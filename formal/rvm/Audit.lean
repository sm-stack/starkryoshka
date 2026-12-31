-- Standalone CI audit of the elaborated environment, using only the pinned toolchain.
-- Run from formal/rvm after `lake build`: lake env lean Audit.lean
import Lean
import Rvm

open Lean Meta

namespace Audit

/-- Axiom policy of one module. Every module may use `propext` and `Quot.sound`.
`Classical.choice` is only for the modules with ring identities, because the
certificates of core's `grobner` depend on it. The commitment with its
extractors, the circuit semantics, the error budget, the exported data and its
comparison with the models are constructive. -/
structure Policy where
  root : Bool := false
  classical : Bool := false

def policy? (m : Name) : Option Policy :=
  if m == `Rvm then
    some { root := true }
  else if [`Rvm.Commitment, `Rvm.Circuit, `Rvm.Drift, `Rvm.Rat, `Rvm.Soundness,
      `Rvm.Compiled.Machines, `Rvm.Compiled.Commit, `Rvm.Compiled.Drift,
      `Rvm.Compiled.Budget].contains m then
    some {}
  else if [`Rvm.Field, `Rvm.Digits, `Rvm.Layout, `Rvm.Restart, `Rvm.Aggregate].contains m then
    some { classical := true }
  else
    none

/-- Rejected by name in every module, before the allowlist. Lean 4.36
replaced the global native-reduction axioms with per-proof auxiliary axioms, but
keep their names in case a toolchain reintroduces them. -/
def forbidden : List Name :=
  [``sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]

/-- Why a theorem constant is not a user-written exported theorem, if it is not. -/
def generated (env : Environment) (n : Name) : Option String := Id.run do
  if isPrivateName n then return some "private"
  -- `_proof_i`, `_simp_i`, `_auxLemma`, `_native` and similar compiler helpers.
  if n.isInternal then return some "internal"
  if env.isProjectionFn n then return some "projection"
  if isInstanceCore env n then return some "instance"
  let .str parent s := n | return none
  let some p := env.find? parent | return none
  let index := s.drop 3
  if (s == "eq_def" || s.startsWith "eq_" && !index.isEmpty && index.all Char.isDigit) &&
      p matches .defnInfo _ then
    return some "equation"
  if ["inj", "injEq", "sizeOf_spec"].contains s && p matches .ctorInfo _ then
    return some "constructor"
  if ["brecOn", "below"].contains s && p matches .inductInfo _ then return some "recursor"
  if s == "congr_simp" then return some "congruence"
  return none

/-- Blank out nested block comments, line comments and character literals,
keeping string literals and escaped identifiers `«…»` so that comment markers
inside them are not misread. A quote after an identifier character is part of the
identifier. -/
partial def strip : List Char → Nat → Bool → List Char → List Char
  | [], _, _, acc => acc.reverse
  | '/' :: '-' :: rest, d, false, acc => strip rest (d + 1) false (' ' :: ' ' :: acc)
  | '-' :: '/' :: rest, d + 1, false, acc => strip rest d false (' ' :: ' ' :: acc)
  | c :: rest, d + 1, false, acc => strip rest (d + 1) false ((if c == '\n' then c else ' ') :: acc)
  | '-' :: '-' :: rest, 0, false, acc => strip (rest.dropWhile (· != '\n')) 0 false acc
  | '\\' :: c :: rest, 0, true, acc => strip rest 0 true (c :: '\\' :: acc)
  | '\'' :: rest, 0, false, acc =>
    let literal := match rest with
      | '\\' :: _ :: rest => some ((rest.dropWhile (· != '\'')).drop 1)
      | _ :: '\'' :: rest => some rest
      | _ => none
    match literal with
    | some rest' =>
      if acc.head?.any isIdRest then strip rest 0 false ('\'' :: acc)
      else strip rest' 0 false (' ' :: acc)
    | none => strip rest 0 false ('\'' :: acc)
  | '«' :: rest, 0, false, acc =>
    let (name, rest) := rest.span (· != '»')
    strip rest 0 false (name.reverse ++ '«' :: acc)
  | '"' :: rest, 0, quoted, acc => strip rest 0 (!quoted) ('"' :: acc)
  | c :: rest, d, quoted, acc => strip rest d quoted (c :: acc)

/-- The scanner must not lose track of strings or escaped identifiers, or a comment
marker in one could hide the code after it. -/
def stripTests : List (String × String) :=
  [("'\"' sorry -- x", "  sorry "), ("'\\\"' sorry", "  sorry"), ("'\\'' \"--\" a", "  \"--\" a"),
    ("'\\\\' b", "  b"), ("'\\x22' b", "  b"), ("⟨'\"', c⟩", "⟨ , c⟩"), ("h' '\"' d", "h'   d"),
    ("f'' x' y", "f'' x' y"), ("\"'\" -- e", "\"'\" "), ("/- '\"' -/ g", "          g"),
    ("«--» set_option a", "«--» set_option a"), ("«/-» sorry", "«/-» sorry"),
    ("a.«-/ \"».b sorry -- c", "a.«-/ \"».b sorry "), ("'«' sorry -- »", "  sorry "),
    ("\"«\" -- »", "\"«\" "), ("/- « -/ g", "        g")]

def identChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''

/-- Occurrence of `token` not preceded by an identifier character. Unless
`prefix` is set, it must also not be followed by one. -/
def occurs (text token : String) («prefix» : Bool := false) : Bool :=
  let parts := text.splitOn token
  (parts.zip parts.tail).any fun (before, after) =>
    !(before.toList.getLast?.any identChar) && («prefix» || !(after.toList.head?.any identChar))

/-- Proof escapes, native evaluation and metaprogramming entry points, with
whether to match them as prefixes (`addDeclWithoutChecking`, `elab_rules`). -/
def banned : List (String × Bool) :=
  [("axiom", false), ("sorry", false), ("admit", false), ("native_decide", false),
    ("bv_decide", false), ("ofReduceBool", false), ("ofReduceNat", false),
    ("trustCompiler", false), ("unsafe", false), ("implemented_by", false), ("extern", false),
    ("debug.skipKernelTC", false), ("addDecl", true), ("addAndCompile", false),
    ("modifyEnv", false), ("elab", true), ("by_elab", false), ("macro", true), ("syntax", false),
    ("notation", true), ("simproc", true), ("dsimproc", true), ("run_cmd", false),
    ("run_elab", false), ("run_meta", false), ("run_tac", false), ("#eval", false),
    ("initialize", false), ("builtin_initialize", false),
    -- `«debug».skipKernelTC` sets the same option as the name above.
    ("set_option", false),
    -- Raw strings, which `strip` does not parse.
    ("r\"", true), ("r#", true)]

/-- The module that a library source path defines. -/
def moduleOf (path : System.FilePath) : Name :=
  (path.withExtension "").components.foldl .str .anonymous

/-- Every Lean source of the library, including the root import file. -/
def sources : IO (Array System.FilePath) := do
  let files ← System.FilePath.walkDir "Rvm"
  let mut out : Array System.FilePath := #["Rvm.lean"]
  for f in files do
    if f.extension == some "lean" && !(← f.isDir) then out := out.push f
  return out.qsort (·.toString < ·.toString)

end Audit

open Audit in
run_cmd do
  for (text, stripped) in stripTests do
    let found := String.ofList (strip text.toList 0 false [])
    unless found == stripped do throwError "strip: {repr text} becomes {repr found}"
  -- 1. Source hygiene, ignoring comments.
  let files ← sources
  let mut texts : Std.HashMap System.FilePath String := {}
  for path in files do
    let text := String.ofList (strip (← IO.FS.readFile path).toList 0 false [])
    for (token, «prefix») in banned do
      if occurs text token «prefix» then throwError "{path}: forbidden `{token}`"
    -- Step 2 repeats this for the imports that Lean read.
    for line in text.splitOn "\n" do
      if occurs line "import" && !line.startsWith "import Rvm." then
        throwError "{path}: `{line}` is not an import of this library"
    texts := texts.insert path text
  -- Every source is an imported module and every imported library module has
  -- a source, so no file escapes the declaration and axiom checks below.
  let found := files.map moduleOf
  let loaded := (← getEnv).header.moduleNames.filter (`Rvm).isPrefixOf
  for m in found do
    unless loaded.contains m do throwError "source module {m} is not imported by Rvm"
  for m in loaded do
    unless found.contains m do throwError "imported module {m} has no source under Rvm"
  -- Activate scoped instances so that `instance` theorems are recognized.
  let mut spaces : NameSet := {}
  for m in (← getEnv).header.moduleNames, data in (← getEnv).header.moduleData do
    if (`Rvm).isPrefixOf m then
      for c in data.constants do
        let mut p := c.name.getPrefix
        while !p.isAnonymous do
          spaces := spaces.insert p
          p := p.getPrefix
  for ns in spaces do
    activateScoped ns
  let env ← getEnv
  -- 2. Every constant of every library module, against its module policy.
  let mut modules : Nat := 0
  let mut constants : Nat := 0
  let mut exported : Array (Name × Bool) := #[]
  let mut skipped : Std.HashMap String Nat := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless (`Rvm).isPrefixOf m do continue
    let some policy := policy? m | throwError "unclassified module {m}"
    if policy.root && !data.constants.isEmpty then
      throwError "the root module {m} must only import and print"
    -- Without `import Lean` the elaborator API is not even in scope. `Init` is
    -- the implicit import of every module.
    for i in data.imports do
      unless i.module == `Init || (`Rvm).isPrefixOf i.module do
        throwError "{m} imports {i.module} from outside this library"
    modules := modules + 1
    for c in data.constants do
      constants := constants + 1
      if c matches .axiomInfo _ then throwError "unexpected axiom {c.name} in {m}"
      for dep in ← collectAxioms c.name do
        if forbidden.contains dep then throwError "{c.name} depends on {dep}"
        if dep == ``propext || dep == ``Quot.sound then continue
        if dep == ``Classical.choice && policy.classical then continue
        throwError "{c.name} in {m} depends on {dep}, outside the module policy"
      unless c.isTheorem do continue
      if let some kind := generated env c.name then
        skipped := skipped.insert kind (skipped.getD kind 0 + 1)
        continue
      unless (← findDeclarationRanges? c.name).isSome do
        throwError "theorem {c.name} in {m} has no source declaration"
      exported := exported.push (c.name, policy.classical)
  -- 3. The printed axiom report in Rvm.lean lists exactly these theorems.
  -- Read the comment-stripped text, so a commented-out directive does not count.
  let some root := texts.get? "Rvm.lean" | throwError "missing Rvm.lean"
  let mut printed : NameSet := {}
  for line in root.splitOn "\n" do
    if line.startsWith "#print axioms " then
      let n := (line.drop 14).toString.trimAscii.toString.toName
      if printed.contains n then throwError "duplicate #print axioms {n}"
      printed := printed.insert n
  for (n, _) in exported do
    unless printed.contains n do throwError "missing #print axioms {n} in Rvm.lean"
  for n in printed do
    unless exported.any (·.1 == n) do throwError "#print axioms {n} is not an exported theorem"
  let constructive := (exported.filter (!·.2)).size
  let detail := skipped.toList.mergeSort (fun a b => a.1 ≤ b.1)
    |>.map (fun (k, v) => s!"{v} {k}") |> ", ".intercalate
  logInfo m!"Audited {files.size} sources and {constants} constants in {modules} modules: \
    {exported.size} exported theorems, {constructive} of them in constructive modules, \
    and no native evaluation; also checked {detail}"
