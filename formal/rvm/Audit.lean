-- Standalone CI audit of the elaborated environment, using only the pinned toolchain.
-- Run from formal/rvm after `lake build`: lake env lean Audit.lean
import Lean
import Rvm

open Lean Meta

namespace Audit

/-- Axiom policy of one module. Every module may use `propext` and `Quot.sound`.
`Classical.choice` is only for the modules with ring identities, because the
certificates of core's `grobner` depend on it, and for what follows from them. Three modules
also use it themselves. `Memory` calls `Classical.byContradiction` in `Bus.supplier` and
`Trace.flag_one`, `Reflect.Queries` takes one opening for each query with `Classical.choose` in
`checkQueries_sound`, and `ProductionChildren` takes one proof for each child.
The commitment with its extractors, the circuit semantics, the packing, the check of a whole
program, the schedule of WHIR, the error budget with its derivation, the exported data, its
comparison with the models and the evaluated checks of the four programs and of the recorded runs
of `air.rs` are constructive, and so are the specification and `constructive_security_claims`.
A module of the specification has no proof that a person wrote, and imports exactly
`imports`, so that its text shows what it depends on. -/
structure Policy where
  root : Bool := false
  classical : Bool := false
  imports : Option (List Name) := none

/-- The modules that a reviewer reads, with their imports. -/
def specs : List (Name × List Name) :=
  [(`Rvm.Spec.Types, [`Rvm.Field, `Rvm.Rat]),
    (`Rvm.Spec.Inputs, [`Rvm.Spec.Types, `Rvm.Memory, `Rvm.Chain, `Rvm.Compiled.Aggregate2,
      `Rvm.Compiled.Aggregate4, `Rvm.Compiled.Air, `Rvm.Compiled.Budget,
      `Rvm.Compiled.Drift, `Rvm.Compiled.Machines, `Rvm.Compiled.Production,
      `Rvm.Compiled.Shrink2, `Rvm.Compiled.Shrink4, `Rvm.Compiled.Verifier, `Rvm.Children]),
    (`Rvm.Spec.Claims, [`Rvm.Spec.Types, `Rvm.Spec.Inputs, `Rvm.Commitment, `Rvm.Circuit,
      `Rvm.Restart, `Rvm.Digits, `Rvm.Soundness, `Rvm.Production, `Rvm.Batch, `Rvm.Chips,
      `Rvm.Poseidon2, `Rvm.Memory, `Rvm.AirSkip, `Rvm.Chain, `Rvm.Trace, `Rvm.ProgramTrace,
      `Rvm.Transcript,
      `Rvm.Frobenius, `Rvm.Schedule, `Rvm.Verifier, `Rvm.Children, `Rvm.Soundcalc.Jbr,
      `Rvm.Soundcalc.Whir, `Rvm.Soundcalc.RvmLayer, `Rvm.Soundcalc.BinaryWhir,
      `Rvm.Soundcalc.Profiles])]

def policy? (m : Name) : Option Policy :=
  if m == `Rvm then
    some { root := true }
  else if [`Rvm.Commitment, `Rvm.Circuit, `Rvm.Pack, `Rvm.Drift, `Rvm.Rat, `Rvm.Soundness,
      `Rvm.Compiled.Machines, `Rvm.Compiled.Commit, `Rvm.Compiled.Production,
      `Rvm.Compiled.Drift, `Rvm.Compiled.Budget, `Rvm.Compiled.Poseidon2Keys,
      `Rvm.Compiled.Verifier, `Rvm.Compiled.Aggregate2, `Rvm.Compiled.Aggregate2Cert,
      `Rvm.Compiled.Aggregate4, `Rvm.Compiled.Aggregate4Cert, `Rvm.Compiled.Shrink2,
      `Rvm.Compiled.Shrink2Cert, `Rvm.Compiled.Shrink4, `Rvm.Compiled.Shrink4Cert,
      `Rvm.Compiled.Air, `Rvm.Compiled.AirCert, `Rvm.AirChecks, `Rvm.Reflect.Dag, `Rvm.Schedule,
      `Rvm.FullProgram, `Rvm.Reflect.Table, `Rvm.Reflect.Evidence, `Rvm.Reflect.Equality,
      `Rvm.Reflect.Tampered, `Rvm.ProductionChecks2, `Rvm.ProductionChecks4,
      `Rvm.ProductionChecksShrink2, `Rvm.ProductionChecksShrink4, `Rvm.Soundcalc.Jbr,
      `Rvm.Soundcalc.Whir, `Rvm.Soundcalc.RvmLayer, `Rvm.Soundcalc.BinaryWhir,
      `Rvm.Soundcalc.Profiles, `Rvm.Soundcalc.Tampered,
      `Rvm.SecurityClaimsConstructive].contains m then
    some {}
  else if [`Rvm.Field, `Rvm.Digits, `Rvm.Layout, `Rvm.Restart, `Rvm.Aggregate,
      `Rvm.Production, `Rvm.Batch, `Rvm.Chips, `Rvm.Poseidon2, `Rvm.Memory, `Rvm.Chain,
      `Rvm.Trace, `Rvm.Transcript, `Rvm.Frobenius, `Rvm.Verifier, `Rvm.Children,
      `Rvm.ProgramTrace, `Rvm.Reflect.Arithmetic, `Rvm.Reflect.Combinators,
      `Rvm.Reflect.Tape, `Rvm.Reflect.Queries, `Rvm.Reflect.Checks, `Rvm.Reflect.Selectors,
      `Rvm.Reflect.Feasibility, `Rvm.Reflect.Row, `Rvm.Reflect.Permutation, `Rvm.Reflect.Relation,
      `Rvm.Reflect.Bus, `Rvm.Reflect.Terms, `Rvm.Reflect.Lookups, `Rvm.Reflect.Chips,
      `Rvm.Reflect.Folds, `Rvm.Reflect.ThirdRow, `Rvm.Reflect.Air, `Rvm.Reflect.Certificate,
      `Rvm.Reflect.Wrapper, `Rvm.Reflect.Operations, `Rvm.Reflect.Recorded, `Rvm.AirEquiv,
      `Rvm.AirSkip, `Rvm.ProductionChildren, `Rvm.ProductionShrink,
      `Rvm.SecurityClaims].contains m then
    some { classical := true }
  else
    (specs.lookup m).map fun imports => { imports }

/-- Rejected by name in every module, before the allowlist. Lean 4.36
replaced the global native-reduction axioms with per-proof auxiliary axioms, but
keep their names in case a toolchain reintroduces them. -/
def forbidden : List Name :=
  [``sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]

/-- Why a theorem constant is not a user-written exported theorem, if it is not. A name alone
is no reason: what has a source range was written by a person, also as `T.below` or
`T.brecOn.eq`. Only a private theorem, a projection or an instance may have one. -/
def generated (n : Name) : CoreM (Option String) := do
  let env ← getEnv
  if isPrivateName n then return some "private"
  if env.isProjectionFn n then return some "projection"
  if isInstanceCore env n then return some "instance"
  if (← findDeclarationRanges? n).isSome then return none
  -- `_proof_i`, `_simp_i`, `_auxLemma`, `_native` and similar compiler helpers.
  if n.isInternal then return some "internal"
  let .str parent s := n | return none
  let some p := env.find? parent | return none
  let index := s.drop 3
  if (s == "eq_def" || s.startsWith "eq_" && !index.isEmpty && index.all Char.isDigit) &&
      p matches .defnInfo _ then
    return some "equation"
  if ["inj", "injEq", "sizeOf_spec"].contains s && p matches .ctorInfo _ then
    return some "constructor"
  if ["brecOn", "below"].contains s && p matches .inductInfo _ then return some "recursor"
  -- `brecOn.eq`, for the `brecOn` that the compiler registers for a recursive type.
  if s == "eq" && isBRecOnRecursor env parent then return some "recursor"
  if s == "congr_simp" then return some "congruence"
  return none

/-- Whether the compiler made this proof in a module of the specification. Names do
not decide it: a projection is one by its structure, and no other helper has a
source range. A private theorem or an instance is never a helper. -/
def helper (n : Name) : CoreM Bool := do
  let env ← getEnv
  if env.isProjectionFn n then return true
  return !isPrivateName n && !isInstanceCore env n && (← generated n).isSome &&
    (← findDeclarationRanges? n).isNone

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
    ("notation", true), ("infix", true), ("prefix", false), ("postfix", false),
    ("simproc", true), ("dsimproc", true), ("run_cmd", false),
    ("run_elab", false), ("run_meta", false), ("run_tac", false), ("#eval", false),
    ("initialize", false), ("builtin_initialize", false),
    -- `«debug».skipKernelTC` sets the same option as the name above.
    ("set_option", false),
    -- Raw strings, which `strip` does not parse.
    ("r\"", true), ("r#", true),
    -- Strings with terms inside. `strip` ends them at the first inner quote.
    ("s!", true), ("f!", true), ("m!", true), ("println!", true), ("dbg_trace", true)]

/-- The text without comments, and the first forbidden token in it. -/
def scan (source : String) : String × Option String :=
  let text := String.ofList (strip source.toList 0 false [])
  (text, (banned.find? fun (token, «prefix») => occurs text token «prefix»).map (·.1))

/-- Sources with the token that must reject them. In the first five an inner
quote ends the string for `strip`, which then takes the code after it for a comment. -/
def scanTests : List (String × Option String) :=
  [("s!\"{\"--\"}\" sorry", some "s!"), ("f! \"{\"/-\"}\" axiom a : False", some "f!"),
    ("(m!\"{\"--\"}\") sorry", some "m!"), ("println! \"{\"--\"}\"", some "println!"),
    ("dbg_trace \"{\"--\"}\"", some "dbg_trace"), ("r\"\\\"", some "r\""),
    ("«--» set_option a", some "set_option"), ("'\"' sorry -- x", some "sorry"),
    ("local infixl:65 \" ⊕ \" => f", some "infix"), ("prefix:max \"√\" => f", some "prefix"),
    ("scoped postfix:max \"!\" => f", some "postfix"),
    -- Names and comments with the same letters are accepted.
    ("xs! + foldr! -- s!\"{sorry}\"", none), ("axioms ≠ sorry_free /- axiom -/", none),
    ("List.prefix_append xs.isPrefixOf", none)]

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
  for (text, token) in scanTests do
    unless (scan text).2 == token do throwError "scan: {repr text} gives {repr (scan text).2}"
  -- 1. Source hygiene, ignoring comments.
  let files ← sources
  let mut texts : Std.HashMap System.FilePath String := {}
  for path in files do
    let (text, forbidden?) := scan (← IO.FS.readFile path)
    if let some token := forbidden? then throwError "{path}: forbidden `{token}`"
    -- An `example` leaves no constant for step 2.
    if (specs.lookup (moduleOf path)).isSome && occurs text "example" then
      throwError "{path}: a proof in the specification"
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
  let mut uses : Std.HashMap String Nat := {}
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
    if let some imports := policy.imports then
      unless data.imports.toList.map (·.module) |>.filter (· != `Init) |>.isPerm imports do
        throwError "{m} does not import exactly {imports}"
    modules := modules + 1
    for c in data.constants do
      constants := constants + 1
      if c matches .axiomInfo _ then throwError "unexpected axiom {c.name} in {m}"
      let axioms ← collectAxioms c.name
      for dep in axioms do
        if forbidden.contains dep then throwError "{c.name} depends on {dep}"
        if dep == ``propext || dep == ``Quot.sound then continue
        if dep == ``Classical.choice && policy.classical then continue
        throwError "{c.name} in {m} depends on {dep}, outside the module policy"
      -- A proof can also be a definition or an instance. This comes before
      -- `generated`, which skips private theorems and instances.
      if policy.imports.isSome && !(c matches .ctorInfo _ | .recInfo _) then
        if c.isTheorem || (← Elab.Command.liftTermElabM (isProp c.type)) then
          unless ← Elab.Command.liftCoreM (helper c.name) do
            throwError "{c.name} is a proof in the specification {m}"
      unless c.isTheorem do continue
      if let some kind ← Elab.Command.liftCoreM (generated c.name) then
        skipped := skipped.insert kind (skipped.getD kind 0 + 1)
        continue
      unless (← findDeclarationRanges? c.name).isSome do
        throwError "theorem {c.name} in {m} has no source declaration"
      exported := exported.push (c.name, policy.classical)
      let used := if axioms.isEmpty then "no axiom" else
        " + ".intercalate ((axioms.qsort Name.lt).map toString).toList
      uses := uses.insert used (uses.getD used 0 + 1)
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
  let list := fun (counts : Std.HashMap String Nat) =>
    counts.toList.mergeSort (fun a b => a.1 ≤ b.1)
      |>.map (fun (k, v) => s!"{v} {k}") |> ", ".intercalate
  logInfo m!"Audited {files.size} sources and {constants} constants in {modules} modules: \
    {exported.size} exported theorems, {constructive} of them in constructive modules, \
    and no native evaluation; also checked {list skipped}\n\
    Axioms of the exported theorems: {list uses}"
