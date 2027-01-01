-- Standalone CI audit of the elaborated environment, using only the pinned toolchain.
-- Run from formal/gkr-keccak after `lake build`: lake env lean Audit.lean
import Lean
import GkrKeccak

open Lean Meta

namespace Audit

/-- Axiom policy of one module. Phase 1 may use classical reasoning, except in
the constructive `Collision` and `Frontier`, and only `GadgetProofs`, `Layout`
and `SecurityClaims`, which states their results as `phase1_claims`, may rely on
native `bv_decide` certificates. Phases 2 and 3, with `ProtocolField` and
`SecurityClaimsConstructive`, are constructive. So is `Spec`, which also must not
contain a proof. -/
structure Policy where
  phase : Nat
  classical : Bool := false
  native : Bool := false
  spec : Bool := false

def policy? (m : Name) : Option Policy :=
  if m == `GkrKeccak then
    some { phase := 0 }
  else if m == `GkrKeccak.Spec then
    some { phase := 3, spec := true }
  else if [`GkrKeccak.GadgetProofs, `GkrKeccak.Layout, `GkrKeccak.SecurityClaims].contains m then
    some { phase := 1, classical := true, native := true }
  else if [`GkrKeccak.Collision, `GkrKeccak.Frontier].contains m then
    some { phase := 1 }
  else if [`GkrKeccak.Blueprint, `GkrKeccak.ZkLayout].contains m ||
      (`GkrKeccak.Compiled).isPrefixOf m then
    some { phase := 1, classical := true }
  else if [`GkrKeccak.Char2Field, `GkrKeccak.SumcheckZk, `GkrKeccak.OpeningZk,
      `GkrKeccak.Simulator].contains m then
    some { phase := 2 }
  else if [`GkrKeccak.PiopSoundness, `GkrKeccak.RingSwitch, `GkrKeccak.PairedOpening,
      `GkrKeccak.Sphincs, `GkrKeccak.ProtocolField,
      `GkrKeccak.SecurityClaimsConstructive].contains m then
    some { phase := 3 }
  else
    none

/-- Rejected by name in every module, before the per-phase allowlist. Lean 4.36
replaced the global native-reduction axioms with per-proof auxiliary axioms, but
keep their names in case a toolchain reintroduces them. -/
def forbidden : List Name :=
  [``sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]

/-- The theorem named by a `<theorem>._native.bv_decide.ax_<i>_<j>` axiom. -/
def owner? : Name → Option Name
  | .str (.str (.str thm "_native") "bv_decide") ax => if ax.startsWith "ax_" then thm else none
  | _ => none

/-- Lean 4.36's `bv_decide` adds one axiom per LRAT check, named
`<theorem>._native.bv_decide.ax_<i>_<j>`. Accept it only for an existing theorem
of the same module and with the exact type `verifyBVExpr expr cert = true`. The
audit separately requires that theorem to depend on it. -/
def certificate (env : Environment) (c : ConstantInfo) : Bool := Id.run do
  let .axiomInfo _ := c | return false
  let some thm := owner? c.name | return false
  unless (env.find? thm).any (·.isTheorem) &&
      env.getModuleIdxFor? thm == env.getModuleIdxFor? c.name do
    return false
  let some (ty, lhs, rhs) := c.type.eq? | return false
  return ty.isConstOf ``Bool && rhs.isConstOf ``Bool.true &&
    lhs.isAppOfArity ``Std.Tactic.BVDecide.Reflect.verifyBVExpr 2 &&
    lhs.getAppArgs.all (·.isConst)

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

/-- Whether the compiler made this proof in the specification: a projection of a
structure, or a helper without a source range. -/
def helper (env : Environment) (n : Name) : CoreM Bool := do
  if env.isProjectionFn n then return true
  return !isPrivateName n && !isInstanceCore env n && (generated env n).isSome &&
    (← findDeclarationRanges? n).isNone

/-- Blank out nested block comments and line comments, keeping string literals
so that comment markers inside them are not misread. -/
partial def strip : List Char → Nat → Bool → List Char → List Char
  | [], _, _, acc => acc.reverse
  | '/' :: '-' :: rest, d, false, acc => strip rest (d + 1) false (' ' :: ' ' :: acc)
  | '-' :: '/' :: rest, d + 1, false, acc => strip rest d false (' ' :: ' ' :: acc)
  | c :: rest, d + 1, false, acc => strip rest (d + 1) false ((if c == '\n' then c else ' ') :: acc)
  | '-' :: '-' :: rest, 0, false, acc => strip (rest.dropWhile (· != '\n')) 0 false acc
  | '\\' :: c :: rest, 0, true, acc => strip rest 0 true (c :: '\\' :: acc)
  | '"' :: rest, 0, quoted, acc => strip rest 0 (!quoted) ('"' :: acc)
  | c :: rest, d, quoted, acc => strip rest d quoted (c :: acc)

def identChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''

/-- Occurrence of `token` not preceded by an identifier character. Unless
`prefix` is set, it must also not be followed by one. -/
def occurs (text token : String) («prefix» : Bool := false) : Bool :=
  let parts := text.splitOn token
  (parts.zip parts.tail).any fun (before, after) =>
    !(before.toList.getLast?.any identChar) && («prefix» || !(after.toList.head?.any identChar))

/-- Proof escapes and metaprogramming entry points, with whether to match them
as prefixes (`addDeclWithoutChecking`, `elab_rules`). -/
def banned : List (String × Bool) :=
  [("axiom", false), ("sorry", false), ("admit", false), ("native_decide", false),
    ("unsafe", false), ("implemented_by", false), ("debug.skipKernelTC", false),
    ("addDecl", true), ("addAndCompile", false), ("modifyEnv", false), ("elab", true),
    ("run_cmd", false), ("run_elab", false), ("run_meta", false), ("#eval", false),
    ("initialize", false), ("builtin_initialize", false)]

/-- The module that a library source path defines. -/
def moduleOf (path : System.FilePath) : Name :=
  (path.withExtension "").components.foldl .str .anonymous

/-- Every Lean source of the library, including the root import file. -/
def sources : IO (Array System.FilePath) := do
  let files ← System.FilePath.walkDir "GkrKeccak"
  let mut out : Array System.FilePath := #["GkrKeccak.lean"]
  for f in files do
    if f.extension == some "lean" && !(← f.isDir) then out := out.push f
  return out.qsort (·.toString < ·.toString)

end Audit

open Audit in
run_cmd do
  -- 1. Source hygiene, ignoring comments.
  let files ← sources
  let mut texts : Std.HashMap System.FilePath String := {}
  for path in files do
    let text := String.ofList (strip (← IO.FS.readFile path).toList 0 false [])
    for (token, «prefix») in banned do
      if occurs text token «prefix» then throwError "{path}: forbidden `{token}`"
    -- An `example` leaves no constant for step 2.
    if (policy? (moduleOf path)).any (·.spec) && occurs text "example" then
      throwError "{path}: a proof in the specification"
    texts := texts.insert path text
  -- Every source is an imported module and every imported library module has
  -- a source, so no file escapes the declaration and axiom checks below.
  let found := files.map moduleOf
  let loaded := (← getEnv).header.moduleNames.filter (`GkrKeccak).isPrefixOf
  for m in found do
    unless loaded.contains m do throwError "source module {m} is not imported by GkrKeccak"
  for m in loaded do
    unless found.contains m do throwError "imported module {m} has no source under GkrKeccak"
  -- Activate scoped instances so that `instance` theorems are recognized.
  let mut spaces : NameSet := {}
  for m in (← getEnv).header.moduleNames, data in (← getEnv).header.moduleData do
    if (`GkrKeccak).isPrefixOf m then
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
  let mut certificates : Nat := 0
  let mut exported : Array (Name × Nat) := #[]
  let mut skipped : Std.HashMap String Nat := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless (`GkrKeccak).isPrefixOf m do continue
    let some policy := policy? m | throwError "unclassified module {m}"
    if policy.phase == 0 && !data.constants.isEmpty then
      throwError "the root module {m} must only import and print"
    modules := modules + 1
    for c in data.constants do
      constants := constants + 1
      if let .axiomInfo _ := c then
        unless policy.native && certificate env c do
          throwError "unexpected axiom {c.name} in {m}"
        let some thm := owner? c.name | throwError "unowned certificate {c.name}"
        unless (← collectAxioms thm).contains c.name do
          throwError "certificate {c.name} is not used by {thm}"
        certificates := certificates + 1
        continue
      for dep in ← collectAxioms c.name do
        if forbidden.contains dep then throwError "{c.name} depends on {dep}"
        if dep == ``propext || dep == ``Quot.sound then continue
        if dep == ``Classical.choice && policy.classical then continue
        if policy.native && (env.find? dep).any (certificate env) then
          let some idx := env.getModuleIdxFor? dep | throwError "unresolved {dep}"
          if (policy? env.header.moduleNames[idx.toNat]!).any (·.native) then continue
        throwError "{c.name} in {m} depends on {dep}, outside the Phase {policy.phase} policy"
      -- A proof can also be a definition or an instance. This comes before
      -- `generated`, which skips private theorems and instances.
      if policy.spec && !(c matches .ctorInfo _ | .recInfo _) then
        if c.isTheorem || (← Elab.Command.liftTermElabM (isProp c.type)) then
          unless ← Elab.Command.liftCoreM (helper env c.name) do
            throwError "{c.name} is a proof in the specification {m}"
      unless c.isTheorem do continue
      if let some kind := generated env c.name then
        skipped := skipped.insert kind (skipped.getD kind 0 + 1)
        continue
      unless (← findDeclarationRanges? c.name).isSome do
        throwError "theorem {c.name} in {m} has no source declaration"
      if (`GkrKeccak.ZK).isPrefixOf c.name && policy.phase != 2 then
        throwError "ZK result {c.name} outside a Phase 2 module"
      exported := exported.push (c.name, policy.phase)
  -- 3. The printed axiom report in GkrKeccak.lean lists exactly these theorems.
  -- Read the comment-stripped text, so a commented-out directive does not count.
  let some root := texts.get? "GkrKeccak.lean" | throwError "missing GkrKeccak.lean"
  let mut printed : NameSet := {}
  for line in root.splitOn "\n" do
    if line.startsWith "#print axioms " then
      let n := (line.drop 14).toString.trimAscii.toString.toName
      if printed.contains n then throwError "duplicate #print axioms {n}"
      printed := printed.insert n
  for (n, _) in exported do
    unless printed.contains n do throwError "missing #print axioms {n} in GkrKeccak.lean"
  for n in printed do
    unless exported.any (·.1 == n) do throwError "#print axioms {n} is not an exported theorem"
  let phase (k : Nat) := (exported.filter (·.2 == k)).size
  let detail := skipped.toList.mergeSort (fun a b => a.1 ≤ b.1)
    |>.map (fun (k, v) => s!"{v} {k}") |> ", ".intercalate
  logInfo m!"Audited {files.size} sources and {constants} constants in {modules} modules: \
    {exported.size} exported theorems (Phase 1 {phase 1}, constructive Phase 2 {phase 2}, \
    constructive Phase 3 {phase 3}), {certificates} Phase 1 bv_decide certificates; \
    also checked {detail}"
