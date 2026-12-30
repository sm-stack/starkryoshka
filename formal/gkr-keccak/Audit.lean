-- Standalone CI check using only the pinned toolchain's elaborator API.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import GkrKeccak

open Lean

/-- Lean 4.36's nativeEqTrue generates one dependency per LRAT check. Check
its type as well as its name, including certificates in private lemmas. -/
private def certificate (c : ConstantInfo) : Bool := Id.run do
  let some (ty, lhs, rhs) := c.type.eq? | return false
  return c.name.toString.contains "._native.bv_decide.ax_" &&
    ty.isConstOf ``Bool && rhs.isConstOf ``Bool.true &&
    lhs.isAppOfArity ``Std.Tactic.BVDecide.Reflect.verifyBVExpr 2 &&
    lhs.getAppArgs.all (·.isConst)

run_cmd do
  let env ← getEnv
  let source ← IO.FS.readFile "GkrKeccak.lean"
  let names := source.splitOn "\n" |>.filterMap fun line =>
    if line.startsWith "#print axioms " then some ((line.drop 14).toString.toName) else none
  if names.isEmpty then throwError "empty audit"
  let mut checked := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if `GkrKeccak |>.isPrefixOf m then
      let path := (m.toString.replace "." "/") ++ ".lean"
      for line in (← IO.FS.readFile path).splitOn "\n" do
        if line.trimAscii.startsWith "theorem " then
          let name := (line.trimAscii.toString.splitOn " ")[1]!
          unless names.any (fun n => n.getString! == name && env.getModuleIdxFor? n == env.getModuleIdx? m) do
            throwError "missing #print axioms for {name} in {path}"
      for c in data.constants do
        if c.type.hasSorry || (c.value? true).any (·.hasSorry) then
          throwError "incomplete declaration {c.name}"
        if let .axiomInfo _ := c then
          unless (m == `GkrKeccak.GadgetProofs || m == `GkrKeccak.Layout) && certificate c do throwError "unexpected axiom {c.name}"
          checked := checked + 1
  for n in names do
    unless (env.find? n).any (·.isTheorem) do throwError "missing theorem {n}"
    for dep in ← collectAxioms n do
      if [``propext, ``Classical.choice, ``Quot.sound].contains dep then continue
      let some c := env.find? dep | throwError "unresolved axiom {dep}"
      unless certificate c do throwError "unexpected axiom {dep} in {n}"
      if env.getModuleIdxFor? n == env.getModuleIdx? `GkrKeccak.Frontier ||
          env.getModuleIdxFor? n == env.getModuleIdx? `GkrKeccak.ZkLayout then
        throwError "unexpected native evaluation in {n}"
  logInfo m!"Checked {names.length} exported theorems and {checked} native LRAT certificates"
