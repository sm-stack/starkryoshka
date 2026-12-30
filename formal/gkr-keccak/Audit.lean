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

private def phaseTwo (m : Name) : Bool :=
  [`GkrKeccak.Char2Field, `GkrKeccak.SumcheckZk, `GkrKeccak.OpeningZk,
    `GkrKeccak.Simulator].contains m

private def phaseThree (m : Name) : Bool :=
  [`GkrKeccak.PiopSoundness, `GkrKeccak.Sphincs].contains m

run_cmd do
  let env ← getEnv
  let source ← IO.FS.readFile "GkrKeccak.lean"
  let names := source.splitOn "\n" |>.filterMap fun line =>
    if line.startsWith "#print axioms " then some ((line.drop 14).toString.toName) else none
  if names.isEmpty then throwError "empty audit"
  let mut checked := 0
  let mut third : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if `GkrKeccak |>.isPrefixOf m then
      let path := (m.toString.replace "." "/") ++ ".lean"
      for line in (← IO.FS.readFile path).splitOn "\n" do
        let decl := line.trimAscii.toString
        if decl.startsWith "theorem " || decl.startsWith "@[simp] theorem " then
          let name := ((decl.splitOn "theorem ")[1]!.splitOn " ")[0]!
          unless names.any (fun n => n.getString! == name && env.getModuleIdxFor? n == env.getModuleIdx? m) do
            throwError "missing #print axioms for {name} in {path}"
      for c in data.constants do
        if c.type.hasSorry || (c.value? true).any (·.hasSorry) then
          throwError "incomplete declaration {c.name}"
        -- Include private lemmas as well as the exported constructive results.
        if (phaseTwo m || phaseThree m) && c.isTheorem then
          for dep in ← collectAxioms c.name do
            unless [``propext, ``Quot.sound].contains dep do
              throwError "nonconstructive dependency {dep} in {c.name}"
        if let .axiomInfo _ := c then
          unless (m == `GkrKeccak.GadgetProofs || m == `GkrKeccak.Layout) && certificate c do throwError "unexpected axiom {c.name}"
          checked := checked + 1
  let mut constructive : Nat := 0
  for n in names do
    unless (env.find? n).any (·.isTheorem) do throwError "missing theorem {n}"
    if let some idx := env.getModuleIdxFor? n then
      if phaseThree env.header.moduleNames[idx.toNat]! then third := third + 1
    if (`GkrKeccak.ZK).isPrefixOf n then
      let some idx := env.getModuleIdxFor? n | throwError "missing module for {n}"
      unless phaseTwo env.header.moduleNames[idx.toNat]! do throwError "unaudited module for {n}"
      constructive := constructive + 1
    for dep in ← collectAxioms n do
      if [``propext, ``Classical.choice, ``Quot.sound].contains dep then continue
      let some c := env.find? dep | throwError "unresolved axiom {dep}"
      unless certificate c do throwError "unexpected axiom {dep} in {n}"
      if env.getModuleIdxFor? n == env.getModuleIdx? `GkrKeccak.Frontier ||
          env.getModuleIdxFor? n == env.getModuleIdx? `GkrKeccak.ZkLayout then
        throwError "unexpected native evaluation in {n}"
  logInfo m!"Checked {names.length} exported theorems, {constructive} constructive Phase 2 results, {third} constructive Phase 3 results, {checked} Phase 1 native LRAT certificates"
