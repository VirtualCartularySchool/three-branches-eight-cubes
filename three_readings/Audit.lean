import ThreeReadings
import Lean

/- Standalone fail-closed audit. Enumerate each imported project's module table
   (including generated and private names), independently of namespace or spelling.
   A declaration of kind axiom is forbidden even if unreachable from the results. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd
  let modules := #[`ThreeReadings]
  let allowed := #[`propext, `Quot.sound]
  let env ← getEnv
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let mut used : Array Name := #[]
  for modName in modules do
    let some idx := env.getModuleIdx? modName
      | throwError "missing module {modName}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    let mut nth : Nat := 0
    for n in names do
      let some info := env.find? n
        | throwError "missing declaration {modName} {n}"
      unless env.getModuleIdxFor? n == some idx do
        throwError "unexpected owner of {n} in {modName}"
      if info.isAxiom then
        throwError "project axiom {modName} {n}"
      let ax ← Lean.collectAxioms n
      for a in ax do
        unless allowed.contains a do
          throwError "forbidden dependency {a} in {modName} {n}"
        unless used.contains a do
          used := used.push a
      let kind := if info.isTheorem then "theorem" else "other"
      logInfo s!"DECL {modName} {kind} {n} {ax}"
      if info.isTheorem then
        nth := nth + 1
    logInfo s!"MODULE {modName} declarations={names.size} theoremConstants={nth}"
    total := total + names.size
    thms := thms + nth
  for n in #[`ThreeReadings.observe_linear, `ThreeReadings.three_iff, `ThreeReadings.third,
             `ThreeReadings.two_determine, `ThreeReadings.two_iff, `ThreeReadings.reconstruct,
             `ThreeReadings.pair_unique, `ThreeReadings.one_insufficient,
             `ThreeReadings.increments_110] do
    let some info := env.find? n | throwError "missing result {n}"
    unless info.isTheorem && env.getModuleIdxFor? n == env.getModuleIdx? `ThreeReadings do
      throwError "expected theorem of ThreeReadings: {n}"
  if total == 0 then
    throwError "empty audit"
  logInfo s!"PASS modules={modules.size} declarations={total} theoremConstants={thms} projectAxioms=0 forbidden=0 used={used}"
