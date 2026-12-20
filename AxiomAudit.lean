import Lean
import ThreeBranchesSupplementBridge

/-!
Lists the axioms behind every declaration of the namespace `ThreeBranches.Supplement`
(both Lean files of section 8).  This file proves nothing.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut total : Nat := 0
  let mut theorems : Nat := 0
  let mut noAxioms : Nat := 0
  let mut other : Array (Name × Name) := #[]
  let names := env.constants.fold (init := (#[] : Array Name)) fun acc name _ =>
    if (`ThreeBranches.Supplement).isPrefixOf name then acc.push name else acc
  for name in names.qsort (fun a b => a.toString < b.toString) do
    let axs ← collectAxioms name
    total := total + 1
    if let some (.thmInfo _) := env.find? name then
      theorems := theorems + 1
    if axs.isEmpty then
      noAxioms := noAxioms + 1
    for a in axs do
      unless allowed.contains a do
        other := other.push (name, a)
  logInfo m!"declarations in ThreeBranches.Supplement: {total}; theorems among them: {theorems}; without any axiom: {noAxioms}; axioms other than propext, Classical.choice, Quot.sound: {other}"
