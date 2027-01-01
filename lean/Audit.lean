import ParallelSampling
import Lean.Util.CollectAxioms

/-! Reject nonstandard dependencies, including unfinished proofs.
Run with `lake env lean Audit.lean` after building the library. -/

open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut deps : Array Name := #[]
  for (name, info) in env.constants do
    unless (`ParallelSampling).isPrefixOf name do continue
    if let .axiomInfo _ := info then throwError "Project axiom: {name}"
    if !info.isTheorem then continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
      unless deps.contains ax do deps := deps.push ax
    unless name.isInternal do count := count + 1
  if count == 0 then throwError "No project theorems found"
  logInfo m!"Checked {count} named theorems. Axioms: {deps.toList}"
