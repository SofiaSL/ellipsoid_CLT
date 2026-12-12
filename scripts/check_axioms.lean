import solution
import proof.all

/-!
# Axiom audit

Checks that every declaration of the project that is reachable from the CLT or
from `proof.all` depends on no axiom beyond
`propext`, `Classical.choice` and `Quot.sound`. In particular no `sorry` (`sorryAx`) and no
`native_decide` (`Lean.ofReduceBool`) is allowed.

Run with `lake env lean scripts/check_axioms.lean`. The command fails (non-zero exit status) on
the first violation.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``EllipsoidFitting.CriticalCLT.ellipsoid_threshold_CLT,
      ``EllipsoidFittingChallenge.ellipsoid_threshold_CLT] do
    unless env.contains name do
      throwError "Missing CLT declaration {name}"
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    let userName := (privateToUserName? name).getD name
    if (`EllipsoidFitting).isPrefixOf userName || (`EllipsoidFittingChallenge).isPrefixOf userName then
      let axioms ← Lean.collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "{name} depends on disallowed axiom {axiomName}"
      checked := checked + 1
  logInfo m!"Audited {checked} project declarations: only propext, Classical.choice, Quot.sound."
