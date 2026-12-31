import solution
import Lean.Util.CollectAxioms
import Lean.DeclarationRange

/-!
# Axiom and dependency audit for the ellipsoid CLT

Check declarations by source module, including private lemmas, instances and
lemmas in Mathlib namespaces. Trace the public statement through Lean's proof
terms to check that it still uses the simplified arguments.
-/

open Lean Elab Command
open EllipsoidFitting.CriticalCLT

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let isLocal := fun (name : Name) => match env.getModuleIdxFor? name with
    | some i => [`Ellipsoid, `main, `solution].contains env.header.moduleNames[i.toNat]!.getRoot
    | none => false
  let mut checked : Nat := 0
  for mod in env.header.moduleNames do
    if [`roadmap, `proof, `model, `graph, `linalg, `quantitative, `random_matrix,
        `tighter, `definitions].contains mod.getRoot then
      throwError "Archived module {mod} in the public CLT"
  for (name, _) in env.constants.toList do
    if isLocal name then
      for axiomName in ← Lean.collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on disallowed axiom {axiomName}"
      checked := checked + 1
  let mut pending := [``EllipsoidFittingChallenge.ellipsoid_threshold_CLT]
  let mut visited : NameSet := {}
  -- Overlapping declaration ranges count once, including mutual definitions.
  let mut lines : Std.HashSet (Name × Nat) := {}
  while let name :: rest := pending do
    pending := rest
    if visited.contains name || !isLocal name then continue
    visited := visited.insert name
    let some decl := env.find? name | throwError "Cannot read {name}"
    if let some r ← findDeclarationRanges? name then
      let some idx := env.getModuleIdxFor? name | throwError "No source module for {name}"
      let mod := env.header.moduleNames[idx.toNat]!
      for i in [r.range.pos.line:r.range.endPos.line + 1] do
        lines := lines.insert (mod, i)
    pending := decl.getUsedConstantsAsSet.toList ++ pending
  for name in [``ellipsoid_threshold_CLT, ``infinite_threshold_CLT, ``map_infiniteLastFit,
      ``tail_infiniteLastFit, ``fitting_window, ``fit_limit_of_pilot, ``surplus_CLT,
      ``pilotCompletion, ``pilotExclusion, ``Offset.ScoreTest.excludes,
      ``Separator.Soft.common_weight_bound, ``AngularCoefficient.gaussian_mean_eq,
      ``AngularCoefficient.gaussian_mean_eq_drift,
      ``SectionCone.laplace_step, ``SectionCone.characteristic_step,
      ``RowVariation.monomial_weight, ``GOE.Mixed.scalar_exact, ``Level.scalarGap_trace,
      ``Level.invert_window, ``Level.weightedMean_scalar, ``Level.weightedMean_bound,
      ``Level.late_scalar, ``Level.Free.late_scalar, ``PilotWidth.Late.Control.scalar_bound,
      ``Offset.adequate_loss_tail, ``Offset.RowTest.compare, ``Offset.Gibbs.moment_bounds,
      ``Spectral.Transport.Coupled.inward,
      ``Separator.Light.tests_width, ``Separator.Light.frozen_bound, ``Separator.Light.condition_bound,
      ``Separator.Light.certify, ``Separator.Light.uniform, ``Separator.marginEstimate,
      ``Separator.Soft.smooth_comparison, ``Separator.Soft.game_derivatives, ``Separator.Soft.pay_rows,
      ``Level.Joint.transport, ``Spectral.binMean_jensen, ``Spectral.support_fine,
      ``Offset.Score.drift_cost_all_sizes] do
    unless visited.contains name do throwError "CLT proof does not use {name}"
  -- These limits and covariance estimates belong to the supplementary argument.
  -- They remain subject to the axiom check above.
  for name in [``PilotWidth.surplus_of_centered_losses, ``PilotWidth.centered_loss_CLT,
      ``PilotWidth.predictable_variance, ``PilotWidth.diagonal_transport, ``Covariance.transport,
      ``CenteredLoss.gaussian_limit, ``CenteredLoss.joint_gaussian_limit] do
    if visited.contains name then
      throwError "CLT proof unexpectedly uses the companion centered-loss argument {name}"
  -- Each branch must use the common theorem. Merely importing it is insufficient.
  for (roots, shared) in [
      ([``surplus_CLT], [``surplus_CLT_of_energy, ``initialEnergyCLT, ``pilotStep, ``pilotChar_limit,
        ``pilotEnergyConcentration_of_step, ``PilotWidth.pilotStep_of_truncation]),
      ([``Level.Joint.coupling], [``Level.Joint.spread_second, ``Level.Joint.second, ``Level.Joint.close,
        ``Level.Joint.midpoint_mem, ``Level.Joint.mixture_gap]),
      ([``lastSeparator_of_not_cappedFit, ``Separator.exists_normalized], [``separator_after]),
      -- Check each conditional game before the second argument imports
      -- the first via the dual bound and the corrected cone's width.
      ([``Separator.Light.frozen_bound, ``Separator.frozen_bound],
        [``Separator.Soft.game_tail, ``Separator.Soft.netGame_mean]),
      ([``Level.Joint.capControl, ``Level.Joint.freeControl], [``Level.window_of_control, ``Level.invert_window]),
      ([``Offset.quadratic_rows, ``Separator.Soft.transfer], [``Offset.Lift.compare, ``Offset.Gibbs.moment_bounds]),
      ([``pilotCompletion, ``Offset.Score.signed_width], [``Spectral.support_comparison, ``Spectral.Transport.Coupled.inward])] do
    for root in roots do
      unless visited.contains root do throwError "CLT proof does not use {root}"
      let mut todo := [root]
      let mut seen : NameSet := {}
      while let n :: rest := todo do
        todo := rest
        if seen.contains n || !visited.contains n then continue
        seen := seen.insert n
        let some decl := env.find? n | throwError "Cannot read {n}"
        todo := decl.getUsedConstantsAsSet.toList ++ todo
      for name in shared do
        unless seen.contains name do throwError "{root} does not use {name}"
  logInfo m!"Audited {checked} declarations. Only propext, Classical.choice and Quot.sound are used."
  logInfo m!"The CLT uses all checked simplifications and reaches {visited.toList.length} project declarations."
  logInfo m!"The reached declarations cover {lines.size} distinct lines of project source."
