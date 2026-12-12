import roadmap.ellipsoid_clt
import roadmap.ellipsoid_clt_signed_gap
import Lean.Util.CollectAxioms

/-!
# Shortest dependency paths for the two critical-window laws

Follow each declaration to constants in its type and body. A hypothesis such as
`ShiftedFitProfile` is visible in the type even when the proof has no admissions.
For admitted nodes we also report paths to either coefficient using only the
statement and definitions. Imported Mathlib and production lemmas are leaves
for this local graph. The axiom checks use the full dependency closure.
-/

open Lean Filter EllipsoidFitting.CriticalCLT
open scoped Topology

namespace CriticalPaths

/- The reference coefficient and limiting variance in the original moment problem. -/
example (t : ℝ) :
    Tendsto (fun d : ℕ => (statDimension d t - haarCenter d) / (d : ℝ))
      atTop (𝓝 (-(16 / (9 * Real.pi^2)) * t)) ∧
    Tendsto (fun d : ℕ => projEnergyVar d t / (d : ℝ)^2)
      atTop (𝓝 (4/Real.pi^2 - 1/4 + 1/2)) :=
  deformed_energy_moments t

private def inGraph (n : Name) : Bool :=
  (`EllipsoidFitting.CriticalCLT).isPrefixOf n ||
    n.toString.contains ".EllipsoidFitting.CriticalCLT." ||
    (`AngularCoefficient).isPrefixOf n

private def label (n : Name) : String :=
  n.toString.replace "EllipsoidFitting.CriticalCLT." ""

private def edges (c : ConstantInfo) (statements : Bool) : Array Name :=
  c.type.getUsedConstants ++ if statements && c.isTheorem then #[] else
    ((c.value? true).map Expr.getUsedConstants).getD #[]

/-- Breadth-first search with one reversed shortest path per reachable declaration. -/
private partial def paths (env : Environment) (root : Name) (statements := false) :
    Array (List Name) := Id.run do
  let mut queue := #[[root]]
  let mut seen := (∅ : NameSet).insert root
  let mut i := 0
  while i < queue.size do
    let p := queue[i]!
    i := i + 1
    let some c := env.find? p.head! | continue
    for x in edges c statements do
      if inGraph x && !seen.contains x then
        queue := queue.push (x :: p)
        seen := seen.insert x
  return queue

private def showPath (p : List Name) : String :=
  s!"{p.length - 1}  " ++ String.intercalate " → " (p.reverse.map label)

run_cmd do
  let env ← getEnv
  let inputs := [``InitialEnergyCLT, ``PilotStepEstimate, ``SeparatorSpread, ``PilotSupport,
    ``ThreeSliceEstimate, ``FullSeparatorEstimate, ``FlatSupportEstimate, ``DirectionalEstimate, ``Offset.ScoreEstimate, ``Spectral.MeanEstimate, ``PilotWidth.GaussianTraces, ``Separator.separatorSpread,
    ``PilotWidth.TruncatedEstimate, ``PilotWidth.LocalComparison, ``Separator.MarginEstimate, ``SupportGainEstimate]
  let targets := inputs ++ [``deformed_energy_moments, ``ShiftedFitProfile, ``PilotLaw,
    ``PilotCompletion, ``PilotExclusion, ``kappaT, ``kappa]
  for root in [``rankOne_fluctuation_CLT, ``rankOne_fluctuation_CLT_of_estimates,
      ``rankOne_fluctuation_CLT_of_full_estimates, ``rankOne_fluctuation_CLT_of_local,
      ``rankOne_fluctuation_CLT_of_three, ``rankOne_fluctuation_CLT_of_fixed, ``rankOne_fluctuation_CLT_of_comparison,
      ``ellipsoid_threshold_CLT, ``rankOne_fit_probability, ``shiftedFitProfile, ``pilotExclusion,
      ``Offset.scoreEstimate, ``signedResponse_limit, ``actual_oneLeg_limit,
      ``rankOne_fluctuation_CLT_of_scores, ``rankOne_section_lower, ``not_reference_CLT,
      ``signed_gap, ``actual_oneLeg_gap, ``not_signed_angular_ghost_balance, ``oneLeg_fit_profile] do
    let mut count : Nat := 0
    for p in paths env root do
      let x := p.head!
      let some c := env.find? x | continue
      if targets.contains x then logInfo (showPath p)
      if (edges c false).contains ``sorryAx then
        count := count + 1
        logInfo m!"admission  {showPath p}"
        for r in paths env x true do
          if [``kappaT, ``kappa].contains r.head! then
            logInfo m!"statement  {showPath r}"
    logInfo m!"{label root} reaches {count} direct admissions."
  for target in [``deformed_energy_moments, ``ShiftedFitProfile.center_iff,
      ``shiftedFitProfile_of_estimates, ``rankOne_fluctuation_CLT_of_estimates] do
    let some c := env.find? target | throwError "Missing declaration {target}"
    if (edges c false).contains ``sorryAx then
      throwError "{target} has a direct admission"
  for target in [``projectionEnergy_linearization, ``haar_norm_fourth, ``energyRV_memLp,
      ``projectionSlope_memLp, ``statDimension_zero, ``deformed_energy_moments_of_limits,
      ``deformation_error, ``mean_variance_transfer, ``rankOne_fluctuation_CLT_of_estimates,
      ``rankOne_fluctuation_CLT_of_full_estimates, ``rankOne_fluctuation_CLT_of_local,
      ``rankOne_fluctuation_CLT_of_three, ``rankOne_fluctuation_CLT_of_fixed, ``rankOne_fluctuation_CLT_of_comparison,
      ``ellipsoid_threshold_CLT, ``rankOne_fit_probability, ``shiftedFitProfile, ``pilotExclusion,
      ``Offset.scoreEstimate, ``signedResponse_limit, ``actual_oneLeg_limit,
      ``rankOne_fluctuation_CLT_of_scores, ``rankOne_section_lower, ``not_reference_CLT,
      ``signed_gap, ``actual_oneLeg_gap, ``not_signed_angular_ghost_balance, ``initialEnergyCLT, ``deformed_energy_moments,
      ``SectionCone.laplace_step, ``SectionCone.generating_polynomial, ``masterSteiner_weights,
      ``intrinsic_tail_CLT, ``crofton_interlacing, ``deformed_Haar_fit_limit,
      ``capacity_interval, ``oneLeg_conditional_rotation, ``centered_energy_CLT,
      ``deformedHaarProb_eq_ratio_tail, ``independent_normal_deconvolution,
      ``independent_crossing_limit, ``oneLeg_fit_profile] do
    for ax in ← Lean.collectAxioms target do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{target} depends on {ax}"

end CriticalPaths
