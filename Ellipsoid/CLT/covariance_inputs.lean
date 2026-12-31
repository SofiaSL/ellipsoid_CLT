import Ellipsoid.CLT.covariance_local
import Ellipsoid.CLT.covariance_loss_limit
import Ellipsoid.CLT.covariance_exceptional
import Ellipsoid.CLT.covariance_line

/-! # Local covariance transport from estimates for each system

Each system supplies its own line approximation, fourth moment, tail
bounds and ray expansion. These suffice for the loss covariance and
both mixed pairings, uniformly over the probe correlation.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow

/-- Estimates for a single cone sequence in the interior. The good probe
sets and cutoffs can be chosen before the other system is specified.
Paper: Companion Section 8.1, equation (8.2) and Lemma 8.1. -/
structure SingleInputs (p : ℝ) (r a : ℕ → ℝ) (K : ∀ d, SectionCone (MatE d)) : Prop
    extends Interior p r a K where
  line : LineApprox a K
  fourth : ∃ B : ℝ, ∀ᶠ d in atTop, (∫ z, leftLoss (a d) (K d) z ^ 4 ∂jointLaw d) ≤ B
  rays : ∃ (T δ e : ℕ → ℝ) (C u : ℝ), 0 < u ∧
    Tendsto T atTop atTop ∧ Tendsto δ atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) ∧
    Tendsto (fun d => |δ d| * (T d + (T d)^3)) atTop (𝓝 0) ∧
    ∀ᶠ d in atTop, 0 ≤ e d ∧ RayTails (a d) (T d) C u (δ d) (K d) ∧
      SingleRayWindow (a d) (T d) (e d) (K d)

variable {K M : ∀ d, SectionCone (MatE d)} {a b r : ℕ → ℝ} {p : ℝ}

/-- The quadratic loss approximation in L².
Paper: Companion Lemma 8.1. -/
theorem SingleInputs.loss_small (hx : SingleInputs p r a K)
    (hp : 0 < p) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun d => lossError (a d) (K d)) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := hx.fourth
  obtain ⟨T,δ,e,C,u,hu,hT,hδ,_,_,ht⟩ := hx.rays
  exact lossError_small hp hr hx.regular hx.radius_lower hB hx.line hu hT hδ
    (C := C) (ht.mono fun _ h => h.2.1)

/-- The first system supplies the translated ray expansion and the tail.
Only the bounded time interval needs both line approximations.
Paper: Companion Lemma 8.2. -/
theorem SingleInputs.rayInputs (hx : SingleInputs p r a K) (hy : SingleInputs p r b M)
    (hr : Tendsto r atTop (𝓝 0)) : RayInputs a b K M := by
  obtain ⟨T,δ,e,C,u,hu,hT,_,he,hδ,ht⟩ := hx.rays
  refine ⟨compactRays_of_line hr hx.regular hy.regular hx.line hy.line,
    T,δ,e,C,u,hu,hT,he,hδ,?_⟩
  filter_upwards [ht] with d h
  exact ⟨h.1,h.2.1,fun _ hc => h.2.2.rayWindow hc (M d)⟩

/-- The loss covariance (8.4) and both mixed pairings (8.5) together
give the uniform drift error in (8.6) from the two separate systems.
Paper: Companion Proposition 8.3, equation (8.6). -/
theorem single_inputs_uniform (hp : 0 < p) (hr : Tendsto r atTop (𝓝 0))
    (hx : SingleInputs p r a K) (hy : SingleInputs p r b M) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ c ∈ Icc (0:ℝ) 1, localError c (a d) (b d) (K d) (M d) < ε :=
  localError_uniform hp hr hx.toInterior hy.toInterior
    (hx.loss_small hp hr) (hy.loss_small hp hr)
    (hx.rayInputs hy hr) (hy.rayInputs hx hr) ε hε

end EllipsoidFitting.CriticalCLT.CovarianceCut
