import graph.polynomial.matrix_norm_moments
import graph.vertical.root.pair.gram.normal_components
import graph.projected.identity
import graph.middle.tail_envelope

/-!
# Projection obstruction

This module collects the following parts, each in its own section:

- `collision_product_moment_transfer`: Scalar Young transfer for a prefix times an actual collision matrix
- `normal_fiber_partner_equiv`: The actual two-point-fiber partner is a faithful involution
- `projection_obstruction`: A necessary radius for the projected identity in the dual certificate
-/

/-! ## `collision_product_moment_transfer` -/

section

/-! # Scalar Young transfer for a prefix times an actual collision matrix -/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Normalizing before the elementary square inequality avoids losses
from the number of convolution terms or from polynomial coefficients. -/
theorem norm_mul_even_le_scaled_four {d q : ℕ} (P Q : Mat d)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ‖P*Q‖^(2*q) ≤ (a*b)^(2*q)/2*(‖P‖^(4*q)/a^(4*q)+‖Q‖^(4*q)/b^(4*q)) := by
  let x := ‖P‖/a
  let y := ‖Q‖/b
  have hx2 : (x^(2*q))^2 = x^(4*q) := by rw [← pow_mul]; congr 1; omega
  have hy2 : (y^(2*q))^2 = y^(4*q) := by rw [← pow_mul]; congr 1; omega
  have hs := sq_nonneg (x^(2*q)-y^(2*q))
  rw [sub_sq,hx2,hy2] at hs
  have hyoung : (x*y)^(2*q) ≤ (x^(4*q)+y^(4*q))/2 := by rw [mul_pow]; linarith
  have hscale := mul_le_mul_of_nonneg_right hyoung
    (pow_nonneg (mul_nonneg ha.le hb.le) (2*q))
  have he : (x*y)^(2*q)*(a*b)^(2*q) = (‖P‖*‖Q‖)^(2*q) := by
    rw [← mul_pow]
    congr 1
    dsimp only [x,y]
    field_simp [ha.ne',hb.ne']
  rw [he] at hscale
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le P Q) (2*q)).trans
  convert hscale using 1
  dsimp only [x,y]
  rw [div_pow,div_pow]
  ring

/-- The actual product has the product of the two moment radii. The
common dimension allowance occurs once, as in scalar Holder. -/
theorem integral_norm_mul_even_le_of_four
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {d q : ℕ}
    (P Q : α → Mat d) {a b M : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hP : Integrable (fun v => ‖P v‖^(4*q)) μ)
    (hQ : Integrable (fun v => ‖Q v‖^(4*q)) μ)
    (hPm : (∫ v, ‖P v‖^(4*q) ∂μ) ≤ M*a^(4*q))
    (hQm : (∫ v, ‖Q v‖^(4*q) ∂μ) ≤ M*b^(4*q)) :
    (∫ v, ‖P v*Q v‖^(2*q) ∂μ) ≤ M*(a*b)^(2*q) := by
  have hPa : (∫ v, ‖P v‖^(4*q) ∂μ)/a^(4*q) ≤ M :=
    (div_le_iff₀ (pow_pos ha _)).mpr hPm
  have hQb : (∫ v, ‖Q v‖^(4*q) ∂μ)/b^(4*q) ≤ M :=
    (div_le_iff₀ (pow_pos hb _)).mpr hQm
  calc
    _ ≤ ∫ v, (a*b)^(2*q)/2*
        (‖P v‖^(4*q)/a^(4*q)+‖Q v‖^(4*q)/b^(4*q)) ∂μ :=
      integral_mono_of_nonneg
        (Filter.Eventually.of_forall (fun v => pow_nonneg (norm_nonneg _) _))
        (((hP.div_const _).add (hQ.div_const _)).const_mul _)
        (Filter.Eventually.of_forall (fun v => norm_mul_even_le_scaled_four (P v) (Q v) ha hb))
    _ = (a*b)^(2*q)/2*((∫ v, ‖P v‖^(4*q) ∂μ)/a^(4*q)+
        (∫ v, ‖Q v‖^(4*q) ∂μ)/b^(4*q)) := by
      rw [integral_const_mul,integral_add (hP.div_const _) (hQ.div_const _),integral_div,integral_div]
    _ ≤ (a*b)^(2*q)/2*(M+M) :=
      mul_le_mul_of_nonneg_left (add_le_add hPa hQb) (by positivity)
    _ = _ := by ring

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `normal_fiber_partner_equiv` -/

section

/-! # The actual two-point-fiber partner is a faithful involution

The computed map swaps each literal two-point numerical fiber and fixes
all other fibers. Thus the row and circle partner maps used in source-piece
extraction are genuine permutations; their injectivity is not a decoder
hypothesis.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick

variable {X Y : Type*} [Fintype X]

theorem normalFiberPartner_label (f : X→ Y) (a : X) : f (normalFiberPartner f a)=f a := by
  by_cases h : Nat.card {x : X // f x=f a}=2
  · exact (normalFiberPartner_spec f a h).1
  · rw [normalFiberPartner,dite_eq_right h]

theorem normalFiberPartner_involutive (f : X→ Y) : Function.Involutive (normalFiberPartner f) := by
  intro a
  by_cases h : Nat.card {x : X // f x=f a}=2
  · have ha:=normalFiberPartner_spec f a h
    have hc : Nat.card {x : X // f x=f (normalFiberPartner f a)}=2 := by
      rw [ha.1]
      exact h
    have hb:=normalFiberPartner_spec f (normalFiberPartner f a) hc
    rcases hb.2.2 a ha.1.symm with he|he
    · exact False.elim (ha.2.1 he.symm)
    · exact he.symm
  · have he : normalFiberPartner f a=a:=by rw [normalFiberPartner,dite_eq_right h]
    rw [he]
    exact he

noncomputable def normalFiberPartnerEquiv (f : X→ Y) : Equiv.Perm X where
  toFun:=normalFiberPartner f
  invFun:=normalFiberPartner f
  left_inv:=normalFiberPartner_involutive f
  right_inv:=normalFiberPartner_involutive f

theorem normalFiberPartner_injective (f : X→ Y) : Function.Injective (normalFiberPartner f):=
  (normalFiberPartnerEquiv f).injective

/-- The true two-point support, and no other fiber, is moved by the map. -/
theorem normalFiberPartner_ne_iff (f : X→ Y) (a : X) :
    normalFiberPartner f a≠a ↔ Nat.card {x : X // f x=f a}=2 := by
  constructor
  · intro hne
    by_contra h
    apply hne
    rw [normalFiberPartner,dite_eq_right h]
  · intro h
    exact (normalFiberPartner_spec f a h).2.1

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `projection_obstruction` -/

section

/-! # A necessary radius for the projected identity in the dual certificate -/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.ProjectedIdentityFeedback
open GramRankOne CompressedLiftGram

/-- The squared Frobenius norm of the projected identity times the rank-one
denominator is exactly the dimension. -/
theorem projection_energy_mul_scale {d m : ℕ} (hd : d ≠ 0)
    (v : Fin m → Fin d → ℝ) (hT : IsUnit (traceFreeGram v).det) :
    frobInner (projPerp v 1) (projPerp v 1) * identityFeedbackScale v = d := by
  have hM := (gramMatrix_inv_eq_rankOne hd v hT).1
  have htrace : frobInner (projPerp v 1) (projPerp v 1) = (projPerp v 1).trace := by
    have h := frobInner_projS_one_one v hM
    rw [frobInner_one_right] at h
    have ht : (projPerp v 1).trace = (d : ℝ) - (projS v 1).trace := by
      rw [projPerp_apply, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
    linarith only [h, ht]
  have h := congrArg (fun w => sampleNormVector v ⬝ᵥ w)
    (identityFeedbackScale_smul_gramInverse_sampleNorm hd v hT)
  have hprod : identityFeedbackScale v *
      (sampleNormVector v ⬝ᵥ ((gramMatrix v)⁻¹ *ᵥ sampleNormVector v)) =
      identityRankOneResponse v := by simpa only [identityRankOneResponse, dotProduct_smul, smul_eq_mul] using h
  rw [htrace, projectedIdentity_trace_eq hd, sub_mul,
    mul_comm (sampleNormVector v ⬝ᵥ _) (identityFeedbackScale v), hprod]
  unfold identityFeedbackScale
  field_simp [show (d : ℝ) ≠ 0 by exact_mod_cast hd]
  ring

/-- On the off-diagonal Gram and squared-coordinate Gram windows, any two-sided
operator radius for the actual projected identity is at least a constant over √d. -/
theorem projection_radius_floor {d m : ℕ} (hd : 1 ≤ d) (hm : m ≤ d^2)
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v - (1+γ) • (1 : Mat m)) (2 * Real.sqrt γ * (1001/1000 : ℝ)))
    (hH : ‖H2Covariance.h2Gram v‖ ≤ 2) {r : ℝ} (hr : 0 ≤ r)
    (hQ : QFBound (projPerp v 1) r) : (1/601 : ℝ) ≤ (d : ℝ) * r^2 := by
  have hd0 : d ≠ 0 := by omega
  have hT := (traceFreeGram_inverse_of_offdiag_window hd0 v hγ hγ1 hG).1
  have h := mul_le_mul_of_nonneg_left
    (identityFeedbackScale_le_of_window_h2 hd hm v hγ hγ1 hG hH)
    (frobInner_self_nonneg (projPerp v 1))
  rw [projection_energy_mul_scale hd0 v hT] at h
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have he : (1 : ℝ) ≤ frobInner (projPerp v 1) (projPerp v 1) * 601 := by
    apply le_of_mul_le_mul_right _ hdpos
    linarith only [h]
  linarith only [he, MiddleTailSourceVariance.frob_le_dim_of_qfBound hQ hr]

end EllipsoidFitting.Graph.ProjectedIdentityFeedback

end
