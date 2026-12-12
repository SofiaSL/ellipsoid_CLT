import roadmap.critical_row_quartic
import proof.bounded_product_integration

/-! # A conditional coefficient bound for the capped Gram score

The matrix and every coefficient on the right are evaluated on the
deleted sample. The original Gaussian row is integrated out. -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ChainEnergy
open EllipsoidFitting.Graph Quantitative ProperRecursion
  RemainingScaffold.FreshQuadraticGate RemainingScaffold.ProductVariance
open private aligned_fresh_poly coordinate_squares from roadmap.critical_row_quartic
variable {d m : ℕ}

/-- Change of a clipped squared Frobenius norm around an arbitrary fixed
reference. Its range has width at most the sum of the reference and cap. -/
theorem clipped_gram_increment_square {d : ℕ} (A X : Mat d) (b C : ℝ) (hc : 0 ≤ b+C) :
    (min (frobInner X X - b) C - min (frobInner A A - b) C)^2 ≤
      8*(frobInner A (X-A))^2 + 2*(min (frobInner (X-A) (X-A)) (b+C))^2 := by
  let Δ := X-A
  let a := frobInner A Δ
  let B := frobInner Δ Δ
  let z := min (frobInner X X - b) C - min (frobInner A A - b) C
  have hB : 0 ≤ B := frobInner_self_nonneg _
  have hlo (Y : Mat d) : -b ≤ min (frobInner Y Y-b) C :=
    le_min (by linarith only [frobInner_self_nonneg Y]) (by linarith only [hc])
  have hcap : |z| ≤ b+C := by
    apply abs_le.mpr
    dsimp only [z]
    constructor
    · linarith only [hlo X, min_le_right (frobInner A A-b) C]
    · linarith only [hlo A, min_le_right (frobInner X X-b) C]
  have hchange : frobInner X X - b - (frobInner A A - b) = 2*a+B := by
    have he : X=A+Δ := by dsimp only [Δ]; abel
    change _ = 2*frobInner A Δ + frobInner Δ Δ
    conv_lhs => rw [he]
    rw [frobInner_add_left,frobInner_add_right,frobInner_add_right,frobInner_comm Δ A]
    ring
  have hraw : |z| ≤ |2*a+B| := by
    apply (abs_min_sub_min_le_max (frobInner X X-b) C (frobInner A A-b) C).trans
    rw [hchange,sub_self,abs_zero,max_eq_left (abs_nonneg _)]
  have h : |z| ≤ 2*|a| + min B (b+C) := by
    rcases le_total B (b+C) with hh|hh
    · rw [min_eq_left hh]
      exact hraw.trans ((abs_add_le _ _).trans_eq (by rw [abs_mul,abs_of_nonneg hB]; norm_num))
    · rw [min_eq_right hh]
      linarith only [hcap,abs_nonneg a]
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  change z^2 ≤ 8*a^2 + 2*(min B (b+C))^2
  nlinarith only [hs,sq_nonneg (2*|a|-min B (b+C)),sq_abs a]

/-- A bound at each frozen sample for the squared change of the capped
nonlinear Gram score after inserting one independent Gaussian row. -/
theorem clipped_gram_conditional (r : Fin (m+1)) (w : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) (offset cap : ℝ) (hc : 0 ≤ offset+cap) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    let A := evaluateFramed w H
    let c := alignmentCoefficients r w f K A
    let B := rowAlignmentMass r w f K (fun b : Fin d × Fin d => Matrix.single b.1 b.2 1)
    let score := fun X : Mat d => min (frobInner X X-offset) cap
    (∫ x, (score (evaluateFramed (r.insertNth x w) H) - score A)^2 ∂gaussianPoint d) ≤
      8*(∑ G ∈ c.support, (c G)^2 * fourierWeight G) +
        2*min ((offset+cap)^2) ((9:ℝ)^4*B^2) := by
  intro H A c B score
  let C := offset+cap
  let Δ (x : Fin d → ℝ) := evaluateFramed (r.insertNth x w) H - A
  let a (x : Fin d → ℝ) := frobInner A (Δ x)
  let b (x : Fin d → ℝ) := frobInner (Δ x) (Δ x)
  have hC : 0 ≤ C := hc
  have ha : Integrable (fun x => (a x)^2) (gaussianPoint d) :=
    (measurePreserving_funUnique (gaussianPoint d) (Fin 1)).symm.integrable_comp_of_integrable
      ((aligned_fresh_poly r w f K A).pow 2).integrable
  have hb : IsPolyFn (fun x : Fin 1 → Fin d → ℝ => b (x 0)) := by
    simpa only [coordinate_squares] using
      IsPolyFn.sum Finset.univ (fun (t : Fin d × Fin d) _ =>
        (aligned_fresh_poly r w f K (Matrix.single t.1 t.2 1)).pow 2)
  have hi : Integrable (fun x => (min (b x) C)^2) (gaussianPoint d) := by
    have hib : Integrable (fun x : Fin 1 → Fin d → ℝ => (min (b (x 0)) C)^2) (gaussianSample d 1) := by
      apply integrable_bounded (B := C^2) ((hb.continuous.measurable.min measurable_const).pow_const 2)
      intro x
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_min (frobInner_self_nonneg _) hC) (min_le_right ..) 2
    exact (measurePreserving_funUnique (gaussianPoint d) (Fin 1)).symm.integrable_comp_of_integrable hib
  have hp (x : Fin d → ℝ) := clipped_gram_increment_square A
    (evaluateFramed (r.insertNth x w) H) offset cap hc
  calc
    _ ≤ ∫ x, (8*(a x)^2 + 2*(min (b x) C)^2) ∂gaussianPoint d :=
      integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((ha.const_mul 8).add (hi.const_mul 2)) (.of_forall hp)
    _ = 8*(∫ x, (a x)^2 ∂gaussianPoint d) + 2*(∫ x, (min (b x) C)^2 ∂gaussianPoint d) := by
      rw [integral_add (ha.const_mul 8) (hi.const_mul 2),integral_const_mul,integral_const_mul]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (row_alignment_parseval r w f K A).le (by norm_num))
      (mul_le_mul_of_nonneg_left (deleted_matrix_clipped_fourth r w f K C hC) (by norm_num))

end EllipsoidFitting.Roadmap.ChainEnergy

open MeasureTheory
open scoped ENNReal
namespace EllipsoidFitting.Graph.RemainingScaffold.ProductVariance

/-- Integrate an upper bound proved after freezing the other sample rows. -/
theorem ofReal_integral_pi_le_conditional {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (r : Fin (n+1))
    (F : (Fin (n+1) → Ω) → ℝ) (U : (Fin n → Ω) → ℝ)
    (hm : Measurable F) (hn : ∀ v, 0 ≤ F v) {B : ℝ} (hb : ∀ v, |F v| ≤ B)
    (hu : ∀ w, (∫ x, F (r.insertNth x w) ∂μ) ≤ U w) :
    ENNReal.ofReal (∫ v, F v ∂Measure.pi (fun _ : Fin (n+1) => μ)) ≤
      ∫⁻ w, ENNReal.ofReal (U w) ∂Measure.pi (fun _ : Fin n => μ) := by
  rw [integral_pi_insertNth F hm hb r]
  have hp := insertNth_measurePreserving (μ:=μ) r
  have hi := hp.integrable_comp_of_integrable (integrable_bounded hm hb)
  have him : Integrable (fun w => ∫ x, F (r.insertNth x w) ∂μ) (Measure.pi (fun _ : Fin n => μ)) := hi.integral_prod_right
  rw [ofReal_integral_eq_lintegral_ofReal him
    (.of_forall fun w => integral_nonneg fun x => hn (r.insertNth x w))]
  exact lintegral_mono fun w => ENNReal.ofReal_le_ofReal (hu w)

end EllipsoidFitting.Graph.RemainingScaffold.ProductVariance
