import graph.polynomial.finite_forcing
import graph.polynomial.horizon
import Mathlib.Analysis.PSeries

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph ProperRecursion Quantitative VerticalTailVariance
  OriginalEstimatesProof VerticalLongFiniteCoefficients
open private level_poly weighted_level_word_energy from graph.polynomial.finite_forcing

private theorem reciprocal_mode_budget (D : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val),
      ((j.val : ℝ)^2)⁻¹ ≤ 1 := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range
    (fun j : ℕ => if 2 ≤ j then ((j : ℝ)^2)⁻¹ else 0), ← Finset.sum_filter]
  have he : (Finset.range (D+1)).filter (fun j => 2 ≤ j) = Finset.Ioo 1 (D+1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
    omega
  rw [he]
  exact (sum_Ioo_inv_sq_le (α := ℝ) 1 (D+1)).trans (by norm_num)

/-- Adding an arbitrary bounded weight and vertical stem to the entire signed
activated source costs its squared weight and the geometric factor γ to
the number of additional rows, uniformly in the horizontal degree. -/
theorem activated_weighted_stem_second {d m K : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m : ℝ)/(d : ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hm : orderedMass γ f ≤ 1)
    (p : Option ℕ) (weight : FramedShape→ℝ) {B : ℝ} (hB : 0≤ B) (hweight : ∀τ, |weight τ|≤ B) :
    let H := properHorizontalPolynomial (activationCoefficients K) (12*K+2) f
    (∫ v : Fin m → Fin d → ℝ, frobInner (weightedLevel v p weight H) (weightedLevel v p weight H)
        ∂gaussianSample d m) ≤ 32 * d * B^2 * γ^(p.elim 0 (fun k=>k+1)) := by
  let D := 12*K+2
  let s := Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val)
  let X := fun j (v : Fin m → Fin d → ℝ) => weightedLevel v p weight (properHorizontalChain f j)
  let E := fun j v => frobInner (X j v) (X j v)
  let b := activationCoefficients K
  let w := fun j : Fin (D+1) => (j.val : ℝ)^2 * b j.val^2
  have hw := activation_nonlinear_energy K (12*K+1)
  rw [show 2+(12*K+1) = D+1 by dsimp [D]; omega] at hw
  have hw16 : ∑ j ∈ s, w j ≤ 16 := hw
  have hi (j : ℕ) : Integrable (E j) (gaussianSample d m) := by
    simp only [E, X, frobInner_eq_sum, ←sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ =>
      ((level_poly p weight _ i a).pow 2).integrable
  let F := 2*(d:ℝ)*B^2*γ^(p.elim 0 (fun k=>k+1))
  have hF : 0≤ F := mul_nonneg (by positivity) (pow_nonneg hγ _)
  have hM (j : Fin (D+1)) (hj : j∈s) : (∫v,E j.val v ∂gaussianSample d m)≤ F :=
    weighted_level_word_energy hd hγ hcal f hf hm j.val (Finset.mem_filter.mp hj).2 p weight hB (fun _=>hweight _)
  let U := fun v => ∑ j ∈ s, w j * E j.val v
  have hU : Integrable U (gaussianSample d m) := integrable_finsetSum _ fun j _ => (hi _).const_mul _
  apply (integral_mono_of_nonneg (.of_forall fun _ => frobInner_self_nonneg _) hU
    (.of_forall (fun v => ?_))).trans
  · rw [show (∫ v, U v ∂gaussianSample d m) = ∑ j ∈ s, w j * ∫ v, E j.val v ∂gaussianSample d m by
          simp only [U, integral_finsetSum _ (fun j _ => (hi j.val).const_mul (w j)), integral_const_mul]]
    calc
      _ ≤ ∑ j ∈ s, w j * F := Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hM j hj) (by dsimp [w]; positivity)
      _ = (∑ j ∈ s, w j) * F := by rw [Finset.sum_mul]
      _ ≤ 16 * F := mul_le_mul_of_nonneg_right hw16 hF
      _ = _ := by dsimp only [F];ring
  · have hpoint (a t : Fin d) : (∑ j ∈ s, b j.val * X j.val v a t)^2 ≤
        ∑ j ∈ s, w j * (X j.val v a t)^2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => (j.val : ℝ)⁻¹)
        (fun j => (j.val : ℝ) * b j.val * X j.val v a t)
      have hl : (∑ j ∈ s, (j.val : ℝ)⁻¹ * ((j.val : ℝ) * b j.val * X j.val v a t)) =
          ∑ j ∈ s, b j.val * X j.val v a t := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        field_simp [show (j.val : ℝ) ≠ 0 by exact_mod_cast (by omega : j.val ≠ 0)]
      rw [hl] at h
      simp only [inv_pow, mul_pow] at h
      exact h.trans ((mul_le_mul_of_nonneg_right (reciprocal_mode_budget D)
        (Finset.sum_nonneg fun _ _ => by positivity)).trans_eq (by simp [w]))
    change frobInner (weightedLevel v p weight (properHorizontalPolynomial b D f)) (weightedLevel v p weight (properHorizontalPolynomial b D f)) ≤ _
    simp only [properHorizontalPolynomial,map_sum,map_smul, frobInner_eq_sum, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, ←sq]
    apply (Finset.sum_le_sum (fun a _ => Finset.sum_le_sum fun t _ => hpoint a t)).trans_eq
    simp only [U, E, frobInner_eq_sum, ←sq, Finset.mul_sum]
    calc
      _ = ∑ a : Fin d, ∑ j ∈ s, ∑ t : Fin d, w j * X j.val v a t ^ 2 := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
      _ = _ := by rw [Finset.sum_comm]

end EllipsoidFitting.Roadmap.VerticalPolynomial
