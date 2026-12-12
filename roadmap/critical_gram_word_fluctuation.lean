import roadmap.critical_gram_word_volume

/-! # The calibrated nonlinear fluctuation from the low-frequency fourth traces -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.CriticalGram
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
open private score_weights_subpower from roadmap.critical_window_tasks

/-- The centered nonlinear fluctuation tolerates a dimension-dependent
multiplier up to d^(ε/2)/16 in the input fourth trace. -/
theorem nonlinear_fluctuation_of_word_fourths_varying {ε : ℝ} (he : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {T : ℕ → ℝ} (hT : ∀ᶠ d : ℕ in atTop,16*T d≤(d:ℝ)^(ε/2))
    (fourth : let P := witness he hu
      ∀k : ℕ, ∀ᶠ d : ℕ in atTop,let f := retainedWith ε P.dualCoefficients P.size d
        ∀j, 1≤ j → j≤2^k*(2*(12*degree ε d+2)) →
          (∫v : Fin (P.samplePlus d) → Fin d → ℝ,
            let A := gramApproximation f (P.size d) (HorizontalTasks.wordCostBudget ε d) j v
            ((A*A.transpose)^2).trace ∂gaussianSample d (P.samplePlus d)) ≤ T d*(j:ℝ)^2/d) :
    NonlinearGramFluctuation he hu := by
  obtain ⟨k,hk⟩ := exists_nat_ge (1/ε)
  have hke : 1≤(k:ℝ)*ε := (div_le_iff₀ he).mp hk
  let b : ℝ := 16*(1+10*300000000)
  have grow {a : ℝ} (ha : 0< a) (c : ℝ) : ∀ᶠ d : ℕ in atTop,c≤(d:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop c
  filter_upwards [centered_gram_word_volume_bound_varying he hu hs k hT (fourth k),
    score_weights_subpower he hu (by positivity : 0<ε/32),grow (by positivity : 0<ε/32) 7,
    grow (by positivity : 0<ε/8) (40+8*b^2),eventually_ge_atTop (1:ℕ)] with d raw weights large finish hd
  let x := (d:ℝ)
  let W := weightBound (degree ε d)
  have hx : 1≤ x := by dsimp only [x]; exact_mod_cast hd
  have hp := zero_lt_one.trans_le hx
  have hw0 : 0≤ W := (Finset.sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))).trans
    (activation_first_weighted_abs (degree ε d))
  have hc : max 2 (1+20*W^2) ≤ x^(ε/16) := by
    have h : 1+20*W^2 ≤ 7*x^(ε/32) := by
      change 3*(1+W+W^2)≤ x^(ε/32) at weights
      linarith only [weights,hw0,sq_nonneg W]
    have bnd : 7*x^(ε/32) ≤ x^(ε/16) := (mul_le_mul_of_nonneg_right large (Real.rpow_nonneg hp.le _)).trans_eq
      (by rw [←Real.rpow_add hp]; congr 1; ring)
    exact max_le (by nlinarith only [large,Real.one_le_rpow hx (by positivity : 0≤ε/32),bnd]) (h.trans bnd)
  let r := x^(-(1/2:ℝ)+ε/8)
  let q := x^(-ε/2)
  have hq : q^k≤ r := by
    dsimp only [q,r]
    rw [←Real.rpow_mul_natCast hp.le]
    apply Real.rpow_le_rpow_of_exponent_le hx
    nlinarith only [hke,he]
  have hr : 0≤ r := Real.rpow_nonneg hp.le _
  let M := max (2*q^k) ((1+20*W^2)*r)
  have hM : M≤ x^(-(1/2:ℝ)+3*ε/16) := by
    apply (max_le ((mul_le_mul_of_nonneg_left hq (by norm_num : 0≤(2:ℝ))).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hc) hr))
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hc) hr)).trans_eq
    dsimp only [r]
    rw [←Real.rpow_add hp]; congr 1; ring
  have hM0 : 0≤ M := (mul_nonneg (by norm_num : (0:ℝ)≤2) (pow_nonneg (Real.rpow_nonneg hp.le _) _)).trans
    (le_max_left _ _)
  let V := x^(1+3*ε/8)
  have var : x^2*M^2≤ V := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0 hM 2) (sq_nonneg x)).trans_eq
    rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_natCast x 2,←Real.rpow_add hp]
    dsimp only [V]
    congr 1; push_cast; ring
  have hv : 1≤ V := Real.one_le_rpow hx (by linarith only [he])
  have gap : (40+8*b^2)*V ≤ x^(1+ε/2) :=
    (mul_le_mul_of_nonneg_right finish (zero_le_one.trans hv)).trans_eq (by
      dsimp only [V]; rw [←Real.rpow_add hp]; congr 1; ring)
  apply raw.trans
  change 2*x^2*M^2+2*b^2+8 ≤ x^(1+ε/2)/4
  nlinarith only [var,hv,gap,mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hv)]

/-- Quadratic growth in the frequency of the selected fourth trace gives
the original centered nonlinear fluctuation with its specified factor of
one quarter. The first collision uses the full untruncated matrix. -/
theorem nonlinear_fluctuation_of_word_fourths {ε : ℝ} (he : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {T : ℝ} (hT : 0≤ T)
    (fourth : let P := witness he hu
      ∀k : ℕ, ∀ᶠ d : ℕ in atTop,let f := retainedWith ε P.dualCoefficients P.size d
        ∀j, 1≤ j → j≤2^k*(2*(12*degree ε d+2)) →
          (∫v : Fin (P.samplePlus d) → Fin d → ℝ,
            let A := gramApproximation f (P.size d) (HorizontalTasks.wordCostBudget ε d) j v
            ((A*A.transpose)^2).trace ∂gaussianSample d (P.samplePlus d)) ≤ T*(j:ℝ)^2/d) :
    NonlinearGramFluctuation he hu := by
  apply nonlinear_fluctuation_of_word_fourths_varying he hu hs (T:=fun _ => T) _ fourth
  exact ((tendsto_rpow_atTop (by positivity : 0<ε/2)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (16*T)

end EllipsoidFitting.Roadmap.CriticalGram
