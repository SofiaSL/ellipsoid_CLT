import Ellipsoid.CLT.offset_union

/-! # Escape from arbitrary sets of capped directions -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow
open private log_eventually large_log separated entropy gaussian_tail
  from Ellipsoid.CLT.offset_pilot
open private error_bound large_sqrt from Ellipsoid.CLT.offset_net
open private remainder_net from Ellipsoid.CLT.offset_frame
open private norm_tail from Ellipsoid.CLT.offset_union

attribute [local irreducible] η ζ cap invTemp

variable {d j : ℕ} {S : Set (MatE d)}

private lemma cost {x n L : ℝ} (hn : x^2/L^200 ≤ n) (h : 64 ≤ L) :
    4*x^2*L ≤ n * (((L^20000)⁻¹)^6/16) * L^240001 := by
  have hl : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  refine le_trans (b := x^2/L^200 * (((L^20000)⁻¹)^6/16) * L^240001) ?_ (by gcongr)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (h.trans (le_self_pow₀ hl (by decide : (119800:ℕ) ≠ 0))) (sq_nonneg x)]

private lemma exponent {x n L : ℝ} (hx : 0 < x) (hn : x^2/L^200 ≤ n) (h : 512 ≤ L)
    (hp : L^240201 ≤ x) :
    x ≤ n * ((L^20000)⁻¹)^12 / 512 := by
  have hl : 0 < L := by linarith
  refine le_trans (b := x^2/L^200 * ((L^20000)⁻¹)^12 / 512) ?_ (by gcongr)
  field_simp
  refine le_trans ?_ hp
  rw [pow_succ (n := 240200)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

private theorem general_comparison [Fintype S] {U : Set (MatE d)} {β a x e : ℝ}
    (hj : 0 < j) (hS : S.Nonempty) (hs : S ⊆ U)
    (hβ : 0 < β) (he : e ≤ x^6 / 16) (ha : log (Fintype.card S) ≤ j * (x^6/16) * β)
    (hg : (Measure.pi fun _ : Fin j => stdGaussian (MatE d)).real (lowLoss U 0 (j*x^6)) ≤ 1/2)
    (hc : RowComparison S β e (stdGaussianPi d) feature) (ha' : a ≤ j*x^12/512) :
    (pilotLawMeasure d j).real (lowTrue 0 S (j*(x^6/16))) ≤ exp (-a) := by
  have hh : lowLoss (j := j) S 0 (j*x^6) ⊆ lowLoss U 0 (j*x^6) := by
    rintro Γ ⟨B,hB,h⟩
    exact ⟨B,hs hB,h⟩
  have hn := bestLoss_mean hS hj ((measureReal_mono hh (measure_ne_top _ _)).trans hg)
  refine le_trans ?_ ((rows_loss_tail hS hβ (measurable_feature d) hc 0 hj hn he ha).trans
    (Real.exp_le_exp.mpr (by linarith only [ha'])))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro v ⟨B,hB,h⟩
  refine ⟨B,hB,?_⟩
  simpa only [totalLoss,Function.comp_apply,Pi.zero_apply,add_zero,feature_inner,
    trueLoss,zero_add] using h

private theorem escape_finite :
    ∀ᶠ d : ℕ in atTop, ∀ j : ℕ,
      (d:ℝ)^2 / log (d:ℝ)^200 ≤ j → (j:ℝ) ≤ (d:ℝ)^2 →
      ∀ (U S : Set (MatE d)) [Fintype S], S.Nonempty → S ⊆ U →
      log (Fintype.card S) ≤ 4*(d:ℝ)^2*log d →
      (∀ B ∈ U, ‖B‖ = 1 ∧ (toMat B).IsHermitian ∧ ‖toMat B‖ ≤ cap d) →
      (∫ g, directionSupport U g ∂stdGaussian (MatE d)) ≤ √j - d*(ζ d)^2/64 →
      (pilotLawMeasure d j).real (lowTrue 0 S (j*(η d^6/16))) ≤ exp (-(d:ℝ)) := by
  obtain ⟨K,hK,hcmp⟩ := quadratic_rows
  filter_upwards [large_log (32*K),large_log 8388608,large_sqrt 1200003,log_eventually 32000,
    log_eventually 240201,eventually_ge_atTop (33554432:ℕ)] with d hk hL hs hp hp' hd
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hlog : 1 ≤ log (d:ℝ) := by linarith only [hL]
  have hc : 0 ≤ cap d := by unfold cap; positivity
  have hb : 0 < invTemp d := by unfold invTemp; positivity
  intro j hlo hhi U S _ hS hSU hcard hn hw
  have hj : 0 < j := by exact_mod_cast (show (0:ℝ) < j by exact lt_of_lt_of_le (by positivity) hlo)
  obtain ⟨hx,hx',hy⟩ := separated hL
  have hr : √j ≤ (d:ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity,hhi⟩
  have hlo' : (√j)^2 * (1-17*η d) ≤ j := by
    rw [Real.sq_sqrt (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  have hz : adequate (0 : Fin j → ℝ) (η d) ‖(0 : MatE d)‖ := by
    intro J _
    simp only [norm_zero,Pi.zero_apply,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (by positivity))
  have hg := (adequate_loss_tail (ε := 0) hr hx hx' zero_le_one hy hj hlo' hhi
    (entropy hL hj hhi) 0 hz (hS.mono hSU) hw (by
      intro B hB
      rw [norm_zero,(hn B hB).1,zero_pow (by decide),one_pow,zero_add,add_zero]
      exact ⟨sub_le_self _ (by positivity),le_rfl⟩)).trans (gaussian_tail hd hlog hp)
  have he : K*(1+invTemp d^2)*d*cap d^3 ≤ η d^6/16 := by
    unfold invTemp cap η
    exact error_bound hK.le hd' hlog hk hs
  have ha : log (Fintype.card S) ≤ j * (η d^6/16) * invTemp d := by
    unfold η invTemp
    exact hcard.trans (cost hlo (by linarith only [hL]))
  have ha' : (d:ℝ) ≤ j * η d^12/512 := by
    unfold η
    exact exponent hd' hlo (by linarith only [hL]) hp'
  exact general_comparison hj hS hSU hb he ha hg
    (hcmp S hS _ _ hc hb fun B hB => (hn B (hSU hB)).2) ha'

private theorem norm_failure (hd : 0 < d) (hL : 32 ≤ log (d:ℝ))
    (hpow : log (d:ℝ)^2 ≤ d) (hj : (j:ℝ) ≤ (d:ℝ)^2) :
    (pilotLawMeasure d j).real {v | ¬ NormGood v} + exp (-(d:ℝ)) ≤
      3*exp (-(d:ℝ)/16) := by
  have h : (d:ℝ)^2 * exp (-(1/8)*(d:ℝ)) ≤ exp (-(d:ℝ)/16) := by
    rw [← Real.exp_log (by positivity : 0 < (d:ℝ)^2),Real.log_pow,← Real.exp_add,
      Real.exp_le_exp]
    push_cast
    nlinarith only [hL,hpow]
  have h' : exp (-(d:ℝ)) ≤ exp (-(d:ℝ)/16) :=
    Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) d])
  linarith only [h,h',norm_tail hj]

private lemma spare_width (hL : 1 ≤ log (d:ℝ)) :
    (d:ℝ)*(ζ d)^2/64 ≤ d / log (d:ℝ)^1101 := by
  have hp : 0 < log (d:ℝ) := by linarith
  rw [ζ,inv_pow,← pow_mul,← div_eq_mul_inv]
  have hu := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) d)
    (by positivity : 0 < log (d:ℝ)^1101)
    (pow_le_pow_right₀ hL (by decide : 1101 ≤ (8000:ℕ)*2))
  linarith only [hu,show (0:ℝ) ≤ d / log (d:ℝ)^1101 by positivity]

end EllipsoidFitting.CriticalCLT.Offset
