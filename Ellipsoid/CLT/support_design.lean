import Ellipsoid.CLT.spectral_comparison
import Ellipsoid.CLT.support_gain
import Ellipsoid.Library.tighter.small_ball_opnorm
import Ellipsoid.Library.tighter.exact_sparse

/-!
# A single Gaussian design bound for the whole reserved block

A net controls the sum of squared projections simultaneously in every
direction. Every subfamily inherits the same bound. This permits a
simultaneous concentration argument after conditioning on arbitrary
heavy rows.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Matrix Filter Finset
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow
variable {d m : ℕ}

def designGood (s : Finset (Fin m)) (v : Fin m → Fin d → ℝ) :=
  ColBound v s (25 * s.card)

theorem designGood_empty (s : Finset (Fin m)) :
    designGood (d:=d) s 0 := by
  intro z
  have hz : 0 ≤ z ⬝ᵥ z := dot_self_nonneg _
  simp only [Pi.zero_apply,zero_dotProduct,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero]
  positivity

theorem designGood_closed (s : Finset (Fin m)) :
    IsClosed {v : Fin m → Fin d → ℝ | designGood s v} := by
  simp only [designGood,ColBound,Set.ofPred_forall]
  refine isClosed_iInter fun z => isClosed_le ?_ continuous_const
  unfold dotProduct
  fun_prop

private theorem project_mgf (s : Finset (Fin m)) (y : Fin d → ℝ) (hy : y ⬝ᵥ y = 1) :
    let F (v : Fin m → Fin d → ℝ) := exp (∑ i ∈ s, (1/4:ℝ) * ((v i ⬝ᵥ y)^2-1))
    Integrable F (pilotLawMeasure d m) ∧
    (∫ v, F v ∂pilotLawMeasure d m) ≤ exp ((s.card:ℝ)/8) := by
  intro F
  let t (i : Fin m) : ℝ := if i ∈ s then 1/4 else 0
  let f (i : Fin m) (g : Fin d → ℝ) := exp (t i * ((g ⬝ᵥ y)^2-1))
  have he : F = fun v => ∏ i, f i (v i) := by
    funext v
    unfold F f t
    rw [← exp_sum]
    simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  have ht (i : Fin m) : |t i| ≤ 1/4 := by unfold t; split <;> norm_num
  rw [he]
  refine ⟨Integrable.fintype_prod (f:=f) (μ:=fun _ => stdGaussianPi d)
    (fun i => (dot_sq_mgf y hy (ht i)).1),?_⟩
  change (∫ v, ∏ i, f i (v i) ∂Measure.pi (fun _ => stdGaussianPi d)) ≤ _
  rw [integral_fintype_prod_eq_prod f]
  refine (prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => (exp_pos _).le)
    (fun i _ => (dot_sq_mgf y hy (ht i)).2)).trans_eq ?_
  rw [← exp_sum]
  simp only [t,ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_ite,mul_zero,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  congr 1
  ring

private theorem project_tail (s : Finset (Fin m)) (y : Fin d → ℝ) (hy : y ⬝ᵥ y = 1) :
    (pilotLawMeasure d m).real {v | 9 * s.card < ∑ i ∈ s, (v i ⬝ᵥ y)^2} ≤ exp (-(s.card:ℝ)) := by
  obtain ⟨hi,hu⟩ := project_mgf s y hy
  have h := (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => (exp_pos _).le) hi
    (exp (2*s.card))).trans hu
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (le_of_mul_le_mul_left (h.trans ?_) (exp_pos _))
  · intro v hv
    change 9 * s.card < ∑ i ∈ s, (v i ⬝ᵥ y)^2 at hv
    apply exp_le_exp.mpr
    rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
    linarith
  · rw [← exp_add,exp_le_exp]
    linarith only [Nat.cast_nonneg (α:=ℝ) s.card]

theorem design_tail (hd : 0 < d) (s : Finset (Fin m)) :
    (pilotLawMeasure d m).real {v | ¬ designGood s v} ≤
      (9:ℝ)^d * exp (-(s.card:ℝ)) := by
  obtain ⟨N,hc,hn,hnet⟩ := exists_dot_net hd
  let E (y : Fin d → ℝ) := {v : Fin m → Fin d → ℝ | 9*s.card < ∑ i ∈ s, (v i ⬝ᵥ y)^2}
  have hsub : {v : Fin m → Fin d → ℝ | ¬ designGood s v} ⊆ ⋃ y ∈ N, E y := by
    intro v hv
    by_contra h
    apply hv
    let a (i : Fin m) : ℝ := if i ∈ s then 1 else 0
    have he (y) : y ⬝ᵥ (signedCov a v *ᵥ y) =
        (∑ i ∈ s, (v i ⬝ᵥ y)^2) - s.card * (y ⬝ᵥ y) := by
      rw [quad_signedCov]
      simp only [a,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,
        sum_sub_distrib,sum_const,nsmul_eq_mul]
    have hb (y) (hy : y ∈ N) : |y ⬝ᵥ (signedCov a v *ᵥ y)| ≤ 8 * s.card := by
      have hu : (∑ i ∈ s, (v i ⬝ᵥ y)^2) ≤ 9 * s.card :=
        le_of_not_gt fun hh => h (Set.mem_iUnion₂.mpr ⟨y,hy,hh⟩)
      rw [he,hn y hy]
      have hl : 0 ≤ ∑ i ∈ s, (v i ⬝ᵥ y)^2 := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hq := qfBound_of_net (signedCov_isSymm a v) hn hnet (by positivity) hb
    intro z
    have hz := (le_abs_self _).trans (hq.2 z)
    rw [he] at hz
    linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le N E).trans
      ((sum_le_sum fun y hy => project_tail s y (hn y hy)).trans ?_))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (exp_pos _).le

end EllipsoidFitting.CriticalCLT.Spectral
