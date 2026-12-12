import roadmap.ellipsoid_clt_shift_residual

/-!
# Comparing projected and normalized polynomial scores
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral RowVariation GOE GOE.Mixed
variable {d : ℕ} {q a b : ℝ}

variable (K : SectionCone (MatE d)) (i : Bool)

def raw (g : MatE d) := ⟪test i g,K.proj g⟫

theorem raw_bound (hd : 2 ≤ d) (p : Pair d) : |raw K i p.2| ≤ envelope p := by
  apply (abs_real_inner_le_norm _ _).trans
  apply le_trans _ (growth hd i p)
  gcongr
  exact (K.proj_norm_le _).trans (le_add_of_nonneg_left (norm_nonneg _))

theorem raw_int (hd : 2 ≤ d) : Integrable (raw K i) (stdGaussian (MatE d)) := by
  have h : Continuous (raw K i) := (test_cont i).inner K.continuous_proj
  have hm : MeasurePreserving Prod.snd (law d) (stdGaussian (MatE d)) := measurePreserving_snd
  apply (hm.integrable_comp h.aestronglyMeasurable).mp
  exact (envelope_int d).mono' (h.comp continuous_snd).aestronglyMeasurable
    (.of_forall fun p => by rw [Real.norm_eq_abs]; exact raw_bound K i hd p)

theorem raw_size (hd : 2 ≤ d) (hl : 10^20 ≤ log d) :
    |∫ g, raw K i g ∂stdGaussian (MatE d)| ≤ 220*(d:ℝ)^2 := by
  have hd' : 0 < d := by omega
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast hd'
  let S : Set (Pair d) := Prod.snd ⁻¹' (Good d)ᶜ
  have hs : MeasurableSet S := measurable_snd (good_meas d).compl
  have hi : Integrable (fun p : Pair d => charge p.2) (law d) :=
    measurePreserving_snd.integrable_comp_of_integrable (charge_cost hd').1
  have hj := (envelope_int d).indicator hs
  have he (p : Pair d) :
      ‖raw K i p.2‖ ≤ 72*d*charge p.2 + S.indicator envelope p := by
    have hm : ‖p.2‖ ≤ charge p.2 := by
      unfold charge
      field_simp
      nlinarith [sq_nonneg (‖p.2‖-(d:ℝ)),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sq_nonneg ⟪ofMat (1:Mat d),p.2⟫)]
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp,Real.norm_eq_abs]
      exact (raw_bound K i hd p).trans (le_add_of_nonneg_left
        (mul_nonneg (by positivity) ((norm_nonneg _).trans hm)))
    rw [indicator_of_notMem hp,add_zero]
    have hg : p.2 ∈ Good d := notMem_compl_iff.mp hp
    apply (norm_inner_le_norm _ _).trans
    have ht := clipped_bound i p.2
    rw [clipped,indicator_of_mem hg] at ht
    exact mul_le_mul ht ((K.proj_norm_le _).trans hm) (norm_nonneg _) (by positivity)
  rw [← Real.norm_eq_abs,← one_smul ℝ (∫ g, raw K i g ∂stdGaussian (MatE d)),
    ← probReal_univ (μ:=stdGaussian (MatE d)),← integral_fun_snd]
  apply (norm_integral_le_of_norm_le ((hi.const_mul (72*d)).fun_add hj) (.of_forall he)).trans
  rw [integral_add (hi.const_mul _) hj,integral_const_mul,law,GaussianPath.pairLaw,
    integral_fun_snd charge,probReal_univ,one_smul,(charge_cost hd').2]
  have hsmall := envelope_small hd' hl hs (good_snd hd' hl)
  unfold law GaussianPath.pairLaw at hsmall
  linarith only [hsmall,one_div_le_one_div_of_le zero_lt_one hD,one_le_pow₀ hD (n:=2)]

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
