import roadmap.ellipsoid_clt_shift_geometry

/-!
# Polynomial growth and clipping errors

The same fourth-degree envelope controls the contribution of atypical
probes to the shifted energy and the regression error from clipping.
Its integral on every exceptional event used below is at most 1/d.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral RowVariation GOE.Mixed
variable {d : ℕ} {q : ℝ}

def envelope (p : Pair d) := 100000*(d:ℝ)^2*(1+‖p.1‖^4+‖p.2‖^4)

theorem envelope_int (d : ℕ) : Integrable (envelope (d:=d)) (law d) := by
  have h := (IsGaussian.memLp_id (stdGaussian (MatE d)) 4 (by norm_num)).integrable_norm_pow
    (p:=4) (by norm_num)
  exact (((integrable_const (1:ℝ)).fun_add (measurePreserving_fst.integrable_comp_of_integrable h)).fun_add
    (measurePreserving_snd.integrable_comp_of_integrable h)).const_mul _

theorem envelope_nonneg (p : Pair d) : 0 ≤ envelope p := by unfold envelope;positivity

private theorem envelope_square (p : Pair d) :
    (envelope p)^2 ≤ 10^11*(d:ℝ)^4*(1+‖p.1‖^8+‖p.2‖^8) := by
  rw [envelope,mul_pow,mul_pow,← pow_mul,mul_assoc,mul_comm ((d:ℝ)^(2*2)),← mul_assoc,
    show (10:ℝ)^11*(d:ℝ)^4*(1+‖p.1‖^8+‖p.2‖^8) =
      10^11*(1+‖p.1‖^8+‖p.2‖^8)*(d:ℝ)^4 by ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith only [sq_nonneg (1-‖p.1‖^4),sq_nonneg (1-‖p.2‖^4),
    sq_nonneg (‖p.1‖^4-‖p.2‖^4),sq_nonneg (‖p.1‖^4),sq_nonneg (‖p.2‖^4)]

private theorem absorbed {a : ℝ} (ha : 10^20 ≤ a) :
    10/a^18*a^14 + 10^11/a^10*(1+105*a^8+105*a^8) ≤ 1/a := by
  have hp : 0 < a := by linarith
  have hl : 1 ≤ a := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ a^8 by positivity),
    pow_le_pow_right₀ hl (show 6 ≤ 8 by decide),one_le_pow₀ (n:=8) hl]

theorem envelope_small (hd : 0 < d) (hl : 10^20 ≤ log d) {S : Set (Pair d)}
    (hs : MeasurableSet S) (hb : (law d).real S ≤ 10/(d:ℝ)^18) :
    (∫ p, S.indicator envelope p ∂law d) ≤ 1/(d:ℝ) := by
  have hD : 0 < (d:ℝ) := by positivity
  have hL : 10^20 ≤ (d:ℝ) := hl.trans (log_le_self hD.le)
  have h := (IsGaussian.memLp_id (stdGaussian (MatE d)) 8 (by norm_num)).integrable_norm_pow
    (p:=8) (by norm_num)
  have h1 : Integrable (fun p => ‖p.1‖^8) (law d) :=
    measurePreserving_fst.integrable_comp_of_integrable h
  have h2 : Integrable (fun p => ‖p.2‖^8) (law d) :=
    measurePreserving_snd.integrable_comp_of_integrable h
  have hc := ((integrable_const (1:ℝ)).fun_add h1).fun_add h2
  have hi := (integrable_const (μ := law d) ((d:ℝ)^14)).indicator hs
  have hj := hc.const_mul (10^11/(d:ℝ)^10)
  refine (integral_mono ((envelope_int d).indicator hs) (hi.fun_add hj) ?_).trans ?_
  · intro p
    change S.indicator envelope p ≤ S.indicator (fun _ => (d:ℝ)^14) p +
      10^11/(d:ℝ)^10*(1+‖p.1‖^8+‖p.2‖^8)
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp,indicator_of_mem hp]
      apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)^14 by positivity)
      rw [mul_add,show (d:ℝ)^14 * (10^11/(d:ℝ)^10*(1+‖p.1‖^8+‖p.2‖^8)) =
        10^11*(d:ℝ)^4*(1+‖p.1‖^8+‖p.2‖^8) by field_simp]
      nlinarith only [envelope_square p,sq_nonneg ((d:ℝ)^14-envelope p),
        sq_nonneg ((d:ℝ)^14),sq_nonneg (envelope p)]
    rw [indicator_of_notMem hp,indicator_of_notMem hp]
    positivity
  · rw [integral_add hi hj,integral_indicator hs,setIntegral_const,smul_eq_mul,integral_const_mul,
      integral_add ((integrable_const _).fun_add h1) h2,integral_add (integrable_const _) h1,
      integral_const,integral_fun_fst (fun x : MatE d => ‖x‖^8),
      integral_fun_snd (fun x : MatE d => ‖x‖^8)]
    simp only [probReal_univ,one_smul]
    apply le_trans _ (absorbed hL)
    gcongr <;> exact eighth_moment d

theorem good_snd (hd : 0 < d) (hl : 10^20 ≤ log d) :
    (law d).real (Prod.snd ⁻¹' (Good d)ᶜ) ≤ 10/(d:ℝ)^18 := by
  rw [measurePreserving_snd.measureReal_preimage (good_meas d).compl.nullMeasurableSet]
  apply (good_tail hd).trans
  have hD : 0 < (d:ℝ) := by positivity
  have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have he : exp (-((d:ℝ)/12500)) ≤ 1/(d:ℝ)^18 := by
    have ht := Late.log_tail hD (by linarith)
    apply le_trans _ (le_trans ht (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ h1 (by decide))))
    rw [exp_le_exp]
    have hh := Real.pow_div_factorial_le_exp (log d) (log_nonneg d) 3
    rw [Real.exp_log hD] at hh
    norm_num [Nat.factorial] at hh
    nlinarith only [hh,mul_le_mul_of_nonneg_right hl (sq_nonneg (log d)),sq_nonneg (log d)]
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he,show 0 ≤ ((d:ℝ)^18)⁻¹ by positivity]

theorem growth (hd : 2 ≤ d) (i : Bool) (p : Pair d) :
    ‖test i p.2‖*(‖p.1‖ + ‖p.2‖) ≤ envelope p := by
  let a := max (1:ℝ) (max ‖p.1‖ ‖p.2‖)
  have ha : 1 ≤ a := le_max_left _ _
  have hx : ‖p.1‖ ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have hy : ‖p.2‖ ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  have hu := Late.norm_test (by omega) i ha ((norm_normalized hd p.2).trans hy)
  have h4 : a^4 ≤ 1 + ‖p.1‖^4 + ‖p.2‖^4 := by
    unfold a
    rcases max_choice (1:ℝ) (max ‖p.1‖ ‖p.2‖) with h|h <;> rw [h]
    · nlinarith [show 0 ≤ ‖p.1‖^4 by positivity,show 0 ≤ ‖p.2‖^4 by positivity]
    rcases max_choice ‖p.1‖ ‖p.2‖ with h|h <;> rw [h] <;>
      nlinarith [show 0 ≤ ‖p.1‖^4 by positivity,show 0 ≤ ‖p.2‖^4 by positivity]
  have hn : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hh : 0 < a := by linarith
  rw [test_eq,envelope]
  apply (mul_le_mul hu (add_le_add hx hy) (by positivity) (by positivity)).trans
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (show (a^3+2*a)*(a+a) ≤ 6*(1+‖p.1‖^4+‖p.2‖^4) by
      linarith only [h4,pow_le_pow_right₀ ha (show 2 ≤ 4 by decide)]) (Nat.cast_nonneg d)).trans
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))


theorem test_bound (K : SectionCone (MatE d)) (i : Bool) (hd : 2 ≤ d)
    (hq : q ∈ Icc (0:ℝ) 1) (p : Pair d) :
    |⟪test i p.2,K.proj (p.1+q • p.2)⟫| ≤ envelope p := by
  apply (abs_real_inner_le_norm _ _).trans
  apply le_trans _ (growth hd i p)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (K.proj_norm_le _).trans
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg hq.1]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) hq.2)

theorem test_int (K : SectionCone (MatE d)) (i : Bool) {q : ℝ} (hd : 2 ≤ d)
    (_hl : 10^20 ≤ log d) (hq : q ∈ Icc (0:ℝ) 1) :
    Integrable (fun p => ⟪test i p.2,K.proj (p.1+q • p.2)⟫) (law d) := by
  have ht := test_cont (d:=d) i
  have hk := K.continuous_proj
  exact (envelope_int d).mono' (by fun_prop) (.of_forall fun p => by
    rw [Real.norm_eq_abs];exact test_bound K i hd hq p)

private theorem indicator_eq (K : SectionCone (MatE d)) (i : Bool) (q : ℝ) (p : Pair d) :
    ⟪clipped i p.2,K.proj (p.1+q • p.2)⟫ =
    (Prod.snd ⁻¹' Good d).indicator (fun p => ⟪test i p.2,K.proj (p.1+q • p.2)⟫) p := by
  by_cases hp : p.2 ∈ Good d
  · rw [clipped,indicator_of_mem hp,indicator_of_mem (mem_preimage.mpr hp)]
  rw [clipped,indicator_of_notMem hp,inner_zero_left,indicator_of_notMem
    (show p ∉ Prod.snd ⁻¹' Good d from hp)]

theorem clip_int (K : SectionCone (MatE d)) (i : Bool) {q : ℝ} (hd : 2 ≤ d)
    (hl : 10^20 ≤ log d) (hq : q ∈ Icc (0:ℝ) 1) :
    Integrable (fun p => ⟪clipped i p.2,K.proj (p.1+q • p.2)⟫) (law d) := by
  simp_rw [indicator_eq K i q]
  exact (test_int K i hd hl hq).indicator ((good_meas d).preimage measurable_snd)

theorem clip_error (K : SectionCone (MatE d)) (i : Bool) {q : ℝ} (hd : 2 ≤ d)
    (hl : 10^20 ≤ log d) (hq : q ∈ Icc (0:ℝ) 1) :
    |(∫ p, ⟪clipped i p.2,K.proj (p.1 + q • p.2)⟫ ∂law d) -
      (∫ p, ⟪test i p.2,K.proj (p.1 + q • p.2)⟫ ∂law d)| ≤ 1/(d:ℝ) := by
  have hd' : 0 < d := by omega
  let S : Set (Pair d) := Prod.snd ⁻¹' (Good d)ᶜ
  have hS : MeasurableSet S := (good_meas d).compl.preimage measurable_snd
  rw [← integral_sub (clip_int K i hd hl hq) (test_int K i hd hl hq),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((envelope_int d).indicator hS) (.of_forall
    fun p => ?_)).trans (envelope_small hd' hl hS (good_snd hd' hl))
  rw [Real.norm_eq_abs,clipped]
  by_cases hp : p.2 ∈ Good d
  · rw [indicator_of_mem hp,sub_self,abs_zero,indicator_of_notMem
      (show p ∉ S from notMem_compl_iff.mpr hp)]
  rw [indicator_of_notMem hp,inner_zero_left,zero_sub,abs_neg,indicator_of_mem
    (show p ∈ S from hp)]
  exact test_bound K i hd hq p

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
