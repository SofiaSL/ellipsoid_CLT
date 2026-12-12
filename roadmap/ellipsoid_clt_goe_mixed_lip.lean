import roadmap.ellipsoid_clt_goe_local_lip
import roadmap.ellipsoid_clt_goe_power_concentration

/-!
# Lipschitz estimates for a mixed GOE trace

The power is at most three. All constants are uniform in the scalar
coefficients of the linear combination of the two Gaussian probes.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.GOE.Mixed
open TighterWindow Resolvent
open private Offset.spectral_norm Offset.norm_spectral from roadmap.ellipsoid_clt_offset_spectral
open private GOE.mul_left GOE.mul_right normalized_distance from roadmap.ellipsoid_clt_goe_power_concentration

variable {d n : ℕ} {a b : ℝ}

theorem positive_norm (g : MatE d) : ‖positive g‖ ≤ ‖normalized g‖ := by
  rw [positive_spec,normalized_spectral,Offset.spectral_norm,Offset.spectral_norm,
    pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  change ∀ i, ‖max (eig g i) 0‖ ≤ ‖eig g‖
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (norm_le_pi_norm _ i)) (norm_nonneg _)

theorem norm_normalized (hd : 2 ≤ d) (g : MatE d) : ‖normalized g‖ ≤ ‖g‖ := by
  have hs : scale d ≤ 1 := (div_le_one (by positivity : 0 < √(d:ℝ))).mpr
    (Real.sqrt_le_sqrt (by exact_mod_cast hd))
  refine le_trans ?_ ((H_bound g).trans (mul_le_of_le_one_left (norm_nonneg _) hs))
  rw [normalized_spectral,Offset.spectral_norm,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Offset.norm_spectral,Real.norm_eq_abs,sq_abs]
  exact Finset.single_le_sum (f := fun j => eig g j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

private theorem positive_distance (g h : MatE d) :
    ‖ofMat (positive g-positive h)‖ ≤ scale d*‖g-h‖ := by
  have he : ofMat (positive g-positive h) = scale d • (goePositive d g-goePositive d h) := by
    change scale d • ofMat (toMat (goePositive d g)) - scale d • ofMat (toMat (goePositive d h)) = _
    rw [ofMat_toMat,ofMat_toMat,smul_sub]
  rw [he,norm_smul,Real.norm_of_nonneg (by unfold scale; positivity)]
  exact mul_le_mul_of_nonneg_left (by simpa using (goePositive_lipschitz d).norm_sub_le g h)
    (by unfold scale; positivity)

private theorem power_dist (hd : 0 < d) {A B : Mat d} (ha : ‖A‖ ≤ 8) (hb : ‖B‖ ≤ 8)
    (n : ℕ) : ‖ofMat (A^n-B^n)‖ ≤ 16^n*‖ofMat (A-B)‖ := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  induction n with
  | zero => simp [show ofMat (0:Mat d) = 0 by rfl]
  | succ n ih =>
    have he : ofMat (A^(n+1)-B^(n+1)) =
        ofMat (A*(A^n-B^n)) + ofMat ((A-B)*B^n) := by
      rw [pow_succ',pow_succ',Matrix.mul_sub,Matrix.sub_mul]
      change _ = ofMat (_ + _)
      rw [sub_add_sub_cancel]
    have hB : ‖B^n‖ ≤ 16^n := (norm_pow_le _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _)
    rw [he,pow_succ]
    exact (norm_add_le _ _).trans ((add_le_add
      ((GOE.mul_left _ _).trans (mul_le_mul ha ih (norm_nonneg _) (by norm_num)))
      ((GOE.mul_right _ _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _)))).trans
      (by linarith [show 0 ≤ 16^n*‖ofMat (A-B)‖ by positivity]))

theorem frob_operator (A : Mat d) : ‖ofMat A‖ ≤ ‖A‖*√d := by
  simpa only [Matrix.mul_one,Spectral.identity_norm] using GOE.mul_left A 1

theorem trace_operator (hd : 0 < d) (A : Mat d) :
    |(d:ℝ)⁻¹ * A.trace| ≤ ‖A‖ := by
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((trace_frob_bound A).trans
    (mul_le_mul_of_nonneg_left (frob_operator A) (by positivity))) (by positivity : 0 ≤ (d:ℝ)⁻¹)).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt (by positivity)]

structure Small (A : MatE d → Mat d) : Prop where
  cont : Continuous A
  growth : ∀ g, ‖A g‖ ≤ 8*max 1 ‖g‖
  bounded : ∀ g ∈ Good d, ‖A g‖ ≤ 8
  dist : ∀ g h, ‖ofMat (A g-A h)‖ ≤ scale d*‖g-h‖

theorem small_normalized (hd : 2 ≤ d) : Small (d:=d) normalized where
  cont := by
    have ht := continuous_toMat (d := d)
    unfold normalized symPart
    fun_prop
  growth g := (norm_normalized hd g).trans (by linarith [le_max_right (1:ℝ) ‖g‖,norm_nonneg g])
  bounded g hg := (normalized_norm hg).trans (by norm_num)
  dist := normalized_distance

theorem small_positive (hd : 2 ≤ d) : Small (d:=d) positive where
  cont := by
    have ht := continuous_toMat (d := d)
    have hg := (goePositive_lipschitz d).continuous
    unfold positive
    fun_prop
  growth g := (positive_norm g).trans ((small_normalized hd).growth g)
  bounded g hg := (positive_norm g).trans ((small_normalized hd).bounded g hg)
  dist := positive_distance

theorem small_const {M : Mat d} (hm : ‖M‖ ≤ 8) : Small (fun _ => M) where
  cont := continuous_const
  growth g := hm.trans (by linarith [le_max_left (1:ℝ) ‖g‖])
  bounded _ _ := hm
  dist g h := by
    rw [sub_self,show ofMat (0:Mat d) = 0 by rfl,norm_zero]
    unfold scale
    positivity

theorem small_mix (hd : 2 ≤ d) {g : MatE d} (hg : g ∈ Good d)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    Small (fun h => a • normalized g + b • normalized h) where
  cont := by have ht := (small_normalized hd).cont; fun_prop
  growth h := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (add_le_add (mul_le_of_le_one_left (norm_nonneg _) ha)
      (mul_le_of_le_one_left (norm_nonneg _) hb)).trans (by
        linarith [normalized_norm hg,norm_normalized hd h,le_max_right (1:ℝ) ‖h‖,
          le_max_left (1:ℝ) ‖h‖])
  bounded h hh := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (add_le_add (mul_le_of_le_one_left (norm_nonneg _) ha)
      (mul_le_of_le_one_left (norm_nonneg _) hb)).trans (by linarith [normalized_norm hg,normalized_norm hh])
  dist h k := by
    rw [add_sub_add_left_eq_sub,← smul_sub,Spectral.norm_scalar]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (normalized_distance h k)

def stat (n : ℕ) (A B : MatE d → Mat d) (g : MatE d) :=
  (d:ℝ)⁻¹ * ((A g)^n * B g).trace

variable {A B : MatE d → Mat d}

private theorem stat_growth (hd : 0 < d) (hn : n ≤ 3) (ha : Small A) (hb : Small B)
    (g : MatE d) : |stat n A B g| ≤ 100000*(1+‖g‖^4) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hi : 1 ≤ max 1 ‖g‖ := le_max_left _ _
  have hj : max 1 ‖g‖ ^ 4 ≤ 1+‖g‖^4 := by
    rcases le_total 1 ‖g‖ with h|h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h,one_pow]
      linarith [show 0 ≤ ‖g‖^4 by positivity]
  calc
    _ ≤ ‖A g ^ n * B g‖ := trace_operator hd _
    _ ≤ ‖A g‖ ^ n * ‖B g‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_pow_le _ _) (norm_nonneg _))
    _ ≤ (8*max 1 ‖g‖)^n * (8*max 1 ‖g‖) := by gcongr; exact ha.growth g; exact hb.growth g
    _ ≤ (8*max 1 ‖g‖)^4 := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ _ := by rw [mul_pow]; linarith [show 0 ≤ ‖g‖^4 by positivity]

private theorem stat_lip (hd : 0 < d) (hn : n ≤ 3) (ha : Small A) (hb : Small B)
    (g : MatE d) (hg : g ∈ Good d) (h : MatE d) (hh : h ∈ Good d) :
    |stat n A B g-stat n A B h| ≤ 100000/d*‖g-h‖ := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have he : A g ^ n * B g - A h ^ n * B h =
      (A g ^ n-A h ^ n) * B g + A h ^ n * (B g-B h) := by rw [sub_mul,mul_sub,sub_add_sub_cancel]
  have hp : ‖A h ^ n‖ ≤ 512 := (norm_pow_le _ _).trans
    ((pow_le_pow_left₀ (norm_nonneg _) (ha.bounded h hh) _).trans
      ((pow_le_pow_right₀ (by norm_num) hn).trans (by norm_num)))
  have hq : (16:ℝ)^n ≤ 4096 := (pow_le_pow_right₀ (by norm_num) hn).trans (by norm_num)
  have h1 := (GOE.mul_right (A g ^ n-A h ^ n) (B g)).trans
    (mul_le_mul (hb.bounded g hg) ((power_dist hd (ha.bounded g hg) (ha.bounded h hh) n).trans
      (mul_le_mul hq (ha.dist g h) (norm_nonneg _) (by norm_num))) (norm_nonneg _) (by norm_num))
  have h2 := (GOE.mul_left (A h ^ n) (B g-B h)).trans
    (mul_le_mul hp (hb.dist g h) (norm_nonneg _) (by norm_num))
  rw [stat,stat,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)⁻¹),
    ← trace_sub,he]
  refine (mul_le_mul_of_nonneg_left ((trace_frob_bound _).trans
    (mul_le_mul_of_nonneg_left ((Spectral.norm_add _ _).trans (add_le_add h1 h2))
      (by positivity))) (by positivity : 0 ≤ (d:ℝ)⁻¹)).trans ?_
  unfold scale
  field_simp
  nlinarith [show √2 ≤ 2 by rw [Real.sqrt_le_iff];norm_num,norm_nonneg (g-h)]

theorem stat_tail (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ (n : ℕ), n ≤ 3 → ∀ (A B : MatE d → Mat d), Small A → Small B →
    Integrable (stat n A B) (stdGaussian (MatE d)) ∧
    (stdGaussian (MatE d)).real {g | (log (d:ℝ)^k)⁻¹ <
      |stat n A B g - ∫ y, stat n A B y ∂stdGaussian (MatE d)|} ≤
      8*exp (-((d:ℝ)/12500)) := by
  filter_upwards [local_tail (by norm_num : (1:ℝ) ≤ 100000) k,eventually_gt_atTop (0:ℕ)]
    with d ht hd
  intro n hn A B ha hb
  refine ht _ ?_ (stat_growth hd hn ha hb) (stat_lip hd hn ha hb)
  have hA := ha.cont
  have hB := hb.cont
  unfold stat
  fun_prop

end EllipsoidFitting.CriticalCLT.GOE.Mixed
