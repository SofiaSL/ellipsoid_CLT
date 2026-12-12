import roadmap.ellipsoid_clt_shift_clip

/-!
# First variation of the shifted width

The Gaussian sum without the polynomial shift is an exactly scaled
Gaussian. The projection tangent gives a lower bound, and global
smoothness bounds the upper error by the squared perturbation norm.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral RowVariation
variable {d : ℕ} (K : SectionCone (MatE d)) (i s : Bool)
open private Offset.large_log from roadmap.ellipsoid_clt_offset_pilot

private theorem ordinary_energy (q : ℝ) :
    Integrable (fun p => K.energy (p.1 + q • p.2)) (law d) ∧
    (∫ p, K.energy (p.1 + q • p.2) ∂law d) = (1+q^2)*K.dimension := by
  have hi : Integrable K.energy (stdGaussian (MatE d)) :=
    integrable_norm_sq_matE.mono_nonneg K.continuous_energy.aestronglyMeasurable
      (.of_forall K.energy_nonneg) (.of_forall K.energy_le)
  have he (p : Pair d) : K.energy (p.1+q • p.2) = (1+q^2)*K.energy (ordinary q p) := by
    rw [← scaled_ordinary,K.energy_smul _ (sqrt_nonneg _),Real.sq_sqrt (by positivity)]
  have hp := ordinary_preserving (d:=d) q
  simp_rw [he]
  refine ⟨(hp.integrable_comp_of_integrable hi).const_mul _,?_⟩
  rw [integral_const_mul,SectionCone.dimension,← hp.map_eq,integral_map
    hp.measurable.aemeasurable K.continuous_energy.aestronglyMeasurable]

private theorem perturbation (p : Pair d) (q : ℝ) :
    K.energy (probe i s q p) - (K.energy (p.1+q • p.2) +
      (2*(q*weight d s))*⟪clipped i p.2,K.proj (p.1+q • p.2)⟫) ∈
      Icc 0 ((q*weight d s)^2*(72*d)^2) := by
  have he : probe i s q p = p.1+q • p.2 + (q*weight d s) • clipped i p.2 := by
    rw [probe,Z,smul_add,smul_smul,add_assoc]
  have hh := K.energy_error (p.1+q • p.2) ((q*weight d s) • clipped i p.2)
  rw [← he,real_inner_smul_right,real_inner_comm,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    ← mul_assoc,sub_sub] at hh
  exact ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (clipped_bound i p.2) _) (sq_nonneg _))⟩

theorem U_lower {q : ℝ} (hd : 2 ≤ d) (hl : 10^20 ≤ log d) (hq : q ∈ Icc (0:ℝ) 1) :
    (1+q^2)*K.dimension + (2*(q*weight d s))*
      (∫ p, ⟪clipped i p.2,K.proj (p.1 + q • p.2)⟫ ∂law d) ≤ U K i s q := by
  obtain ⟨hi,he⟩ := ordinary_energy K q
  have hj := (clip_int K i hd hl hq).const_mul (2*(q*weight d s))
  rw [← he,← integral_const_mul,← integral_add hi hj]
  exact integral_mono (hi.fun_add hj) (energy_int K i s q)
    (fun p => sub_nonneg.mp (perturbation K i s p q).1)

theorem U_upper {q : ℝ} (hd : 2 ≤ d) (hl : 10^20 ≤ log d) (hq : q ∈ Icc (0:ℝ) 1) :
    U K i s q ≤ (1+q^2)*K.dimension + (2*(q*weight d s))*
      (∫ p, ⟪clipped i p.2,K.proj (p.1 + q • p.2)⟫ ∂law d) + (q*weight d s)^2*(72*d)^2 := by
  obtain ⟨hi,he⟩ := ordinary_energy K q
  have hj := (clip_int K i hd hl hq).const_mul (2*(q*weight d s))
  have hc := integrable_const (μ:=law d) ((q*weight d s)^2*(72*d)^2)
  apply (integral_mono (energy_int K i s q) ((hi.fun_add hj).fun_add hc)
    (fun p => sub_le_iff_le_add'.mp (perturbation K i s p q).2)).trans_eq
  rw [integral_add (hi.fun_add hj) hc,integral_add hi hj,integral_const_mul,he,
    integral_const,probReal_univ,one_smul]

/-! ## The small initial velocity -/

private theorem initial_scale {a L δ r q w c : ℝ} (ha : 1 ≤ a) (hL : 10^20 ≤ L)
    (hr : a^2/4 ≤ r) (hδ : δ-r ≤ 1) (hw : |w| = (L^32)⁻¹)
    (hq : q ∈ Icc (0:ℝ) (L^80)⁻¹) (hc : |c| ≤ 10^10*(a+q^2*a^2)) :
    (1+q^2)*δ + 2*(q*w)*c + (q*w)^2*(72*a)^2 - r*(1+q^2) ≤
      a*L^90 + r*q^2/L^60 := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hq' : q ≤ (L^32)⁻¹ := hq.2.trans (inv_anti₀ (by positivity)
    (pow_le_pow_right₀ hL1 (by decide)))
  have hx := inv_le_one_of_one_le₀ (one_le_pow₀ (n:=32) hL1)
  have hq1 := hq'.trans hx
  have hq0 := hq.1
  have h1 : (1+q^2)*δ - r*(1+q^2) ≤ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hδ (show 0 ≤ 1+q^2 by positivity),
      pow_le_one₀ hq0 hq1 (n:=2)]
  have h2 : 2*(q*w)*c ≤ 2*10^10*a + 2*10^10*q^2*a^2/L^64 := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_nonneg hq0,hw]
    have hu := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*(q*(L^32)⁻¹) by positivity)
    apply hu.trans
    have hq2 := mul_le_of_le_one_right hq0 hx
    have hq3 := mul_le_mul_of_nonneg_right hq' (show 0 ≤ (L^32)⁻¹ by positivity)
    rw [show (L^32)⁻¹*(L^32)⁻¹ = (L^64)⁻¹ by ring] at hq3
    rw [div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_right (hq2.trans hq1)
        (show 0 ≤ a by linarith),mul_le_mul_of_nonneg_right hq3 (show 0 ≤ q^2*a^2 by positivity)]
  have h3 : (q*w)^2*(72*a)^2 = 72^2*q^2*a^2/L^64 := by
    rw [mul_pow,← sq_abs w,hw,inv_pow,← pow_mul,div_eq_mul_inv]
    ring
  have h4 : 2+2*10^10*a ≤ a*L^90 := by
    have hh := mul_le_mul_of_nonneg_left (hL.trans (le_self_pow₀ hL1
      (show (90:ℕ) ≠ 0 by decide))) (by linarith : 0 ≤ a)
    linarith
  have h5 : 2*10^10*q^2*a^2/L^64 + 72^2*q^2*a^2/L^64 ≤ r*q^2/L^60 := by
    rw [← add_div,show 64 = 4+60 by decide,pow_add,← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have hh : 4*(2*10^10+72^2) ≤ L^4 :=
      (by linarith only [hL] : 4*(2*10^10+72^2) ≤ L).trans (le_self_pow₀ hL1 (by decide))
    have hr0 : 0 ≤ r := by linarith [sq_nonneg a]
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ r*q^2 by positivity),
      mul_le_mul_of_nonneg_right hr (sq_nonneg q)]
  linarith only [h1,h2,h3,h4,h5]

theorem initial_of_regression
    (h : ∀ {d : ℕ} (K : SectionCone (MatE d)) (i : Bool) {q : ℝ} (_hd : 2 ≤ d)
      (_hl : 10^20 ≤ log d) (_hq : q ∈ Icc (0:ℝ) 1),
      |∫ p, ⟪clipped i p.2,K.proj (p.1 + q • p.2)⟫ ∂law d| ≤
        10^10*(d+q^2*(d:ℝ)^2)) : Initial := by
  filter_upwards [eventually_ge_atTop 2,Offset.large_log (10^20),prefixCone_initial_bound]
    with d hd hl hδ
  intro m v i s q hq
  have hq' : q ∈ Icc (0:ℝ) 1 := ⟨hq.1,hq.2.trans
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [hl])))⟩
  have hr : (d:ℝ)^2/4 ≤ D d 0 := by
    rw [D,haarCenter,Nat.cast_zero,sub_zero]
    nlinarith only [Nat.cast_nonneg (α:=ℝ) d]
  have he : (prefixCone v 0).dimension - D d 0 ≤ 1 := by
    rw [D,Nat.cast_zero,sub_zero]
    exact (abs_le.mp (hδ v)).2
  have hn : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  exact (sub_le_sub (U_upper (prefixCone v 0) i s hd hl hq') le_rfl).trans
    (initial_scale hn hl hr he (abs_weight d s) hq (h _ i hd hl hq'))

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
