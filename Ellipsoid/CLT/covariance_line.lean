import Ellipsoid.CLT.covariance_compact
import Ellipsoid.CLT.covariance_speed_bound

/-! # Single-probe line estimates imply compact ray estimates

One envelope controls the quadratic remainder and its derivative at all
times in a fixed interval. Reflection transfers the second envelope to
the correlated probe. The displacement between levels is controlled by
the trace shift in the regularity hypotheses.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow

/-- Uniform quadratic approximation, with its derivative, at a single
probe and the system's own row level.
Paper: Companion Lemma 8.1. -/
def LineApprox (a : ℕ → ℝ) (K : ∀ d, SectionCone (MatE d)) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ E : ∀ d, Joint d → ℝ,
    Tendsto (fun d => ∫ p, E d p ^ 2 ∂jointLaw d) atTop (𝓝 0) ∧
    ∀ᶠ d in atTop, Integrable (fun p => E d p ^ 2) (jointLaw d) ∧
      ∀ p, ∀ t ∈ Icc (-R) R,
        |lineRemainder (K d) p.2.1 (Level.rowVector (a d) p.1) t| ≤ E d p ∧
        |deriv (lineRemainder (K d) p.2.1 (Level.rowVector (a d) p.1)) t| ≤ E d p

open private raw raw_sixth change_le from Ellipsoid.CLT.covariance_speed_bound
open private reflect reflect_preserving from Ellipsoid.CLT.covariance_radial
open private first_preserving from Ellipsoid.CLT.covariance_cut
open private row_memLp from Ellipsoid.CLT.covariance_ray_tail

variable {d : ℕ} {a b c r R σ : ℝ} {K M : SectionCone (MatE d)}

/-! ## One integrable bound for the unchanged factors and the shift -/

private lemma rms_le {F : Joint d × ℝ → ℝ} {W : Joint d → ℝ} {B : ℝ}
    (hR : 0 < R) (hF : MemLp F 2 (intervalLaw d R))
    (hw : Integrable W (jointLaw d)) (hb : (∫ p, W p ∂jointLaw d) ≤ B)
    (hu : ∀ p t, t ∈ Ioc 0 R → F (p,t) ^ 2 ≤ W p) :
    rms R F ≤ Real.sqrt (B*R) := by
  apply Real.sqrt_le_sqrt
  have h := integral_mono_ae hF.integrable_sq
    (hw.comp_fst (ν := volume.restrict (Ioc 0 R))) (by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem measurableSet_Ioc)] with p hp
      exact hu p.1 p.2 hp)
  rw [integral_fun_fst W, Measure.real, Measure.restrict_apply_univ, ← Measure.real_def,
    Real.volume_real_Ioc, sub_zero, max_eq_left hR.le, smul_eq_mul, mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right hb hR.le)

private lemma row_moment (hd : 0 < d) (ha : |a| / Real.sqrt d ≤ 1) :
    Integrable (fun p : Joint d => ‖Level.rowVector a p.1‖^6) (jointLaw d) ∧
    (∫ p : Joint d, ‖Level.rowVector a p.1‖^6 ∂jointLaw d) ≤ 1000000000 := by
  refine ⟨(((row_memLp (d := d) a).mono_exponent
    (by norm_num : (6:ENNReal) ≤ 8)).integrable_norm_pow (p := 6) (by decide)).comp_fst _, ?_⟩
  rw [integral_fun_fst (fun x => ‖Level.rowVector a x‖^6), probReal_univ, one_smul]
  exact row_six hd ha

private lemma weights (hd : 0 < d) (hr : r ≤ 1) (hx : Regular r a K)
    (hy : Regular r b M) (hc : c ∈ Icc (0:ℝ) 1) :
    ∃ W : Joint d → ℝ, Integrable W (jointLaw d) ∧ (∫ p, W p ∂jointLaw d) ≤ 10^10 ∧
    ∀ p, 1 + (‖mix c p.2‖/d)^2 + ‖Level.rowVector a p.1‖^6 + ‖Level.rowVector b p.1‖^6 +
      raw a K Prod.fst p ^ 6 + raw a M (mix c) p ^ 6 ≤ W p := by
  obtain ⟨h₁, b₁⟩ := row_moment hd (hx.shift.trans hr)
  obtain ⟨h₂, b₂⟩ := row_moment hd (hy.shift.trans hr)
  obtain ⟨h₃, b₃⟩ := raw_sixth hd hr hx first_preserving
  obtain ⟨h₄, b₄⟩ := raw_sixth hd hr ({hy with shift := hx.shift} : Regular r a M)
    (mix_preserving hc)
  have hp : MeasurePreserving (fun p : Joint d => mix c p.2) (jointLaw d)
      (stdGaussian (MatE d)) := (mix_preserving (d := d) hc).comp (measurePreserving_snd
    (μ := standardPointLaw d) (ν := probes d))
  have h₀ : Integrable (fun p : Joint d => (‖mix c p.2‖/d)^2) (jointLaw d) := by
    simp only [div_pow]
    exact (hp.integrable_comp_of_integrable integrable_norm_sq_matE).div_const _
  have b₀ : (∫ p : Joint d, (‖mix c p.2‖/d)^2 ∂jointLaw d) = 1 := by
    simp only [div_pow, integral_div]
    rw [← integral_map hp.measurable.aemeasurable
      (show AEStronglyMeasurable (fun x : MatE d => ‖x‖^2) _ by fun_prop),
      hp.map_eq, integral_norm_sq_matE, div_self (by positivity)]
  have h := (integrable_const (1:ℝ)).fun_add h₀
  refine ⟨_, (((h.fun_add h₁).fun_add h₂).fun_add h₃).fun_add h₄, ?_, fun _ => le_rfl⟩
  rw [integral_add (((h.fun_add h₁).fun_add h₂).fun_add h₃) h₄,
    integral_add ((h.fun_add h₁).fun_add h₂) h₃, integral_add (h.fun_add h₁) h₂,
    integral_add h h₁, integral_add (integrable_const _) h₀,
    integral_const, probReal_univ, one_smul, b₀]
  linarith only [b₁,b₂,b₃,b₄]

private lemma small_six {x W : ℝ} (hx : 0 ≤ x) (h : 1 + x^6 ≤ W) :
    x ≤ Real.sqrt W ∧ x^2 ≤ Real.sqrt W := by
  have h₀ : 1 ≤ W := (le_add_of_nonneg_right (by positivity)).trans h
  have hu (k : ℕ) (hk : k ≤ 6) : x^k ≤ W := by
    rcases le_total x 1 with hl|hl
    · exact (pow_le_one₀ hx hl).trans h₀
    exact (pow_le_pow_right₀ hl hk).trans ((le_add_of_nonneg_left zero_le_one).trans h)
  exact ⟨Real.le_sqrt_of_sq_le (hu 2 (by decide)), Real.le_sqrt_of_sq_le
    (by rw [← pow_mul]; exact hu 4 (by decide))⟩

private def scale (R : ℝ) := 1 + 4 * R * (1+R)

private lemma shift_estimate (hd : 0 < d) (hr : 0 ≤ r)
    (ha : |a|/Real.sqrt d ≤ r) (hb : |b|/Real.sqrt d ≤ r)
    {x A B t W : ℝ} (hx : x/d ≤ W) (ht : |t| ≤ R)
    (hA : A ≤ W) (hB : B ≤ W) (hn : 0 ≤ W) (h₀ : 0 ≤ x) (h₁ : 0 ≤ A) (h₂ : 0 ≤ B) :
    |t| * (|a-b| / (Real.sqrt 2 * d * Real.sqrt d)) * (2*x + |t| *(A+B)) ≤
      (scale R * r) * W := by
  have hp : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hR := (abs_nonneg _).trans ht
  have hD : |a-b| / (Real.sqrt 2 * d * Real.sqrt d) ≤ 2*r/d := by
    have h : |a-b| / Real.sqrt d ≤ 2*r := by
      rw [two_mul]
      exact (div_le_div_of_nonneg_right (abs_sub _ _) (by positivity)).trans
        (by rw [add_div]; exact add_le_add ha hb)
    rw [show |a-b| / (Real.sqrt 2 * d * Real.sqrt d) =
      (|a-b| / Real.sqrt d) / d / Real.sqrt 2 by field_simp]
    exact (div_le_self (by positivity) (Real.one_le_sqrt.mpr (by norm_num))).trans
      (div_le_div_of_nonneg_right h (by positivity))
  have hh : (2*x + |t| *(A+B)) / d ≤ 2*W + R*(W+W) := by
    rw [add_div, mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num))
      ((div_le_self (by positivity) hp).trans (mul_le_mul ht (add_le_add hA hB)
        (by positivity) hR))
  calc
    _ ≤ R * (2*r/d) * (2*x + |t| *(A+B)) := by gcongr
    _ = R * (2*r) * ((2*x + |t| *(A+B))/d) := by ring
    _ ≤ R * (2*r) * (2*W + R*(W+W)) := by gcongr
    _ ≤ _ := by unfold scale; linarith only [mul_nonneg hr hn]

private lemma factors (hd : 0 < d) (hx : Regular r a K) (hy : Regular r b M)
    (hc : c ∈ Icc (0:ℝ) 1) (hs : σ = 1 ∨ σ = -1) (p : Joint d)
    {t W : ℝ} (ht : t ∈ Ioc 0 R)
    (h : 1 + (‖mix c p.2‖/d)^2 + ‖Level.rowVector a p.1‖^6 + ‖Level.rowVector b p.1‖^6 +
      raw a K Prod.fst p ^ 6 + raw a M (mix c) p ^ 6 ≤ W) :
    proxySpeed a K σ (p,t)^2 ≤ (scale R)^2*W ∧
    rayChange c a M σ (p,t)^2 ≤ (scale R)^2*W ∧
    |rayChange c a M σ (p,t) - proxyChange c b K M σ (p,t)| ≤
      |lineRemainder M (mix c p.2) (Level.rowVector b p.1) (-(σ*c*t))| +
        (scale R * r) * Real.sqrt W := by
  have hR := ht.1.trans_le ht.2
  have hh : |-(σ*c*t)| ≤ R := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hc.1, abs_of_pos ht.1]
    rcases hs with rfl|rfl <;> simpa using (mul_le_of_le_one_left ht.1.le hc.2).trans ht.2
  have hv : 1 + (‖mix c p.2‖/d)^2 + ‖Level.rowVector a p.1‖^6 + ‖Level.rowVector b p.1‖^6 +
      raw a K Prod.fst p ^ 6 ≤ W := (le_add_of_nonneg_right (by positivity)).trans h
  have hw : 1 + (‖mix c p.2‖/d)^2 + ‖Level.rowVector a p.1‖^6 + ‖Level.rowVector b p.1‖^6 ≤ W :=
    (le_add_of_nonneg_right (by positivity)).trans hv
  have hy' := small_six (x := raw a M (mix c) p) (abs_nonneg _) (W := W)
    (le_trans (add_le_add_left (by simp only [add_assoc]; exact le_add_of_nonneg_right (by positivity)) _) h)
  have hx' := small_six (x := raw a K Prod.fst p) (abs_nonneg _) (W := W)
    (le_trans (add_le_add_left (by simp only [add_assoc]; exact le_add_of_nonneg_right (by positivity)) _) hv)
  have ha := small_six (x := ‖Level.rowVector a p.1‖) (norm_nonneg _) (W := W)
    (by nlinarith [sq_nonneg (‖mix c p.2‖/d), show 0 ≤ ‖Level.rowVector b p.1‖^6 by positivity])
  have hb := small_six (x := ‖Level.rowVector b p.1‖) (norm_nonneg _) (W := W)
    (by nlinarith [sq_nonneg (‖mix c p.2‖/d), show 0 ≤ ‖Level.rowVector a p.1‖^6 by positivity])
  have hz : (‖mix c p.2‖/d)^2 ≤ W := by
    linarith only [hw, show 0 ≤ ‖Level.rowVector a p.1‖^6 by positivity,
      show 0 ≤ ‖Level.rowVector b p.1‖^6 by positivity]
  have hn := (sq_nonneg _).trans hz
  have hK := radius_pos hd hx.dim
  have hM := radius_pos hd hy.dim
  have sqb (x : ℝ) (h : |x| ≤ scale R * Real.sqrt W) : x^2 ≤ (scale R)^2*W := by
    simpa only [sq_abs, mul_pow, Real.sq_sqrt hn] using pow_le_pow_left₀ (abs_nonneg _) h 2
  refine ⟨sqb _ ?_, sqb _ ?_, ?_⟩
  · rw [proxySpeed, modelSpeed, abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by unfold scale; positivity)
    refine (sub_le_self _ (mul_nonneg ht.1.le (sq_nonneg _))).trans ?_
    unfold leftStat statistic
    rw [mul_assoc, mul_div_cancel₀ _ hK.ne']
    refine ((le_abs_self _).trans ?_).trans
      (le_mul_of_one_le_left (Real.sqrt_nonneg W) (by unfold scale; simp; positivity))
    rw [abs_mul, show |σ| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]
    exact hx'.1
  · rw [abs_neg] at hh
    refine (change_le M _ _ hh).trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left hy'.1 (by positivity : 0 ≤ 2*R))
      (mul_le_mul_of_nonneg_left ha.2 (sq_nonneg R))).trans (by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by unfold scale; nlinarith) (by positivity))
  · exact (rayChange_error hd hK hM hs c a b (p,t)).trans (add_le_add le_rfl
      (shift_estimate hd hx.pos.le hx.shift hy.shift (Real.le_sqrt_of_sq_le hz) hh ha.1 hb.1
        (Real.sqrt_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)))

private lemma square_pair {x y z : ℝ} (h : |x| ≤ |y| + z) :
    x^2 ≤ 2 * (y^2 + z^2) := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  nlinarith only [hh, sq_nonneg (|y|-z), sq_abs y]

/-- A single-probe estimate at each of the two original levels is enough
for both signs and all correlations, including the endpoints.
Paper: Companion Lemma 8.2, equation (8.5). -/
theorem compactRays_of_line {a b r : ℕ → ℝ} {K M : ∀ d, SectionCone (MatE d)}
    (hr : Tendsto r atTop (𝓝 0))
    (hx : ∀ᶠ d in atTop, Regular (r d) (a d) (K d))
    (hy : ∀ᶠ d in atTop, Regular (r d) (b d) (M d))
    (hK : LineApprox a K) (hM : LineApprox b M) : CompactRays a b K M := by
  intro R hR
  obtain ⟨E, he, hE⟩ := hK R hR
  obtain ⟨F, hf, hF⟩ := hM R hR
  let L := scale R
  have h₁ := (he.mul_const R).sqrt
  have h₂ := (((hf.add (((hr.const_mul L).pow 2).mul_const ((10:ℝ)^10))).const_mul 2).mul_const R).sqrt
  simp only [mul_zero, zero_mul, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, Real.sqrt_zero] at h₁ h₂
  refine ⟨Real.sqrt ((L^2 * 10^10) * R), Real.sqrt_nonneg _, fun η hη => ?_⟩
  filter_upwards [h₁.eventually_le_const hη, h₂.eventually_le_const hη,
    eventually_gt_atTop (0:ℕ), hr.eventually_le_const zero_lt_one, hx, hy, hE, hF]
    with d h₁ h₂ hd hrd hx hy hE hF
  intro c hc σ hs
  obtain ⟨W, hw, hb, hu⟩ := weights hd hrd hx hy hc
  obtain ⟨hi, hj, hp, hq⟩ := ray_lp hc (a d) (b d) (K d) (M d) σ R
  have h₀ := fun p t (ht : t ∈ Ioc 0 R) => factors hd hx hy hc hs p ht (hu p)
  refine ⟨?_, ?_, rms_le hR hp (hw.const_mul (L^2)) ?_ (fun p t ht => (h₀ p t ht).1),
    rms_le hR hj (hw.const_mul (L^2)) ?_ (fun p t ht => (h₀ p t ht).2.1)⟩
  · refine (rms_le hR (hi.sub hp) hE.1 le_rfl ?_).trans h₁
    intro p t ht
    have ht' : -(σ*t) ∈ Icc (-R) R := by
      apply abs_le.mp
      rw [abs_neg, abs_mul, show |σ| = 1 by rcases hs with rfl|rfl <;> norm_num,
        one_mul, abs_of_pos ht.1]
      exact ht.2
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((raySpeed_error (radius_pos hd hx.dim)
      hs (a d) (p,t)).trans ((div_le_self (abs_nonneg _) (by norm_num)).trans
        (hE.2 p _ ht').2)) _
  · let U (p : Joint d) := (p.1, reflect c p.2)
    have hU : MeasurePreserving U (jointLaw d) (jointLaw d) :=
      (MeasurePreserving.id _).prod (reflect_preserving hc)
    have hg : Integrable (fun p => F d (U p)^2) (jointLaw d) :=
      hU.integrable_comp_of_integrable hF.1
    have hW := (hg.fun_add (hw.const_mul ((L*r d)^2))).const_mul 2
    refine (rms_le hR (hj.sub hq) hW ?_ ?_).trans h₂
    · rw [integral_const_mul, integral_add hg (hw.const_mul _), integral_const_mul,
        ← integral_map hU.measurable.aemeasurable
          (show AEStronglyMeasurable (fun p => F d p ^ 2) _ by
            rw [hU.map_eq]; exact hF.1.aestronglyMeasurable), hU.map_eq]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hb (sq_nonneg _))) (by norm_num)
    intro p t ht
    have ht' : -(σ*c*t) ∈ Icc (-R) R := by
      apply abs_le.mp
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos ht.1, abs_of_nonneg hc.1]
      rcases hs with rfl|rfl <;> simpa using (mul_le_of_le_one_left ht.1.le hc.2).trans ht.2
    have hn : 0 ≤ W p := (by positivity : 0 ≤ 1 + (‖mix c p.2‖/d)^2 +
      ‖Level.rowVector (a d) p.1‖^6 + ‖Level.rowVector (b d) p.1‖^6 +
      raw (a d) (K d) Prod.fst p ^ 6 + raw (a d) (M d) (mix c) p ^ 6).trans (hu p)
    have ht'' := (hF.2 (U p) _ ht').1
    have hh := square_pair (((h₀ p t ht).2.2).trans (add_le_add
      (ht''.trans (le_abs_self _)) le_rfl))
    rw [mul_pow, Real.sq_sqrt hn] at hh
    exact hh
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

end EllipsoidFitting.CriticalCLT.CovarianceCut
