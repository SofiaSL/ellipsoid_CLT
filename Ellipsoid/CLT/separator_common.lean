import Ellipsoid.CLT.separator_concentration
import Ellipsoid.CLT.offset_frame
import Ellipsoid.CLT.sampling
import Ellipsoid.Library.tighter.exact_upper44b_conditional

/-! # Common estimates for the two separator games

Conditioning on the head preserves the joint row law. The probability of
irregular rows is charged once, outside the union over possible heads.
Paper: Lemmas 6.11 and 6.18 and the exceptional-tail comparison. -/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped Topology ENNReal RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Separator
open Offset TighterWindow

variable {d m : ℕ}

def redraw (H : Finset (Fin m)) (v x : Fin m → Point d) (r : Fin m) :=
  if r ∈ H then v r else x r

theorem redraw_preserving (H : Finset (Fin m)) :
    let μ := iid (stdGaussianPi d) m
    MeasurePreserving (fun p => redraw H p.1 p.2) (μ.prod μ) μ := by
  let ν := stdGaussianPi d
  let g (r : Fin m) : Point d × Point d → Point d := if r ∈ H then Prod.fst else Prod.snd
  have hg (r : Fin m) : MeasurePreserving (g r) (ν.prod ν) ν := by
    unfold g
    split
    · exact measurePreserving_fst
    · exact measurePreserving_snd
  have hp := (measurePreserving_arrowProdEquivProdArrow _ _ (Fin m)
    (fun _ => ν) (fun _ => ν)).symm _
  have ht := (measurePreserving_pi _ _ hg).comp hp
  convert ht using 1
  funext p r
  by_cases h : r ∈ H <;> simp only [redraw,g,Function.comp_apply,h,ite_true,ite_false] <;> rfl

def rowScore (v : Fin m → Point d) (z : Fin m → ℝ) (B : MatE d) :=
  ∑ r, z r * ⟪feature (v r),B⟫

def headCount (d : ℕ) := ⌊(d:ℝ) * log d ^ 20002⌋₊

def deviation (d : ℕ) := (d:ℝ)/(log d ^ 2400)

def radial (g : Fin d → ℝ) : ℝ := (g ⬝ᵥ g - (d:ℝ)) / √d

theorem log_pow_div_sqrt (p : ℕ) :
    Tendsto (fun d : ℕ => log d ^ p / √d) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 (2*p) one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := h.sqrt
  rw [sqrt_zero] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hl : 0 ≤ log d := log_nonneg (by exact_mod_cast hd)
  simp only [Function.comp_apply, one_mul, add_zero, mul_comm 2 p, pow_mul]
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]

lemma radial_eq (g : Fin d → ℝ) :
    radial g = (chiSq d g - d) / √d := by simp [radial, dotProduct, chiSq, sq]

theorem eventually_log_gap (A : ℝ) (k q : ℕ) :
    ∀ᶠ d : ℕ in atTop, A * log d ^ k / √d ≤ 1 / log d ^ q := by
  have ht := (log_pow_div_sqrt (k+q)).const_mul A
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const zero_lt_one, (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop 0] with d hh hd
  have hp : 0 < log d := hd
  rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,mul_assoc,← pow_add,mul_div_assoc]
  exact hh.le

private lemma one_radius_bound (hd : 1 ≤ d) (hl : 64 ≤ log d)
    (hs : 4 * log d / √d ≤ 1) :
    stdGaussianPoint d {g | log d < |radial g|} ≤ ENNReal.ofReal (2 / (d:ℝ)^4) := by
  let θ := 4 * log d / √d
  have hp : (0:ℝ) < d := by positivity
  have hsqrt : 0 < √d := by positivity
  have hθ : 0 < θ := by
    unfold θ
    have : 0 < log d := by linarith
    positivity
  have h := prob_chiSq_fine hd hθ hs
  refine le_trans (measure_mono ?_) (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro g hg
    change log d < |radial g| at hg
    rw [radial_eq, abs_div, abs_of_pos hsqrt, lt_div_iff₀ hsqrt] at hg
    have he : θ * d / 4 = log d * √d := by
      unfold θ
      field_simp
      rw [sq_sqrt hp.le]
    rw [Set.mem_ofPred_eq, he]
    exact hg.le
  · have he : θ^2 * d / 256 = log d ^2 / 16 := by
      unfold θ
      rw [div_pow, sq_sqrt hp.le]
      field_simp
      ring
    rw [he]
    have h : -(log d ^2 / 16) ≤ -(4 * log d) := by nlinarith
    refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    rw [exp_neg, show 4 * log d = (↑(4:ℕ):ℝ) * log d by norm_num,
      exp_nat_mul, exp_log hp, div_eq_mul_inv]

lemma radial_max_bound (hd : 1 ≤ d) (hl : 64 ≤ log d)
    (hs : 4 * log d / √d ≤ 1) (hm : (m:ℝ) ≤ (d:ℝ)^2) :
    stdGaussianSample d m {v | ¬ ∀ i, |radial (v i)| ≤ log d} ≤
      ENNReal.ofReal (2 / (d:ℝ)^2) := by
  let S := {g : Fin d → ℝ | log d < |radial g|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (show Measurable (@radial d) by unfold radial dotProduct; fun_prop).abs
  have hsub : {v : Fin m → Fin d → ℝ | ¬ ∀ i, |radial (v i)| ≤ log d} ⊆
      ⋃ i, (fun v : Fin m → Fin d → ℝ => v i) ⁻¹' S := by
    intro v hv
    obtain ⟨i,hi⟩ := not_forall.mp hv
    exact Set.mem_iUnion.mpr ⟨i,not_le.mp hi⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have h (i : Fin m) : stdGaussianSample d m ((fun v => v i) ⁻¹' S) =
      stdGaussianPoint d S :=
    (measurePreserving_eval (fun _ : Fin m => stdGaussianPoint d) i).measure_preimage
      hS.nullMeasurableSet
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul_right (one_radius_bound hd hl hs) (m:ℝ≥0∞)).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right hm (show 0 ≤ 2/(d:ℝ)^4 by positivity)).trans_eq ?_
  have hne : (d:ℝ) ≠ 0 := by positivity
  field_simp

private theorem count_log {D x : ℝ} (hd : 2 ≤ D) (hx : x ≤ D^2) (hx0 : 0 ≤ x) :
    log (x+1) ≤ 3*log D := by
  have hp : 0 < D := by linarith
  have h : x+1 ≤ D^3 := by
    rw [pow_succ]
    have h1 : 1 ≤ D^2 := one_le_pow₀ (by linarith)
    linarith only [hx,h1,mul_le_mul_of_nonneg_left hd (sq_nonneg D)]
  have hl := log_le_log (by positivity) h
  rw [log_pow] at hl
  norm_num at hl
  exact hl

private theorem union_rate {D p : ℝ} (hd : 2 ≤ D) (hp : 1 ≤ p)
    (hu : 22400 * p ^ 24803 ≤ D) :
    3*p + (D*p^20002)*(3*p) + D ≤ (D / p^2400)^2 / (2 * 40^2) := by
  have hD : 0 < D := by linarith
  have hp' : 0 < p := by linarith
  have h1 : 1 ≤ D*p^20002 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hp)
  have h2 : D ≤ D*p^20003 := le_mul_of_one_le_right hD.le (one_le_pow₀ hp)
  have h3 : 3*p ≤ (D*p^20002)*(3*p) := le_mul_of_one_le_left (by positivity) h1
  have h4 : 7 * D * p^20003 ≤ (D / p^2400)^2 / (2 * 40^2) := by
    rw [div_pow,← pow_mul,show (2400:ℕ)*2 = 4800 by decide]
    field_simp
    linarith only [hu]
  linarith only [h2,h3,h4]

theorem count_rate (hd : 2 ≤ d) (hm : m ≤ d^2) (hp : 1 ≤ log d)
    (hu : 22400 * log d ^ 24803 ≤ d) :
    (((headCount d + 1:ℕ) * (m+1)^headCount d : ℕ):ℝ) *
      exp (-(deviation d)^2/(2*40^2)) ≤ exp (-(d:ℝ)) := by
  have hD : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0:ℝ) < d := by linarith
  have hk : (headCount d:ℝ) ≤ d * log d ^ 20002 := Nat.floor_le (by positivity)
  have h2 : (headCount d:ℝ) ≤ (d:ℝ)^2 := by
    rw [sq]
    refine hk.trans (mul_le_mul_of_nonneg_left ?_ hd'.le)
    have hh : log d ^ 20002 ≤ log d ^ 24803 := pow_le_pow_right₀ hp (by decide)
    linarith only [hh,hu,one_le_pow₀ (n:=24803) hp]
  have hN : (m:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hm
  have ha := count_log hD h2 (Nat.cast_nonneg _)
  have hb := count_log hD hN (Nat.cast_nonneg _)
  have hc := mul_le_mul hk hb (log_nonneg (by simp)) (by positivity)
  push_cast
  rw [← Real.log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) (exp_pos _).ne',
    log_exp,log_exp,log_mul (by positivity) (by positivity),log_pow]
  unfold deviation
  linarith only [ha,hc,union_rate hD hp hu]

theorem regular_rate (hd : 1 ≤ d) (hl : 64 ≤ log d)
    (hs : 4 * log d / √d ≤ 1) (hm : m ≤ d^2) :
    (iid (stdGaussianPi d) m).real {v | ¬ ∀ r, Soft.Regular (v r)} ≤ 2/(d:ℝ)^2 := by
  have hD : (0:ℝ) < d := by positivity
  have hμ := radial_max_bound hd hl hs (by exact_mod_cast hm : (m:ℝ) ≤ (d:ℝ)^2)
  have hsub : {v : Fin m → Point d | ¬ ∀ r, Soft.Regular (v r)} ⊆
      {v | ¬ ∀ i, |radial (v i)| ≤ log d} := by
    intro v hv h
    apply hv
    intro i
    have hu := (le_abs_self _).trans (h i)
    rw [radial_eq,div_le_iff₀ (by positivity)] at hu
    rw [div_le_iff₀ (by positivity),one_mul] at hs
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq,mul_pow,sq_sqrt hD.le]
    change chiSq d (v i) ≤ _
    nlinarith only [hD,hu,mul_le_mul_of_nonneg_right hs (sqrt_nonneg (d:ℝ)),sq_sqrt hD.le]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono hsub).trans hμ)).trans_eq (ENNReal.toReal_ofReal (by positivity))

theorem coord_moment (m : ℕ) {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun g => ∑ i, f (g i)) (stdGaussianOn (Fin m)) ∧
    (∫ g, ∑ i, f (g i) ∂stdGaussianOn (Fin m)) = m * ∫ x, f x ∂gaussianReal 0 1 := by
  have hi (i : Fin m) : Integrable (fun g => f (g i)) (stdGaussianOn (Fin m)) :=
    integrable_comp_eval (μ := fun _ : Fin m => gaussianReal 0 1) hf
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  unfold stdGaussianOn
  simp_rw [integral_comp_eval (μ := fun _ : Fin m => gaussianReal 0 1) hf.aestronglyMeasurable]
  simp

lemma coord_integrable (k : ℕ) : Integrable (fun x : ℝ => |x| ^ k) (gaussianReal 0 1) := by
  simpa only [Real.norm_eq_abs,id_eq] using
    (memLp_id_gaussianReal (μ := 0) (v := 1) k).integrable_norm_pow'

theorem coord_sq (m : ℕ) :
    Integrable (@sqSum m) (stdGaussianOn (Fin m)) ∧
    (∫ g, sqSum g ∂stdGaussianOn (Fin m)) = m := by
  have hs : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    simpa [norm_pow] using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_norm_pow'
  have he : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    simpa only [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
      sub_zero, NNReal.coe_one] using (variance_fun_id_gaussianReal (μ := 0) (v := 1))
  refine ⟨(coord_moment m hs).1, (coord_moment m hs).2.trans ?_⟩
  rw [he,mul_one]

end EllipsoidFitting.CriticalCLT.Separator
