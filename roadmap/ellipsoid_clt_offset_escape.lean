import roadmap.ellipsoid_clt_offset_comparison
import roadmap.ellipsoid_clt_trace_width
import tighter.chi_square
import tighter.gordon_escape_tis

/-!
# Exponential bounds on shifted Gaussian residuals

For any fixed additive offset and any bounded set of matrix directions,
the residual norm is uniformly large if the deterministic combined radius
exceeds the Gaussian width. The bound is independent of the offset.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real WithLp
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow
open private support_bdd from roadmap.ellipsoid_clt_trace_width

variable {d n : ℕ}

abbrev Index (d : ℕ) := Fin d × Fin d

/-! ## Three Gaussian marginals -/

private lemma preimage_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure ν]
    {f : X → Y} (hp : MeasurePreserving f μ ν) (s : Set Y) :
    μ.real (f ⁻¹' s) ≤ ν.real s :=
  ENNReal.toReal_mono (measure_ne_top _ _) (hp.measure_preimage_le s)

private lemma scalar_tail {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianOn (Design (Index d) n)).real {x | t ≤ scalar x} ≤ exp (-t^2/2) := by
  have hp : MeasurePreserving scalar (stdGaussianOn (Design (Index d) n)) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Design (Index d) n => gaussianReal 0 1) (.inr ())
  refine (preimage_le hp {x | t ≤ x}).trans ?_
  refine (measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) t ht
    (integrable_exp_mul_gaussianReal t)).trans_eq ?_
  rw [mgf_gaussianReal (μ := 0) (v := 1) (X := id) HasLaw.id,← Real.exp_add]
  congr 1
  simp only [zero_mul,NNReal.coe_one,one_mul]
  ring

private lemma support_tail {t : ℝ} (ht : 0 ≤ t) {S : Set (MatE d)}
    (hS : S.Nonempty) (hb : ∀ B ∈ S, ‖B‖ ≤ 2) :
    (stdGaussianOn (Auxiliary (Index d) n)).real
      {y | 2*t ≤ directionSupport S (-probe y) -
        ∫ g, directionSupport S g ∂stdGaussian (MatE d)} ≤ exp (-t^2/2) := by
  have hp : MeasurePreserving (fun y => -probe y)
      (stdGaussianOn (Auxiliary (Index d) n)) (stdGaussian (MatE d)) := by
    have h : MeasurePreserving (WithLp.toLp 2) (stdGaussianOn (Index d))
        (stdGaussian (MatE d)) := ⟨by fun_prop,map_pi_eq_stdGaussian⟩
    have hg : MeasurePreserving (fun g => -g) (stdGaussian (MatE d)) (stdGaussian (MatE d)) :=
      ⟨by fun_prop,stdGaussian_map_neg⟩
    exact hg.comp (h.comp measurePreserving_comp_inl)
  let m := ∫ g, directionSupport S g ∂stdGaussian (MatE d)
  have hl := directionSupport_lipschitz hS hb
  have hf : Concentration.EuclidLip (fun x => directionSupport S (embedMat x)) 2 := by
    intro x y
    have h := hl.dist_le_mul (embedMat x) (embedMat y)
    rw [Real.dist_eq,dist_eq_norm,embedMat_sub,norm_embedMat] at h
    simpa using h
  refine (preimage_le hp {g | 2*t ≤ directionSupport S g - m}).trans ?_
  have he : MeasurePreserving embedMat (stdGaussianPi (d*d)) (stdGaussian (MatE d)) :=
    ⟨measurable_embedMat,stdGaussianPi_map_embedMat⟩
  have hs : MeasurableSet {g | 2*t ≤ directionSupport S g - m} :=
    measurableSet_le measurable_const ((hl.continuous.sub continuous_const).measurable)
  rw [← he.measureReal_preimage hs.nullMeasurableSet]
  have H := tis_upper (by norm_num : (0:ℝ) < 2) hf (2*t)
  rw [max_eq_left (by positivity),show -(2*t)^2/(2*2^2) = -t^2/2 by ring,
    ← integral_matE_eq hl.continuous] at H
  have H' := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at H'
  exact H'

private lemma norm_tail (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianOn (Auxiliary (Index d) n)).real
      {y | ‖normal y‖ ^ 2 ≤ (n:ℝ) - 2 * √n * t} ≤ exp (-t^2/2) := by
  have hp : MeasurePreserving (fun y => fun i => y (.inr i))
      (stdGaussianOn (Auxiliary (Index d) n)) (stdGaussianPi n) := measurePreserving_comp_inr
  have h := chiSq_lower_tail hn (sq_nonneg t)
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq ht,← mul_assoc] at h
  simp only [EuclideanSpace.real_norm_sq_eq]
  exact (preimage_le hp {x | chiSq n x ≤ (n:ℝ) - 2 * √n * t}).trans
    (h.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])))

private lemma linear_tail {t : ℝ} (ht : 0 ≤ t) (z : V (Fin n)) :
    (stdGaussianOn (Auxiliary (Index d) n)).real
      {y | t * ‖z‖ < ⟪-z,normal y⟫} ≤ exp (-t^2/2) := by
  by_cases hz : z = 0
  · simp [hz]; positivity
  let f (x : Fin n → ℝ) := ⟪-z,(toLp 2 x : V (Fin n))⟫
  have hp : MeasurePreserving (fun y => fun i => y (.inr i))
      (stdGaussianOn (Auxiliary (Index d) n)) (stdGaussianPi n) := measurePreserving_comp_inr
  refine (preimage_le hp {x | t * ‖z‖ < f x}).trans ?_
  have h : MeasurePreserving (WithLp.toLp 2) (stdGaussianPi n)
      (stdGaussian (V (Fin n))) := ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have hmean : ∫ x, f x ∂stdGaussianPi n = 0 := by
    have hi : Integrable (fun x : V (Fin n) => x) (stdGaussian (V (Fin n))) := IsGaussian.integrable_id
    unfold f
    rw [← integral_map h.measurable.aemeasurable
      (show AEStronglyMeasurable (fun x : V (Fin n) => ⟪-z,x⟫) _ from
        (continuous_const.inner continuous_id).aestronglyMeasurable),h.map_eq,
      integral_inner hi,integral_id_stdGaussian,inner_zero_right]
  have hl : Concentration.EuclidLip f ‖z‖ := by
    intro x y
    unfold f
    rw [← inner_sub_right]
    apply (abs_real_inner_le_norm _ _).trans_eq
    rw [norm_neg,← toLp_sub]
    congr 1
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs,sq_abs]
  have hz' := norm_pos_iff.mpr hz
  have H := tis_upper hz' hl (t * ‖z‖)
  rw [max_eq_left (by positivity),show -(t * ‖z‖)^2/(2*‖z‖^2) = -t^2/2 by field_simp,
    hmean] at H
  simp only [sub_zero] at H
  have H' := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at H'
  exact (measureReal_mono (show {x | t * ‖z‖ < f x} ⊆ {x | t * ‖z‖ ≤ f x} from
    fun x hx => (show t * ‖z‖ < f x from hx).le)).trans H'

/-! ## Uniform radial estimate -/

theorem shifted_norm {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (ha' : a ≤ 2)
    (v z : V (Fin n)) (hv : (n:ℝ) - 2 * √n * t ≤ ‖v‖ ^ 2)
    (hz : ⟪-z,v⟫ ≤ t * ‖z‖) :
    √((n:ℝ)*a^2 + ‖z‖^2) - 8*t ≤ ‖a • v + z‖ := by
  let r := √((n:ℝ)*a^2 + ‖z‖^2)
  have hr : r^2 = (n:ℝ)*a^2 + ‖z‖^2 := Real.sq_sqrt (by positivity)
  have hr' : 0 ≤ r := Real.sqrt_nonneg _
  have hv' : a * √n ≤ r := by
    have h : (a * √n)^2 ≤ r^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity),hr]
      nlinarith [sq_nonneg ‖z‖]
    nlinarith
  have hz' : ‖z‖ ≤ r := by nlinarith [show 0 ≤ (n:ℝ)*a^2 by positivity]
  rw [inner_neg_left,real_inner_comm] at hz
  have hu : a^2 * √n ≤ 2*r :=
    calc
      _ = a * (a * √n) := by ring
      _ ≤ 2 * r := mul_le_mul ha' hv' (by positivity) (by norm_num)
  have hw := mul_le_mul ha' hz' (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  have hsq : r ^ 2 ≤ ‖a • v + z‖^2 + 8*t*r := by
    rw [norm_add_sq_real,norm_smul,Real.norm_of_nonneg ha,real_inner_smul_left]
    linarith only [hr,mul_le_mul_of_nonneg_left hv (sq_nonneg a),
      mul_le_mul_of_nonneg_left hz ha,mul_le_mul_of_nonneg_left hu ht,
      mul_le_mul_of_nonneg_left hw ht]
  change r - 8*t ≤ _
  by_contra! h
  have h' := mul_lt_mul_of_pos_right h (show 0 < r by linarith [norm_nonneg (a • v + z)])
  nlinarith [mul_le_mul_of_nonneg_left (show ‖a • v + z‖ ≤ r by linarith)
    (norm_nonneg (a • v + z))]

private lemma auxiliary_tail {t u : ℝ} (ht : 0 ≤ t) (hn : 0 < n)
    {S : Set (MatE d)} (hS : S.Nonempty) (hb : ∀ B ∈ S, ‖B‖ ≤ 2)
    (z : V (Fin n))
    (hgap : ∀ B ∈ S, u + 10*t + (∫ g, directionSupport S g ∂stdGaussian (MatE d)) ≤
      √((n:ℝ)*‖B‖^2 + ‖z‖^2)) :
    1 - 3 * exp (-t^2/2) ≤ (stdGaussianOn (Auxiliary (Index d) n)).real
      {y | ∀ B ∈ S, u < auxiliaryScore z y B} := by
  let μ := stdGaussianOn (Auxiliary (Index d) n)
  let m := ∫ g, directionSupport S g ∂stdGaussian (MatE d)
  let A := {y : Auxiliary (Index d) n → ℝ | 2*t ≤ directionSupport S (-probe y) - m}
  let U := {y : Auxiliary (Index d) n → ℝ | ‖normal y‖ ^ 2 ≤ (n:ℝ) - 2 * √n * t}
  let W := {y : Auxiliary (Index d) n → ℝ | t * ‖z‖ < ⟪-z,normal y⟫}
  have hbad : μ.real (A ∪ U ∪ W) ≤ 3 * exp (-t^2/2) := by
    refine (measureReal_union_le _ _).trans ?_
    have hA : μ.real A ≤ exp (-t^2/2) := support_tail ht hS hb
    have hU : μ.real U ≤ exp (-t^2/2) := norm_tail hn ht
    have hW : μ.real W ≤ exp (-t^2/2) := linear_tail ht z
    linarith [measureReal_union_le (μ := μ) A U]
  let G := {y | ∀ B ∈ S, u < auxiliaryScore z y B}
  have hall : (A ∪ U ∪ W) ∪ G = univ := by
    refine eq_univ_of_forall fun y => or_iff_not_imp_left.mpr fun hy B hB => ?_
    have hA : directionSupport S (-probe y) - m < 2*t :=
      lt_of_not_ge (fun h => hy (.inl (.inl h)))
    have hU : (n:ℝ) - 2 * √n * t < ‖normal y‖ ^ 2 :=
      lt_of_not_ge (fun h => hy (.inl (.inr h)))
    have hW : ⟪-z,normal y⟫ ≤ t * ‖z‖ := le_of_not_gt (fun h => hy (.inr h))
    have hu := shifted_norm ht (norm_nonneg _) (hb _ hB) (normal y) z hU.le hW
    have hm : ⟪-probe y,B⟫ ≤ directionSupport S (-probe y) :=
      le_csSup (support_bdd hb _) ⟨B,hB,rfl⟩
    rw [inner_neg_left] at hm
    unfold auxiliaryScore
    unfold m at hA
    linarith only [hgap B hB,hA,hu,hm]
  have h := measureReal_union_le (μ := μ) (A ∪ U ∪ W) G
  rw [hall,probReal_univ] at h
  change _ ≤ μ.real G
  linarith

private lemma design_tail {t u : ℝ} (ht : 0 ≤ t) (hn : 0 < n)
    {S : Set (MatE d)} (hS : S.Nonempty) (hb : ∀ B ∈ S, ‖B‖ ≤ 2)
    (z : V (Fin n))
    (hgap : ∀ B ∈ S, u + 10*t + (∫ g, directionSupport S g ∂stdGaussian (MatE d)) ≤
      √((n:ℝ)*‖B‖^2 + ‖z‖^2)) :
    (stdGaussianOn (Design (Index d) n)).real
      {x | ∀ B ∈ S, u ≤ designScore z x B}ᶜ ≤ 3 * exp (-t^2/2) := by
  have hm : MeasurableSet {x | ∀ B ∈ S, u ≤ designScore z x B} := by
    simp only [Set.ofPred_forall]
    refine IsClosed.measurableSet (isClosed_iInter fun B => isClosed_iInter fun _ =>
      isClosed_le continuous_const ?_)
    unfold designScore evalRows scalar
    fun_prop
  rw [measureReal_compl hm,probReal_univ]
  rw [sub_le_comm]
  exact (auxiliary_tail ht hn hS hb z hgap).trans
    (ENNReal.toReal_mono (measure_ne_top _ _) (comparison hn hS z u))

/-! ## Residuals of independent rows -/

def measurements (Γ : Fin n → MatE d) (B : MatE d) : V (Fin n) :=
  toLp 2 fun i => ⟪Γ i,B⟫

private def rows (x : Design (Index d) n → ℝ) (i : Fin n) : MatE d :=
  toLp 2 fun p => x (.inl (i,p))

private lemma rows_law :
    MeasurePreserving rows (stdGaussianOn (Design (Index d) n))
      (Measure.pi fun _ : Fin n => stdGaussian (MatE d)) := by
  have hc : MeasurePreserving (MeasurableEquiv.curry (Fin n) (Index d) ℝ)
      (stdGaussianOn (Fin n × Index d)) (Measure.pi fun _ : Fin n => stdGaussianOn (Index d)) :=
    ⟨(MeasurableEquiv.curry _ _ _).measurable, by
      simpa only [Measure.infinitePi_eq_pi] using
        Measure.infinitePi_map_curry (fun (_ : Fin n) (_ : Index d) => gaussianReal 0 1)⟩
  have h := measurePreserving_pi (fun _ : Fin n => stdGaussianOn (Index d))
    (fun _ => stdGaussian (MatE d)) (f := fun _ => toLp 2)
    (fun _ => ⟨by fun_prop,map_pi_eq_stdGaussian⟩)
  exact h.comp (hc.comp measurePreserving_comp_inl)

private lemma measurements_rows (x : Design (Index d) n → ℝ) (B : MatE d) :
    measurements (rows x) B = evalRows x B := by
  ext i
  change ⟪rows x i,B⟫ = _
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct]
  simp [rows,dotProduct,evalRows]

/-- An offset comparison in probability. A combined radius larger than
the width by twelve deviations leaves a uniform residual of size at least
`u` except with the indicated failure probability.
Paper: From three fixed levels to an unrestricted upper bound, (S5). -/
theorem residual_tail {t u : ℝ} (ht : 0 ≤ t) (hn : 0 < n)
    {S : Set (MatE d)} (hS : S.Nonempty) (hb : ∀ B ∈ S, ‖B‖ ≤ 2)
    (z : V (Fin n))
    (hgap : ∀ B ∈ S, u + 12*t + (∫ g, directionSupport S g ∂stdGaussian (MatE d)) ≤
      √((n:ℝ)*‖B‖^2 + ‖z‖^2)) :
    (Measure.pi fun _ : Fin n => stdGaussian (MatE d)).real
      {Γ | ∃ B ∈ S, ‖measurements Γ B + z‖ < u} ≤ 4 * exp (-t^2/2) := by
  have hm : MeasurableSet {Γ | ∃ B ∈ S, ‖measurements Γ B + z‖ < u} := by
    simp only [Set.ofPred_exists,← exists_prop]
    refine IsOpen.measurableSet (isOpen_iUnion fun B => isOpen_iUnion fun _ =>
      isOpen_lt ?_ continuous_const)
    unfold measurements
    fun_prop
  rw [← rows_law.measureReal_preimage hm.nullMeasurableSet]
  let μ := stdGaussianOn (Design (Index d) n)
  let D := {x | ∀ B ∈ S, u + 2*t ≤ designScore z x B}
  let A := {x : Design (Index d) n → ℝ | t ≤ scalar x}
  have ha : μ.real A ≤ exp (-t^2/2) := scalar_tail ht
  have hd : μ.real Dᶜ ≤ 3 * exp (-t^2/2) :=
    design_tail ht hn hS hb z (fun B hB => by linarith only [hgap B hB])
  refine le_trans (b := μ.real (Dᶜ ∪ A)) (measureReal_mono ?_) ?_
  · rintro x ⟨B,hB,h⟩
    rw [measurements_rows] at h
    refine or_iff_not_imp_right.mpr fun h' hx => ?_
    have hu : scalar x < t := lt_of_not_ge h'
    have hv := hx B hB
    unfold designScore at hv
    linarith only [h,hv,mul_le_mul_of_nonneg_right hu.le (norm_nonneg B),
      mul_le_mul_of_nonneg_left (hb B hB) ht]
  linarith only [ha,hd,measureReal_union_le (μ := μ) Dᶜ A]


/-! ## Combining the trace gap and the offset size -/

private theorem combined_radius {j : ℕ} {δ b a z : ℝ} (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/8)
    (hj : (d:ℝ)^2/4 * (1 - δ) ≤ j) (hn : (j:ℝ)*(1-δ) ≤ n)
    (hb : b^2 ≤ 4) (ha : 1-δ ≤ a^2 + b^2) (hz : (j:ℝ)*(a^2-δ) ≤ z^2) :
    (d:ℝ)/2 - 4*δ*d ≤ √((n:ℝ)*b^2 + z^2) := by
  have hpre : (j:ℝ)*(1-6*δ) ≤ (n:ℝ)*b^2 + z^2 := by
    have h : 1 - 6*δ ≤ (1-δ)*b^2 + (a^2 - δ) := by nlinarith
    linarith only [hz,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg j),
      mul_le_mul_of_nonneg_right hn (sq_nonneg b)]
  refine Real.le_sqrt_of_sq_le (le_trans ?_ hpre)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hj (by linarith))
  have h : (1/2 - 4*δ)^2 ≤ 1/4 * (1-δ) * (1-6*δ) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (d:ℝ))]

/-- Gaussian rows restricted to a surviving set of size `n` after deletion.
The offset may be arbitrary subject to its lower norm bound. The dropped
part of the PSD direction need only admit the stated deterministic estimates.
Paper: From three fixed levels to an unrestricted upper bound, (S3)–(S5). -/
theorem atypical_residual {j : ℕ} {ζ δ ε : ℝ} (hn : 0 < n)
    (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/8) (he : ε ≤ 1) (hsep : 2048*δ ≤ ζ^2)
    (hj : (d:ℝ)^2/4 * (1-δ) ≤ j) (hnj : (j:ℝ)*(1-δ) ≤ n)
    (z : V (Fin n)) {S : Set (MatE d)} (hS : S.Nonempty)
    (hwidth : (∫ g, directionSupport S g ∂stdGaussian (MatE d)) ≤ (d:ℝ)/2 - (d:ℝ)*ζ^2/64)
    (h : ∀ B ∈ S, ∃ T : MatE d, 1-δ ≤ ‖T‖^2 + ‖B‖^2 ∧ ‖T‖^2 + ‖B‖^2 ≤ 1+ε ∧
      (j:ℝ)*(‖T‖^2-δ) ≤ ‖z‖^2) :
    (Measure.pi fun _ : Fin n => stdGaussian (MatE d)).real
      {Γ | ∃ B ∈ S, ‖measurements Γ B + z‖ < δ*d} ≤
        4 * exp (-((d:ℝ)*ζ^2/1024)^2/2) := by
  have hb : ∀ B ∈ S, ‖B‖ ≤ 2 := by
    intro B hB
    obtain ⟨T,_,ht,_⟩ := h B hB
    nlinarith [sq_nonneg ‖T‖]
  refine residual_tail (by positivity) hn hS hb z fun B hB => ?_
  obtain ⟨T,ha,_,hz⟩ := h B hB
  have hu := combined_radius hδ hsmall hj hnj
    (by nlinarith [hb _ hB,norm_nonneg B] : ‖B‖^2 ≤ 4) ha hz
  linarith only [hwidth,hu,mul_le_mul_of_nonneg_left hsep (Nat.cast_nonneg d),
    mul_nonneg hδ (Nat.cast_nonneg d)]

end EllipsoidFitting.CriticalCLT.Offset
