import roadmap.ellipsoid_clt_goe_variance

/-!
# Concentration of the GOE projection slope

A scalar first moment suffices for the L² limit of the slope. Divide the
trace of the positive part by √d to get a 1-Lipschitz support function. Its
fourth centered moment is bounded independently of the dimension. Reflection
controls both factors of the slope using the same moment estimate.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped Topology RealInnerProductSpace

namespace EllipsoidFitting.CriticalCLT
open EllipsoidFitting.TighterWindow

/-! ## Gaussian support of the positive contractions -/

/-- Positive trace at the Lipschitz scale. -/
def traceSupport {d : ℕ} (g : MatE d) : ℝ :=
  positiveTrace (symPart (toMat g)) / Real.sqrt d

private lemma trace_ball_norm {d : ℕ} {X : Mat d}
    (hx : X.PosSemidef) (h1 : ((1 : Mat d) - X).PosSemidef) :
    ‖ofMat X‖ ≤ Real.sqrt d := by
  apply Real.le_sqrt_of_sq_le
  rw [norm_sq_ofMat]
  have h := frobInner_nonneg_of_posSemidef hx h1
  rw [frobInner_sub_right, frobInner_comm X 1, frobInner_one_left] at h
  have ht := h1.trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin] at ht
  linarith

private def traceOutputs {d : ℕ} (g : MatE d) : Set ℝ :=
  {q | ∃ X : Mat d, X.PosSemidef ∧ ((1 : Mat d) - X).PosSemidef ∧
    q = frobInner (symPart (toMat g)) X}

private lemma traceOutputs_zero {d : ℕ} (g : MatE d) : 0 ∈ traceOutputs g := by
  exact ⟨0, PosSemidef.zero, by simpa using (PosSemidef.one (n := Fin d) (R := ℝ)),
    by simp [frobInner]⟩

private lemma traceOutputs_bound {d : ℕ} (g : MatE d) :
    ‖g‖ * Real.sqrt d ∈ upperBounds (traceOutputs g) := by
  rintro _ ⟨X,hx,h1,rfl⟩
  rw [frobInner_symPart _ hx.isHermitian.isSymm, ← inner_ofMat]
  exact (real_inner_le_norm g _).trans
    (mul_le_mul_of_nonneg_left (trace_ball_norm hx h1) (norm_nonneg g))

theorem traceSupport_lipschitz {d : ℕ} (hd : 0 < d) :
    LipschitzWith 1 (@traceSupport d) := by
  have hr := Real.sqrt_pos.mpr (by exact_mod_cast hd : (0:ℝ) < d)
  refine LipschitzWith.of_le_add fun x y => ?_
  change sSup (traceOutputs x) / Real.sqrt d ≤ sSup (traceOutputs y) / Real.sqrt d + dist x y
  rw [div_le_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne', dist_eq_norm]
  apply csSup_le ⟨_,traceOutputs_zero x⟩
  rintro _ ⟨X,hx,h1,rfl⟩
  have hy := le_csSup (show BddAbove (traceOutputs y) from ⟨_,traceOutputs_bound y⟩)
    (show frobInner (symPart (toMat y)) X ∈ traceOutputs y from ⟨X,hx,h1,rfl⟩)
  have hxy := traceOutputs_bound (x-y)
    (show frobInner (symPart (toMat (x-y))) X ∈ traceOutputs (x-y) from ⟨X,hx,h1,rfl⟩)
  rw [frobInner_symPart _ hx.isHermitian.isSymm, ← inner_ofMat, inner_sub_left] at hxy
  rw [frobInner_symPart _ hx.isHermitian.isSymm, ← inner_ofMat] at hy ⊢
  linarith

private lemma traceSupport_zero (d : ℕ) : traceSupport (0 : MatE d) = 0 := by
  have h : IsGreatest (traceOutputs (0 : MatE d)) 0 :=
    ⟨traceOutputs_zero _, by simpa using traceOutputs_bound (0 : MatE d)⟩
  change sSup (traceOutputs (0 : MatE d)) / _ = 0
  rw [h.csSup_eq, zero_div]

/-- Mean trace divided by the natural d^(3/2) scale. -/
def meanPositiveTrace (d : ℕ) : ℝ :=
  (∫ g : MatE d, traceSupport g ∂stdGaussian (MatE d)) / d

private def traceDeviation {d : ℕ} (g : MatE d) : ℝ :=
  traceSupport g - ∫ x : MatE d, traceSupport x ∂stdGaussian (MatE d)

private theorem traceDeviation_four_integrable {d : ℕ} (hd : 0 < d) :
    Integrable (fun g : MatE d => (traceDeviation g)^4) (stdGaussian (MatE d)) := by
  have hm : MemLp (@traceSupport d) 4 (stdGaussian (MatE d)) :=
    (traceSupport_lipschitz hd).comp_memLp (traceSupport_zero d)
      (IsGaussian.memLp_id _ _ (by norm_num))
  have h : MemLp (@traceDeviation d) ((4:ℕ) : ENNReal) (stdGaussian (MatE d)) := by
    norm_num
    exact hm.sub (memLp_const _)
  have ha (x : ℝ) : |x|^4 = x^4 := by
    rw [show (4:ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
  simpa only [Real.norm_eq_abs, ha] using
    h.integrable_norm_pow (by norm_num)

private theorem traceDeviation_four_bound {d : ℕ} (hd : 0 < d) (t : ℝ) (_ht : 0 < t) :
    (stdGaussian (MatE d)).real {g | t ≤ traceDeviation g ^ 4} ≤
      2 * Real.exp (-(Real.sqrt t / 5)) := by
  let r := Real.sqrt (Real.sqrt t)
  have h := concentration_matE (traceSupport_lipschitz hd) (Real.sqrt_nonneg (Real.sqrt t))
  have he : stdGaussian (MatE d) {g | r ≤ |traceDeviation g|} ≤
      ENNReal.ofReal (2 * Real.exp (-(Real.sqrt t / 5))) := by
    refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    rw [Real.exp_le_exp, neg_le_neg_iff, one_pow, mul_one,
      Real.sq_sqrt (Real.sqrt_nonneg t), le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left pi_sq_lt_ten.le (Real.sqrt_nonneg t)]
  refine (measureReal_mono (s₂ := {g | r ≤ |traceDeviation g|}) ?_ (measure_ne_top _ _)).trans ?_
  · intro g hg
    change t ≤ traceDeviation g ^ 4 at hg
    rw [show (4:ℕ) = 2 * 2 by norm_num, pow_mul] at hg
    have hk := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hg)
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (sq_nonneg (traceDeviation g)), Real.sqrt_sq_eq_abs] at hk
    exact hk
  · simpa only [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤
      2 * Real.exp (-(Real.sqrt t / 5)))] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he

private def momentBound : ℝ := ∫ t in Ioi (0:ℝ), 2 * Real.exp (-(Real.sqrt t / 5))

private theorem traceDeviation_four {d : ℕ} (hd : 0 < d) :
    (∫ g : MatE d, traceDeviation g ^ 4 ∂stdGaussian (MatE d)) ≤ momentBound := by
  have hh := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ) < 0)
    (by norm_num : (0:ℝ) < 1 / 2) (by norm_num : (0:ℝ) < 1 / 5)
  have hab : IntegrableOn (fun t => 2 * Real.exp (-(Real.sqrt t / 5))) (Ioi 0) := by
    refine (hh.const_mul 2).congr (.of_forall fun t => ?_)
    simp only [Real.sqrt_eq_rpow, Real.rpow_zero, one_mul]
    ring_nf
  let F (t : ℝ) := (stdGaussian (MatE d)).real {g | t ≤ traceDeviation g ^ 4}
  have hf : Measurable F := by
    apply Antitone.measurable
    intro a b hab
    exact measureReal_mono (fun _ hx => hab.trans hx) (measure_ne_top _ _)
  have he : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), F t ≤
      2 * Real.exp (-(Real.sqrt t / 5)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact traceDeviation_four_bound hd t ht
  have hf' : IntegrableOn F (Ioi 0) := hab.mono_nonneg hf.aestronglyMeasurable
    (.of_forall fun _ => measureReal_nonneg) he
  rw [(traceDeviation_four_integrable hd).integral_eq_integral_meas_le
    (.of_forall fun x => by change (0:ℝ) ≤ traceDeviation x ^ 4; positivity)]
  exact integral_mono_ae hf' hab he

/-! ## Product bound for the projection slope -/

private theorem slope_product_arith {D m x y : ℝ} (hD : 1 ≤ D) :
    (-2 / D^2 * ((x + m*D) * (y + m*D)) + 2 * m^2)^2 ≤
      12 * (m^2 + 1) / D^2 * ((x^4 + 1) + (y^4 + 1)) := by
  have hp : 0 < D := by linarith
  have he : -2 / D^2 * ((x + m*D) * (y + m*D)) + 2 * m^2 =
      (-2 * (m*D*x + m*D*y + x*y)) / D^2 := by field_simp; ring
  have hs (a b c : ℝ) : (a+b+c)^2 ≤ 3 * (a^2+b^2+c^2) := by
    nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c)]
  let B := (x^4 + 1) + (y^4 + 1)
  have hu : x^2 + y^2 ≤ B := by unfold B; nlinarith [sq_nonneg (x^2-1),sq_nonneg (y^2-1)]
  have hv : (x*y)^2 ≤ D^2 * B := by
    refine le_trans (b := B) ?_ (le_mul_of_one_le_left (by unfold B; positivity) (by nlinarith))
    unfold B
    nlinarith [sq_nonneg (x^2-y^2), sq_nonneg (x*y)]
  have hk : (m*D*x + m*D*y + x*y)^2 ≤ 3 * ((m^2 + 1) * D^2 * B) := by
    refine (hs _ _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg (m*D))]
  rw [he]
  change _ ≤ _ * B
  field_simp
  linarith

private lemma uncenter_support {d : ℕ} (hd : 0 < d) (g : MatE d) :
    traceDeviation g + meanPositiveTrace d * d = traceSupport g := by
  rw [traceDeviation, meanPositiveTrace,
    div_mul_cancel₀ _ (by exact_mod_cast hd.ne' : (d:ℝ) ≠ 0), sub_add_cancel]

private theorem slope_support_identity {d : ℕ} (hd : 0 < d) (z : RowNoise d) :
    projectionSlope (haarMatrix z) / (d:ℝ)^2 =
      -2 / (d:ℝ)^2 * (traceSupport (initialProbe z) * traceSupport (-initialProbe z)) := by
  have hr := Real.sqrt_pos.mpr (by exact_mod_cast hd : (0:ℝ) < d)
  have h1 : symPart (toMat (initialProbe z)) = haarMatrix z := by
    simp only [haarMatrix, canonicalGaussian, symPart, one_div]
    rfl
  have h2 : symPart (toMat (-initialProbe z)) = -haarMatrix z := by
    rw [← h1, toMat_neg, symPart, symPart, transpose_neg, ← neg_add, smul_neg]
  rw [traceSupport, traceSupport, h1, h2, projectionSlope, div_mul_div_comm,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]
  ring

private def traceMajorant {d : ℕ} (g : MatE d) := traceDeviation g ^ 4 + 1

private theorem slope_square_bound {d : ℕ} (hd : 0 < d) (z : RowNoise d) (c : ℝ) :
    (projectionSlope (haarMatrix z) / (d:ℝ)^2 + c)^2 ≤
      24 * (meanPositiveTrace d ^ 2 + 1) / (d:ℝ)^2 *
        (traceMajorant (initialProbe z) + traceMajorant (-initialProbe z)) +
        2 * (c - 2 * meanPositiveTrace d ^ 2)^2 := by
  have h := slope_product_arith (m := meanPositiveTrace d) (x := traceDeviation (initialProbe z))
    (y := traceDeviation (-initialProbe z)) (by exact_mod_cast hd : (1:ℝ) ≤ d)
  rw [uncenter_support hd, uncenter_support hd, ← slope_support_identity hd] at h
  let a := projectionSlope (haarMatrix z) / (d:ℝ)^2
  let b := 2 * meanPositiveTrace d ^ 2
  refine le_trans (b := 2 * (a+b)^2 + 2 * (c-b)^2) ?_ ?_
  · change (a + c)^2 ≤ _
    nlinarith [sq_nonneg ((a+b)-(c-b))]
  · refine add_le_add_left ?_ _
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by unfold traceMajorant; ring)

private theorem trace_majorant_moment {d : ℕ} (hd : 0 < d)
    (f : RowNoise d → MatE d) (hf : MeasurePreserving f (rowNoiseLaw d) (stdGaussian (MatE d))) :
    Integrable (fun z => traceMajorant (f z)) (rowNoiseLaw d) ∧
      (∫ z, traceMajorant (f z) ∂rowNoiseLaw d) ≤ momentBound + 1 := by
  have hi : Integrable (@traceMajorant d) (stdGaussian (MatE d)) :=
    (traceDeviation_four_integrable hd).add (integrable_const _)
  refine ⟨(hf.integrable_comp hi.aestronglyMeasurable).mpr hi, ?_⟩
  have h := integral_map (f := @traceMajorant d) hf.measurable.aemeasurable
    (by rw [hf.map_eq]; exact hi.aestronglyMeasurable)
  rw [← h, hf.map_eq]
  unfold traceMajorant
  rw [integral_add (traceDeviation_four_integrable hd) (integrable_const _), integral_const,
    probReal_univ, one_smul]
  exact add_le_add_left (traceDeviation_four hd) _

private theorem slope_integral_bound {d : ℕ} (hd : 0 < d) (c : ℝ) :
    (∫ z : RowNoise d, (projectionSlope (haarMatrix z) / (d:ℝ)^2 + c)^2 ∂rowNoiseLaw d) ≤
      24 * (meanPositiveTrace d ^ 2 + 1) / (d:ℝ)^2 * (2 * (momentBound + 1)) +
        2 * (c - 2 * meanPositiveTrace d ^ 2)^2 := by
  have hn : MeasurePreserving (fun g : MatE d => -g) (stdGaussian (MatE d))
      (stdGaussian (MatE d)) := ⟨measurable_neg, stdGaussian_map_neg⟩
  obtain ⟨hi, hI⟩ := trace_majorant_moment hd _ (initialProbe_preserving d)
  obtain ⟨hj, hJ⟩ := trace_majorant_moment hd (fun z => -initialProbe z)
    (hn.comp (initialProbe_preserving d))
  let A := 24 * (meanPositiveTrace d ^ 2 + 1) / (d:ℝ)^2
  let B := 2 * (c - 2 * meanPositiveTrace d ^ 2)^2
  have ht : Integrable (fun z : RowNoise d =>
      traceMajorant (initialProbe z) + traceMajorant (-initialProbe z)) (rowNoiseLaw d) := hi.add hj
  have hs : Integrable (fun z : RowNoise d =>
      A * (traceMajorant (initialProbe z) + traceMajorant (-initialProbe z))) (rowNoiseLaw d) :=
    ht.const_mul A
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (hs.add (integrable_const B)) (.of_forall fun z => slope_square_bound hd z c)).trans ?_
  simp only [Pi.add_apply, integral_add hs (integrable_const B), integral_const_mul,
    integral_add hi hj, integral_const, probReal_univ, one_smul]
  exact add_le_add_left
    (mul_le_mul_of_nonneg_left ((add_le_add hI hJ).trans_eq (two_mul _).symm)
      (show 0 ≤ A by unfold A; positivity)) _

/-! ## Reduction to the positive first moment -/

theorem traceSupport_nonneg {d : ℕ} (g : MatE d) : 0 ≤ traceSupport g :=
  div_nonneg (le_csSup (show BddAbove (traceOutputs g) from ⟨_, traceOutputs_bound g⟩)
    (traceOutputs_zero g)) (Real.sqrt_nonneg _)

theorem meanPositiveTrace_nonneg (d : ℕ) : 0 ≤ meanPositiveTrace d :=
  div_nonneg (integral_nonneg traceSupport_nonneg) (Nat.cast_nonneg d)

theorem meanPositiveTrace_le_one {d : ℕ} (hd : 0 < d) : meanPositiveTrace d ≤ 1 := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  rw [meanPositiveTrace, div_le_iff₀ hp, one_mul]
  have hi : Integrable (fun g : MatE d => ‖g‖ ^ 2 + (d:ℝ)^2) (stdGaussian (MatE d)) :=
    integrable_norm_sq_matE.add (integrable_const _)
  refine (integral_mono_of_nonneg (.of_forall traceSupport_nonneg)
    (hi.div_const (2 * (d:ℝ))) (.of_forall fun g => ?_)).trans ?_
  · have h := (traceSupport_lipschitz hd).dist_le_mul g 0
    rw [traceSupport_zero, dist_zero_right, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (traceSupport_nonneg g), NNReal.coe_one, one_mul] at h
    refine h.trans ((le_div_iff₀ (by positivity)).mpr ?_)
    nlinarith [sq_nonneg (‖g‖ - (d:ℝ))]
  · rw [integral_div, integral_add integrable_norm_sq_matE (integrable_const _),
      integral_norm_sq_matE, integral_const, probReal_univ, one_smul,
      div_le_iff₀ (by positivity)]
    exact le_of_eq (by ring)

/-- The root mean square error around the deterministic proxy is O(1/d). -/
theorem projectionSlope_concentration :
    ∃ C : ℝ, ∀ d : ℕ, 0 < d →
       (∫ z : RowNoise d, (projectionSlope (haarMatrix z) / (d:ℝ)^2 +
            2 * meanPositiveTrace d ^ 2)^2 ∂rowNoiseLaw d) ≤ C / (d:ℝ)^2 := by
  refine ⟨48 * (2 * (momentBound + 1)), fun d hd => ?_⟩
  have h := slope_integral_bound hd (2 * meanPositiveTrace d ^ 2)
  rw [sub_self, zero_pow (by norm_num : (2:ℕ) ≠ 0), mul_zero, add_zero, div_mul_eq_mul_div] at h
  have hm : 0 ≤ momentBound := integral_nonneg fun _ => by positivity
  refine h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (sq_nonneg _))
  nlinarith [meanPositiveTrace_nonneg d, meanPositiveTrace_le_one hd]

private theorem dim_sq_tendsto :
    Tendsto (fun d : ℕ => (d:ℝ)^2) atTop atTop :=
  (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop

theorem projectionSlope_centered :
    Tendsto (fun d : ℕ => ∫ z : RowNoise d,
      (projectionSlope (haarMatrix z) / (d:ℝ)^2 + 2 * meanPositiveTrace d ^ 2)^2
        ∂rowNoiseLaw d) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := projectionSlope_concentration
  exact squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    ((eventually_gt_atTop (0:ℕ)).mono hC) (tendsto_const_nhds.div_atTop dim_sq_tendsto)

/-- Only the expected normalized positive first moment is needed. -/
theorem semicircle_projectionSlope_of_mean
    (hm : Tendsto meanPositiveTrace atTop (𝓝 (2 * Real.sqrt 2 / (3 * Real.pi)))) :
    Tendsto (fun d : ℕ => ∫ z : RowNoise d,
      (projectionSlope (haarMatrix z)/(d:ℝ)^2 + kappa)^2 ∂rowNoiseLaw d) atTop (𝓝 0) := by
  have he : kappa - 2 * (2 * Real.sqrt 2 / (3 * Real.pi)) ^ 2 = 0 := by
    rw [kappa, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have h1 := (((hm.pow 2).add_const 1).const_mul 24).div_atTop dim_sq_tendsto
  have h2 := (((hm.pow 2).const_mul 2).const_sub kappa).pow 2
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    ((eventually_gt_atTop (0:ℕ)).mono fun d hd => slope_integral_bound hd kappa) ?_
  simpa only [he, zero_pow (by norm_num : (2:ℕ) ≠ 0), mul_zero, zero_mul, add_zero] using
    (h1.mul_const (2 * (momentBound + 1))).add (h2.const_mul 2)

/-! ## Spectral form of the remaining expectation -/

/-- The support on positive contractions is the sum of the positive eigenvalues. -/
theorem positiveTrace_eq_eigenvalues {d : ℕ} {H : Mat d} (h : H.IsHermitian) :
    positiveTrace H = ∑ i, max (h.eigenvalues i) 0 := by
  let p (i : Fin d) := max (h.eigenvalues i) 0
  let s (i : Fin d) : ℝ := if 0 < h.eigenvalues i then 1 else 0
  have hs : (specMat h s).PosSemidef :=
    posSemidef_iff_loewnerLB_zero.mpr (loewnerLB_specMat h
      (fun i => by unfold s; split <;> norm_num))
  have ht : ((1 : Mat d) - specMat h s).PosSemidef := by
    have h1 : specMat h (fun _ => 1) = 1 := by
      rw [specMat, diagonal_one, Matrix.mul_one, eigU_mul_transpose]
    rw [← h1, ← specMat_sub]
    exact posSemidef_iff_loewnerLB_zero.mpr (loewnerLB_specMat h
      (fun i => by unfold s; split <;> norm_num))
  unfold positiveTrace
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨specMat h s, hs, ht, ?_⟩
    have he := frobInner_specMat h h.eigenvalues s
    rw [← eq_specMat_eigenvalues h] at he
    rw [he]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold s
    split
    · next hpos => rw [mul_one, max_eq_left hpos.le]
    · next hneg => rw [mul_zero, max_eq_right (le_of_not_gt hneg)]
  · rintro _ ⟨X, hx, hu, rfl⟩
    have h1 := frobInner_specMat_nonneg h (ψ := p) (fun i => le_max_right _ _) hu
    have h2 := frobInner_specMat_nonneg h (ψ := fun i => p i - h.eigenvalues i)
      (fun i => sub_nonneg.mpr (le_max_left _ _)) hx
    rw [frobInner_sub_right, frobInner_one_right, trace_specMat] at h1
    rw [specMat_sub, ← eq_specMat_eigenvalues h, frobInner_sub_left] at h2
    change frobInner H X ≤ ∑ i, p i
    linarith

theorem meanPositiveTrace_eq_spectral (d : ℕ) :
    meanPositiveTrace d = ∫ g : MatE d, (∑ i,
      max ((symPart_isHermitian (toMat g)).eigenvalues i / Real.sqrt d) 0) / (d:ℝ)
      ∂stdGaussian (MatE d) := by
  rw [meanPositiveTrace, integral_div]
  refine congrArg (fun r : ℝ => r / d) (integral_congr_ae (.of_forall fun g => ?_))
  rw [traceSupport, positiveTrace_eq_eigenvalues (symPart_isHermitian (toMat g)), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← max_div_div_right (Real.sqrt_nonneg _), zero_div]

end EllipsoidFitting.CriticalCLT
