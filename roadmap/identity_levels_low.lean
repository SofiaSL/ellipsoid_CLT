import roadmap.gaussian_rotation
import roadmap.projection_gap_reduction
import definitions
import proof.geometric.word_combination

/-! # Levels 0 and 1 of the identity-attached MP graph expansion

`identity_levels_sharp` asks for `‖offdiag[(1−γ) S_L + γ(−1)^L T_{L+1}]‖ ≲ d^(1/2+η)` where
`S_L = Σ_{l ≤ L} (−1)^l g_{l+1}(𝓛*_off 𝓛) I` and `g_0 = 1`, `g_1 = X − γ`. Level 0 is the identity itself
(off-diagonal part `0`); level 1 is `offdiag(𝓛*𝓛 I) = offdiag(Σ ‖vᵢ‖² vᵢvᵢᵀ)`. This file bounds level 1:
it is a Wishart matrix plus a diagonal-weight correction, controlled by `wishart_edge` and the row-norm
concentration, after rescaling the repo's `N(0, I/d)` samples to standard normals. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace EllipsoidFitting.Roadmap

open EllipsoidFitting.Graph EllipsoidFitting.Graph.CompressedLiftGram

variable {d m : ℕ}

/-- The rescaling `x ↦ x/√d` on one point. -/
noncomputable def scalePt (d : ℕ) (x : Fin d → ℝ) : Fin d → ℝ := fun i => (Real.sqrt d)⁻¹ * x i

/-- The rescaling on a sample. -/
noncomputable def scaleSample (d m : ℕ) (X : Fin m → Fin d → ℝ) : Fin m → Fin d → ℝ :=
  fun r => scalePt d (X r)

theorem gaussianPoint_eq_map (hd : 0 < d) :
    gaussianPoint d = (GaussianQuadratic.standardGaussian d).map (scalePt d) := by
  unfold gaussianPoint GaussianQuadratic.standardGaussian scalePt
  rw [Measure.pi_map_pi (μ := fun _ : Fin d => gaussianReal 0 1)
    (f := fun _ (x : ℝ) => (Real.sqrt d)⁻¹ * x) (fun _ => by fun_prop)]
  congr 1; ext1 i
  rw [gaussianReal_map_const_mul]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  congr 1
  · simp
  · ext
    simp only [NNReal.coe_mul, NNReal.coe_one, mul_one, NNReal.coe_inv, NNReal.coe_natCast,
      NNReal.coe_mk]
    rw [inv_pow, Real.sq_sqrt hdR.le]

theorem gaussianSample_eq_map (hd : 0 < d) (m : ℕ) :
    gaussianSample d m = (rowMeasure m d).map (scaleSample d m) := by
  unfold gaussianSample rowMeasure scaleSample
  rw [Measure.pi_map_pi (μ := fun _ : Fin m => GaussianQuadratic.standardGaussian d)
    (f := fun _ (x : Fin d → ℝ) => scalePt d x)
    (fun _ => (measurable_pi_iff.2 fun i => (measurable_pi_apply i).const_mul _).aemeasurable)]
  congr 1; ext1 r
  rw [gaussianPoint_eq_map hd]

theorem scaleSample_measurable (d m : ℕ) : Measurable (scaleSample d m) := by
  unfold scaleSample scalePt
  refine measurable_pi_iff.2 fun r => measurable_pi_iff.2 fun i => ?_
  fun_prop

theorem gaussianSample_apply (hd : 0 < d) (m : ℕ) {B : Set (Fin m → Fin d → ℝ)}
    (hB : MeasurableSet B) :
    gaussianSample d m B = rowMeasure m d {X | scaleSample d m X ∈ B} := by
  rw [gaussianSample_eq_map hd, Measure.map_apply (scaleSample_measurable d m) hB]
  rfl

/-- The centered sample covariance `Σ_r v_r v_rᵀ − (m/d) I` of the sample. -/
noncomputable def wishartMat (v : Fin m → Fin d → ℝ) : Mat d :=
  liftMap v (fun _ => (1 : ℝ)) - ((m : ℝ) / d) • (1 : Mat d)

theorem quad_liftMap_one (v : Fin m → Fin d → ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ (liftMap v (fun _ => (1 : ℝ)) *ᵥ x) = ∑ r, (v r ⬝ᵥ x) ^ 2 := by
  rw [liftMap_apply, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, dotProduct_smul,
    one_smul]
  simp only [smul_eq_mul]
  rw [dotProduct_comm x (v r)]; ring

theorem wishart_quad_eq (hd : 0 < d) (X : Fin m → Fin d → ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ (wishartMat (scaleSample d m X) *ᵥ x) = (d : ℝ)⁻¹ * qf (rowMat X) x := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold wishartMat
  rw [Matrix.sub_mulVec, dotProduct_sub, quad_liftMap_one, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, ← rowStat_eq_qf]
  unfold rowStat
  have h1 : ∀ r : Fin m, (scaleSample d m X r ⬝ᵥ x) ^ 2 = (d : ℝ)⁻¹ * (∑ i, x i * X r i) ^ 2 := by
    intro r
    have : scaleSample d m X r ⬝ᵥ x = (Real.sqrt d)⁻¹ * ∑ i, x i * X r i := by
      unfold scaleSample scalePt dotProduct
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, mul_pow, inv_pow, Real.sq_sqrt hdR.le]
  simp_rw [h1]
  have h2 : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
  rw [h2, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem wishartMat_isSymm (v : Fin m → Fin d → ℝ) : (wishartMat v).IsSymm := by
  unfold wishartMat
  exact (liftMap_isSymm v _).sub (Matrix.isSymm_one.smul _)

theorem continuous_wishartMat : Continuous (fun v : Fin m → Fin d → ℝ => wishartMat v) := by
  unfold wishartMat liftMap
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  fun_prop

theorem measurableSet_qfBound_wishart (r : ℝ) :
    MeasurableSet {v : Fin m → Fin d → ℝ | QFBound (wishartMat v) r} := by
  have : {v : Fin m → Fin d → ℝ | QFBound (wishartMat v) r} =
      ⋂ x : Fin d → ℝ, {v | |x ⬝ᵥ (wishartMat v *ᵥ x)| ≤ r * (x ⬝ᵥ x)} := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun h x => h.2 x, fun h => ⟨wishartMat_isSymm v, h⟩⟩
  rw [this]
  refine (isClosed_iInter fun x => ?_).measurableSet
  refine isClosed_le (Continuous.abs ?_) continuous_const
  have := continuous_wishartMat (m := m) (d := d)
  unfold dotProduct Matrix.mulVec
  fun_prop

/-- **Wishart edge in the repo's units** (`v_r ∼ N(0, I/d)`): the centered sample covariance has operator
norm at most `4t/d` except with probability `(2⌈2√d⌉+1)^d · 2e^(−t²/(16m))`. -/
theorem wishartMat_qfBound (hm : 0 < m) (hd : 0 < d) (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 2 * m) :
    gaussianSample d m {v | ¬QFBound (wishartMat v) (4 * t / d)} ≤
      ENNReal.ofReal (((2 * ⌈2 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ) ^ d *
        (2 * Real.exp (-(t ^ 2 / (16 * m))))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hB : MeasurableSet {v : Fin m → Fin d → ℝ | ¬QFBound (wishartMat v) (4 * t / d)} :=
    (measurableSet_qfBound_wishart _).compl
  rw [gaussianSample_apply hd m hB]
  have hsub : {X : Fin m → Fin d → ℝ | scaleSample d m X ∈
      {v | ¬QFBound (wishartMat v) (4 * t / d)}} ⊆
      {X | ∃ u : Fin d → ℝ, enorm u = 1 ∧ 4 * t < |qf (rowMat X) u|} := by
    intro X hX
    simp only [Set.mem_setOf_eq] at hX ⊢
    by_contra hn
    push Not at hn
    apply hX
    refine ⟨wishartMat_isSymm _, fun x => ?_⟩
    rw [wishart_quad_eq hd X x]
    have hq := qf_le_of_sphere (rowMat X) (M := 4 * t) hn x
    rw [abs_mul, abs_of_pos (inv_pos.2 hdR)]
    have hxx : x ⬝ᵥ x = enorm x ^ 2 := by rw [← sqn_eq]; simp [RadialGaussianStein.sqRadius, dotProduct, sq]
    rw [hxx]
    calc (d : ℝ)⁻¹ * |qf (rowMat X) x| ≤ (d : ℝ)⁻¹ * (4 * t * enorm x ^ 2) :=
          mul_le_mul_of_nonneg_left hq (inv_pos.2 hdR).le
      _ = 4 * t / d * enorm x ^ 2 := by ring
  refine (measure_mono hsub).trans ?_
  have := wishart_edge m d hm hd t ht0 ht
  rw [← ENNReal.ofReal_toReal (measure_ne_top (rowMeasure m d) _)]
  exact ENNReal.ofReal_le_ofReal this

theorem rowMeasure_row (r : Fin m) {S : Set (Fin d → ℝ)} (hS : MeasurableSet S) :
    rowMeasure m d {X | X r ∈ S} = GaussianQuadratic.standardGaussian d S := by
  have h := Measure.pi_map_eval (μ := fun _ : Fin m => GaussianQuadratic.standardGaussian d) r
  simp only [measure_univ, Finset.prod_const_one, one_smul] at h
  have h2 : ((rowMeasure m d).map (Function.eval r)) S = GaussianQuadratic.standardGaussian d S := by
    unfold rowMeasure; rw [h]
  rw [Measure.map_apply (measurable_pi_apply r) hS] at h2
  exact h2

theorem gammaN_rowNorm_tail (hd : 0 < d) (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 2 * d) :
    GaussianQuadratic.standardGaussian d {x | t ≤ |∑ i, (x i ^ 2 - 1)|} ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (16 * d)))) := by
  have hsub : {x : Fin d → ℝ | t ≤ |∑ i, (x i ^ 2 - 1)|} ⊆
      {x | t ≤ ∑ i, (x i ^ 2 - 1)} ∪ {x | t ≤ -∑ i, (x i ^ 2 - 1)} := by
    intro x hx
    simp only [Set.mem_setOf_eq, Set.mem_union] at hx ⊢
    rcases le_abs'.1 hx with h | h
    · right; linarith
    · left; exact h
  have hup := chi_sum_upper_tail d hd t ht0 ht
  have hlo := chi_sum_lower_tail d hd t ht0
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlo' : Real.exp (-(t ^ 2 / (8 * d))) ≤ Real.exp (-(t ^ 2 / (16 * d))) := by
    apply Real.exp_le_exp.2
    have : t ^ 2 / (16 * d) ≤ t ^ 2 / (8 * d) :=
      div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
    linarith
  have hreal : (GaussianQuadratic.standardGaussian d).real ({x | t ≤ ∑ i, (x i ^ 2 - 1)} ∪ {x | t ≤ -∑ i, (x i ^ 2 - 1)}) ≤
      2 * Real.exp (-(t ^ 2 / (16 * d))) := by
    refine (measureReal_union_le _ _).trans ?_
    have h1 : (GaussianQuadratic.standardGaussian d).real {x | t ≤ ∑ i, (x i ^ 2 - 1)} ≤ Real.exp (-(t ^ 2 / (16 * d))) := hup
    have h2 : (GaussianQuadratic.standardGaussian d).real {x | t ≤ -∑ i, (x i ^ 2 - 1)} ≤ Real.exp (-(t ^ 2 / (8 * d))) := hlo
    linarith
  refine (measure_mono hsub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (GaussianQuadratic.standardGaussian d) _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- All `m` rows have `|‖x_r‖² − d| ≤ t`, i.e. `|‖v_r‖² − 1| ≤ t/d`, except with probability
`2m·exp(−t²/(16d))`. -/
theorem rowMeasure_rowNorm_tail (hd : 0 < d) (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 2 * d) :
    rowMeasure m d {X | ∃ r, t ≤ |∑ i, (X r i ^ 2 - 1)|} ≤
      ENNReal.ofReal (m * (2 * Real.exp (-(t ^ 2 / (16 * d))))) := by
  have hS : MeasurableSet {x : Fin d → ℝ | t ≤ |∑ i, (x i ^ 2 - 1)|} :=
    measurableSet_le measurable_const (by fun_prop)
  have hu : {X : Fin m → Fin d → ℝ | ∃ r, t ≤ |∑ i, (X r i ^ 2 - 1)|} =
      ⋃ r : Fin m, {X | X r ∈ {x : Fin d → ℝ | t ≤ |∑ i, (x i ^ 2 - 1)|}} := by
    ext X; simp
  rw [hu]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  have : ∀ r : Fin m, rowMeasure m d {X | X r ∈ {x : Fin d → ℝ | t ≤ |∑ i, (x i ^ 2 - 1)|}} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (16 * d)))) := fun r => by
    rw [rowMeasure_row r hS]; exact gammaN_rowNorm_tail hd t ht0 ht
  refine (Finset.sum_le_sum fun r _ => this r).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]

/-! ### Level 1, deterministically -/

theorem quad_liftMap (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ (liftMap v w *ᵥ x) = ∑ r, w r * (v r ⬝ᵥ x) ^ 2 := by
  rw [liftMap_apply, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul]
  rw [dotProduct_comm x (v r)]; ring

/-- An operator-norm bound passes to the off-diagonal part with a factor two. -/
theorem qfBound_offdiag {X : Mat d} {r : ℝ} (hX : QFBound X r) : QFBound (offdiagProjection d X) (r + r) := by
  have hdiag : QFBound (Matrix.diagonal fun i => X i i) r := by
    refine PolynomialDiagonal.diagonal_qf_of_coords _ fun i => ?_
    have h := hX.2 (Pi.single i 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
  have e : offdiagProjection d X = X - Matrix.diagonal fun i => X i i := by
    ext a b
    simp only [offdiagProjection_apply, SeedAlgebra.seedOffDiag, Matrix.sub_apply, Matrix.diagonal_apply]
    by_cases h : a = b
    · subst h; simp
    · simp [h]
  rw [e]
  exact hX.sub hdiag

/-- `‖liftMap v η‖ ≤ ρ (m/d + R_W)` when `|η_r| ≤ ρ` and the centered covariance has norm `R_W`. -/
theorem qfBound_liftMap_eta (v : Fin m → Fin d → ℝ) {ρ R : ℝ} (hρ : 0 ≤ ρ)
    (hη : ∀ r, |eta v r| ≤ ρ) (hW : QFBound (wishartMat v) R) :
    QFBound (liftMap v (eta v)) (ρ * ((m : ℝ) / d + R)) := by
  refine ⟨liftMap_isSymm v _, fun x => ?_⟩
  rw [quad_liftMap]
  have h1 : |∑ r, eta v r * (v r ⬝ᵥ x) ^ 2| ≤ ∑ r, ρ * (v r ⬝ᵥ x) ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (v r ⬝ᵥ x))]
    exact mul_le_mul_of_nonneg_right (hη r) (sq_nonneg _)
  refine h1.trans ?_
  rw [← Finset.mul_sum]
  have h2 := hW.2 x
  have h3 : ∑ r, (v r ⬝ᵥ x) ^ 2 = x ⬝ᵥ (wishartMat v *ᵥ x) + (m : ℝ) / d * (x ⬝ᵥ x) := by
    unfold wishartMat
    rw [Matrix.sub_mulVec, dotProduct_sub, quad_liftMap_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    ring
  rw [h3]
  have h4 : x ⬝ᵥ (wishartMat v *ᵥ x) ≤ R * (x ⬝ᵥ x) := (le_abs_self _).trans h2
  have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  nlinarith

/-- **Level 1, deterministic.** With `‖wishartMat v‖ ≤ R` and `|η_r| ≤ ρ`,
`‖offdiag(𝓛*_off 𝓛 I)‖ ≤ 2R + 2ρ(m/d + R)`. -/
theorem qfBound_level_one (v : Fin m → Fin d → ℝ) {ρ R : ℝ} (hρ : 0 ≤ ρ)
    (hη : ∀ r, |eta v r| ≤ ρ) (hW : QFBound (wishartMat v) R) :
    QFBound (offdiagProjection d (liftMap v (constraintMap v (1 : Mat d))))
      ((R + R) + (ρ * ((m : ℝ) / d + R) + ρ * ((m : ℝ) / d + R))) := by
  have hc : constraintMap v (1 : Mat d) = (fun _ => (1 : ℝ)) + eta v := by ext i; simp [eta]
  have hoff1 : offdiagProjection d (1 : Mat d) = 0 := by
    ext a b; by_cases hab : a = b <;> simp [SeedAlgebra.seedOffDiag, hab]
  have e : offdiagProjection d (liftMap v (constraintMap v (1 : Mat d))) =
      offdiagProjection d (wishartMat v) + offdiagProjection d (liftMap v (eta v)) := by
    rw [hc, map_add, map_add]
    unfold wishartMat
    rw [map_sub, map_smul, hoff1, smul_zero, sub_zero]
  rw [e]
  exact (qfBound_offdiag hW).add (qfBound_offdiag (qfBound_liftMap_eta v hρ hη hW))

/-- **Level 1, quantitative.** For `0 ≤ t ≤ 2m` and `0 ≤ s ≤ 2d`, the off-diagonal level-one matrix has norm at most
`(R+R) + 2ρ(m/d + R)` with `R = 4t/d`, `ρ = s/d`, except with probability
`(2⌈2√d⌉+1)^d·2e^(−t²/(16m)) + 2m e^(−s²/(16d))`. -/
theorem level_one_prob (hm : 0 < m) (hd : 0 < d) (t s : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 2 * m)
    (hs0 : 0 ≤ s) (hs : s ≤ 2 * d) :
    gaussianSample d m {v | ¬QFBound (offdiagProjection d (liftMap v (constraintMap v (1 : Mat d))))
      ((4 * t / d + 4 * t / d) + ((s / d) * ((m : ℝ) / d + 4 * t / d) +
        (s / d) * ((m : ℝ) / d + 4 * t / d)))} ≤
      ENNReal.ofReal (((2 * ⌈2 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-(t ^ 2 / (16 * m))))) +
      ENNReal.ofReal (m * (2 * Real.exp (-(s ^ 2 / (16 * d))))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hsub : {v : Fin m → Fin d → ℝ | ¬QFBound (offdiagProjection d (liftMap v (constraintMap v (1 : Mat d))))
      ((4 * t / d + 4 * t / d) + ((s / d) * ((m : ℝ) / d + 4 * t / d) +
        (s / d) * ((m : ℝ) / d + 4 * t / d)))} ⊆
      {v | ¬QFBound (wishartMat v) (4 * t / d)} ∪ {v | ∃ r, s / d < |eta v r|} := by
    intro v hv
    by_contra hn
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
    obtain ⟨hW, hη⟩ := hn
    apply hv
    have hη' : ∀ r, |eta v r| ≤ s / d := fun r => by
      by_contra h; exact hη ⟨r, not_le.mp h⟩
    exact qfBound_level_one v (by positivity) hη' hW
  have hη_meas : MeasurableSet {v : Fin m → Fin d → ℝ | ∃ r, s / d < |eta v r|} := by
    have : {v : Fin m → Fin d → ℝ | ∃ r, s / d < |eta v r|} =
        ⋃ r : Fin m, {v | s / d < |eta v r|} := by ext v; simp
    rw [this]
    refine MeasurableSet.iUnion fun r => ?_
    refine measurableSet_lt measurable_const ?_
    have : Measurable fun v : Fin m → Fin d → ℝ => eta v r := by
      simp only [eta, Pi.sub_apply, constraintMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.one_apply]
      fun_prop
    exact this.abs
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · exact wishartMat_qfBound hm hd t ht0 ht
  · rw [gaussianSample_apply hd m hη_meas]
    refine le_trans (measure_mono ?_) (rowMeasure_rowNorm_tail hd s hs0 hs)
    intro X hX
    simp only [Set.mem_setOf_eq] at hX ⊢
    obtain ⟨r, hr⟩ := hX
    refine ⟨r, ?_⟩
    have h1 : eta (scaleSample d m X) r = (d : ℝ)⁻¹ * ∑ i, (X r i ^ 2 - 1) := by
      have e0 : eta (scaleSample d m X) r = scaleSample d m X r ⬝ᵥ scaleSample d m X r - 1 := by
        simp [eta, constraintMap_apply]
      rw [e0]
      have e1 : scaleSample d m X r ⬝ᵥ scaleSample d m X r = (d : ℝ)⁻¹ * ∑ i, X r i ^ 2 := by
        unfold scaleSample scalePt dotProduct
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ = (d : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hdR.le]
        calc _ = ((Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹) * (X r i * X r i) := by ring
          _ = _ := by rw [this]; ring
      rw [e1, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp
    rw [h1, abs_mul, abs_of_pos (inv_pos.2 hdR)] at hr
    have : s < |∑ i, (X r i ^ 2 - 1)| := by
      have := hr
      rw [div_eq_inv_mul] at this
      exact lt_of_mul_lt_mul_left this (inv_pos.2 hdR).le
    exact this.le

/-! ### Level 1, asymptotically -/

open Filter Topology

theorem ev_log_le (r : ℝ) (hr : 0 < r) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, Real.log d ≤ c * (d : ℝ) ^ r := by
  have h := (isLittleO_log_rpow_atTop hr).comp_tendsto tendsto_natCast_atTop_atTop
  filter_upwards [h.bound hc, eventually_gt_atTop 1] with d hd hd1
  have h0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1.le)
  simpa [Real.norm_eq_abs, abs_of_nonneg h0,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) r)] using hd

theorem alg_W (d u L : ℝ) (hd : 2 ≤ d) (hu : 1000 ≤ u) (hL : L ≤ u / 100) (hL0 : 0 ≤ L) :
    d * (6 + L) + 3 + 2 * L ≤ d * u / 8 := by
  nlinarith [mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 hu), mul_nonneg (by linarith : 0 ≤ d) hL0,
    mul_le_mul_of_nonneg_left hL (by linarith : 0 ≤ d)]

theorem termW_le {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ (d : ℝ) ^ 2 / 2 →
      ((2 * ⌈2 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ) ^ d *
        (2 * Real.exp (-(((d : ℝ) ^ ((3 : ℝ) / 2 + η)) ^ 2 / (16 * m)))) ≤ (d : ℝ) ^ (-2 : ℝ) / 2 := by
  filter_upwards [ev_log_le (2 * η) (by positivity) (1 / 100) (by norm_num),
    GeometricWord.eventually_const_le_rpow 1000 (b := 2 * η) (by positivity), eventually_ge_atTop 2] with d hlog hu hd2
  intro m hm0 hm
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hd0 : (0 : ℝ) < d := by linarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  set u : ℝ := (d : ℝ) ^ (2 * η) with hudef
  set L : ℝ := Real.log d with hLdef
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have ht2 : ((d : ℝ) ^ ((3 : ℝ) / 2 + η)) ^ 2 = (d : ℝ) ^ 3 * u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le,
      show ((3 : ℝ) / 2 + η) * ((2 : ℕ) : ℝ) = 3 + 2 * η by push_cast; ring, Real.rpow_add hd0,
      show ((d : ℝ) ^ (3 : ℝ)) = (d : ℝ) ^ 3 by exact_mod_cast Real.rpow_natCast (d : ℝ) 3]
  -- the exponent
  have hexp : Real.exp (-(((d : ℝ) ^ ((3 : ℝ) / 2 + η)) ^ 2 / (16 * m))) ≤
      Real.exp (-(d * u / 8)) := by
    apply Real.exp_le_exp.2
    rw [ht2]
    have : (d : ℝ) * u / 8 ≤ (d : ℝ) ^ 3 * u / (16 * m) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hu0 : 0 ≤ u := by linarith
      nlinarith [mul_nonneg hu0 (sq_nonneg (d : ℝ)), mul_nonneg (mul_nonneg hu0 hd0.le) (sub_nonneg.2 hm)]
    linarith
  -- the base
  have hbase : ((2 * ⌈2 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ) ≤ 7 * d := by
    have h1 : (⌈2 * Real.sqrt d⌉₊ : ℝ) ≤ 2 * Real.sqrt d + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : Real.sqrt d ≤ d := by
      rw [Real.sqrt_le_left hd0.le]; nlinarith
    push_cast; nlinarith
  have hpow : ((2 * ⌈2 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ) ^ d ≤ Real.exp (d * (6 + L)) := by
    refine (pow_le_pow_left₀ (by positivity) hbase d).trans ?_
    have hlog7 : Real.log 7 ≤ 6 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have : (7 * (d : ℝ)) ^ d = Real.exp (d * Real.log (7 * d)) := by
      calc (7 * (d : ℝ)) ^ d = (Real.exp (Real.log (7 * d))) ^ d := by
            rw [Real.exp_log (by positivity)]
        _ = _ := by rw [← Real.exp_nat_mul]
    rw [this]
    apply Real.exp_le_exp.2
    rw [Real.log_mul (by norm_num) hd0.ne']
    nlinarith
  have hmain : ((2 * ⌈2 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ) ^ d *
        (2 * Real.exp (-(((d : ℝ) ^ ((3 : ℝ) / 2 + η)) ^ 2 / (16 * m)))) ≤
      Real.exp (d * (6 + L)) * (2 * Real.exp (-(d * u / 8))) :=
    mul_le_mul hpow (mul_le_mul_of_nonneg_left hexp (by norm_num)) (by positivity) (by positivity)
  refine hmain.trans ?_
  have hneg : (d : ℝ) ^ (-2 : ℝ) = Real.exp (-2 * L) := by
    rw [Real.rpow_def_of_pos hd0]; congr 1; rw [hLdef]; ring
  rw [hneg]
  have hW := alg_W d u L hdR hu (by linarith [hlog]) hL0
  have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hB : Real.exp (d * (6 + L)) * (2 * Real.exp (-(d * u / 8))) =
      2 * Real.exp (d * (6 + L) - d * u / 8) := by
    rw [sub_eq_add_neg, Real.exp_add]; ring
  rw [hB]
  have : 4 * Real.exp (d * (6 + L) - d * u / 8) ≤ Real.exp (-2 * L) := by
    calc 4 * Real.exp (d * (6 + L) - d * u / 8) ≤ Real.exp 3 * Real.exp (d * (6 + L) - d * u / 8) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp (3 + (d * (6 + L) - d * u / 8)) := by rw [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  linarith

theorem termR_le {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ (d : ℝ) ^ 2 / 2 →
      (m : ℝ) * (2 * Real.exp (-(((d : ℝ) ^ ((1 : ℝ) / 2 + η)) ^ 2 / (16 * d)))) ≤
        (d : ℝ) ^ (-2 : ℝ) / 2 := by
  filter_upwards [ev_log_le (2 * η) (by positivity) (1 / 100) (by norm_num),
    GeometricWord.eventually_const_le_rpow 1000 (b := 2 * η) (by positivity), eventually_ge_atTop 2] with d hlog hu hd2
  intro m hm
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hd0 : (0 : ℝ) < d := by linarith
  set u : ℝ := (d : ℝ) ^ (2 * η) with hudef
  set L : ℝ := Real.log d with hLdef
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hs2 : ((d : ℝ) ^ ((1 : ℝ) / 2 + η)) ^ 2 = (d : ℝ) * u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le,
      show ((1 : ℝ) / 2 + η) * ((2 : ℕ) : ℝ) = 1 + 2 * η by push_cast; ring, Real.rpow_add hd0,
      Real.rpow_one]
  have hexp : -(((d : ℝ) ^ ((1 : ℝ) / 2 + η)) ^ 2 / (16 * d)) = -(u / 16) := by
    rw [hs2]; field_simp
  rw [hexp]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hneg : (d : ℝ) ^ (-2 : ℝ) = Real.exp (-2 * L) := by
    rw [Real.rpow_def_of_pos hd0]; congr 1; rw [hLdef]; ring
  have hd2e : (d : ℝ) ^ 2 = Real.exp (2 * L) := by
    rw [hLdef, ← Real.rpow_natCast, Real.rpow_def_of_pos hd0]; congr 1; push_cast; ring
  have h1 : (m : ℝ) * (2 * Real.exp (-(u / 16))) ≤ (d : ℝ) ^ 2 * Real.exp (-(u / 16)) := by
    nlinarith [Real.exp_pos (-(u / 16))]
  refine h1.trans ?_
  rw [hneg, hd2e, ← Real.exp_add]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have : 2 * Real.exp (2 * L + -(u / 16)) ≤ Real.exp (-2 * L) := by
    calc 2 * Real.exp (2 * L + -(u / 16)) ≤ Real.exp 1 * Real.exp (2 * L + -(u / 16)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (1 + (2 * L + -(u / 16))) := by rw [Real.exp_add 1, Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  linarith

/-- **Level 1 of the identity-attached expansion, sharp.** For `0 < η < 1/2`, eventually in `d`, uniformly in
the sample size `d²/8 ≤ m ≤ d²/2`, the off-diagonal matrix `offdiag(𝓛*𝓛 I) = offdiag(Σ ‖vᵢ‖² vᵢvᵢᵀ)` has operator
norm at most `20 d^(1/2+η)` except with probability `d⁻²`. -/
theorem level_one_sharp {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∀ᶠ d : ℕ in atTop, ∀ m : ℕ, (d : ℝ) ^ 2 / 8 ≤ m → (m : ℝ) ≤ (d : ℝ) ^ 2 / 2 →
      gaussianSample d m {v | ¬QFBound
        (offdiagProjection d (liftMap v (constraintMap v (1 : Mat d))))
        (20 * (d : ℝ) ^ ((1 : ℝ) / 2 + η))} ≤ ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ)) := by
  filter_upwards [termW_le hη0, termR_le hη0, GeometricWord.eventually_const_le_rpow 4 (b := 1 / 2 - η) (by linarith),
    eventually_ge_atTop 2] with d hW hR h4 hd2
  intro m hm1 hm2
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hd0 : (0 : ℝ) < d := by linarith
  have hd : 0 < d := by omega
  have hmR : (0 : ℝ) < m := by nlinarith
  have hm : 0 < m := by exact_mod_cast hmR
  set a : ℝ := (d : ℝ) ^ ((1 : ℝ) / 2 + η) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hd0 _
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have ht : (d : ℝ) ^ ((3 : ℝ) / 2 + η) = d * a := by
    rw [ha, ← Real.rpow_one_add' hd0.le (by linarith)]; congr 1; ring
  have ha_le : a ≤ d := by
    rw [ha]
    calc (d : ℝ) ^ ((1 : ℝ) / 2 + η) ≤ (d : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
      _ = d := Real.rpow_one _
  have ht2m : d * a ≤ 2 * m := by
    -- d * a * d^(1/2-η) = d^2
    have : (d : ℝ) * a * (d : ℝ) ^ ((1 : ℝ) / 2 - η) = (d : ℝ) ^ 2 := by
      rw [ha, mul_assoc, ← Real.rpow_add hd0]
      rw [show ((1 : ℝ) / 2 + η + (1 / 2 - η)) = 1 by ring, Real.rpow_one]; ring
    nlinarith [mul_pos hd0 ha0]
  have hs2d : a ≤ 2 * d := by linarith
  have hprob := level_one_prob hm hd (d * a) a (by positivity) ht2m ha0.le hs2d
  rw [← ht] at hprob
  have hrad : ((4 * ((d : ℝ) ^ ((3 : ℝ) / 2 + η)) / d + 4 * ((d : ℝ) ^ ((3 : ℝ) / 2 + η)) / d) +
      ((a / d) * ((m : ℝ) / d + 4 * ((d : ℝ) ^ ((3 : ℝ) / 2 + η)) / d) +
        (a / d) * ((m : ℝ) / d + 4 * ((d : ℝ) ^ ((3 : ℝ) / 2 + η)) / d))) ≤ 20 * a := by
    rw [ht]
    have e1 : 4 * ((d : ℝ) * a) / d = 4 * a := by field_simp
    rw [e1]
    have hmd : (m : ℝ) / d ≤ d / 2 := by
      rw [div_le_iff₀ hd0]; nlinarith
    have ha2 : a * a / d ≤ a := by
      -- a^2/d = d^(2η) ≤ a
      have : a * a = (d : ℝ) * (d : ℝ) ^ (2 * η) := by
        rw [ha, ← Real.rpow_add hd0, show ((1 : ℝ) / 2 + η + (1 / 2 + η)) = 1 + 2 * η by ring,
          Real.rpow_add hd0, Real.rpow_one]
      rw [this, mul_div_cancel_left₀ _ hd0.ne', ha]
      exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
    have h3 : (a / d) * ((m : ℝ) / d + 4 * a) ≤ (a / d) * (d / 2 + 4 * a) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4' : (a / d) * (d / 2 + 4 * a) = a / 2 + 4 * (a * a / d) := by field_simp
    nlinarith
  refine le_trans (measure_mono ?_) (hprob.trans ?_)
  · intro v hv
    simp only [Set.mem_setOf_eq] at hv ⊢
    intro hq
    exact hv (hq.mono hrad)
  · have h1 := hW m hm hm2
    have h2 := hR m hm2
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith

/-- **Level 0 and level 1 in the expansion.** `g₀ = 1` has no off-diagonal part, and the off-diagonal part of
`g₁(𝓛*_off 𝓛) I = 𝓛*_off 𝓛 I − γ I` is exactly the level-one matrix of `level_one_sharp`. -/
theorem offdiag_level_zero (v : Fin m → Fin d → ℝ) (γ : ℝ) :
    offdiagProjection d (Polynomial.aeval (WrapTelescope.offdiagLiftConstraint v) (1 : Polynomial ℝ) (1 : Mat d)) = 0 := by
  simp only [map_one, Module.End.one_apply]
  ext a b; by_cases h : a = b <;> simp [SeedAlgebra.seedOffDiag, h]

theorem offdiag_level_one (v : Fin m → Fin d → ℝ) (γ : ℝ) :
    offdiagProjection d
        (Polynomial.aeval (WrapTelescope.offdiagLiftConstraint v) (MPInverse.mpGraphPolynomial γ 1) (1 : Mat d)) =
      offdiagProjection d (liftMap v (constraintMap v (1 : Mat d))) := by
  have hoff1 : offdiagProjection d (1 : Mat d) = 0 := by
    ext a b; by_cases h : a = b <;> simp [SeedAlgebra.seedOffDiag, h]
  rw [MPInverse.mpGraphPolynomial_one]
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
    Module.End.mul_apply, Module.algebraMap_end_apply, WrapTelescope.offdiagLiftConstraint_apply, map_smul, hoff1,
    smul_zero, sub_zero]
  exact offdiagProjection_idempotent _

end EllipsoidFitting.Roadmap
