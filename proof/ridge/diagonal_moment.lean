import proof.ridge.fourth_moment
import proof.seed.trace_bound

/-!
# The diagonal fluctuation of the capped ridge residual

The diagonal of the trace-free part of the capped ridge residual has squared length
`O(1/d)`: its cube has mean at most `C/d³`. The residual is rotation equivariant, so each
diagonal entry has the law of the quadratic form `θᵀ X θ` at any fixed unit vector `θ`, and hence
of its average over a uniform direction. Gaussian directions are independent of their norms, so
that average is controlled by the Gaussian quadratic form, whose sixth moment is
`O(‖X‖_F⁶/d⁶)` for trace-free `X`.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator ENNReal

namespace EllipsoidFitting.Graph.RemainingScaffold
open ProductVariance GramRankOne CompressedLiftGram ProjectedIdentityRotation MPInverse

/-- The squared length of the diagonal of the trace-free part of the capped ridge residual. -/
noncomputable def ridgeDiagonalFluctuation {d m : ℕ} (v : Fin m → Fin d → ℝ) (lam : ℝ) : ℝ :=
  ∑ i, (cappedRidgeResidual v lam i i - (cappedRidgeResidual v lam).trace / d) ^ 2

/-- Every unit vector is a row of some orthogonal matrix. -/
theorem exists_rotation_transpose_single {d : ℕ} (i : Fin d) (θ : Fin d → ℝ)
    (hθ : θ ⬝ᵥ θ = 1) :
    ∃ U : Rotation d, (U : Mat d)ᵀ *ᵥ Pi.single i 1 = θ := by
  have hx : ‖(WithLp.toLp 2 θ : EuclideanSpace ℝ (Fin d))‖ = 1 := by
    have h2 : ‖(WithLp.toLp 2 θ : EuclideanSpace ℝ (Fin d))‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, one_pow, ← hθ]
      simp [dotProduct, pow_two]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h2
  have hy : ‖(WithLp.toLp 2 (Pi.single i (1 : ℝ)) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
    simp
  obtain ⟨U, hU⟩ : ∃ U : Rotation d, rotatePoint U θ = Pi.single i 1 :=
    ⟨ofEuclideanIsometry (Submodule.reflection (ℝ ∙ ((WithLp.toLp 2 θ :
      EuclideanSpace ℝ (Fin d)) - WithLp.toLp 2 (Pi.single i (1 : ℝ))))ᗮ), by
      rw [rotatePoint_ofEuclideanIsometry, Submodule.reflection_sub (hx.trans hy.symm)]⟩
  exact ⟨U, by rw [← hU, transpose_mulVec_rotatePoint]⟩

/-- A diagonal entry of a rotation-equivariant matrix function of a Gaussian sample has the law
of its quadratic form at any fixed unit vector. -/
theorem integral_diag_pow_eq_quadratic {d m : ℕ} (F : (Fin m → Fin d → ℝ) → Mat d)
    (hrot : ∀ (U : Rotation d) v, F (rotateSample U v) = conjugate U (F v)) (i : Fin d)
    (θ : Fin d → ℝ) (hθ : θ ⬝ᵥ θ = 1) (k : ℕ) :
    ∫ v, F v i i ^ k ∂gaussianSample d m = ∫ v, (θ ⬝ᵥ (F v *ᵥ θ)) ^ k ∂gaussianSample d m := by
  obtain ⟨U, hU⟩ := exists_rotation_transpose_single i θ hθ
  have hrow : ∀ a, θ a = (U : Mat d) i a := by
    intro a
    rw [← hU, Matrix.mulVec_single_one]
    rfl
  have key : ∀ X : Mat d, conjugate U X i i = θ ⬝ᵥ (X *ᵥ θ) := by
    intro X
    simp only [conjugate, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      hrow, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  calc ∫ v, F v i i ^ k ∂gaussianSample d m
      = ∫ v, F (rotateSample U v) i i ^ k ∂gaussianSample d m :=
        (integral_rotateSample U (fun v => F v i i ^ k)).symm
    _ = ∫ v, (θ ⬝ᵥ (F v *ᵥ θ)) ^ k ∂gaussianSample d m := by
        congr 1
        funext v
        rw [hrot, key]

private theorem t9_dot_self_pos {d : ℕ} {g : Fin d → ℝ} (hg : g ≠ 0) : 0 < g ⬝ᵥ g := by
  have hnn : 0 ≤ g ⬝ᵥ g := by simpa using dotProduct_star_self_nonneg g
  exact lt_of_le_of_ne hnn (Ne.symm (mt dotProduct_self_eq_zero.mp hg))

theorem unitDir_dot_self_of_ne_zero {d : ℕ} {g : Fin d → ℝ} (hg : g ≠ 0) :
    unitDir g ⬝ᵥ unitDir g = 1 := by
  have hpos := t9_dot_self_pos hg
  rw [unitDir, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private theorem t9_unitDir_dot_self_le {d : ℕ} (g : Fin d → ℝ) :
    unitDir g ⬝ᵥ unitDir g ≤ 1 := by
  by_cases hg : g = 0
  · subst hg
    simp [unitDir]
  · exact (unitDir_dot_self_of_ne_zero hg).le

theorem quadratic_eq_sqNorm_mul_unitDir {d : ℕ} (X : Mat d) (g : Fin d → ℝ) :
    g ⬝ᵥ (X *ᵥ g) = (g ⬝ᵥ g) * (unitDir g ⬝ᵥ (X *ᵥ unitDir g)) := by
  by_cases hg : g = 0
  · subst hg
    simp
  · have hpos := t9_dot_self_pos hg
    have hc : (g ⬝ᵥ g) * ((Real.sqrt (g ⬝ᵥ g))⁻¹ * (Real.sqrt (g ⬝ᵥ g))⁻¹) = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']
    simp only [unitDir, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    calc g ⬝ᵥ (X *ᵥ g)
        = ((g ⬝ᵥ g) * ((Real.sqrt (g ⬝ᵥ g))⁻¹ * (Real.sqrt (g ⬝ᵥ g))⁻¹)) * (g ⬝ᵥ (X *ᵥ g)) := by
          rw [hc, one_mul]
      _ = _ := by ring

private theorem t9_quad_sq_le {d : ℕ} (X : Mat d) (θ : Fin d → ℝ) :
    (θ ⬝ᵥ (X *ᵥ θ)) ^ 2 ≤ frobInner X X * (θ ⬝ᵥ θ) ^ 2 := by
  have h := frobInner_sq_le_self_mul_self X (vecMulVec θ θ)
  rwa [frobInner_vecMulVec_same_eq_quadratic, frobInner_vecMulVec_self_same] at h

private theorem t9_unitDir_quad_sixth_le {d : ℕ} (X : Mat d) (g : Fin d → ℝ) :
    (unitDir g ⬝ᵥ (X *ᵥ unitDir g)) ^ 6 ≤ (frobInner X X) ^ 3 := by
  have h1 := t9_quad_sq_le X (unitDir g)
  have hnn : 0 ≤ unitDir g ⬝ᵥ unitDir g := by
    simpa using dotProduct_star_self_nonneg (unitDir g)
  have h2 : (unitDir g ⬝ᵥ unitDir g) ^ 2 ≤ 1 := pow_le_one₀ hnn (t9_unitDir_dot_self_le g)
  have hF := frobInner_self_nonneg X
  have h3 : (unitDir g ⬝ᵥ (X *ᵥ unitDir g)) ^ 2 ≤ frobInner X X := by
    calc _ ≤ frobInner X X * (unitDir g ⬝ᵥ unitDir g) ^ 2 := h1
      _ ≤ frobInner X X * 1 := mul_le_mul_of_nonneg_left h2 hF
      _ = _ := mul_one _
  calc (unitDir g ⬝ᵥ (X *ᵥ unitDir g)) ^ 6 = ((unitDir g ⬝ᵥ (X *ᵥ unitDir g)) ^ 2) ^ 3 := by ring
    _ ≤ (frobInner X X) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) h3 3

private theorem t9_one_le_integral_sqNorm_pow {d : ℕ} (hd : 0 < d) (k : ℕ) :
    1 ≤ ∫ g, (g ⬝ᵥ g) ^ k ∂gaussianPoint d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : ((Real.sqrt (d : ℝ))⁻¹) ^ 2 = (d : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  have he (z : Fin d → ℝ) :
      (((Real.sqrt (d : ℝ))⁻¹ • z) ⬝ᵥ ((Real.sqrt (d : ℝ))⁻¹ • z)) ^ k =
        ((d : ℝ)⁻¹) ^ k * (z ⬝ᵥ z) ^ k := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, ← pow_two, hr, mul_pow]
  rw [gaussianPoint_eq_map_smul, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [he]
  rw [integral_const_mul]
  have hJ := dimension_pow_le_integral_probe_squaredNorm_pow (d := d) k
  calc (1 : ℝ) = ((d : ℝ)⁻¹) ^ k * (d : ℝ) ^ k := by
        rw [← mul_pow, inv_mul_cancel₀ hdR.ne', one_pow]
    _ ≤ ((d : ℝ)⁻¹) ^ k * ∫ z, (z ⬝ᵥ z) ^ k ∂GaussianQuadratic.standardGaussian d :=
        mul_le_mul_of_nonneg_left hJ (by positivity)
    _ = _ := rfl

/-- The sixth moment of a trace-free quadratic form in a uniform direction. -/
theorem integral_unitDir_quadratic_sixth_le {d : ℕ} (hd : 0 < d) (X : Mat d) (hX : X.IsSymm)
    (htr : X.trace = 0) {B : ℝ} (hB : 0 ≤ B) (hXB : frobInner X X ≤ B ^ 2) :
    ∫ g, (unitDir g ⬝ᵥ (X *ᵥ unitDir g)) ^ 6 ∂gaussianPoint d ≤ 2 * (26 * B / d) ^ 6 := by
  have hR := t9_one_le_integral_sqNorm_pow hd 6
  have hI0 : 0 ≤ ∫ g, (unitDir g ⬝ᵥ (X *ᵥ unitDir g)) ^ 6 ∂gaussianPoint d :=
    integral_nonneg fun g => by positivity
  have hfm : Measurable fun θ : Fin d → ℝ => (θ ⬝ᵥ (X *ᵥ θ)) ^ 6 := by fun_prop
  have hsq : Measurable fun x : Fin d → ℝ => x ⬝ᵥ x :=
    (continuous_id.dotProduct continuous_id).measurable
  have hprod : ∫ g, (g ⬝ᵥ (X *ᵥ g)) ^ 6 ∂gaussianPoint d =
      (∫ g, (unitDir g ⬝ᵥ (X *ᵥ unitDir g)) ^ 6 ∂gaussianPoint d) *
        ∫ g, (g ⬝ᵥ g) ^ 6 ∂gaussianPoint d := by
    calc ∫ g, (g ⬝ᵥ (X *ᵥ g)) ^ 6 ∂gaussianPoint d
        = ∫ g, (fun θ : Fin d → ℝ => (θ ⬝ᵥ (X *ᵥ θ)) ^ 6) (unitDir g) *
            (fun t : ℝ => t ^ 6) (g ⬝ᵥ g) ∂gaussianPoint d := by
          refine integral_congr_ae (ae_of_all _ fun g => ?_)
          change (g ⬝ᵥ (X *ᵥ g)) ^ 6 = (unitDir g ⬝ᵥ (X *ᵥ unitDir g)) ^ 6 * (g ⬝ᵥ g) ^ 6
          rw [quadratic_eq_sqNorm_mul_unitDir X g]
          ring
      _ = _ := (indepFun_unitDir_sqNorm hd).integral_fun_comp_mul_comp
          (f := fun θ : Fin d → ℝ => (θ ⬝ᵥ (X *ᵥ θ)) ^ 6) (g := fun t : ℝ => t ^ 6)
          measurable_unitDir.aemeasurable hsq.aemeasurable
          hfm.aestronglyMeasurable (measurable_id.pow_const 6).aestronglyMeasurable
  have hbound : ∫ g, (g ⬝ᵥ (X *ᵥ g)) ^ 6 ∂gaussianPoint d ≤ 2 * (26 * B / d) ^ 6 := by
    have h := GaussianRidgeMoments.integral_gaussianPoint_quadratic_even_le X hX hB
      (by rw [htr, abs_zero]; exact hB) hXB 3
    have e1 : ∀ g : Fin d → ℝ, |g ⬝ᵥ (X *ᵥ g)| ^ (2 * 3) = (g ⬝ᵥ (X *ᵥ g)) ^ 6 := fun g => by
      rw [Even.pow_abs (even_two_mul 3)]
      norm_num
    have e2 : 2 * ((8 * ((3 : ℕ) : ℝ) + 2) * B / (d : ℝ)) ^ (2 * 3) = 2 * (26 * B / d) ^ 6 := by
      norm_num
    simp only [e1] at h
    rw [e2] at h
    exact h
  calc ∫ g, (unitDir g ⬝ᵥ (X *ᵥ unitDir g)) ^ 6 ∂gaussianPoint d
      ≤ (∫ g, (unitDir g ⬝ᵥ (X *ᵥ unitDir g)) ^ 6 ∂gaussianPoint d) *
          ∫ g, (g ⬝ᵥ g) ^ 6 ∂gaussianPoint d := le_mul_of_one_le_right hI0 hR
    _ = ∫ g, (g ⬝ᵥ (X *ᵥ g)) ^ 6 ∂gaussianPoint d := hprod.symm
    _ ≤ _ := hbound

private theorem t9_integral_diag_sixth_le {d m : ℕ} (hd : 0 < d)
    (F : (Fin m → Fin d → ℝ) → Mat d)
    (hrot : ∀ (U : Rotation d) v, F (rotateSample U v) = conjugate U (F v))
    (hsym : ∀ v, (F v).IsSymm) (htr : ∀ v, (F v).trace = 0)
    {B : ℝ} (hB : 0 ≤ B) (hFB : ∀ v, frobInner (F v) (F v) ≤ B ^ 2)
    (hmeas : ∀ a b, Measurable fun v => F v a b) (i : Fin d) :
    ∫ v, F v i i ^ 6 ∂gaussianSample d m ≤ 2 * (26 * B / d) ^ 6 := by
  have hnull : gaussianPoint d {0} = 0 := by
    have : NullSingletonClass (gaussianReal 0 ((d : NNReal)⁻¹)) :=
      nullSingletonClass_gaussianReal (inv_ne_zero (by exact_mod_cast hd.ne'))
    have : NullSingletonClass (gaussianPoint d) := by
      unfold gaussianPoint
      exact Measure.pi_nullSingletonClass ⟨0, hd⟩
    exact measure_singleton 0
  have hae : ∀ᵐ g ∂gaussianPoint d, g ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not, Set.ofPred_eq_eq_singleton] using hnull
  let φ : (Fin d → ℝ) → (Fin m → Fin d → ℝ) → ℝ :=
    fun g v => (unitDir g ⬝ᵥ (F v *ᵥ unitDir g)) ^ 6
  have hconst : (fun _ : Fin d → ℝ => ∫ v, F v i i ^ 6 ∂gaussianSample d m) =ᵐ[gaussianPoint d]
      fun g => ∫ v, φ g v ∂gaussianSample d m := by
    filter_upwards [hae] with g hg
    exact integral_diag_pow_eq_quadratic F hrot i (unitDir g) (unitDir_dot_self_of_ne_zero hg) 6
  have hD : ∫ v, F v i i ^ 6 ∂gaussianSample d m =
      ∫ g, ∫ v, φ g v ∂gaussianSample d m ∂gaussianPoint d := by
    rw [← integral_congr_ae hconst]
    simp
  have hU : ∀ a, Measurable fun p : (Fin d → ℝ) × (Fin m → Fin d → ℝ) => unitDir p.1 a :=
    fun a => (measurable_pi_apply a).comp (measurable_unitDir.comp measurable_fst)
  have hFm : ∀ a b, Measurable fun p : (Fin d → ℝ) × (Fin m → Fin d → ℝ) => F p.2 a b :=
    fun a b => (hmeas a b).comp measurable_snd
  have hmφ : Measurable (Function.uncurry φ) := by
    have h : Measurable fun p : (Fin d → ℝ) × (Fin m → Fin d → ℝ) =>
        (∑ a, unitDir p.1 a * ∑ b, F p.2 a b * unitDir p.1 b) ^ 6 :=
      (Finset.measurable_sum _ fun a _ => (hU a).mul
        (Finset.measurable_sum _ fun b _ => (hFm a b).mul (hU b))).pow_const 6
    convert h using 1
    funext p
    rfl
  have hint : Integrable (Function.uncurry φ) ((gaussianPoint d).prod (gaussianSample d m)) := by
    refine Integrable.of_bound hmφ.aestronglyMeasurable ((B ^ 2) ^ 3) (ae_of_all _ fun p => ?_)
    have h1 := t9_unitDir_quad_sixth_le (F p.2) p.1
    have h0 : 0 ≤ (unitDir p.1 ⬝ᵥ (F p.2 *ᵥ unitDir p.1)) ^ 6 := by positivity
    change ‖(unitDir p.1 ⬝ᵥ (F p.2 *ᵥ unitDir p.1)) ^ 6‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1.trans (pow_le_pow_left₀ (frobInner_self_nonneg _) (hFB p.2) 3)
  rw [hD, integral_integral_swap hint]
  calc ∫ v, ∫ g, φ g v ∂gaussianPoint d ∂gaussianSample d m
      ≤ ∫ _v, 2 * (26 * B / d) ^ 6 ∂gaussianSample d m :=
        integral_mono hint.integral_prod_right (integrable_const _)
          fun v => integral_unitDir_quadratic_sixth_le hd (F v) (hsym v) (htr v) hB (hFB v)
    _ = 2 * (26 * B / d) ^ 6 := by simp

private theorem t9_measurable_trace {d m : ℕ} (lam : ℝ) :
    Measurable fun v : Fin m → Fin d → ℝ => (cappedRidgeResidual v lam).trace := by
  simp only [Matrix.trace, Matrix.diag]
  exact Finset.measurable_sum _ fun c _ => measurable_cappedRidgeResidual_entry lam c c

/-- **The diagonal fluctuation has cube mean `O(d⁻³)`.** -/
theorem integral_ridgeDiagonalFluctuation_cube_le {d m : ℕ} (hd : 0 < d) {lam : ℝ}
    (hlam : 0 < lam) :
    ∫ v, ridgeDiagonalFluctuation v lam ^ 3 ∂gaussianSample d m ≤
      2 * (26 * 91 : ℝ) ^ 6 / (d : ℝ) ^ 3 := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  let X : (Fin m → Fin d → ℝ) → Mat d := fun v =>
    cappedRidgeResidual v lam - ((cappedRidgeResidual v lam).trace / (d : ℝ)) • (1 : Mat d)
  have hdiag : ∀ v i, X v i i =
      cappedRidgeResidual v lam i i - (cappedRidgeResidual v lam).trace / d := by
    intro v i
    simp [X]
  have hrot : ∀ (U : Rotation d) v, X (rotateSample U v) = conjugate U (X v) := by
    intro U v
    simp only [X, cappedRidgeResidual_rotate, trace_conjugate, conjugate_sub, conjugate_smul,
      conjugate_one]
  have hsym : ∀ v, (X v).IsSymm := fun v =>
    (cappedRidgeResidual_isSymm v lam).sub (Matrix.isSymm_one.smul _)
  have htr : ∀ v, (X v).trace = 0 := by
    intro v
    simp only [X, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, div_mul_cancel₀ _ hd0, sub_self]
  have hfrob : ∀ v, frobInner (X v) (X v) ≤ 91 ^ 2 := fun v =>
    (frobInner_remove_trace_le _).trans ((cappedRidgeResidual_frob_le v hlam).trans (by norm_num))
  have hmeas : ∀ a b, Measurable fun v => X v a b := by
    intro a b
    simp only [X, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (measurable_cappedRidgeResidual_entry lam a b).sub
      (((t9_measurable_trace lam).div_const _).mul_const _)
  have hbound : ∀ i, ∫ v, X v i i ^ 6 ∂gaussianSample d m ≤ 2 * (26 * 91 / d) ^ 6 :=
    fun i => t9_integral_diag_sixth_le hd X hrot hsym htr (by norm_num) hfrob hmeas i
  have hint : ∀ i, Integrable (fun v => X v i i ^ 6) (gaussianSample d m) := by
    intro i
    refine Integrable.of_bound ((hmeas i i).pow_const 6).aestronglyMeasurable ((91 ^ 2) ^ 3)
      (ae_of_all _ fun v => ?_)
    have h1 := (entry_square_le_frobInner (X v) i i).trans (hfrob v)
    have h0 : 0 ≤ X v i i ^ 6 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    calc X v i i ^ 6 = (X v i i ^ 2) ^ 3 := by ring
      _ ≤ (91 ^ 2) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) h1 3
  have hFl : ∀ v, ridgeDiagonalFluctuation v lam = ∑ i, X v i i ^ 2 := by
    intro v
    simp only [ridgeDiagonalFluctuation, hdiag]
  calc ∫ v, ridgeDiagonalFluctuation v lam ^ 3 ∂gaussianSample d m
      ≤ ∫ v, (d : ℝ) ^ 2 * ∑ i, X v i i ^ 6 ∂gaussianSample d m := by
        refine integral_mono_of_nonneg (ae_of_all _ fun v => ?_)
          ((integrable_finsetSum _ fun i _ => hint i).const_mul _) (ae_of_all _ fun v => ?_)
        · change 0 ≤ ridgeDiagonalFluctuation v lam ^ 3
          rw [hFl]
          positivity
        · change ridgeDiagonalFluctuation v lam ^ 3 ≤ (d : ℝ) ^ 2 * ∑ i, X v i i ^ 6
          rw [hFl]
          have h := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin d)))
            (f := fun i => X v i i ^ 2) (fun i _ => sq_nonneg _) 2
          calc (∑ i, X v i i ^ 2) ^ 3 = (∑ i, X v i i ^ 2) ^ (2 + 1) := rfl
            _ ≤ ((Finset.univ : Finset (Fin d)).card : ℝ) ^ 2 * ∑ i, (X v i i ^ 2) ^ (2 + 1) := h
            _ = (d : ℝ) ^ 2 * ∑ i, X v i i ^ 6 := by
                rw [Finset.card_univ, Fintype.card_fin]
                congr 1
                exact Finset.sum_congr rfl fun i _ => by ring
    _ = (d : ℝ) ^ 2 * ∑ i, ∫ v, X v i i ^ 6 ∂gaussianSample d m := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
    _ ≤ (d : ℝ) ^ 2 * ∑ _i : Fin d, 2 * (26 * 91 / (d : ℝ)) ^ 6 := by
        gcongr with i
        exact hbound i
    _ = 2 * (26 * 91 : ℝ) ^ 6 / (d : ℝ) ^ 3 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- Markov's inequality for the diagonal fluctuation. -/
theorem ridgeDiagonalFluctuation_failure_le {d m : ℕ} (hd : 0 < d) {lam r : ℝ} (hlam : 0 < lam)
    (hr : 0 < r) :
    gaussianSample d m {v | r ^ 2 < ridgeDiagonalFluctuation v lam} ≤
      ENNReal.ofReal (2 * (26 * 91 : ℝ) ^ 6 / ((d : ℝ) ^ 3 * r ^ 6)) := by
  have hnn : ∀ v : Fin m → Fin d → ℝ, 0 ≤ ridgeDiagonalFluctuation v lam := fun v =>
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hle : ∀ v : Fin m → Fin d → ℝ, ridgeDiagonalFluctuation v lam ≤ d * 8192 := by
    intro v
    have hterm : ∀ i, (cappedRidgeResidual v lam i i -
        (cappedRidgeResidual v lam).trace / d) ^ 2 ≤ 8192 := by
      intro i
      have h := entry_square_le_frobInner (cappedRidgeResidual v lam -
        ((cappedRidgeResidual v lam).trace / (d : ℝ)) • (1 : Mat d)) i i
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at h
      exact h.trans ((frobInner_remove_trace_le _).trans (cappedRidgeResidual_frob_le v hlam))
    calc ridgeDiagonalFluctuation v lam ≤ ∑ _i : Fin d, (8192 : ℝ) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = d * 8192 := by simp
  have hmeas : Measurable fun v : Fin m → Fin d → ℝ => ridgeDiagonalFluctuation v lam := by
    unfold ridgeDiagonalFluctuation
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_cappedRidgeResidual_entry lam i i).sub
        ((t9_measurable_trace lam).div_const _)).pow_const 2
  have hint : Integrable (fun v => ridgeDiagonalFluctuation v lam ^ 3) (gaussianSample d m) := by
    refine Integrable.of_bound (hmeas.pow_const 3).aestronglyMeasurable ((d * 8192) ^ 3)
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hnn v) 3)]
    exact pow_le_pow_left₀ (hnn v) (hle v) 3
  have hsub : {v : Fin m → Fin d → ℝ | r ^ 2 < ridgeDiagonalFluctuation v lam} ⊆
      {v | r ^ 6 ≤ ridgeDiagonalFluctuation v lam ^ 3} := by
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv ⊢
    calc r ^ 6 = (r ^ 2) ^ 3 := by ring
      _ ≤ ridgeDiagonalFluctuation v lam ^ 3 := pow_le_pow_left₀ (by positivity) hv.le 3
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun v => pow_nonneg (hnn v) 3) hint (r ^ 6)
  have hb := integral_ridgeDiagonalFluctuation_cube_le (m := m) hd hlam
  have h6 : 0 < r ^ 6 := by positivity
  have h3 : (0 : ℝ) < (d : ℝ) ^ 3 := by positivity
  have hreal : (gaussianSample d m).real {v | r ^ 6 ≤ ridgeDiagonalFluctuation v lam ^ 3} ≤
      2 * (26 * 91 : ℝ) ^ 6 / ((d : ℝ) ^ 3 * r ^ 6) := by
    rw [le_div_iff₀ (mul_pos h3 h6)]
    have h := hmarkov.trans hb
    rw [le_div_iff₀ h3] at h
    calc (gaussianSample d m).real {v | r ^ 6 ≤ ridgeDiagonalFluctuation v lam ^ 3} *
          ((d : ℝ) ^ 3 * r ^ 6) =
        r ^ 6 * (gaussianSample d m).real {v | r ^ 6 ≤ ridgeDiagonalFluctuation v lam ^ 3} *
          (d : ℝ) ^ 3 := by ring
      _ ≤ _ := h
  calc gaussianSample d m {v | r ^ 2 < ridgeDiagonalFluctuation v lam}
      ≤ gaussianSample d m {v | r ^ 6 ≤ ridgeDiagonalFluctuation v lam ^ 3} := measure_mono hsub
    _ = ENNReal.ofReal
          ((gaussianSample d m).real {v | r ^ 6 ≤ ridgeDiagonalFluctuation v lam ^ 3}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

end EllipsoidFitting.Graph.RemainingScaffold
