import roadmap.ellipsoid_clt_goe_approximation
import roadmap.ellipsoid_clt_goe_polynomial
import roadmap.ellipsoid_clt_goe_gradient

/-!
# Gradient overlap under Gaussian rotation

Approximate each normalized positive part in mean square by its Chebyshev
partial sums. Young's inequality controls the two approximation errors in
the inner product. Mixed word moments give the L¹ limit at fixed order.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT
open TighterWindow GaussianPath
namespace GOE

variable {d : ℕ}

private def positive (x : MatE d) : MatE d :=
  (Real.sqrt 2 / Real.sqrt d) • goePositive d x

private def approx (N : ℕ) (x : MatE d) : MatE d :=
  ofMat (aeval (normalized x) (posPoly N))

private def base (x : MatE d) := ‖positive x‖ ^ 2 / d

private def errorSq (N : ℕ) (x : MatE d) := ‖positive x - approx N x‖ ^ 2 / d

private def cost (δ : ℝ) (N : ℕ) (x : MatE d) :=
  δ * base x + (1+δ⁻¹) * errorSq N x

private def polyPair (t : ℝ) (N : ℕ) (p : MatE d × MatE d) :=
  (aeval (normalized p.1) (posPoly N) * aeval (normalized (pos t p)) (posPoly N)).trace / (d:ℝ)

private def partialKernel (t : ℝ) (N : ℕ) :=
  ∑ j ∈ Finset.range N, posCoeff j ^ 2 * Real.cos t ^ j

private lemma inner_approx (x y : MatE d) (N : ℕ) :
    ⟪approx N x, approx N y⟫ =
      (aeval (normalized x) (posPoly N) * aeval (normalized y) (posPoly N)).trace := by
  have hs : (normalized x).IsSymm := (symPart_isHermitian (toMat x)).isSymm.smul _
  have ht := Graph.OriginalEstimatesProof.matrix_aeval_isSymm hs (posPoly N)
  rw [approx,approx,inner_ofMat,toMat_ofMat,frobInner,ht.eq]

private lemma inner_gradient (x y : MatE d) :
    ⟪goeGradient d y,goeGradient d x⟫ = 2 * ⟪positive x, positive y⟫ / d := by
  rw [real_inner_comm,goeGradient,goeGradient,positive,positive, real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_left,real_inner_smul_right]
  have h : (Real.sqrt 2 / Real.sqrt d)^2 = 2 / d := by
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [← mul_assoc (Real.sqrt 2 / Real.sqrt d),← sq,h]
  ring

private lemma young {δ : ℝ} (hδ : 0 < δ) (x y : MatE d) :
    2 * |⟪x,y⟫| ≤ δ * ‖x‖^2 + δ⁻¹ * ‖y‖^2 := by
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  field_simp
  nlinarith [sq_nonneg (δ*‖x‖ - ‖y‖)]

private lemma inner_difference {δ : ℝ} (hδ : 0 < δ) (x y a b : MatE d) :
    2 * |⟪x,y⟫ - ⟪a,b⟫| ≤
      (δ*‖x‖^2 + (1+δ⁻¹)*‖x-a‖^2) + (δ*‖y‖^2 + (1+δ⁻¹)*‖y-b‖^2) := by
  have he : ⟪x,y⟫ - ⟪a,b⟫ = ⟪x,y-b⟫ + ⟪y,x-a⟫ - ⟪x-a,y-b⟫ := by
    simp only [inner_sub_left,inner_sub_right,real_inner_comm y x,real_inner_comm y a]
    ring
  rw [he]
  linarith [abs_sub (⟪x,y-b⟫ + ⟪y,x-a⟫) ⟪x-a,y-b⟫, abs_add_le ⟪x,y-b⟫ ⟪y,x-a⟫,
    young hδ x (y-b),young hδ y (x-a),young (by norm_num : (0:ℝ) < 1) (x-a) (y-b)]

private lemma overlap_difference {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (N : ℕ)
    (p : MatE d × MatE d) :
    |⟪goeGradient d (pos t p),goeGradient d p.1⟫ - 2 * polyPair t N p| ≤
      cost δ N p.1 + cost δ N (pos t p) := by
  rw [inner_gradient,polyPair,← inner_approx,← mul_div_assoc,← sub_div,← mul_sub,
    abs_div, abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d),abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (div_le_div_of_nonneg_right (inner_difference hδ _ _ _ _) (Nat.cast_nonneg d)).trans_eq ?_
  unfold cost base errorSq
  ring

private lemma base_eq (x : MatE d) : base x = (2 / (d:ℝ)) * coneSup x ^ 2 / d := by
  rw [base,positive,norm_smul,goePositive_norm,Real.norm_eq_abs,mul_pow,sq_abs,div_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sq_sqrt (Nat.cast_nonneg _)]

private lemma base_integrable (d : ℕ) : Integrable (@base d) (stdGaussian (MatE d)) := by
  simp only [show (@base d) = fun x => (2/(d:ℝ))*coneSup x ^ 2 / d from funext base_eq]
  exact (integrable_coneSup_sq.const_mul _).div_const _

private lemma base_bound (hd : 0 < d) :
    (∫ x : MatE d, base x ∂stdGaussian (MatE d)) ≤ 1 := by
  simp_rw [base_eq]
  rw [integral_div,integral_const_mul,integral_coneSup_sq,muD]
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h' : 0 < (d:ℝ) := by linarith
  field_simp
  linarith


private def errorMean (N d : ℕ) := ∫ x : MatE d, errorSq N x ∂stdGaussian (MatE d)

private def limitingError (N : ℕ) :=
  ∫ x, (max x 0 - (posPoly N).eval x)^2 * semicircleDensity x

private lemma error_integrable (N d : ℕ) : Integrable (@errorSq d N) (stdGaussian (MatE d)) :=
  positive_approximation_integrable (posPoly N) d

private lemma cost_bound {δ : ℝ} (hδ : 0 < δ) (hd : 0 < d) (N : ℕ)
    (f : MatE d × MatE d → MatE d)
    (hf : MeasurePreserving f (pairLaw (MatE d)) (stdGaussian (MatE d))) :
    Integrable (fun p => cost δ N (f p)) (pairLaw (MatE d)) ∧
      (∫ p, cost δ N (f p) ∂pairLaw (MatE d)) ≤ δ + (1+δ⁻¹) * errorMean N d := by
  have hi := (base_integrable d).const_mul δ
  have hj := (error_integrable N d).const_mul (1+δ⁻¹)
  have hc : Integrable (@cost d δ N) (stdGaussian (MatE d)) := hi.add hj
  refine ⟨(hf.integrable_comp hc.aestronglyMeasurable).mpr hc, ?_⟩
  have h := integral_map (f := @cost d δ N) hf.measurable.aemeasurable
    (by rw [hf.map_eq]; exact hc.aestronglyMeasurable)
  rw [← h,hf.map_eq]
  unfold cost
  rw [integral_add hi hj,integral_const_mul,integral_const_mul]
  exact add_le_add_left (mul_le_of_le_one_right hδ.le (base_bound hd)) _

private lemma triangle (x y z w : ℝ) :
    |x - 2*w| ≤ |x - 2*y| + 2*|y-z| + 2*|z-w| := by
  have h1 := abs_sub_le x (2*y) (2*w)
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h1
  linarith [abs_sub_le y z w]

private def overlapError (t : ℝ) (d : ℕ) :=
  ∫ p, |⟪goeGradient d (pos t p),goeGradient d p.1⟫ - 2 * posKernel (Real.cos t)|
    ∂pairLaw (MatE d)

private def polyError (t : ℝ) (N d : ℕ) :=
  ∫ p, |polyPair t N p - partialKernel t N| ∂pairLaw (MatE d)

private lemma overlap_bound {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (N : ℕ) (hd : 0 < d) :
    overlapError t d ≤ 2 * (δ + (1+δ⁻¹) * errorMean N d) + 2 * polyError t N d +
      2 * |partialKernel t N - posKernel (Real.cos t)| := by
  obtain ⟨hi,hI⟩ := cost_bound hδ hd N Prod.fst measurePreserving_fst
  obtain ⟨hj,hJ⟩ := cost_bound hδ hd N (pos t) (pos_preserving t)
  have hc : Integrable (fun p => cost δ N p.1 + cost δ N (pos t p)) (pairLaw (MatE d)) :=
    hi.add hj
  have hp : Integrable (fun p => 2 * |polyPair t N p - partialKernel t N|) (pairLaw (MatE d)) :=
    ((Pair.posPoly_integrable t N d).sub (integrable_const (partialKernel t N))).abs.const_mul _
  let K := 2 * |partialKernel t N - posKernel (Real.cos t)|
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    ((hc.add hp).add (integrable_const K)) (.of_forall fun p => ?_)).trans ?_
  · exact (triangle _ (polyPair t N p) (partialKernel t N) _).trans
      (add_le_add_left (add_le_add_left (overlap_difference hδ t N p) _) _)
  · rw [integral_add' (hc.add hp) (integrable_const K), integral_add' hc hp, integral_add hi hj,
      integral_const_mul,integral_const,probReal_univ,one_smul]
    exact add_le_add_left (add_le_add_left ((add_le_add hI hJ).trans_eq (two_mul _).symm) _) _


private lemma overlap_limit (t : ℝ) : Tendsto (overlapError t) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / 4
  have hδ : 0 < δ := by unfold δ; positivity
  have hL : Tendsto limitingError atTop (𝓝 0) := posPoly_L2
  have hK : Tendsto (partialKernel t) atTop (𝓝 (posKernel (Real.cos t))) :=
    tendsto_posKernel (Real.abs_cos_le_one t)
  have hN := (((hL.const_mul (1+δ⁻¹)).const_add δ).const_mul 2).add
    (((hK.sub_const (posKernel (Real.cos t))).abs).const_mul 2)
  simp only [sub_self,abs_zero,mul_zero,add_zero] at hN
  obtain ⟨N,hεN⟩ := (hN.eventually (gt_mem_nhds (show 2*δ < ε by unfold δ; linarith))).exists
  have hE : Tendsto (errorMean N) atTop (𝓝 (limitingError N)) := positive_approximation (posPoly N)
  have hP : Tendsto (polyError t N) atTop (𝓝 0) := Pair.posPoly_limit t N
  have hd := ((((hE.const_mul (1+δ⁻¹)).const_add δ).const_mul 2).add (hP.const_mul 2)).add_const
    (2 * |partialKernel t N - posKernel (Real.cos t)|)
  simp only [mul_zero,add_zero] at hd
  filter_upwards [eventually_gt_atTop (0:ℕ),hd.eventually (gt_mem_nhds hεN)] with d hd' h
  have hn : 0 ≤ overlapError t d := integral_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
  exact lt_of_le_of_lt (overlap_bound hδ t N hd') h

end GOE

/-- Gradient covariance along the Gaussian rotation converges in L¹.
The factor two converts the variance-one semicircle normalization back
to the symmetric part of a matrix with independent standard entries. -/
theorem goeGradient_overlap (t : ℝ) :
    Tendsto (fun d : ℕ => ∫ p, |⟪goeGradient d (pos t p),goeGradient d p.1⟫ -
      2 * GOE.posKernel (Real.cos t)| ∂pairLaw (MatE d)) atTop (𝓝 0) :=
  GOE.overlap_limit t

end EllipsoidFitting.CriticalCLT
