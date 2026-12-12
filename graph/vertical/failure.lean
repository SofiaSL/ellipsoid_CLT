import graph.original.estimates
import graph.vertical.tail_variance

/-!
# From raw vertical estimates to the actual proper cutoff

The padded raw expansion differs from the proper expansion by exactly two
finite path levels. Their geometric variance is proved in VerticalTailVariance;
this file applies the original uniform graph-moment estimate and takes a finite
union of failures. No estimate about a hereditary cutoff is an input field.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalTailVariance
open Quantitative ProperRecursion VerticalRawEvaluation

/-- A common absolute coefficient budget for the two path tails. -/
noncomputable def pathTailL1Budget (b : ℕ → ℝ) (D : ℕ)
    (f : DerivationTree →₀ ℝ) : ℝ :=
  32 * ∑ j : Fin (D + 1), |b j.val| * finiteCoefficientL1 f ^ j.val

theorem pathLevel_l1_le (b : ℕ → ℝ) (D : ℕ) (f : DerivationTree →₀ ℝ) (l : ℕ) :
    finiteCoefficientL1 (pathLevel b D f l) ≤
      ∑ j : Fin (D + 1), |b j.val| * finiteCoefficientL1 f ^ j.val := by
  calc
    _ ≤ ∑ a : PathChoice f D, |a.coefficient b l| := by
      simpa only [pathLevel, finiteCoefficientL1_single] using
        finiteCoefficientL1_sum_le Finset.univ
          (fun a : PathChoice f D => Finsupp.single (a.tree l) (a.coefficient b l))
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [PathChoice.coefficient, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        mul_one, Finset.abs_prod]
      rw [← Finset.mul_sum,
        ← Fintype.sum_pow (fun t : f.support => |f t.val|) j.val]
      congr 2
      exact Finset.sum_coe_sort f.support (fun t => |f t|)

theorem scaled_pathLevel_l1_le (b : ℕ → ℝ) (D : ℕ) (f : DerivationTree →₀ ℝ)
    (l : ℕ) (a : ℝ) (ha : |a| ≤ 32) :
    finiteCoefficientL1 (a • pathLevel b D f l) ≤ pathTailL1Budget b D f := by
  rw [finiteCoefficientL1_smul]
  exact (mul_le_mul_of_nonneg_left (pathLevel_l1_le b D f l) (abs_nonneg a)).trans
    (mul_le_mul_of_nonneg_right ha (Finset.sum_nonneg (fun j _ =>
      mul_nonneg (abs_nonneg _) (pow_nonneg (finiteCoefficientL1_nonneg f) _))))

/-- Explicit size bound shared by the two actual tail vectors. -/
def pathTailVertexBudget (D S L : ℕ) : ℕ := 3 * (1 + (L + 2) + D * S) + 1

theorem scaled_pathLevel_support_vertexCount (b : ℕ → ℝ) (D S L : ℕ)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, t.cost ≤ S)
    (l : ℕ) (hl : l ≤ L + 2) (a : ℝ) (t : DerivationTree)
    (ht : t ∈ (a • pathLevel b D f l).support) :
    (Cactus.encode t).toShape.vertexCount ≤ pathTailVertexBudget D S L := by
  rw [Cactus.encode_vertexCount]
  have hc := pathLevel_support_cost b D S f hf l t (Finsupp.support_smul ht)
  unfold pathTailVertexBudget
  omega

/-- Uniform moment transfer with an arbitrarily small positive cushion.
The cushion allows an original nonideal estimate equal to zero. -/
theorem original_moment_failure {d m q : ℕ} {γ : ℝ}
    (I : OriginalGraphEstimates d m q γ) (f : DerivationTree →₀ ℝ) (Dv : ℕ) (A : ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hA : finiteCoefficientL1 f ≤ A) {E e δ a : ℝ}
    (hvar : leadingVariance γ f ≤ E) (hE : 0 ≤ E) (he : 0 < e)
    (hd : 0 < d) (hq : 0 < q) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (horder : (a + 1) * Real.log d ≤ (q : ℝ) * δ) :
    gaussianSample d m {v | ¬ QFBound (evaluate v f)
      (boundaryRadius δ E (I.nonideal Dv A + e))} ≤ ENNReal.ofReal ((d : ℝ) ^ (-a)) := by
  apply evaluate_spectral_failure_of_variance_le f γ hvar hE
    (by linarith [I.nonideal_nonneg Dv A]) hd hq hδ hδ1 horder
  apply (I.moment f Dv A hf hsize hA).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  apply pow_le_pow_left₀
  · exact add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (I.nonideal_nonneg Dv A)
  · linarith

/-- Radius for either padded path tail, derived from its geometric variance
and the explicit coefficient and vertex budgets. -/
noncomputable def pathTailRadius {d m q : ℕ} {γ : ℝ}
    (I : OriginalGraphEstimates d m q γ) (b : ℕ → ℝ) (D S L : ℕ)
    (f : DerivationTree →₀ ℝ) (B δ e : ℝ) : ℝ :=
  boundaryRadius δ (1024 * B * γ ^ L)
    (I.nonideal (pathTailVertexBudget D S L) (pathTailL1Budget b D f) + e)

theorem pathTail_failure {d m q : ℕ} {γ : ℝ}
    (I : OriginalGraphEstimates d m q γ) (b : ℕ → ℝ) (hb : b 1 = 0)
    (D S L : ℕ) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hsize : ∀ t ∈ f.support, t.cost ≤ S)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hM : orderedMass γ f ≤ 1)
    {B e δ a : ℝ} (hB : ∑ j : Fin (D + 1), b j.val ^ 2 ≤ B) (he : 0 < e)
    (hd : 0 < d) (hq : 0 < q) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (horder : (a + 1) * Real.log d ≤ (q : ℝ) * δ)
    (c : ℝ) (hc : |c| ≤ 32) (l : ℕ) (hl0 : L ≤ l + 1) (hl1 : l ≤ L + 2) :
    gaussianSample d m {v | ¬ QFBound
      (evaluate v (c • pathLevel b D f l))
      (pathTailRadius I b D S L f B δ e)} ≤ ENNReal.ofReal ((d : ℝ) ^ (-a)) := by
  have hB0 : 0 ≤ B := (Finset.sum_nonneg (fun j _ => sq_nonneg (b j.val))).trans hB
  apply original_moment_failure I _ (pathTailVertexBudget D S L) (pathTailL1Budget b D f)
    (proper_support_smul c _ (pathLevel_support_proper b hb D f hf l))
    (scaled_pathLevel_support_vertexCount b D S L f hsize l hl1 c)
    (scaled_pathLevel_l1_le b D f l c hc)
    (scaled_pathLevel_leadingVariance_le b hb D L f hf hγ hγ1 hM hB c hc l hl0)
    (by positivity) he hd hq hδ hδ1 horder

/-- Remove the constant mode when representing only the nonlinear vertical
operation. Its supported arities are unchanged. -/
noncomputable def nonconstantCoefficients (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else b j

@[simp] theorem nonconstantCoefficients_zero (b : ℕ → ℝ) : nonconstantCoefficients b 0 = 0 := by
  simp [nonconstantCoefficients]

@[simp] theorem nonconstantCoefficients_one (b : ℕ → ℝ) : nonconstantCoefficients b 1 = b 1 := by
  simp [nonconstantCoefficients]

theorem nonconstant_horizontal (b : ℕ → ℝ) (D : ℕ) (f : DerivationTree →₀ ℝ) :
    properHorizontalPolynomial (nonconstantCoefficients b) D f = properHorizontalPolynomial b D f := by
  apply Finset.sum_congr rfl
  intro j hj
  have hj0 : j.val ≠ 0 := by have := (Finset.mem_filter.mp hj).2; omega
  simp [nonconstantCoefficients, hj0]

theorem evaluate_nonconstant_pathLevel {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (b : ℕ → ℝ) (hb : b 1 = 0) (D : ℕ) (f : DerivationTree →₀ ℝ) (l : ℕ) :
    evaluate v (pathLevel (nonconstantCoefficients b) D f l) =
      verticalLevel v l (properHorizontalPolynomial b D f) := by
  rw [evaluate_pathLevel v _ (by simpa using hb)]
  simp only [nonconstantCoefficients_zero, zero_smul, zero_add, nonconstant_horizontal]

/-- Deterministic conversion of the raw vertical error to the proper cutoff.
Only two actual graph-matrix tails are subtracted.

Paper: Quantitative-sharpening note §6.2: vertical records. -/
theorem verticalError_eq_raw_sub_tails {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (hγ : γ ≠ 1) (b : ℕ → ℝ) (hb : b 1 = 0) (D L : ℕ)
    (f : DerivationTree →₀ ℝ) :
    let H := properHorizontalPolynomial b D f
    verticalError v γ L H =
      (rawVerticalLeading v γ (L + 2) H + corrPrimal v γ (evaluateFramed v H)) -
        evaluate v (firstTailMultiplier γ •
          pathLevel (nonconstantCoefficients b) D f (L + 1)) -
        evaluate v (secondTailMultiplier γ •
          pathLevel (nonconstantCoefficients b) D f (L + 2)) := by
  dsimp only
  rw [rawVerticalLeading_eq v γ hγ]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_smul,
    evaluate_nonconstant_pathLevel v b hb, verticalError]
  abel

/-- An elementary finite union transfer, usable before choosing any model
for the original raw error. -/
theorem failure_sub_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (X Y Z : Ω → Mat d) (r s t : ℝ) :
    μ {ω | ¬ QFBound (X ω - Y ω - Z ω) (r + s + t)} ≤
      μ {ω | ¬ QFBound (X ω) r} + μ {ω | ¬ QFBound (Y ω) s} +
        μ {ω | ¬ QFBound (Z ω) t} := by
  have hsub : {ω | ¬ QFBound (X ω - Y ω - Z ω) (r + s + t)} ⊆
      ({ω | ¬ QFBound (X ω) r} ∪ {ω | ¬ QFBound (Y ω) s}) ∪
        {ω | ¬ QFBound (Z ω) t} := by
    intro ω hbad
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    exact hbad ((hn.1.1.sub hn.1.2).sub hn.2)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))

/-- The original vertical field is conditional on the input norm. Its
unconditional failure is the input-norm failure plus its stated budget. -/
theorem raw_vertical_failure {d m q : ℕ} {γ : ℝ}
    (I : OriginalGraphEstimates d m q γ) (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ)
    (hH : H ∈ horizontalSpace)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv) (hA : finiteCoefficientL1 H ≤ A) :
    gaussianSample d m {v | ¬ QFBound
      (rawVerticalLeading v γ N H + corrPrimal v γ (evaluateFramed v H))
      (I.verticalRadius N Dv A RH)} ≤
      gaussianSample d m {v | ¬ QFBound (evaluateFramed v H) RH} + I.verticalFailure N := by
  have hsub : {v : Fin m → Fin d → ℝ | ¬ QFBound
      (rawVerticalLeading v γ N H + corrPrimal v γ (evaluateFramed v H))
      (I.verticalRadius N Dv A RH)} ⊆
      {v | ¬ QFBound (evaluateFramed v H) RH} ∪
      {v | QFBound (evaluateFramed v H) RH ∧ ¬ QFBound
        (rawVerticalLeading v γ N H + corrPrimal v γ (evaluateFramed v H))
        (I.verticalRadius N Dv A RH)} := by
    intro v hv
    by_cases hg : QFBound (evaluateFramed v H) RH
    · exact Or.inr ⟨hg, hv⟩
    · exact Or.inl hg
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (I.vertical H N Dv A RH hH hsize hA)))

theorem nonconstant_square_sum_le (b : ℕ → ℝ) (D : ℕ) :
    (∑ j : Fin (D + 1), nonconstantCoefficients b j.val ^ 2) ≤
      ∑ j : Fin (D + 1), b j.val ^ 2 := by
  apply Finset.sum_le_sum
  intro j hj
  by_cases hz : j.val = 0
  · simp [nonconstantCoefficients, hz, sq_nonneg]
  · simp [nonconstantCoefficients, hz]

/-- Actual finite proper vertical failure from the original conditional raw
estimate and two applications of the original uniform graph-moment estimate.

Paper: Quantitative-sharpening note §8: application of the original estimates. -/
theorem proper_vertical_failure {d m q : ℕ} {γ : ℝ}
    (I : OriginalGraphEstimates d m q γ) (b : ℕ → ℝ) (hb : b 1 = 0)
    (D S L : ℕ) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hsize : ∀ t ∈ f.support, t.cost ≤ S)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4) (hM : orderedMass γ f ≤ 1)
    {B e δ a : ℝ} (hB : ∑ j : Fin (D + 1), b j.val ^ 2 ≤ B) (he : 0 < e)
    (hd : 0 < d) (hq : 0 < q) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (horder : (a + 1) * Real.log d ≤ (q : ℝ) * δ) (RH : ℝ) :
    let H := properHorizontalPolynomial b D f
    let r := I.verticalRadius (L + 2) (3 * (D * S) + 1) (finiteCoefficientL1 H) RH
    let t := pathTailRadius I (nonconstantCoefficients b) D S L f B δ e
    gaussianSample d m {v | ¬ QFBound (verticalError v γ L H) (r + t + t)} ≤
      gaussianSample d m {v | ¬ QFBound (evaluateFramed v H) RH} +
        I.verticalFailure (L + 2) +
          ENNReal.ofReal ((d : ℝ) ^ (-a)) + ENNReal.ofReal ((d : ℝ) ^ (-a)) := by
  dsimp only
  have hne : γ ≠ 1 := by linarith
  obtain ⟨hα, hβ⟩ := tail_multiplier_abs_le γ hγ hγ1
  have hn1 : nonconstantCoefficients b 1 = 0 := by simpa using hb
  have hnB := (nonconstant_square_sum_le b D).trans hB
  have hT1 := pathTail_failure I _ hn1 D S L f hf hsize hγ (by linarith) hM hnB
    he hd hq hδ hδ1 horder _ hα (L + 1) (by omega) (by omega)
  have hT2 := pathTail_failure I _ hn1 D S L f hf hsize hγ (by linarith) hM hnB
    he hd hq hδ hδ1 horder _ hβ (L + 2) (by omega) (by omega)
  have hRaw := raw_vertical_failure I (properHorizontalPolynomial b D f) (L + 2)
    (3 * (D * S) + 1) (finiteCoefficientL1 (properHorizontalPolynomial b D f)) RH
    (properHorizontalPolynomial_mem_horizontalSpace b D f hf)
    (properHorizontalPolynomial_support_vertexCount b D f S hsize) le_rfl
  have heq (v : Fin m → Fin d → ℝ) := verticalError_eq_raw_sub_tails v γ hne b hb D L f
  dsimp only at heq
  simp_rw [heq]
  exact (failure_sub_sub (gaussianSample d m) _ _ _ _ _ _).trans
    (add_le_add (add_le_add hRaw hT1) hT2)

/-- The seed is the arity-zero path level, independently of any retained
recursion coefficients. -/
noncomputable def seedCoefficients (j : ℕ) : ℝ := if j = 0 then 1 else 0

theorem evaluate_seed_pathLevel {d m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ) :
    evaluate v (pathLevel seedCoefficients 0 0 l) = seedLevel v l := by
  rw [evaluate_pathLevel v seedCoefficients (by simp [seedCoefficients])]
  simp [seedCoefficients, properHorizontalPolynomial]

/-- Paper: Quantitative-sharpening note §6.2: vertical records. -/
theorem seedError_eq_raw_sub_tails {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (hγ : γ ≠ 1) (L : ℕ) :
    seedError v L = (rawSeedLeading v γ (L + 2) - calR v) -
      evaluate v (firstTailMultiplier γ • pathLevel seedCoefficients 0 0 (L + 1)) -
      evaluate v (secondTailMultiplier γ • pathLevel seedCoefficients 0 0 (L + 2)) := by
  rw [rawSeedLeading_eq v γ hγ]
  simp only [map_smul, evaluate_seed_pathLevel, seedError]
  abel

/-- The seed cutoff failure is likewise the original raw seed budget plus
two geometric graph-moment tails.

Paper: Quantitative-sharpening note §8: application of the original estimates. -/
theorem proper_seed_failure {d m q : ℕ} {γ : ℝ}
    (I : OriginalGraphEstimates d m q γ) (L : ℕ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    {e δ a : ℝ} (he : 0 < e) (hd : 0 < d) (hq : 0 < q) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (horder : (a + 1) * Real.log d ≤ (q : ℝ) * δ) :
    let t := pathTailRadius I seedCoefficients 0 0 L 0 1 δ e
    gaussianSample d m {v | ¬ QFBound (seedError v L) (I.seedRadius (L + 2) + t + t)} ≤
      I.seedFailure (L + 2) +
        ENNReal.ofReal ((d : ℝ) ^ (-a)) + ENNReal.ofReal ((d : ℝ) ^ (-a)) := by
  dsimp only
  have hne : γ ≠ 1 := by linarith
  obtain ⟨hα, hβ⟩ := tail_multiplier_abs_le γ hγ hγ1
  have hp : ∀ t ∈ (0 : DerivationTree →₀ ℝ).support, Cactus.Proper t := by simp
  have hs : ∀ t ∈ (0 : DerivationTree →₀ ℝ).support, t.cost ≤ 0 := by simp
  have hmass : orderedMass γ (0 : DerivationTree →₀ ℝ) ≤ 1 := by simp [orderedMass]
  have hb : seedCoefficients 1 = 0 := by simp [seedCoefficients]
  have hB : (∑ j : Fin (0 + 1), seedCoefficients j.val ^ 2) ≤ 1 := by simp [seedCoefficients]
  have hT1 := pathTail_failure I _ hb 0 0 L 0 hp hs hγ (by linarith) hmass hB
    he hd hq hδ hδ1 horder _ hα (L + 1) (by omega) (by omega)
  have hT2 := pathTail_failure I _ hb 0 0 L 0 hp hs hγ (by linarith) hmass hB
    he hd hq hδ hδ1 horder _ hβ (L + 2) (by omega) (by omega)
  simp_rw [seedError_eq_raw_sub_tails _ γ hne L]
  exact (failure_sub_sub (gaussianSample d m) _ _ _ _ _ _).trans
    (add_le_add (add_le_add (I.seed (L + 2)) hT1) hT2)

/-- The seed and vertical cutoff failures control the actual dual step error,
with the bounded scalar conversion already proved in ProperCorrection. -/
theorem dualStepError_failure_le {d m : ℕ} {γ : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ ≠ 1)
    (C c : ℝ) (b bDual : ℕ → ℝ) (hb : bDual 1 = 0) (hzero : bDual 0 = C * c)
    (hscale : ∀ j, 2 ≤ j → bDual j = dualRatio γ * b j) (L D S : ℕ)
    (eSeed eVertical : ℝ) :
    let H := properHorizontalPolynomial b D (retained bDual L D S)
    gaussianSample d m {v | ¬ QFBound
      (dualStepError v γ C c (evaluateFramed v H) bDual L D S)
      (|C * c| * eSeed + |dualRatio γ| * eVertical)} ≤
      gaussianSample d m {v | ¬ QFBound (seedError v L) eSeed} +
      gaussianSample d m {v | ¬ QFBound (verticalError v γ L H) eVertical} := by
  dsimp only
  have hsub : {v : Fin m → Fin d → ℝ | ¬ QFBound
      (dualStepError v γ C c
        (evaluateFramed v (properHorizontalPolynomial b D (retained bDual L D S))) bDual L D S)
      (|C * c| * eSeed + |dualRatio γ| * eVertical)} ⊆
      {v | ¬ QFBound (seedError v L) eSeed} ∪
      {v | ¬ QFBound (verticalError v γ L (properHorizontalPolynomial b D (retained bDual L D S)))
        eVertical} := by
    intro v hv
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    exact hv (dualStepError_bound v hγ0 hγ1 C c b bDual hb hzero hscale L D S hn.1 hn.2)
  exact (measure_mono hsub).trans (measure_union_le _ _)

end EllipsoidFitting.Graph.VerticalTailVariance
