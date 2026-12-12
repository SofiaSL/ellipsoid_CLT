import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import graph.vertical.receiver_leave_one_row
import random_matrix.hermite_contractions
import proof.seed.trace_bound

/-! # Leave-one-out lower bound for the inverse Gram trace -/

open Matrix
open scoped BigOperators Classical RealInnerProductSpace

namespace EllipsoidFitting.Graph.RemainingScaffold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- Span of all feature rows except row `i`. -/
noncomputable def omittedRowSpan (x : Fin m → E) (i : Fin m) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range (fun j : {j : Fin m // j ≠ i} => x j.val))

/-- A lower bound on the inverse Gram trace from any row-wise approximations by
linear combinations of the other rows. It applies to an arbitrary real feature family. -/
theorem gram_inverse_trace_mul_residuals (x y : Fin m → E)
    (hG : IsUnit (Matrix.gram ℝ x).det) (hy : ∀ i, y i ∈ omittedRowSpan x i) :
    (m:ℝ)^2 ≤ ((Matrix.gram ℝ x)⁻¹).trace * ∑ i, ‖x i - y i‖^2 := by
  let G := Matrix.gram ℝ x
  let w := fun i : Fin m => ∑ j, G⁻¹ i j • x j
  have hdual (i k : Fin m) : ⟪w i, x k⟫ = (1 : Matrix (Fin m) (Fin m) ℝ) i k := by
    simp only [w, sum_inner, real_inner_smul_left]
    exact congrFun (congrFun (Matrix.nonsing_inv_mul G hG) i) k
  have hker (i : Fin m) : omittedRowSpan x i ≤ (innerSL ℝ (w i)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change ⟪w i, x j.val⟫ = 0
    rw [hdual, Matrix.one_apply, ite_eq_right (Ne.symm j.property)]
  have hone (i : Fin m) : ⟪w i, x i - y i⟫ = 1 := by
    have hz : ⟪w i, y i⟫ = 0 := hker i (hy i)
    rw [inner_sub_right, hdual, hz, Matrix.one_apply_eq, sub_zero]
  have hnorm (i : Fin m) : ‖w i‖^2 = G⁻¹ i i := by
    rw [← real_inner_self_eq_norm_sq (w i)]
    change ⟪w i, ∑ j, G⁻¹ i j • x j⟫ = _
    simp only [inner_sum, real_inner_smul_right, hdual, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    simp
  have hrow (i : Fin m) : 1 ≤ ‖w i‖ * ‖x i-y i‖ := by
    rw [← hone i]
    exact real_inner_le_norm _ _
  have hsum : (m:ℝ) ≤ ∑ i, ‖w i‖ * ‖x i - y i‖ := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  have h := (pow_le_pow_left₀ (Nat.cast_nonneg m) hsum 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖w i‖) (fun i => ‖x i-y i‖))
  simpa only [hnorm, Matrix.trace, Matrix.diag] using h

/-- Canonical leave-one-out distances give a lower bound on the inverse trace. -/
theorem gram_inverse_trace_mul_omittedRowDistances [FiniteDimensional ℝ E]
    (x : Fin m → E) (hG : IsUnit (Matrix.gram ℝ x).det) :
    (m:ℝ)^2 ≤ ((Matrix.gram ℝ x)⁻¹).trace *
      ∑ i, ‖x i - (omittedRowSpan x i).starProjection (x i)‖^2 :=
  gram_inverse_trace_mul_residuals x _ hG (fun i => (omittedRowSpan x i).starProjection_apply_mem _)

/-- An upper bound on the average squared distance gives the matching lower
bound on the normalized inverse trace. -/
theorem gram_inverse_trace_lower_of_mean_distance [FiniteDimensional ℝ E]
    (x : Fin m → E) (hG : IsUnit (Matrix.gram ℝ x).det) (hm : 0 < m) {a : ℝ} (ha : 0 < a)
    (hmean : (∑ i, ‖x i - (omittedRowSpan x i).starProjection (x i)‖^2)/(m:ℝ) ≤ a) :
    (m:ℝ)/a ≤ ((Matrix.gram ℝ x)⁻¹).trace := by
  have h := gram_inverse_trace_mul_omittedRowDistances x hG
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have ht := pos_of_mul_pos_left ((sq_pos_of_pos hmR).trans_le h)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hb := h.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ hmR).mp hmean) ht.le)
  rw [sq, ← mul_assoc, mul_comm ((m:ℝ)) _] at hb
  exact (div_le_iff₀ ha).mpr ((mul_le_mul_iff_left₀ hmR).mp hb)

open CompressedLiftGram

/-- Full symmetric squared row features in Euclidean Frobenius coordinates. -/
noncomputable def fullRowFeature {d : ℕ} (row : Fin d → ℝ) : EuclideanSpace ℝ (Fin d × Fin d) :=
  frobeniusCoordinates d (vecMulVec row row)

@[simp] theorem gram_fullRowFeature {d : ℕ} (v : Fin m → Fin d → ℝ) :
    Matrix.gram ℝ (fun i => fullRowFeature (v i)) = gramMatrix v := by
  ext i k
  rw [Matrix.gram_apply]
  change inner ℝ (frobeniusCoordinates d _) (frobeniusCoordinates d _) = (v i ⬝ᵥ v k)^2
  rw [frobeniusCoordinates_inner, frobInner_eq_sum, sq, dotProduct, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  simp only [vecMulVec_apply]
  ring

/-- The projection distance of a full feature to the other sample features. -/
noncomputable def fullRowDistanceSq {d : ℕ} (v : Fin m → Fin d → ℝ) (i : Fin m) : ℝ :=
  let x := fun j => fullRowFeature (v j)
  ‖x i - (omittedRowSpan x i).starProjection (x i)‖^2

/-- For the original sample Gram, a single upper bound on the averaged
leave-one-out squared distances yields the reciprocal trace lower bound. -/
theorem fullGram_inverse_trace_lower {d : ℕ} (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (gramMatrix v).det) (hm : 0 < m) {a : ℝ} (ha : 0 < a)
    (hmean : (∑ i, fullRowDistanceSq v i)/(m:ℝ) ≤ a) :
    (m:ℝ)/a ≤ (gramMatrix v)⁻¹.trace := by
  simpa only [gram_fullRowFeature] using gram_inverse_trace_lower_of_mean_distance
    (fun i => fullRowFeature (v i)) (by simpa only [gram_fullRowFeature]) hm ha hmean

/-- Every subfamily of independent rows spans its expected deterministic dimension. -/
theorem finrank_selectedRowSpan {x : Fin m → E} (hx : LinearIndependent ℝ x) (s : Finset (Fin m)) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : s => x i.val))) = s.card := by
  simpa only [Function.comp_def, Fintype.card_coe] using finrank_span_eq_card
    (hx.comp (fun i : s => i.val) Subtype.val_injective)

/-- The complement of a single independent row has dimension exactly `m-1`. -/
theorem finrank_omittedRowSpan {x : Fin m → E} (hx : LinearIndependent ℝ x) (i : Fin m) :
    Module.finrank ℝ (omittedRowSpan x i) = m-1 := by
  have hli : LinearIndependent ℝ (fun j : {j : Fin m // j ≠ i} => x j.val) := hx.comp _ Subtype.val_injective
  rw [omittedRowSpan, finrank_span_eq_card hli]
  rw [Fintype.card_subtype_compl (fun j : Fin m => j = i)]
  simp

/-- The full-rank Gaussian Gram also gives independent angular features
pointwise, since normalizing each row rescales each nonzero feature. -/
theorem unitRows_features_independent {d : ℕ} (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (gramMatrix v).det) :
    LinearIndependent ℝ (fun i => fullRowFeature (unitRows v i)) := by
  let x := fun i => fullRowFeature (v i)
  have hx : LinearIndependent ℝ x := by
    apply Matrix.linearIndependent_of_det_gram_ne_zero
    simpa only [x, gram_fullRowFeature] using hG.ne_zero
  have hunit (i : Fin m) : 0 < Real.sqrt (v i ⬝ᵥ v i) := by
    apply Real.sqrt_pos.mpr
    have h := (norm_pos_iff.mpr (hx.ne_zero i))
    have hsq : ‖x i‖^2 = (v i ⬝ᵥ v i)^2 := by
      rw [← real_inner_self_eq_norm_sq]
      exact congrFun (congrFun (gram_fullRowFeature v) i) i
    have hn : 0 ≤ v i ⬝ᵥ v i := by simpa using dotProduct_star_self_nonneg (v i)
    exact lt_of_le_of_ne hn (fun he => by rw [← he, zero_pow (by decide)] at hsq; nlinarith only [hsq, sq_pos_of_pos h])
  let c := fun i => Units.mk0 ((Real.sqrt (v i ⬝ᵥ v i))⁻¹ ^ 2) (pow_ne_zero _ (inv_ne_zero (hunit i).ne'))
  have he : (fun i => fullRowFeature (unitRows v i)) = c • x := by
    funext i
    change frobeniusCoordinates d (vecMulVec ((Real.sqrt (v i ⬝ᵥ v i))⁻¹ • v i)
      ((Real.sqrt (v i ⬝ᵥ v i))⁻¹ • v i)) = ((Real.sqrt (v i ⬝ᵥ v i))⁻¹ ^ 2) •
        frobeniusCoordinates d (vecMulVec (v i) (v i))
    rw [← map_smul]
    congr 1
    ext k l
    simp only [vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [he]
  exact hx.units_smul c

open MeasureTheory

/-- All angular feature rows are independent almost surely below the symmetric
dimension. This also supplies the exact ranks after deleting one or two rows. -/
theorem ae_unitRows_features_independent {d : ℕ} (h : m ≤ d*(d+1)/2) :
    ∀ᵐ v ∂gaussianSample d m, LinearIndependent ℝ (fun i => fullRowFeature (unitRows v i)) := by
  have hG : ∀ᵐ v ∂gaussianSample d m, IsUnit (gramMatrix v).det :=
    (ae_iff.mpr (gaussianSample_gram_singular h))
  exact hG.mono fun v => unitRows_features_independent v

theorem ae_unitRows_gram_isUnit {d : ℕ} (h : m ≤ d*(d+1)/2) :
    ∀ᵐ v ∂gaussianSample d m, IsUnit (gramMatrix (unitRows v)).det := by
  filter_upwards [ae_unitRows_features_independent h] with v hv
  simpa only [gram_fullRowFeature, isUnit_iff_ne_zero] using
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hv

/-- The Euclidean span of the rank-one features of a base sample. -/
noncomputable def fullFeatureSpan {d n : ℕ} (w : Fin n → Fin d → ℝ) :=
  Submodule.span ℝ (Set.range (fun j => fullRowFeature (w j)))

private theorem fullFeatureSpan_eq_map {d n : ℕ} (w : Fin n → Fin d → ℝ) :
    fullFeatureSpan w = (rankOneSpan w).map (frobeniusCoordinates d).toLinearMap := by
  rw [rankOneSpan, Submodule.map_span, ← Set.range_comp]
  rfl

/-- On a nonsingular base sample, the inverse-Gram formula for the orthogonal
projector equals the geometric projection onto the full feature span. -/
theorem starProjection_fullFeatureSpan {d n : ℕ} (w : Fin n → Fin d → ℝ)
    (hG : IsUnit (gramMatrix w).det) (A : Mat d) :
    (fullFeatureSpan w).starProjection (frobeniusCoordinates d A) =
      frobeniusCoordinates d (projS w A) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [fullFeatureSpan_eq_map]
    exact ⟨_, projS_mem w A, rfl⟩
  · intro x hx
    rw [fullFeatureSpan_eq_map] at hx
    obtain ⟨B,hB,rfl⟩ := hx
    rw [inner_sub_left]
    change ⟪frobeniusCoordinates d A, frobeniusCoordinates d B⟫ -
      ⟪frobeniusCoordinates d (projS w A), frobeniusCoordinates d B⟫ = 0
    rw [frobeniusCoordinates_inner, frobeniusCoordinates_inner, frobInner_projS_comm w hG,
      projS_of_mem w hG hB, sub_self]

/-- Measurable squared angular distance to the span of the base sample.
Singular base samples are assigned zero. -/
noncomputable def rowDistanceToSampleSq {d n : ℕ} (w : Fin n → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  if IsUnit (gramMatrix (unitRows w)).det then
    let A := projPerp (unitRows w) (vecMulVec (unitDir x) (unitDir x))
    frobInner A A
  else 0

theorem rowDistanceToSampleSq_eq_geometric {d n : ℕ} (w : Fin n → Fin d → ℝ) (x : Fin d → ℝ)
    (hG : IsUnit (gramMatrix (unitRows w)).det) :
    rowDistanceToSampleSq w x =
      ‖fullRowFeature (unitDir x) -
        (fullFeatureSpan (unitRows w)).starProjection (fullRowFeature (unitDir x))‖^2 := by
  rw [rowDistanceToSampleSq, ite_eq_left hG]
  simp only [fullRowFeature, starProjection_fullFeatureSpan _ hG, ←map_sub, frobeniusCoordinates_norm_sq]
  rfl

theorem rowDistanceToSampleSq_nonneg {d n : ℕ} (w : Fin n → Fin d → ℝ) (x : Fin d → ℝ) :
    0 ≤ rowDistanceToSampleSq w x := by
  unfold rowDistanceToSampleSq
  split
  · exact frobInner_self_nonneg _
  · exact le_rfl

private theorem fullRowFeature_unitDir_norm_le {d : ℕ} (x : Fin d → ℝ) :
    ‖fullRowFeature (unitDir x)‖^2 ≤ 1 := by
  let v := fun _ : Fin 1 => unitDir x
  have he := congrFun (congrFun (gram_fullRowFeature v) 0) 0
  change inner ℝ (fullRowFeature (unitDir x)) (fullRowFeature (unitDir x)) =
    (unitDir x ⬝ᵥ unitDir x)^2 at he
  rw [← real_inner_self_eq_norm_sq, he]
  have h0 : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
  simp only [unitDir, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    ←mul_assoc, ←sq]
  by_cases hx : x ⬝ᵥ x = 0 <;> simp [hx, Real.sq_sqrt h0]

theorem rowDistanceToSampleSq_le_one {d n : ℕ} (w : Fin n → Fin d → ℝ) (x : Fin d → ℝ) :
    rowDistanceToSampleSq w x ≤ 1 := by
  by_cases hG : IsUnit (gramMatrix (unitRows w)).det
  · rw [rowDistanceToSampleSq_eq_geometric w x hG, ← Submodule.starProjection_orthogonal_val]
    exact (pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2).trans
      (fullRowFeature_unitDir_norm_le x)
  · rw [rowDistanceToSampleSq, ite_eq_right hG]; norm_num

private theorem rowSpan_removeNth {d n : ℕ} (v : Fin (n+1) → Fin d → ℝ) (i : Fin (n+1)) :
    omittedRowSpan (fun j => fullRowFeature (unitRows v j)) i =
      fullFeatureSpan (unitRows (i.removeNth v)) := by
  apply congrArg (Submodule.span ℝ)
  ext z
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq j.property
    exact ⟨k, by change fullRowFeature (unitDir (v (i.succAbove k))) = _; rw [hk]; rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨⟨i.succAbove j, Fin.succAbove_ne i j⟩,rfl⟩

/-- Geometric deletion equals the measurable base/test-row statistic whenever
the remaining angular rows are independent. -/
theorem fullRowDistanceSq_eq_rowDistanceToSampleSq {d n : ℕ} (v : Fin (n+1) → Fin d → ℝ)
    (i : Fin (n+1)) (hG : IsUnit (gramMatrix (unitRows (i.removeNth v))).det) :
    fullRowDistanceSq (unitRows v) i = rowDistanceToSampleSq (i.removeNth v) (v i) := by
  rw [rowDistanceToSampleSq_eq_geometric _ _ hG]
  simp only [fullRowDistanceSq, rowSpan_removeNth]
  rfl

private theorem independent_removeNth {d n : ℕ} (v : Fin (n+1) → Fin d → ℝ)
    (i : Fin (n+1)) (hG : IsUnit (gramMatrix (unitRows v)).det) :
    IsUnit (gramMatrix (unitRows (i.removeNth v))).det := by
  have hli : LinearIndependent ℝ (fun i => fullRowFeature (unitRows v i)) := by
    apply Matrix.linearIndependent_of_det_gram_ne_zero
    simpa only [gram_fullRowFeature] using hG.ne_zero
  have hs : LinearIndependent ℝ (fun j => fullRowFeature (unitRows (i.removeNth v) j)) :=
    hli.comp i.succAbove i.succAbove_right_injective
  simpa only [gram_fullRowFeature, isUnit_iff_ne_zero] using
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hs

private theorem norm_sub_starProjection_antitone {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {S T : Submodule ℝ F}
    (hST : S ≤ T) (x : F) : ‖x-T.starProjection x‖ ≤ ‖x-S.starProjection x‖ := by
  rw [Submodule.starProjection_minimal]
  have hb : BddBelow (Set.range (fun z : T => ‖x-(z:F)‖)) := ⟨0, fun _ ⟨z,hz⟩ => hz ▸ norm_nonneg _⟩
  exact ciInf_le hb (⟨S.starProjection x, hST (S.starProjection_apply_mem x)⟩ : T)

theorem rowDistanceToSampleSq_insert_le {d n : ℕ} (w : Fin n → Fin d → ℝ) (x y : Fin d → ℝ)
    (i : Fin (n+1)) : rowDistanceToSampleSq (i.insertNth y w) x ≤ rowDistanceToSampleSq w x := by
  let v : Fin (n+1) → Fin d → ℝ := i.insertNth y w
  by_cases hv : IsUnit (gramMatrix (unitRows v)).det
  · have hw : IsUnit (gramMatrix (unitRows w)).det := by
      simpa only [v, Fin.removeNth_insertNth] using independent_removeNth v i hv
    rw [rowDistanceToSampleSq_eq_geometric _ _ hv, rowDistanceToSampleSq_eq_geometric _ _ hw]
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply norm_sub_starProjection_antitone
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply Submodule.subset_span
    exact ⟨i.succAbove j, by change fullRowFeature (unitDir (v (i.succAbove j))) = _; rw [show v (i.succAbove j) = w j by simp [v]]; rfl⟩
  · simpa only [rowDistanceToSampleSq, show ¬ IsUnit (gramMatrix (unitRows (i.insertNth y w))).det from hv,
      Bool.false_eq_true, ite_false] using rowDistanceToSampleSq_nonneg w x

/-- Joint measurability in the base sample and the independent test row. -/
theorem measurable_rowDistanceToSampleSq {d n : ℕ} :
    Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin d → ℝ) => rowDistanceToSampleSq p.1 p.2) := by
  let W (p : (Fin n → Fin d → ℝ) × (Fin d → ℝ)) := unitRows p.1
  let X (p : (Fin n → Fin d → ℝ) × (Fin d → ℝ)) := vecMulVec (unitDir p.2) (unitDir p.2)
  have hw : Measurable W := Measurable.of_eval (fun i =>
    measurable_unitDir.comp ((measurable_pi_apply i).comp measurable_fst))
  have hx (a b : Fin d) : Measurable (fun p => X p a b) :=
    ((measurable_pi_apply a).comp (measurable_unitDir.comp measurable_snd)).fun_mul
      ((measurable_pi_apply b).comp (measurable_unitDir.comp measurable_snd))
  have hwij (i : Fin n) (j : Fin d) : Measurable (fun p => W p i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hw)
  have hinv (i j : Fin n) : Measurable (fun p => (gramMatrix (W p))⁻¹ i j) :=
    (OriginalEstimatesProof.measurable_gramMatrix_inv_entry d n i j).comp hw
  have hg : MeasurableSet {p | IsUnit (gramMatrix (W p)).det} := by
    simp only [isUnit_iff_ne_zero]
    exact (measurableSet_eq_fun ((OriginalEstimatesProof.continuous_gramMatrix d n).matrix_det.measurable.comp hw)
      measurable_const).compl
  have hproj (a b : Fin d) : Measurable (fun p => projPerp (W p) (X p) a b) := by
    simp only [projPerp_apply, Matrix.sub_apply, projS_apply, liftMap_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, constraintMap_apply, Matrix.mulVec, dotProduct]
    apply (hx a b).fun_sub
    apply Finset.measurable_fun_sum
    intro k _
    apply Measurable.fun_mul _ ((hwij k a).fun_mul (hwij k b))
    apply Finset.measurable_fun_sum
    intro l _
    apply (hinv k l).fun_mul
    apply Finset.measurable_fun_sum
    intro i _
    apply (hwij l i).fun_mul
    exact Finset.measurable_fun_sum _ (fun j _ => (hx i j).fun_mul (hwij l j))
  unfold rowDistanceToSampleSq
  apply Measurable.ite hg _ measurable_const
  simp only [frobInner_eq_sum]
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    (hproj i j).fun_mul (hproj i j)

/-- Almost-sure equality with the measurable leave-one-row function. -/
theorem ae_fullRowDistanceSq_eq {d n : ℕ} (hm : n+1 ≤ d*(d+1)/2) (i : Fin (n+1)) :
    ∀ᵐ v ∂gaussianSample d (n+1), fullRowDistanceSq (unitRows v) i =
      rowDistanceToSampleSq (i.removeNth v) (v i) := by
  filter_upwards [ae_unitRows_gram_isUnit hm] with v hv
  exact fullRowDistanceSq_eq_rowDistanceToSampleSq v i (independent_removeNth v i hv)

theorem aemeasurable_fullRowDistanceSq {d n : ℕ} (hm : n+1 ≤ d*(d+1)/2) (i : Fin (n+1)) :
    AEMeasurable (fun v => fullRowDistanceSq (unitRows v) i) (gaussianSample d (n+1)) := by
  have hw : Measurable (fun v : Fin (n+1) → Fin d → ℝ => i.removeNth v) :=
    Measurable.of_eval (fun j => measurable_pi_apply (i.succAbove j))
  exact (measurable_rowDistanceToSampleSq.comp (hw.prodMk (measurable_pi_apply i))).aemeasurable.congr
    ((ae_fullRowDistanceSq_eq hm i).mono fun _ hv => hv.symm)

end EllipsoidFitting.Graph.RemainingScaffold
