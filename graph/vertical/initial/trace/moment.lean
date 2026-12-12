import graph.vertical.initial.entry_count
import graph.trace.overlap
import graph.actual.collision
import graph.horizontal.initial_collision_decomposition
import graph.norm.weighted_tail
import graph.polynomial.matrix_norm_moments

/-!
# Moment

This module collects the following parts, each in its own section:

- `count`: Exact global Wick configurations for initial-collision trace moments
- `moment`: The actual initial forcing norm moment and its original coefficient L1
-/

/-! ## `count` -/

section

/-! # Exact global Wick configurations for initial-collision trace moments

Every copy keeps its original source, marked sector, injective source labels,
and original-color Wick pairing. Transposed copies swap their actual entry
endpoints, while the matrix trace uses a genuine cyclic outer boundary.
-/

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialWrapHermite
open HorizontalSpaceSupport OriginalEstimatesProof

abbrev TraceEndpoints (k d : ℕ) := Fin k → Fin d × Fin d

def CyclicTraceEndpoints {k d : ℕ} (e : TraceEndpoints k d) : Prop :=
  ∀ b,(e b).2=(e (nextIndex b)).1

def sourceEntryLeft {k d : ℕ} (flip : Fin k → Bool) (e : TraceEndpoints k d) (b : Fin k) : Fin d :=
  if flip b then (e b).2 else (e b).1

def sourceEntryRight {k d : ℕ} (flip : Fin k → Bool) (e : TraceEndpoints k d) (b : Fin k) : Fin d :=
  if flip b then (e b).1 else (e b).2

noncomputable def orientedInitialSum {d m : ℕ} (τ : FramedShape) (flip : Bool)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  if flip then (positiveInitialSum τ v).transpose else positiveInitialSum τ v

@[simp] theorem orientedInitialSum_entry {k d m : ℕ} (τ : Fin k → FramedShape)
    (flip : Fin k → Bool) (e : TraceEndpoints k d) (b : Fin k) (v : Fin m → Fin d → ℝ) :
    orientedInitialSum (τ b) (flip b) v (e b).1 (e b).2=
      positiveInitialSum (τ b) v (sourceEntryLeft flip e b) (sourceEntryRight flip e b) := by
  cases hf : flip b <;> simp only [orientedInitialSum,sourceEntryLeft,sourceEntryRight,hf,
    Bool.false_eq_true,ite_false,ite_true,Matrix.transpose_apply]

theorem orientedInitialSum_isPolyFn {d m : ℕ} (τ : FramedShape) (flip : Bool) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => orientedInitialSum τ flip v i j) := by
  cases flip <;> simp only [orientedInitialSum,Bool.false_eq_true,ite_false,ite_true,Matrix.transpose_apply]
  · exact positiveInitialSum_isPolyFn τ i j
  · exact positiveInitialSum_isPolyFn τ j i

/-- The actual cyclic entry trace, before any graph-specific expectation. -/
theorem matrixProduct_trace_eq_cyclic_entries {k d : ℕ} (A : Fin k → Mat d) (hk : 0< k) :
    (List.ofFn A).prod.trace=∑ e : TraceEndpoints k d,
      if CyclicTraceEndpoints e then ∏ b,A b (e b).1 (e b).2 else 0 := by
  classical
  have hexp (b : Fin k) : A b=∑ p : Fin d × Fin d,
      A b p.1 p.2 • Matrix.single p.1 p.2 (1 : ℝ) := by
    rw [Fintype.sum_prod_type]
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using Matrix.matrix_eq_sum_single (A b)
  have hword : List.ofFn A=List.ofFn (fun b => ∑ p : Fin d × Fin d,
      A b p.1 p.2 • Matrix.single p.1 p.2 (1 : ℝ)) := congrArg List.ofFn (funext hexp)
  rw [hword,matrixProduct_sum,Matrix.trace_sum]
  simp_rw [matrixProduct_smul,Matrix.trace_smul,matrixUnits_trace _ _ hk]
  simp only [CyclicTraceEndpoints,smul_eq_mul,mul_ite,mul_one,mul_zero]
  apply Finset.sum_congr
  · ext e;simp
  · intro e _
    by_cases he : ∀ b,(e b).2=(e (nextIndex b)).1 <;> simp only [he,ite_false]

abbrev RawInitialTraceData {k : ℕ} (τ : Fin k → FramedShape) (d m : ℕ) :=
  TraceEndpoints k d × (∀ b,InitialAssignment (τ b) d m)

def ValidInitialTraceData {k d m : ℕ} (τ : Fin k → FramedShape) (flip : Fin k → Bool)
    (p : RawInitialTraceData τ d m) : Prop :=
  CyclicTraceEndpoints p.1 ∧ ∀ b,ValidAssignment (τ b) (p.2 b)
    (sourceEntryLeft flip p.1 b) (sourceEntryRight flip p.1 b)

abbrev InitialTraceLabeling {k : ℕ} (τ : Fin k → FramedShape) (flip : Fin k → Bool) (d m : ℕ) :=
  {p : RawInitialTraceData τ d m // ValidInitialTraceData τ flip p}

abbrev InitialTracePairing {k d m : ℕ} (τ : Fin k → FramedShape) (flip : Fin k → Bool)
    (p : RawInitialTraceData τ d m) :=
  GlobalNumericPairing (productDegree τ (fun b => (p.2 b).2.2.2))
    (productCoordinate τ (fun b => (p.2 b).1) (fun b => (p.2 b).2.1)
      (fun b => (p.2 b).2.2.1) (sourceEntryLeft flip p.1) (sourceEntryRight flip p.1))

/-- A finite actual trace configuration: cyclic outer entries, one marked
literal source assignment per copy, and a global original-color pairing. -/
abbrev InitialTraceWickConfiguration {k : ℕ} (τ : Fin k → FramedShape)
    (flip : Fin k → Bool) (d m : ℕ) :=
  Σ p : InitialTraceLabeling τ flip d m,InitialTracePairing τ flip p.val

noncomputable def initialTraceMass {k : ℕ} (τ : Fin k → FramedShape)
    (flip : Fin k → Bool) (d m : ℕ) : ℝ :=
  (Nat.card (InitialTraceWickConfiguration τ flip d m) : ℝ)*
    (d : ℝ)⁻¹^(2*(∑ b,((τ b).squares+1)))

theorem initialTraceMass_nonneg {k : ℕ} (τ : Fin k → FramedShape)
    (flip : Fin k → Bool) (d m : ℕ) : 0 ≤ initialTraceMass τ flip d m := by
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)

/-- Exact cyclic trace moments are the finite count of genuine initial
configurations at their common Gaussian normalization. -/
theorem integral_orientedInitialSum_trace_eq_count {k d m : ℕ}
    (τ : Fin k → FramedShape) (hτ : ∀ b,ProperHorizontalShape (τ b))
    (flip : Fin k → Bool) (hk : 0< k) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b => orientedInitialSum (τ b) (flip b) v)).prod.trace
        ∂gaussianSample d m)=initialTraceMass τ flip d m := by
  classical
  let : Fintype (InitialTraceLabeling τ flip d m) := Fintype.ofFinite _
  have hentry (e : TraceEndpoints k d) :
      (∫ v : Fin m → Fin d → ℝ,
        (if CyclicTraceEndpoints e then
          ∏ b,orientedInitialSum (τ b) (flip b) v (e b).1 (e b).2 else 0)
        ∂gaussianSample d m)=
        ∑ x : (∀ b,InitialAssignment (τ b) d m),
          if ValidInitialTraceData τ flip (e,x) then
            (Nat.card (InitialTracePairing τ flip (e,x)) : ℝ)*
              (d : ℝ)⁻¹^(2*(∑ b,((τ b).squares+1))) else 0 := by
    by_cases he : CyclicTraceEndpoints e
    · simp only [orientedInitialSum_entry,ValidInitialTraceData,he,true_and,ite_true]
      rw [integral_product_positiveInitialSum_eq_count τ hτ
        (sourceEntryLeft flip e) (sourceEntryRight flip e)]
      apply Finset.sum_congr
      · ext x;simp
      · intro x _
        by_cases hx : ∀ b,ValidAssignment (τ b) (x b)
          (sourceEntryLeft flip e b) (sourceEntryRight flip e b)
        · simp only [hx,InitialTracePairing]
        · simp only [hx,ite_false]
    · simp only [ValidInitialTraceData,he,false_and,ite_false,
        integral_zero,Finset.sum_const_zero]
  simp_rw [matrixProduct_trace_eq_cyclic_entries _ hk]
  rw [integral_finsetSum]
  · simp_rw [hentry]
    have hs := (Fintype.sum_prod_type (fun p : RawInitialTraceData τ d m =>
      if ValidInitialTraceData τ flip p then (Nat.card (InitialTracePairing τ flip p) : ℝ)*
        (d : ℝ)⁻¹^(2*(∑ b,((τ b).squares+1))) else 0)).symm
    rw [hs]
    change (∑ p : RawInitialTraceData τ d m,
      if ValidInitialTraceData τ flip p then (Nat.card (InitialTracePairing τ flip p) : ℝ)*
        (d : ℝ)⁻¹^(2*(∑ b,((τ b).squares+1))) else 0)=_
    rw [←Finset.sum_filter]
    rw [Finset.sum_subtype _
      (p := fun p : RawInitialTraceData τ d m => ValidInitialTraceData τ flip p)
      (F := inferInstance) (by simp)]
    rw [←Finset.sum_mul]
    simp only [initialTraceMass,InitialTraceWickConfiguration,Nat.card_sigma,Nat.cast_sum]
  · intro e _
    by_cases he : CyclicTraceEndpoints e
    · simp only [ite_eq_left he]
      exact (IsPolyFn.prod Finset.univ (fun b _ => orientedInitialSum_isPolyFn _ _ _ _)).integrable
    · simp only [ite_eq_right he]
      exact (IsPolyFn.const (d := d) (m := m) 0).integrable

theorem product_initialAlternatingMatrix {d : ℕ} (C : Mat d) (r : ℕ) :
    (List.ofFn (fun b : Fin (2*r) => if ActualMixedCollision.alternatingFlip r b then C.transpose else C)).prod=
      (C*C.transpose)^r := by
  rw [List.ofFn_mul',List.prod_flatten,List.map_ofFn]
  have he (i : Fin r) :
      (List.ofFn (fun j : Fin 2 => if ActualMixedCollision.alternatingFlip r ⟨2*i.val+j.val,by omega⟩
        then C.transpose else C)).prod=C*C.transpose := by
    simp [List.ofFn_succ,ActualMixedCollision.alternatingFlip,Nat.add_mod]
  simp only [Function.comp_def,he,List.ofFn_const,List.prod_replicate]

/-- A single source's nonsymmetric CC* trace moment is already an exact
finite global Wick configuration count. -/
theorem integral_positiveInitialSum_CCstar_eq_count {d m r : ℕ}
    (τ : FramedShape) (hτ : ProperHorizontalShape τ) (hr : 0< r) :
    (∫ v : Fin m → Fin d → ℝ,
      ((positiveInitialSum τ v*(positiveInitialSum τ v).transpose)^r).trace
        ∂gaussianSample d m)=
      initialTraceMass (fun _ : Fin (2*r) => τ) (ActualMixedCollision.alternatingFlip r) d m := by
  have hh := integral_orientedInitialSum_trace_eq_count (d := d) (m := m)
    (fun _ : Fin (2*r) => τ) (fun _ => hτ) (ActualMixedCollision.alternatingFlip r) (by omega)
  simpa only [orientedInitialSum,product_initialAlternatingMatrix] using hh

end EllipsoidFitting.Graph.InitialWrapHermite

end

/-! ## `moment` -/

section

/-! # The actual initial forcing norm moment and its original coefficient L1

Each positive initial matrix is symmetric, before any source summation.
Consequently ordinary even trace cycles suffice, with no orientation change
in the rooted configuration. The original H coefficient product appears once
per copy, and its entire sum is exactly finiteCoefficientL1(H)^k.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.InitialWrapHermite
open HorizontalSpaceSupport HorizontalMPEvolution ProperRecursion Quantitative
open HorizontalChainMoments OriginalEstimatesProof WrapProductBridge FreshBoundaryPairContractions

/-- The five-sector sum is symmetric even for an individually oriented source.
The two h2/d sectors exchange, while all other retained terms are symmetric. -/
theorem positiveInitialSum_isSymm {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : (positiveInitialSum τ v).IsSymm := by
  change (positiveInitialSum τ v).transpose=positiveInitialSum τ v
  ext i j
  by_cases hij : i=j
  · subst j
    rfl
  simp only [Matrix.transpose_apply,positiveInitialSum,ite_eq_right hij,ite_eq_right (Ne.symm hij)]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  rw [sum_marked_terms,sum_marked_terms]
  have hp : boundaryPairMatch τ c j i ↔ boundaryPairMatch τ c i j := by
    unfold boundaryPairMatch
    exact or_comm
  have hi : interaction τ v a s c j i=interaction τ v a s c i j := by
    unfold interaction
    ring
  have hr : PairLinearization.pairRemainder d (v a j) (v a i)=
      PairLinearization.pairRemainder d (v a i) (v a j) := by
    unfold PairLinearization.pairRemainder
    ring
  simp only [hp,hi,hr,or_comm]

/-- Plain cyclic copies match the actual unflipped rooted-pattern interface. -/
theorem integral_positiveInitialSum_trace_eq_count {k d m : ℕ}
    (τ : Fin k → FramedShape) (hτ : ∀ b,ProperHorizontalShape (τ b)) (hk : 0< k) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b => positiveInitialSum (τ b) v)).prod.trace ∂gaussianSample d m)=
      initialTraceMass τ (fun _ => false) d m := by
  simpa only [orientedInitialSum,Bool.false_eq_true,ite_false] using
    integral_orientedInitialSum_trace_eq_count (d := d) (m := m) τ hτ (fun _ => false) hk

theorem horizontalPositiveInitialCollision_isSymm {d m : ℕ} (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : (horizontalPositiveInitialCollision H v).IsSymm := by
  change (horizontalPositiveInitialCollision H v).transpose=horizontalPositiveInitialCollision H v
  simp only [horizontalPositiveInitialCollision,Matrix.transpose_sum,Matrix.transpose_smul]
  apply Finset.sum_congr rfl
  intro τ _
  rw [(positiveInitialSum_isSymm τ v).eq]

theorem horizontalPositiveInitialCollision_isPolyFn {d m : ℕ} (H : FramedCombination) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => horizontalPositiveInitialCollision H v i j) := by
  simp only [horizontalPositiveInitialCollision,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum H.support (fun τ _ => (positiveInitialSum_isPolyFn τ i j).smul (H τ))

private theorem horizontalPositiveInitialCollision_eq_supported_sum {d m : ℕ}
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    horizontalPositiveInitialCollision H v=∑ τ : H.support,H τ.val • positiveInitialSum τ.val v := by
  exact (Finset.sum_coe_sort H.support (fun τ => H τ • positiveInitialSum τ v)).symm

/-- Exact signed expansion into the actual finite global Wick counts. -/
theorem integral_horizontalPositiveInitialCollision_trace_pow_eq_count {d m k : ℕ}
    (H : FramedCombination) (hH : H∈horizontalSpace) (hk : 0< k) :
    (∫ v : Fin m → Fin d → ℝ,(horizontalPositiveInitialCollision H v^k).trace
      ∂gaussianSample d m)=
      ∑ word : Fin k → H.support,(∏ b,H (word b).val)*
        initialTraceMass (fun b => (word b).val) (fun _ => false) d m := by
  simp_rw [horizontalPositiveInitialCollision_eq_supported_sum]
  rw [integral_finite_sum_trace_pow_eq_words (fun τ : H.support => H τ.val)
    (fun τ v => positiveInitialSum τ.val v) (fun τ => positiveInitialSum_isPolyFn τ.val) k]
  apply Finset.sum_congr rfl
  intro word _
  rw [integral_positiveInitialSum_trace_eq_count _
    (fun b => horizontalSpace_support hH _ (word b).property) hk]

/-- The actual spectral-norm moment is bounded by its literal positive count,
with exactly the original absolute H coefficient product per copy. -/
theorem integral_horizontalPositiveInitialCollision_norm_even_le_count {d m q : ℕ}
    (H : FramedCombination) (hH : H∈horizontalSpace) (hq : 0< q) :
    (∫ v : Fin m → Fin d → ℝ,‖horizontalPositiveInitialCollision H v‖^(2*q)
      ∂gaussianSample d m) ≤
      ∑ word : Fin (2*q) → H.support,(∏ b,|H (word b).val|)*
        initialTraceMass (fun b => (word b).val) (fun _ => false) d m := by
  have htrace : Integrable (fun v : Fin m → Fin d → ℝ =>
      (horizontalPositiveInitialCollision H v^(2*q)).trace) (gaussianSample d m) :=
    (IsPolyFn.trace_pow (horizontalPositiveInitialCollision_isPolyFn (d := d) (m := m) H) (2*q)).integrable
  have hnorm := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun v : Fin m → Fin d → ℝ => pow_nonneg
      (norm_nonneg (horizontalPositiveInitialCollision H v)) (2*q))) htrace
    (Filter.Eventually.of_forall (fun v => norm_even_le_symmetric_trace
      (horizontalPositiveInitialCollision_isSymm H v) hq))
  apply hnorm.trans
  rw [integral_horizontalPositiveInitialCollision_trace_pow_eq_count H hH (by omega)]
  apply Finset.sum_le_sum
  intro word _
  apply mul_le_mul_of_nonneg_right _ (initialTraceMass_nonneg _ _ _ _)
  exact (le_abs_self _).trans_eq (Finset.abs_prod _ _)

/-- A genuine finite maximum of the normalized configuration counts. It is
zero for an empty source support and introduces no enumeration multiplicity. -/
noncomputable def initialSourceTraceEnvelope (H : FramedCombination) (k d m : ℕ) : ℝ :=
  (insert 0 ((Finset.univ : Finset (Fin k → H.support)).image (fun word =>
    initialTraceMass (fun b => (word b).val) (fun _ => false) d m))).sup'
      (Finset.insert_nonempty _ _) id

theorem initialTraceMass_le_sourceEnvelope {d m k : ℕ} (H : FramedCombination)
    (word : Fin k → H.support) :
    initialTraceMass (fun b => (word b).val) (fun _ => false) d m ≤ initialSourceTraceEnvelope H k d m := by
  apply Finset.le_sup' id
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨word,Finset.mem_univ _,rfl⟩)

/-- The entire coefficient cost is paid exactly once per original source
copy: L1(H)^(2q), times the actual maximum configuration mass. -/
theorem integral_horizontalPositiveInitialCollision_norm_even_le_L1_envelope {d m q : ℕ}
    (H : FramedCombination) (hH : H∈horizontalSpace) (hq : 0< q) :
    (∫ v : Fin m → Fin d → ℝ,‖horizontalPositiveInitialCollision H v‖^(2*q)
      ∂gaussianSample d m) ≤
      (finiteCoefficientL1 H)^(2*q)*initialSourceTraceEnvelope H (2*q) d m := by
  apply (integral_horizontalPositiveInitialCollision_norm_even_le_count H hH hq).trans
  calc
    _ ≤ ∑ word : Fin (2*q) → H.support,(∏ b,|H (word b).val|)*initialSourceTraceEnvelope H (2*q) d m := by
      apply Finset.sum_le_sum
      intro word _
      exact mul_le_mul_of_nonneg_left (initialTraceMass_le_sourceEnvelope H word)
        (Finset.prod_nonneg (fun b _ => abs_nonneg _))
    _ = _ := by
      rw [←Finset.sum_mul]
      congr 1
      calc
        _ = ∏ _b : Fin (2*q),∑ τ : H.support,|H τ.val| :=
          (Fintype.prod_sum (fun (_b : Fin (2*q)) (τ : H.support) => |H τ.val|)).symm
        _ = _ := by
          rw [show (∑ τ : H.support,|H τ.val|)=finiteCoefficientL1 H from
            Finset.sum_coe_sort H.support (fun τ => |H τ|)]
          simp

end EllipsoidFitting.Graph.InitialWrapHermite

end
