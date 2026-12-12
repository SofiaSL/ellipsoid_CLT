import graph.exact_horizontal_chain_labels
import graph.horizontal.join
import graph.actual.copy_support_excess
import graph.horizontal.interval_labels

/-!
# Interval kernel

This module collects the following parts, each in its own section:

- `pair_chain_atoms`: Actual source/chain atoms retain all original graph factors
- `factor_trace_regrouping`: Literal original-label trace regrouping with compensated groups
- `factor_concatenation`: Literal ordered concatenation of original factor-label words
- `interval_kernel`: Original trace kernels construct the actual interval labeling
-/

/-! ## `pair_chain_atoms` -/

section

/-!
# Actual source/chain atoms retain all original graph factors

The source and the injectively labeled positive tail are represented exactly
by their individual original labels.  The only conditions are the actual
tail kernel and the literal intermediate matrix-index equality.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape HorizontalChainGeometry HorizontalChainMoments
  HorizontalChainLabelsExact OriginalEstimatesProof

abbrev SourceTailLabels {n : ℕ} (σ : FramedShape)
    (τ : Fin (n+1) → FramedShape) (d m : ℕ) :=
  GraphLabels σ.toShape d m × FactorLabels (d := d) (m := m) τ

def SourceTailCompatible {n d m : ℕ} {σ : FramedShape}
    (τ : Fin (n+1) → FramedShape) (L : SourceTailLabels σ τ d m) : Prop :=
  HasChainKernel τ L.2 ∧ (L.1).2 σ.toShape.right=(L.2 0).2 (τ 0).toShape.left

noncomputable def sourceTailLabelingEquiv {n d m : ℕ} (σ : FramedShape)
    (τ : Fin (n+1) → FramedShape) :
    PairLabeling σ (chain (List.ofFn τ)) d m ≃
      {L : SourceTailLabels σ τ d m // SourceTailCompatible τ L} where
  toFun L := ⟨((L.leftSquare,L.leftCircle),
    restrictChainLabels τ (L.rightSquare,L.rightCircle)),
      restrict_hasChainKernel τ _,
      L.glue.trans (congrArg L.rightCircle (actual_zero_left n τ)).symm⟩
  invFun L := {
    leftSquare := L.val.1.1
    rightSquare := (descendFactorLabels τ L.val.2 L.property.1).1
    leftCircle := L.val.1.2
    rightCircle := (descendFactorLabels τ L.val.2 L.property.1).2
    glue := by
      have hT := restrict_descendFactorLabels τ L.val.2 L.property.1
      calc
        _ = (L.val.2 0).2 (τ 0).toShape.left := L.property.2
        _ = (restrictChainLabels τ (descendFactorLabels τ L.val.2 L.property.1) 0).2
            (τ 0).toShape.left := (congrArg (fun F => (F 0).2 (τ 0).toShape.left) hT).symm
        _ = _ := congrArg (descendFactorLabels τ L.val.2 L.property.1).2
          (actual_zero_left n τ) }
  left_inv L := by
    have hT := (chainFactorLabelingEquiv τ).left_inv (L.rightSquare,L.rightCircle)
    apply PairLabeling.ext
    · rfl
    · exact congrArg Prod.fst hT
    · rfl
    · exact congrArg Prod.snd hT
  right_inv L := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact restrict_descendFactorLabels τ L.val.2 L.property.1

noncomputable def PairLabeling.atom {σ ρ : FramedShape} {d m : ℕ}
    (L : PairLabeling σ ρ d m) (v : Fin m → Fin d → ℝ) : Mat d :=
  L.weight v • Matrix.single (L.leftCircle σ.toShape.left)
    (L.rightCircle ρ.toShape.right) 1

/-- The collided atom is still the exact product of the source atom and
all individual tail atoms. No globally injective source/tail join is used. -/
theorem PairLabeling.atom_eq_original_product {n d m : ℕ} {σ : FramedShape}
    (τ : Fin (n+1) → FramedShape)
    (L : PairLabeling σ (chain (List.ofFn τ)) d m)
    (v : Fin m → Fin d → ℝ) :
    L.atom v=graphAtom σ.toShape (L.leftSquare,L.leftCircle) v *
      (List.ofFn (fun i => graphAtom (τ i).toShape
        (restrictChainLabels τ (L.rightSquare,L.rightCircle) i) v)).prod := by
  rw [← graphAtom_chain_eq]
  simp only [PairLabeling.atom,graphAtom,PairLabeling.weight,smul_mul_smul_comm]
  rw [L.glue,Matrix.single_mul_single_same]
  simp only [mul_one]

/-- A sector may retain any actual pair-label condition. Its complete atom
sum reindexes exactly by compatible individual original labels. -/
theorem sum_pairChain_atoms_eq_original_labels {n d m : ℕ} (σ : FramedShape)
    (τ : Fin (n+1) → FramedShape)
    (sector : PairLabeling σ (chain (List.ofFn τ)) d m → Prop)
    (v : Fin m → Fin d → ℝ) :
    (∑ L : PairLabeling σ (chain (List.ofFn τ)) d m,
      if sector L then L.atom v else 0)=
    ∑ R : {R : SourceTailLabels σ τ d m // SourceTailCompatible τ R},
      if sector ((sourceTailLabelingEquiv σ τ).symm R) then
        graphAtom σ.toShape R.val.1 v *
          (List.ofFn (fun i => graphAtom (τ i).toShape (R.val.2 i) v)).prod else 0 := by
  apply Fintype.sum_equiv (sourceTailLabelingEquiv σ τ)
  intro L
  rw [Equiv.symm_apply_apply]
  change (if sector L then L.atom v else 0)=
    if sector L then graphAtom σ.toShape (L.leftSquare,L.leftCircle) v *
      (List.ofFn (fun i => graphAtom (τ i).toShape
        (restrictChainLabels τ (L.rightSquare,L.rightCircle) i) v)).prod else 0
  rw [L.atom_eq_original_product τ v]

end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `factor_trace_regrouping` -/

section

/-!
# Literal original-label trace regrouping with compensated groups

An arbitrary scalar attached to a complete original labeling can be retained
while eliminating intermediate matrix indices. This includes products of
centered matched pairs and uncentered tail factors; centering is applied only
to the explicitly marked original groups.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open HorizontalChainMoments

abbrev OriginalFactorLabels {k : ℕ} (τ : Fin k → BipartiteShape) (d m : ℕ) :=
  ∀ i, GraphLabels (τ i) d m

def TraceOccurrenceLabeling.originalFactorLabels {k d m : ℕ}
    {τ : Fin k → BipartiteShape} (l : TraceOccurrenceLabeling τ d m) :
    OriginalFactorLabels τ d m :=
  fun i => (⟨fun a => l.square ⟨i,a⟩,l.square_injective i⟩,
    ⟨fun b => l.circle ⟨i,b⟩,l.circle_injective i⟩)

/-- The scalar may depend jointly on all original labels. Every cyclic
boundary equality is imposed by actual multiplication of the matrix units. -/
theorem trace_sum_original_units {k d m : ℕ} (τ : Fin k → BipartiteShape)
    (Φ : OriginalFactorLabels τ d m → ℝ) (hk : 0 < k) :
    (∑ L : OriginalFactorLabels τ d m,
      Φ L • (List.ofFn (fun i => Matrix.single
        ((L i).2 (τ i).left) ((L i).2 (τ i).right) (1 : ℝ))).prod).trace=
      ∑ l : TraceOccurrenceLabeling τ d m,Φ l.originalFactorLabels := by
  classical
  calc
    _ = ∑ L : OriginalFactorLabels τ d m,
        if traceFactorCondition τ L then Φ L else 0 := by
      rw [Matrix.trace_sum]
      simp_rw [Matrix.trace_smul,matrixUnits_trace _ _ hk]
      simp only [smul_eq_mul,mul_ite,mul_one,mul_zero,traceFactorCondition]
      apply Finset.sum_congr rfl
      intro L _
      by_cases hb : traceFactorCondition τ L
      · have hb' : ∀ i,(L i).2 (τ i).right=(L (nextIndex i)).2 (τ (nextIndex i)).left := hb
        simp only [hb']
      · have hb' : ¬∀ i,(L i).2 (τ i).right=(L (nextIndex i)).2 (τ (nextIndex i)).left := hb
        simp only [hb',ite_false]
    _ = ∑ L : TraceFactorLabeling τ d m,Φ L.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter (traceFactorCondition τ))
        (p := traceFactorCondition τ)
        (by intro L; simp only [Finset.mem_filter,Finset.mem_univ,true_and]) Φ
    _ = _ := by
      apply Fintype.sum_equiv (traceFactorOccurrenceEquiv τ d m)
      intro L
      rfl

/-- Original group weights before imposing the trace boundary. -/
noncomputable def originalCopyWeight {k d m : ℕ} {τ : Fin k → BipartiteShape}
    (L : OriginalFactorLabels τ d m) {C : Type*} (copy : Fin k → C) (r : C)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  ∏ i,if copy i=r then (τ i).labelingWeight v (L i).1 (L i).2 else 1

noncomputable def originalPartiallyCenteredProduct {k d m : ℕ}
    {τ : Fin k → BipartiteShape} (L : OriginalFactorLabels τ d m)
    {C : Type*} [Fintype C] (copy : Fin k → C) (marked : Finset C)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  (∏ r ∈ marked,(originalCopyWeight L copy r v-
    ∫ w : Fin m → Fin d → ℝ,originalCopyWeight L copy r w ∂gaussianSample d m)) *
  (∏ r ∈ (Finset.univ : Finset C) \ marked,originalCopyWeight L copy r v)

theorem TraceOccurrenceLabeling.originalCopyWeight_eq {k d m : ℕ}
    {τ : Fin k → BipartiteShape} (l : TraceOccurrenceLabeling τ d m)
    {C : Type*} (copy : Fin k → C) (r : C) (v : Fin m → Fin d → ℝ) :
    originalCopyWeight l.originalFactorLabels copy r v=l.copyWeight copy r v := by
  rw [l.copyWeight_eq_factorProduct]
  rfl

theorem TraceOccurrenceLabeling.originalPartiallyCenteredProduct_eq {k d m : ℕ}
    {τ : Fin k → BipartiteShape} (l : TraceOccurrenceLabeling τ d m)
    {C : Type*} [Fintype C] (copy : Fin k → C) (marked : Finset C)
    (v : Fin m → Fin d → ℝ) :
    originalPartiallyCenteredProduct l.originalFactorLabels copy marked v=
      l.partiallyCenteredCopyProduct copy marked v := by
  simp only [originalPartiallyCenteredProduct,TraceOccurrenceLabeling.originalCopyWeight_eq,
    TraceOccurrenceLabeling.partiallyCenteredCopyProduct]

/-- Exact deterministic matrix-unit trace regrouping for compensated
original pair groups while every unmarked original tail remains random. -/
theorem trace_sum_original_partially_centered_units {k d m : ℕ}
    (τ : Fin k → BipartiteShape) {C : Type*} [Fintype C]
    (copy : Fin k → C) (marked : Finset C) (hk : 0 < k)
    (v : Fin m → Fin d → ℝ) :
    (∑ L : OriginalFactorLabels τ d m,
      originalPartiallyCenteredProduct L copy marked v •
        (List.ofFn (fun i => Matrix.single
          ((L i).2 (τ i).left) ((L i).2 (τ i).right) (1 : ℝ))).prod).trace=
      ∑ l : TraceOccurrenceLabeling τ d m,l.partiallyCenteredCopyProduct copy marked v := by
  rw [trace_sum_original_units τ _ hk]
  simp only [TraceOccurrenceLabeling.originalPartiallyCenteredProduct_eq]

/-- The resulting integral is the actual surviving marked-group Wick sum,
with the original coordinate powers and injective class multiplicities. -/
theorem integral_trace_sum_original_partially_centered_units {k d m : ℕ}
    (τ : Fin k → BipartiteShape) {C : Type*} [Fintype C]
    (copy : Fin k → C) (marked : Finset C) (hk : 0 < k) :
    (∫ v : Fin m → Fin d → ℝ,
      (∑ L : OriginalFactorLabels τ d m,
        originalPartiallyCenteredProduct L copy marked v •
          (List.ofFn (fun i => Matrix.single
            ((L i).2 (τ i).left) ((L i).2 (τ i).right) (1 : ℝ))).prod).trace
      ∂gaussianSample d m)=
      ∑ p : TraceOverlapPattern τ,partiallyCenteredOverlapWeight d m copy marked p := by
  simp_rw [trace_sum_original_partially_centered_units τ copy marked hk]
  exact integral_sum_traceOccurrenceLabeling_partiallyCenteredCopyProduct τ d m copy marked

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `factor_concatenation` -/

section

/-!
# Literal ordered concatenation of original factor-label words

The word lengths may differ.  Concatenation preserves the complete joint
scalar and original-label filters, and keeps the noncommutative matrix order.
It applies successively to a prefix, the source, the first factor and the tail,
and then to the residual copies themselves.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open HorizontalChainMoments

noncomputable def appendOriginalLabels {a b d m : ℕ}
    (τ : Fin a → BipartiteShape) (σ : Fin b → BipartiteShape)
    (L : OriginalFactorLabels τ d m) (R : OriginalFactorLabels σ d m) :
    OriginalFactorLabels (Fin.append τ σ) d m :=
  Fin.addCases (fun i => by simpa using L i) (fun j => by simpa using R j)

noncomputable def appendOriginalLabelEquiv {a b d m : ℕ}
    (τ : Fin a → BipartiteShape) (σ : Fin b → BipartiteShape) :
    OriginalFactorLabels τ d m × OriginalFactorLabels σ d m ≃
      OriginalFactorLabels (Fin.append τ σ) d m where
  toFun L := appendOriginalLabels τ σ L.1 L.2
  invFun L := (fun i => by simpa using L (Fin.castAdd b i),
    fun j => by simpa using L (Fin.natAdd a j))
  left_inv L := by
    apply Prod.ext <;> funext i <;> simp [appendOriginalLabels]
  right_inv L := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [appendOriginalLabels]

private theorem appendOriginalLabels_packed_left {a b d m : ℕ}
    (τ : Fin a → BipartiteShape) (σ : Fin b → BipartiteShape)
    (L : OriginalFactorLabels τ d m) (R : OriginalFactorLabels σ d m) (i : Fin a) :
    (⟨Fin.append τ σ (Fin.castAdd b i),appendOriginalLabels τ σ L R (Fin.castAdd b i)⟩ :
      Σ ρ : BipartiteShape,GraphLabels ρ d m)=⟨τ i,L i⟩ := by
  refine Sigma.ext (by simp) ?_
  simp only [appendOriginalLabels,Fin.addCases_left]
  exact cast_heq _ _

private theorem appendOriginalLabels_packed_right {a b d m : ℕ}
    (τ : Fin a → BipartiteShape) (σ : Fin b → BipartiteShape)
    (L : OriginalFactorLabels τ d m) (R : OriginalFactorLabels σ d m) (i : Fin b) :
    (⟨Fin.append τ σ (Fin.natAdd a i),appendOriginalLabels τ σ L R (Fin.natAdd a i)⟩ :
      Σ ρ : BipartiteShape,GraphLabels ρ d m)=⟨σ i,R i⟩ := by
  refine Sigma.ext (by simp) ?_
  simp only [appendOriginalLabels,Fin.addCases_right]
  exact cast_heq _ _

noncomputable def originalUnitWord {K d m : ℕ} (τ : Fin K → BipartiteShape)
    (L : OriginalFactorLabels τ d m) : Mat d :=
  (List.ofFn (fun i => Matrix.single ((L i).2 (τ i).left)
    ((L i).2 (τ i).right) (1 : ℝ))).prod

noncomputable def originalAtomWord {K d m : ℕ} (τ : Fin K → BipartiteShape)
    (L : OriginalFactorLabels τ d m) (v : Fin m → Fin d → ℝ) : Mat d :=
  (List.ofFn (fun i => graphAtom (τ i) (L i) v)).prod

/-- Matrix-unit words concatenate in the actual original order. -/
theorem originalUnitWord_append {a b d m : ℕ}
    (τ : Fin a → BipartiteShape) (σ : Fin b → BipartiteShape)
    (L : OriginalFactorLabels τ d m) (R : OriginalFactorLabels σ d m) :
    originalUnitWord (Fin.append τ σ) (appendOriginalLabels τ σ L R)=
      originalUnitWord τ L*originalUnitWord σ R := by
  unfold originalUnitWord
  rw [List.ofFn_add,List.prod_append]
  congr 1
  · congr 1
    apply congrArg List.ofFn
    funext i
    exact congrArg (fun P : Σ ρ : BipartiteShape,GraphLabels ρ d m =>
      Matrix.single (P.2.2 P.1.left) (P.2.2 P.1.right) (1 : ℝ))
        (appendOriginalLabels_packed_left τ σ L R i)
  · congr 1
    apply congrArg List.ofFn
    funext i
    exact congrArg (fun P : Σ ρ : BipartiteShape,GraphLabels ρ d m =>
      Matrix.single (P.2.2 P.1.left) (P.2.2 P.1.right) (1 : ℝ))
        (appendOriginalLabels_packed_right τ σ L R i)

/-- Original graph atoms concatenate in exactly the same order. -/
theorem originalAtomWord_append {a b d m : ℕ}
    (τ : Fin a → BipartiteShape) (σ : Fin b → BipartiteShape)
    (L : OriginalFactorLabels τ d m) (R : OriginalFactorLabels σ d m)
    (v : Fin m → Fin d → ℝ) :
    originalAtomWord (Fin.append τ σ) (appendOriginalLabels τ σ L R) v=
      originalAtomWord τ L v*originalAtomWord σ R v := by
  unfold originalAtomWord
  rw [List.ofFn_add,List.prod_append]
  congr 1
  · congr 1
    apply congrArg List.ofFn
    funext i
    exact congrArg (fun P : Σ ρ : BipartiteShape,GraphLabels ρ d m => graphAtom P.1 P.2 v)
      (appendOriginalLabels_packed_left τ σ L R i)
  · congr 1
    apply congrArg List.ofFn
    funext i
    exact congrArg (fun P : Σ ρ : BipartiteShape,GraphLabels ρ d m => graphAtom P.1 P.2 v)
      (appendOriginalLabels_packed_right τ σ L R i)

/-- A complete joint coefficient or local sector filter is transported,
without factorization assumptions, to the single concatenated original word. -/
theorem sum_original_unit_words_append {a b d m : ℕ}
    (τ : Fin a → BipartiteShape) (σ : Fin b → BipartiteShape)
    (Φ : OriginalFactorLabels τ d m → OriginalFactorLabels σ d m → ℝ) :
    (∑ L : OriginalFactorLabels τ d m,∑ R : OriginalFactorLabels σ d m,
      Φ L R • (originalUnitWord τ L*originalUnitWord σ R))=
    ∑ U : OriginalFactorLabels (Fin.append τ σ) d m,
      Φ ((appendOriginalLabelEquiv τ σ).symm U).1
        ((appendOriginalLabelEquiv τ σ).symm U).2 •
          originalUnitWord (Fin.append τ σ) U := by
  rw [← Fintype.sum_prod_type (f := fun P :
    OriginalFactorLabels τ d m × OriginalFactorLabels σ d m =>
      Φ P.1 P.2 • (originalUnitWord τ P.1*originalUnitWord σ P.2))]
  apply Fintype.sum_equiv (appendOriginalLabelEquiv τ σ)
  intro P
  rw [Equiv.symm_apply_apply]
  change Φ P.1 P.2 • (originalUnitWord τ P.1*originalUnitWord σ P.2)=
    Φ P.1 P.2 • originalUnitWord (Fin.append τ σ) (appendOriginalLabels τ σ P.1 P.2)
  rw [originalUnitWord_append]

/-- Exact regrouping of two heterogeneous original-label blocks into the
single original occurrence word. This retains an arbitrary joint scalar. -/
theorem trace_sum_original_unit_words_append {a b d m : ℕ}
    (τ : Fin a → BipartiteShape) (σ : Fin b → BipartiteShape)
    (Φ : OriginalFactorLabels τ d m → OriginalFactorLabels σ d m → ℝ)
    (h : 0 < a+b) :
    (∑ L : OriginalFactorLabels τ d m,∑ R : OriginalFactorLabels σ d m,
      Φ L R • (originalUnitWord τ L*originalUnitWord σ R)).trace=
    ∑ l : TraceOccurrenceLabeling (Fin.append τ σ) d m,
      Φ ((appendOriginalLabelEquiv τ σ).symm l.originalFactorLabels).1
        ((appendOriginalLabelEquiv τ σ).symm l.originalFactorLabels).2 := by
  rw [sum_original_unit_words_append]
  exact trace_sum_original_units _ _ h

/-- No compatibility or noncollision is imposed on unrelated prefix labels. -/
theorem matrixWord_eq_original_atom_sum {a d m : ℕ}
    (f : Quantitative.DerivationTree →₀ ℝ) (word : Fin a → f.support)
    (v : Fin m → Fin d → ℝ) :
    TraceWords.matrixWord v f word=
      ∑ L : OriginalFactorLabels (fun i => (Cactus.encode (word i).val).toShape) d m,
        originalAtomWord _ L v := by
  unfold TraceWords.matrixWord originalAtomWord
  simp_rw [graph_matrix_eq_sum_units]
  exact matrixProduct_sum _ _

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `interval_kernel` -/

section

/-!
# Original trace kernels construct the actual interval labeling

The tail condition is a literal restriction of the original overlap pattern.
It is equivalent to the actual chain-label kernel, so descent constructs the
injective tail labels and the source/tail glue. No separate interval-labeling
witness is assumed.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.HorizontalInterval

open BipartiteShape FramedShape HorizontalJoin HorizontalChainGeometry
  HorizontalChainMoments HorizontalChainLabelsExact

variable {K d m : ℕ} (ts : Fin K → Quantitative.DerivationTree)
  (l : TraceOccurrenceLabeling (fun i => (Cactus.encode (ts i)).toShape) d m)
  (start n : ℕ) (hend : start+n+1 < K)

def originalTailLabels : FactorLabels (d := d) (m := m) (tailShapes ts start n hend) :=
  fun i => (⟨fun a => l.square ⟨tailBlock start n hend i,a⟩,
      l.square_injective (tailBlock start n hend i)⟩,
    ⟨fun b => l.circle ⟨tailBlock start n hend i,b⟩,
      l.circle_injective (tailBlock start n hend i)⟩)

/-- The predicate depends only on original vertex equalities, and includes
both required chain glues and every forbidden extra tail collision. -/
def OriginalTailKernel
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape)) : Prop :=
  (∀ a b : SquareOccurrence (fun i => (tailShapes ts start n hend i).toShape),
    p.square.r ⟨tailBlock start n hend a.1,a.2⟩ ⟨tailBlock start n hend b.1,b.2⟩ ↔
      squarePlacement n (tailShapes ts start n hend) a=
        squarePlacement n (tailShapes ts start n hend) b) ∧
  (∀ a b : CircleOccurrence (fun i => (tailShapes ts start n hend i).toShape),
    p.circle.r ⟨tailBlock start n hend a.1,a.2⟩ ⟨tailBlock start n hend b.1,b.2⟩ ↔
      circlePlacement n (tailShapes ts start n hend) a=
        circlePlacement n (tailShapes ts start n hend) b)

theorem originalTailLabels_kernel_iff :
    HasChainKernel (tailShapes ts start n hend) (originalTailLabels ts l start n hend) ↔
      OriginalTailKernel ts start n hend l.pattern := Iff.rfl

/-- Exact descent of the tail labels, including the actual intermediate
matrix index of the source/tail product. -/
noncomputable def IntervalLabeling.of_originalTailKernel
    (h : OriginalTailKernel ts start n hend l.pattern) :
    IntervalLabeling ts l start n hend := by
  let T := descendFactorLabels (tailShapes ts start n hend)
    (originalTailLabels ts l start n hend)
    ((originalTailLabels_kernel_iff ts l start n hend).mpr h)
  have hT : restrictChainLabels (tailShapes ts start n hend) T=
      originalTailLabels ts l start n hend :=
    restrict_descendFactorLabels (tailShapes ts start n hend)
      (originalTailLabels ts l start n hend)
      ((originalTailLabels_kernel_iff ts l start n hend).mpr h)
  have hs (i : Fin (n+1)) (a : Fin (tailShapes ts start n hend i).toShape.squares) :
      chainSquareLabels (n+1) (tailShapes ts start n hend) T.1 i a=
        l.square ⟨tailBlock start n hend i,a⟩ := by
    exact congrArg (fun F => (F i).1 a) hT
  have hc (i : Fin (n+1)) (b : Fin (tailShapes ts start n hend i).toShape.circles) :
      chainCircleLabels (n+1) (tailShapes ts start n hend) T.2 i b=
        l.circle ⟨tailBlock start n hend i,b⟩ := by
    exact congrArg (fun F => (F i).2 b) hT
  refine {
    labels := {
      leftSquare := ⟨fun a => l.square ⟨sourceBlock start n hend,a⟩,
        l.square_injective (sourceBlock start n hend)⟩
      rightSquare := T.1
      leftCircle := ⟨fun b => l.circle ⟨sourceBlock start n hend,b⟩,
        l.circle_injective (sourceBlock start n hend)⟩
      rightCircle := T.2
      glue := ?_ }
    sourceSquare := fun _ => rfl
    sourceCircle := fun _ => rfl
    tailSquare := hs
    tailCircle := hc }
  have hn : nextIndex (sourceBlock start n hend)=firstBlock start n hend := by
    apply Fin.ext
    change (start+1)%K=start+1
    exact Nat.mod_eq_of_lt (by omega)
  calc
    _ = l.circle ⟨firstBlock start n hend,
        (Cactus.encode (ts (firstBlock start n hend))).toShape.left⟩ := by
      exact (l.trace_boundary (sourceBlock start n hend)).trans
        (congrArg (fun i : Fin K => l.circle ⟨i,(Cactus.encode (ts i)).toShape.left⟩) hn)
    _ = chainCircleLabels (n+1) (tailShapes ts start n hend) T.2 0
        (tailShapes ts start n hend 0).toShape.left := (hc 0 _).symm
    _ = _ := congrArg T.2 (actual_zero_left n (tailShapes ts start n hend))

/-- Conversely the literal restrictions of any actual product labeling
force precisely this original-word sector predicate. -/
theorem IntervalLabeling.originalTailKernel
    (L : IntervalLabeling ts l start n hend) :
    OriginalTailKernel ts start n hend l.pattern := by
  constructor
  · intro a b
    change l.square ⟨tailBlock start n hend a.1,a.2⟩=
      l.square ⟨tailBlock start n hend b.1,b.2⟩ ↔ _
    rw [← L.tailSquare a.1 a.2,← L.tailSquare b.1 b.2]
    exact L.labels.rightSquare.injective.eq_iff
  · intro a b
    change l.circle ⟨tailBlock start n hend a.1,a.2⟩=
      l.circle ⟨tailBlock start n hend b.1,b.2⟩ ↔ _
    rw [← L.tailCircle a.1 a.2,← L.tailCircle b.1 b.2]
    exact L.labels.rightCircle.injective.eq_iff

/-- Once the original occurrence labels are fixed, there is exactly one
actual pair-labeling witness for a compatible tail kernel. -/
theorem IntervalLabeling.eq_of_original_labels
    (L R : IntervalLabeling ts l start n hend) : L=R := by
  have hlabels : L.labels=R.labels := by
    apply PairLabeling.ext
    · apply Function.Embedding.ext
      intro a
      exact (L.sourceSquare a).trans (R.sourceSquare a).symm
    · apply Function.Embedding.ext
      intro a
      obtain ⟨i,b,rfl⟩ := actual_square_cover (n+1) (tailShapes ts start n hend) a
      exact (L.tailSquare i b).trans (R.tailSquare i b).symm
    · apply Function.Embedding.ext
      intro b
      exact (L.sourceCircle b).trans (R.sourceCircle b).symm
    · apply Function.Embedding.ext
      intro b
      obtain ⟨i,c,rfl⟩ := actual_circle_cover (n+1) (tailShapes ts start n hend) (by omega) b
      exact (L.tailCircle i c).trans (R.tailCircle i c).symm
  cases L
  cases R
  cases hlabels
  rfl

theorem nonempty_intervalLabeling_iff_originalTailKernel :
    Nonempty (IntervalLabeling ts l start n hend) ↔
      OriginalTailKernel ts start n hend l.pattern := by
  constructor
  · rintro ⟨L⟩
    exact IntervalLabeling.originalTailKernel ts l start n hend L
  · intro h
    exact ⟨IntervalLabeling.of_originalTailKernel ts l start n hend h⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.HorizontalInterval

end
