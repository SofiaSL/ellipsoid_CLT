import graph.receiver_path_continuation
import graph.defect_port_cut

/-!
# Physical circle

This module collects the following parts, each in its own section:

- `trace_glue_cuts`: Actual trace-glue cuts in the greedy residual core
- `physical_circle`: Actual physical circle nodes of the trace core
-/

/-! ## `trace_glue_cuts` -/

section

/-!
# Actual trace-glue cuts in the greedy residual core

An outgoing trace node represents a block's right circle and its successor's
left circle. Cut the cyclic root, every node incident to S, and every R/F
branch transition. In a core with no adjacent F/R, retained nodes are F/F
or R/R. A circle class labels at most one F/F node and at most one R/R
node, by its actual first and last appearances respectively.

The cut has at most one plus twice the S count plus the F-run-start count,
hence at most six times the original deficit plus two on the actual greedy
core. This does not assert a global mate decoder or a common block partner.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

theorem traceNextIndex_injective {k : ℕ} :
    Function.Injective (nextIndex : Fin k → Fin k) := by
  intro i j hij
  have hv : (i.val + 1) % k = (j.val + 1) % k := congrArg Fin.val hij
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  by_cases hie : i.val + 1 = k
  · by_cases hje : j.val + 1 = k
    · omega
    · have hjl : j.val + 1 < k := by omega
      rw [hie, Nat.mod_self, Nat.mod_eq_of_lt hjl] at hv
      omega
  · have hil : i.val + 1 < k := by omega
    by_cases hje : j.val + 1 = k
    · rw [hje, Nat.mod_self, Nat.mod_eq_of_lt hil] at hv
      omega
    · have hjl : j.val + 1 < k := by omega
      rw [Nat.mod_eq_of_lt hil, Nat.mod_eq_of_lt hjl] at hv
      omega

theorem traceNextIndex_successor_of_ne_zero {k : ℕ} (i : Fin k)
    (hn : (nextIndex i).val ≠ 0) : (nextIndex i).val = i.val + 1 := by
  have hi := i.isLt
  by_cases hie : i.val + 1 = k
  · have hz : (nextIndex i).val = 0 := by
      change (i.val + 1) % k = 0
      rw [hie, Nat.mod_self]
    exact False.elim (hn hz)
  · have hil : i.val + 1 < k := by omega
    exact Nat.mod_eq_of_lt hil

private noncomputable def traceRootNodes {k : ℕ} {τ : Fin k → BipartiteShape}
    (_p : TraceOverlapPattern τ) : Finset (Fin k) :=
  Finset.univ.filter (fun i => (nextIndex i).val = 0)

private noncomputable def traceSOutgoingNodes {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (Fin k) :=
  Finset.univ.filter (MiddleBlockStep p)

private noncomputable def traceSIncomingNodes {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (Fin k) :=
  Finset.univ.filter (fun i => MiddleBlockStep p (nextIndex i))

private noncomputable def traceRFNodes {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (Fin k) :=
  Finset.univ.filter (fun i => LastBlockStep p i ∧ FirstBlockStep p (nextIndex i))

/-- Actual outgoing trace nodes deleted before physical circle transport. -/
noncomputable def coreTraceGlueCuts {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (Fin k) :=
  (traceRootNodes p ∪ traceSOutgoingNodes p) ∪
    (traceSIncomingNodes p ∪ traceRFNodes p)

theorem mem_coreTraceGlueCuts_iff {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) :
    i ∈ coreTraceGlueCuts p ↔
      (nextIndex i).val = 0 ∨ MiddleBlockStep p i ∨
        MiddleBlockStep p (nextIndex i) ∨
        (LastBlockStep p i ∧ FirstBlockStep p (nextIndex i)) := by
  classical
  simp only [coreTraceGlueCuts, traceRootNodes, traceSOutgoingNodes,
    traceSIncomingNodes, traceRFNodes, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and, or_assoc]

/-- Every retained trace glue is F/F or R/R once actual adjacent F/R peaks
have been removed. -/
theorem coreTraceGlueCuts_retained_tags {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (hNo : NoAdjacentFR p) (i : Fin k)
    (hi : i ∉ coreTraceGlueCuts p) :
    (FirstBlockStep p i ∧ FirstBlockStep p (nextIndex i)) ∨
      (LastBlockStep p i ∧ LastBlockStep p (nextIndex i)) := by
  have hn : (nextIndex i).val ≠ 0 := by
    intro hz
    exact hi ((mem_coreTraceGlueCuts_iff p i).mpr (Or.inl hz))
  have hSi : ¬MiddleBlockStep p i := by
    intro hs
    exact hi ((mem_coreTraceGlueCuts_iff p i).mpr (Or.inr (Or.inl hs)))
  have hSn : ¬MiddleBlockStep p (nextIndex i) := by
    intro hs
    exact hi ((mem_coreTraceGlueCuts_iff p i).mpr (Or.inr (Or.inr (Or.inl hs))))
  have hRF : ¬(LastBlockStep p i ∧ FirstBlockStep p (nextIndex i)) := by
    intro hs
    exact hi ((mem_coreTraceGlueCuts_iff p i).mpr (Or.inr (Or.inr (Or.inr hs))))
  rcases blockStep_trichotomy p i with hF | hR | hS
  · rcases blockStep_trichotomy p (nextIndex i) with hFn | hRn | hSn'
    · exact Or.inl ⟨hF, hFn⟩
    · exact False.elim (hNo i (nextIndex i)
        (traceNextIndex_successor_of_ne_zero i hn) ⟨hF, hRn⟩)
    · exact False.elim (hSn hSn')
  · rcases blockStep_trichotomy p (nextIndex i) with hFn | hRn | hSn'
    · exact False.elim (hRF ⟨hR, hFn⟩)
    · exact Or.inr ⟨hR, hRn⟩
    · exact False.elim (hSn hSn')
  · exact False.elim (hSi hS)

/-- A retained F/F trace class has exactly one possible outgoing node:
its F right boundary records that block's actual first appearance. The
stronger statement only needs the preceding F tags. -/
theorem traceFF_class_unique {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (i j : Fin k) (hFi : FirstBlockStep p i) (hFj : FirstBlockStep p j)
    (hc : pathRightClass p i = pathRightClass p j) : i = j := by
  have he := congrArg (firstAppearance p.circle Sigma.fst) hc
  change circleFirst p ⟨i, (Cactus.encode (ts i)).toShape.right⟩ =
    circleFirst p ⟨j, (Cactus.encode (ts j)).toShape.right⟩ at he
  rw [hFi.2 _ (Ne.symm (Cactus.encode (ts i)).boundary_distinct),
    hFj.2 _ (Ne.symm (Cactus.encode (ts j)).boundary_distinct)] at he
  exact he

/-- A retained R/R trace class likewise has one possible outgoing node:
its successor's R left boundary records the actual last appearance. -/
theorem traceRR_class_unique {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (i j : Fin k) (hRi : LastBlockStep p (nextIndex i))
    (hRj : LastBlockStep p (nextIndex j))
    (hc : pathRightClass p i = pathRightClass p j) : i = j := by
  have hi := Quotient.sound (p.trace_boundary i)
  have hj := Quotient.sound (p.trace_boundary j)
  have hleft : pathLeftClass p (nextIndex i) = pathLeftClass p (nextIndex j) :=
    hi.symm.trans (hc.trans hj)
  have he := congrArg (lastAppearance p.circle Sigma.fst) hleft
  change circleLast p ⟨nextIndex i, (Cactus.encode (ts (nextIndex i))).toShape.left⟩ =
    circleLast p ⟨nextIndex j, (Cactus.encode (ts (nextIndex j))).toShape.left⟩ at he
  rw [hRi.2 _ (Cactus.encode (ts (nextIndex i))).boundary_distinct,
    hRj.2 _ (Cactus.encode (ts (nextIndex j))).boundary_distinct] at he
  exact traceNextIndex_injective he

private theorem traceRootNodes_card_le_one {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : (traceRootNodes p).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have hi0 := (Finset.mem_filter.mp hi).2
  have hj0 := (Finset.mem_filter.mp hj).2
  exact traceNextIndex_injective (Fin.ext (hi0.trans hj0.symm))

private theorem traceSIncomingNodes_card_le_middle {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    (traceSIncomingNodes p).card ≤ middleStepCount p := by
  classical
  let f : traceSIncomingNodes p → {i : Fin k // MiddleBlockStep p i} :=
    fun i => ⟨nextIndex i.val, (Finset.mem_filter.mp i.property).2⟩
  have hf : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    exact traceNextIndex_injective (congrArg Subtype.val he)
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_subtype, Finset.filter_mem_eq_inter,
    Finset.univ_inter, middleStepCount] using hc

private theorem traceRFNodes_card_le_FRunStarts {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (traceRFNodes p).card ≤ (coreFRunStarts p).card := by
  classical
  have hstart (i : traceRFNodes p) : FirstRunStart p (nextIndex i.val) := by
    obtain ⟨hR, hF⟩ := (Finset.mem_filter.mp i.property).2
    refine ⟨hF, ?_⟩
    intro r hr hFr
    have hn : (nextIndex i.val).val ≠ 0 := by omega
    have hs := traceNextIndex_successor_of_ne_zero i.val hn
    have hir : i.val = r := by apply Fin.ext; omega
    exact encoded_first_last_disjoint ts d p h i.val ⟨by simpa only [hir] using hFr, hR⟩
  let f : traceRFNodes p → coreFRunStarts p := fun i =>
    ⟨nextIndex i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstart i⟩⟩
  have hf : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    exact traceNextIndex_injective (congrArg Subtype.val he)
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe] using hc

/-- The raw cut budget uses actual S incidences and actual branch starts;
no global path reconstruction certificate is assumed. -/
theorem coreTraceGlueCuts_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    (coreTraceGlueCuts p).card ≤ 1 + 2 * middleStepCount p + (coreFRunStarts p).card := by
  have h1 := Finset.card_union_le (traceRootNodes p) (traceSOutgoingNodes p)
  have h2 := Finset.card_union_le (traceSIncomingNodes p) (traceRFNodes p)
  have h3 := Finset.card_union_le
    (traceRootNodes p ∪ traceSOutgoingNodes p) (traceSIncomingNodes p ∪ traceRFNodes p)
  have hr := traceRootNodes_card_le_one p
  have hs := traceSIncomingNodes_card_le_middle p
  have hf := traceRFNodes_card_le_FRunStarts ts d p h
  have ho : (traceSOutgoingNodes p).card = middleStepCount p := rfl
  change (coreTraceGlueCuts p).card ≤ _
  change ((traceRootNodes p ∪ traceSOutgoingNodes p) ∪
    (traceSIncomingNodes p ∪ traceRFNodes p)).card ≤ _
  omega

/-- On the actual residual core, only deficit-dependent trace nodes are
cut. Its small terminal case is included in this cardinality bound. -/
theorem greedyActualPeakCore_traceGlueCuts_card_le_six_deficit_add_two {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) :
    ((coreTraceGlueCuts (greedyActualPeakCore d k ts p h).pattern).card : ℤ) ≤
      6 * dimensionDeficit ts p + 2 := by
  let r := greedyActualPeakCore d k ts p h
  have hc := coreTraceGlueCuts_card_le (fun i => ts (r.keep i)) d r.pattern r.moment_ne_zero
  have hcInt : ((coreTraceGlueCuts r.pattern).card : ℤ) ≤
      1 + 2 * (middleStepCount r.pattern : ℤ) + (coreFRunStarts r.pattern).card := by
    exact_mod_cast hc
  have hf := greedyActualPeakCore_FRunStarts_card_le_twice_deficit_add_one ts d p h
  have hs := middleStepCount_le_twice_deficit ts d p h
  rw [r.middle_count_eq] at hcInt
  change ((coreFRunStarts r.pattern).card : ℤ) ≤ _ at hf
  change ((coreTraceGlueCuts r.pattern).card : ℤ) ≤ _
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `physical_circle` -/

section

/-!
# Actual physical circle nodes of the trace core

An internal circle occurrence is one physical node. An outgoing trace node
joins one block's right boundary to its successor's left boundary. After the
actual trace cuts and S-middle internal-circle cuts, every retained node
contains a first or last class occurrence. Distinct nodes have distinct
occurrence representatives. Consequently each actual circle class has at
most two retained physical nodes, even when it has many block occurrences.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev Shapes {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) :=
  fun i => (Cactus.encode (ts i)).toShape

abbrev InternalCircle {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) :=
  {a : CircleOccurrence (Shapes ts) //
    a.2 ≠ (Shapes ts a.1).left ∧ a.2 ≠ (Shapes ts a.1).right}

abbrev CircleNode {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) :=
  InternalCircle ts ⊕ Fin k

noncomputable def successorEquiv (k : ℕ) : Fin k ≃ Fin k :=
  Equiv.ofBijective nextIndex ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨traceNextIndex_injective, rfl⟩)

@[simp] theorem successorEquiv_apply {k : ℕ} (i : Fin k) :
    successorEquiv k i = nextIndex i := rfl

def nodeClass {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) : CircleNode ts → Quotient p.circle
  | .inl a => Quotient.mk p.circle a.val
  | .inr i => pathRightClass p i

/-- An occurrence's physical trace node. The cyclic predecessor is only
used when the occurrence is an incoming boundary. -/
noncomputable def occurrenceNode {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (a : CircleOccurrence (Shapes ts)) : CircleNode ts :=
  if hl : a.2 = (Shapes ts a.1).left then
    .inr ((successorEquiv k).symm a.1)
  else if hr : a.2 = (Shapes ts a.1).right then .inr a.1
  else .inl ⟨a, hl, hr⟩

/-- The outgoing F right occurrence, or incoming R left occurrence, gives
an endpoint representative on a retained trace node. -/
noncomputable def witness {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) : CircleNode ts → CircleOccurrence (Shapes ts)
  | .inl a => a.val
  | .inr i => if FirstBlockStep p i then ⟨i, (Shapes ts i).right⟩
      else ⟨nextIndex i, (Shapes ts (nextIndex i)).left⟩

theorem occurrenceNode_witness {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (x : CircleNode ts) :
    occurrenceNode ts (witness ts p x) = x := by
  classical
  cases x with
  | inl a =>
      change occurrenceNode ts a.val = Sum.inl a
      unfold occurrenceNode
      split_ifs with hl hr
      · exact False.elim (a.property.1 hl)
      · exact False.elim (a.property.2 hr)
      · rfl
  | inr i =>
      by_cases hi : FirstBlockStep p i
      · change occurrenceNode ts (if FirstBlockStep p i then
          ⟨i,(Shapes ts i).right⟩ else ⟨nextIndex i,(Shapes ts (nextIndex i)).left⟩) = _
        rw [ite_eq_left hi]
        unfold occurrenceNode
        split_ifs with hl hr
        · exact False.elim ((Ne.symm (Cactus.encode (ts i)).boundary_distinct) hl)
        · rfl
        · exact False.elim (hr rfl)
      · change occurrenceNode ts (if FirstBlockStep p i then
          ⟨i,(Shapes ts i).right⟩ else ⟨nextIndex i,(Shapes ts (nextIndex i)).left⟩) = _
        rw [ite_eq_right hi]
        unfold occurrenceNode
        split_ifs with hl hr
        · congr 1
          exact (successorEquiv k).symm_apply_apply i
        · exact False.elim (hl rfl)
        · exact False.elim (hl rfl)

theorem witness_injective {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) : Function.Injective (witness ts p) :=
  Function.LeftInverse.injective (occurrenceNode_witness ts p)

theorem witness_class {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (x : CircleNode ts) :
    Quotient.mk p.circle (witness ts p x) = nodeClass ts p x := by
  cases x with
  | inl a => rfl
  | inr i =>
      by_cases hi : FirstBlockStep p i
      · simp only [witness, hi, ite_true, nodeClass, pathRightClass]
      · simp only [witness, hi, ite_false, nodeClass]
        exact (Quotient.sound (p.trace_boundary i)).symm

def Deleted {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) : CircleNode ts → Prop
  | .inl a => MiddleBlockStep p a.val.1 ∧ BlockMiddleCircle p a.val.1 a.val.2
  | .inr i => i ∈ coreTraceGlueCuts p

noncomputable def cuts {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) : Finset (CircleNode ts) :=
  Finset.univ.filter (Deleted ts p)

theorem witness_first_or_last {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (hNo : NoAdjacentFR p)
    (x : CircleNode ts) (hx : ¬Deleted ts p x) :
    circleFirst p (witness ts p x) = (witness ts p x).1 ∨
      circleLast p (witness ts p x) = (witness ts p x).1 := by
  classical
  cases x with
  | inl a =>
      change circleFirst p a.val = a.val.1 ∨ circleLast p a.val = a.val.1
      rcases blockStep_trichotomy p a.val.1 with hF | hR | hS
      · exact Or.inl (hF.2 a.val.2 a.property.1)
      · exact Or.inr (hR.2 a.val.2 a.property.2)
      · have hn : ¬BlockMiddleCircle p a.val.1 a.val.2 := fun hm => hx ⟨hS, hm⟩
        have hf := circleFirst_le_block p a.val.1 a.val.2
        have hl := block_le_circleLast p a.val.1 a.val.2
        by_cases he : circleFirst p a.val = a.val.1
        · exact Or.inl he
        · apply Or.inr
          by_contra hr
          exact hn ⟨lt_of_le_of_ne hf he, lt_of_le_of_ne hl (Ne.symm hr)⟩
  | inr i =>
      by_cases hiF : FirstBlockStep p i
      · simp only [witness, hiF, ite_true]
        exact Or.inl (hiF.2 _ (Ne.symm (Cactus.encode (ts i)).boundary_distinct))
      · have ht := coreTraceGlueCuts_retained_tags p hNo i hx
        rcases ht with ⟨hF, _⟩ | ⟨_, hRn⟩
        · exact False.elim (hiF hF)
        · simp only [witness, hiF, ite_false]
          exact Or.inr (hRn.2 _ (Cactus.encode (ts (nextIndex i))).boundary_distinct)

private theorem circleOccurrence_eq_of_block_class {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts))
    (a b : CircleOccurrence (Shapes ts)) (ht : a.1 = b.1)
    (hc : Quotient.mk p.circle a = Quotient.mk p.circle b) : a = b := by
  rcases a with ⟨i,c⟩
  rcases b with ⟨j,e⟩
  change i = j at ht
  subst j
  have he : c = e := p.circle_injective i c e (Quotient.exact hc)
  subst e
  rfl

noncomputable def retainedFiber {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (C : Quotient p.circle) : Finset (CircleNode ts) :=
  Finset.univ.filter (fun x => ¬Deleted ts p x ∧ nodeClass ts p x = C)

/-- Every actual circle class has at most two retained physical nodes.
This retains the full trace-backbone repetitions at the block level. -/
theorem retainedFiber_card_le_two {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (hNo : NoAdjacentFR p) (C : Quotient p.circle) :
    (retainedFiber ts p C).card ≤ 2 := by
  classical
  let E : Finset (Fin k) :=
    {firstAppearance p.circle Sigma.fst C, lastAppearance p.circle Sigma.fst C}
  have hm : Set.MapsTo (fun x => (witness ts p x).1) (retainedFiber ts p C) E := by
    intro x hx
    obtain ⟨hr,hC⟩ := (Finset.mem_filter.mp hx).2
    have he := witness_first_or_last ts p hNo x hr
    change firstAppearance p.circle Sigma.fst (Quotient.mk p.circle (witness ts p x)) =
      (witness ts p x).1 ∨
      lastAppearance p.circle Sigma.fst (Quotient.mk p.circle (witness ts p x)) =
      (witness ts p x).1 at he
    rw [witness_class, hC] at he
    exact Finset.mem_insert.mpr (he.elim (fun h => Or.inl h.symm)
      (fun h => Or.inr (Finset.mem_singleton.mpr h.symm)))
  have hi : Set.InjOn (fun x => (witness ts p x).1) (retainedFiber ts p C) := by
    intro x hx y hy hxy
    apply witness_injective ts p
    apply circleOccurrence_eq_of_block_class ts p _ _ hxy
    rw [witness_class, witness_class,
      (Finset.mem_filter.mp hx).2.2, (Finset.mem_filter.mp hy).2.2]
  have hc := Finset.card_le_card_of_injOn (fun x => (witness ts p x).1) hm hi
  exact hc.trans ((Finset.card_insert_le _ _).trans (by simp []))

/-- Only S-middle internal nodes and actual trace-glue cuts are removed.
This cut counts physical nodes, rather than deleting every occurrence of a
possibly long baseline circle class. -/
theorem cuts_card_le {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) :
    (cuts ts p).card ≤ (middleStepCircleOccurrences p).card + (coreTraceGlueCuts p).card := by
  classical
  let f : cuts ts p → middleStepCircleOccurrences p ⊕ coreTraceGlueCuts p := by
    rintro ⟨x,hx⟩
    have hD : Deleted ts p x := (Finset.mem_filter.mp hx).2
    cases x with
    | inl a => exact .inl ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hD⟩⟩
    | inr i => exact .inr ⟨i,hD⟩
  have hf : Function.Injective f := by
    rintro ⟨a | i, ha⟩ ⟨b | j, hb⟩ he
    · have hm := congrArg (Sum.map
        (fun z : middleStepCircleOccurrences p => z.val)
        (fun z : coreTraceGlueCuts p => z.val)) he
      change Sum.inl a.val = Sum.inl b.val at hm
      apply Subtype.ext
      apply congrArg Sum.inl
      exact Subtype.ext (Sum.inl.inj hm)
    · have hm := congrArg (Sum.map
        (fun z : middleStepCircleOccurrences p => z.val)
        (fun z : coreTraceGlueCuts p => z.val)) he
      change Sum.inl a.val = Sum.inr j at hm
      cases hm
    · have hm := congrArg (Sum.map
        (fun z : middleStepCircleOccurrences p => z.val)
        (fun z : coreTraceGlueCuts p => z.val)) he
      change Sum.inr i = Sum.inl b.val at hm
      cases hm
    · have hm := congrArg (Sum.map
        (fun z : middleStepCircleOccurrences p => z.val)
        (fun z : coreTraceGlueCuts p => z.val)) he
      change Sum.inr i = Sum.inr j at hm
      apply Subtype.ext
      exact congrArg Sum.inr (Sum.inr.inj hm)
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_sum] using hc

theorem greedy_core_cuts_card_le_ten_deficit_add_two {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0) :
    ((cuts (fun i => ts ((greedyActualPeakCore d k ts p h).keep i))
      (greedyActualPeakCore d k ts p h).pattern).card : ℤ) ≤
        10 * dimensionDeficit ts p + 2 := by
  let r := greedyActualPeakCore d k ts p h
  have hc : ((cuts (fun i => ts (r.keep i)) r.pattern).card : ℤ) ≤
      ((middleStepCircleOccurrences r.pattern).card : ℤ) +
        ((coreTraceGlueCuts r.pattern).card : ℤ) := by
    exact_mod_cast cuts_card_le (fun i => ts (r.keep i)) r.pattern
  have hm := middleStepCircleOccurrences_card_le_four_deficit
    (fun i => ts (r.keep i)) d r.pattern r.moment_ne_zero
  have ht := greedyActualPeakCore_traceGlueCuts_card_le_six_deficit_add_two ts d p h
  rw [r.deficit_eq] at hm
  change ((coreTraceGlueCuts r.pattern).card : ℤ) ≤ _ at ht
  change ((cuts (fun i => ts (r.keep i)) r.pattern).card : ℤ) ≤ _
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
