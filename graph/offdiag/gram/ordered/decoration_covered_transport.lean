import graph.offdiag.gram.ordered.dirty_singleton_family
import graph.offdiag.gram.glued.intrinsic
import graph.offdiag.gram.ordered.fresh_slot_chart

/-!
# Decoration covered transport

This module collects the following parts, each in its own section:

- `tree_covered_transport`: Original retained coverage through ordered leading decorations
- `tree_mark_transport`: Literal enriched-mark maps for arbitrary ordered leading trees
- `decoration_covered_transport`: Genuine covered-edge source transport for arbitrary marked words
-/

/-! ## `tree_covered_transport` -/

section

/-! # Original retained coverage through ordered leading decorations

These are unconditional reflected-coverage laws for literal old edges.
In particular they can recover old coverage from an actual reconstructed
output, before any conditional source-transport theorem is applied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramMinimalConfigurationLengthEquiv_covered_iff {k l : ℕ} (h : k=l)
    (Q : GramMinimalConfiguration k) (a : Fin k) :
    Fin.cast h a∈gramIntrinsicCoveredEdges (gramMinimalConfigurationLengthEquiv h Q).1 ↔
      a∈gramIntrinsicCoveredEdges Q.1 := by
  cases h
  rfl

/-- A retained original edge is clean in the genuine leading graft
exactly when the corresponding original exterior edge is clean. -/
theorem gramOrderedLeadingInsert_covered_retained {k n : ℕ}
    (hk : 0 < k) (hn : n ≤ k) (hn0 : 0 < n) (hq : 0 < k-n)
    (i : Fin (k-n)) (P : GramZeroDefectSlice n) (Q : GramMinimalConfiguration (k-n))
    (j : Fin (k-n)) :
    gramOrderedLeadingRetainedEdge hk hn hn0 hq i j∈gramIntrinsicCoveredEdges
      (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1 ↔ j∈gramIntrinsicCoveredEdges Q.1 := by
  let a := gramOrderedLeadingStart hk hn hn0 hq i
  let e := finCycle i
  let R := gramMinimalConfigurationReindex Q e (finCycle_nextIndex i)
  have hd := gramGluedExteriorDirtyEdge_iff hk a hn hn0 hq P.val.1 (R).1 P.val.2.val (R).2.val
    (gramClosedIntervalGlue_root_connected_of_zero_deficit hk a hn hn0
      P.val.1 P.val.2.val P.property (gramMinimalConfigurationRaw R)) (e.symm j)
  rw [(R).2.property] at hd
  change gramOrderedLeadingRetainedEdge hk hn hn0 hq i j∈gramIntrinsicDirtyOriginalEdges
    (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1 ↔
      e.symm j∈gramIntrinsicDirtyOriginalEdges (R).1 at hd
  have hc : gramOrderedLeadingRetainedEdge hk hn hn0 hq i j∈gramIntrinsicCoveredEdges
      (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1 ↔ e.symm j∈gramIntrinsicCoveredEdges (R).1 := by
    have hh := not_congr hd
    simpa only [gramIntrinsicDirtyOriginalEdges,Finset.mem_sdiff,Finset.mem_univ,true_and,not_not] using hh
  have hr := gramIntrinsicCoveredEdges_cyclic_mem Q.1 e (finCycle_nextIndex i) (e.symm j)
  rw [Equiv.apply_symm_apply] at hr
  exact hc.trans hr

/-- The original chronological retained edge map, including M0. -/
noncomputable def gramOrderedTreeRetainedEdge {q : ℕ} (hq : 0 < q) (i : Fin q) :
    (n : ℕ) → Fin q↪Fin (q+n)
  | 0 => Function.Embedding.refl _
  | n+1 =>
    { toFun := fun j => gramOrderedLeadingRetainedEdge (by omega : 0 < q+(n+1))
        (by omega : n+1 ≤ q+(n+1)) (by omega : 0 < n+1) (by omega : 0 < q+(n+1)-(n+1))
        (Fin.cast (Nat.add_sub_cancel q (n+1)).symm i)
        (Fin.cast (Nat.add_sub_cancel q (n+1)).symm j)
      inj' := by
        intro x y h
        have he := (gramOrderedLeadingRetainedEdge (by omega : 0 < q+(n+1))
          (by omega : n+1 ≤ q+(n+1)) (by omega : 0 < n+1) (by omega : 0 < q+(n+1)-(n+1))
          (Fin.cast (Nat.add_sub_cancel q (n+1)).symm i)).injective h
        apply Fin.ext
        exact congrArg (fun z : Fin (q+(n+1)-(n+1)) => z.val) he }

theorem gramOrderedTreeRetainedEdge_val {q : ℕ} (hq : 0 < q) (i : Fin q) (n : ℕ) (j : Fin q) :
    (gramOrderedTreeRetainedEdge hq i n j).val=gramSourceBeforeShift i.val n j.val := by
  cases n with
  | zero => simp [gramOrderedTreeRetainedEdge,gramSourceBeforeShift]
  | succ n =>
    change (gramOrderedLeadingRetainedEdge (by omega : 0 < q+(n+1))
      (by omega : n+1 ≤ q+(n+1)) (by omega : 0 < n+1) (by omega : 0 < q+(n+1)-(n+1))
      (Fin.cast (Nat.add_sub_cancel q (n+1)).symm i)
      (Fin.cast (Nat.add_sub_cancel q (n+1)).symm j)).val=_
    rw [gramOrderedLeadingRetainedEdge_val]
    rfl

theorem gramOrderedTreeInsert_covered_retained {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (P : GramRootedLeadingWord n) (Q : GramMinimalConfiguration q) (j : Fin q) :
    gramOrderedTreeRetainedEdge hq i n j∈gramIntrinsicCoveredEdges (gramOrderedTreeInsert hq i n P Q).1 ↔
      j∈gramIntrinsicCoveredEdges Q.1 := by
  cases n with
  | zero => rfl
  | succ n =>
    change GramZeroDefectSlice (n+1) at P
    have h := gramOrderedLeadingInsert_covered_retained (by omega : 0 < q+(n+1))
      (by omega : n+1 ≤ q+(n+1)) (by omega : 0 < n+1) (by omega : 0 < q+(n+1)-(n+1))
      (Fin.cast (Nat.add_sub_cancel q (n+1)).symm i) P
      (gramMinimalConfigurationLengthEquiv (Nat.add_sub_cancel q (n+1)).symm Q)
      (Fin.cast (Nat.add_sub_cancel q (n+1)).symm j)
    exact h.trans (gramMinimalConfigurationLengthEquiv_covered_iff
      (Nat.add_sub_cancel q (n+1)).symm Q j)

theorem gramOrderedTreeRetainedEdge_before {q : ℕ} (hq : 0 < q) (i : Fin q) (n : ℕ)
    (j : Fin q) (hbefore : i.val=0 ∨ j.val < i.val) :
    gramOrderedTreeRetainedEdge hq i n j=Fin.castLE (by omega : q ≤ q+n) j := by
  apply Fin.ext
  rw [gramOrderedTreeRetainedEdge_val]
  change gramSourceBeforeShift i.val n j.val=j.val
  rcases hbefore with hz|hlt
  · simp only [gramSourceBeforeShift,ite_eq_left hz]
  · by_cases hz : i.val=0
    · simp only [gramSourceBeforeShift,ite_eq_left hz]
    · simp only [gramSourceBeforeShift,ite_eq_right hz,ite_eq_left hlt]

theorem gramOrderedTreeInsert_before_covered_iff {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (P : GramRootedLeadingWord n) (Q : GramMinimalConfiguration q) (j : Fin q)
    (hbefore : i.val=0 ∨ j.val < i.val) :
    Fin.castLE (by omega : q ≤ q+n) j∈gramIntrinsicCoveredEdges (gramOrderedTreeInsert hq i n P Q).1 ↔
      j∈gramIntrinsicCoveredEdges Q.1 := by
  have h := gramOrderedTreeInsert_covered_retained hq i n P Q j
  rw [gramOrderedTreeRetainedEdge_before hq i n j hbefore] at h
  exact h

theorem gramOrderedTreeInsert_next_selected_covered_iff {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (P : GramRootedLeadingWord n) (Q : GramMinimalConfiguration q) :
    Fin.castLE (by omega : q ≤ q+n) i∈gramIntrinsicCoveredEdges (gramOrderedTreeInsert hq (nextIndex i) n P Q).1 ↔
      i∈gramIntrinsicCoveredEdges Q.1 := by
  apply gramOrderedTreeInsert_before_covered_iff
  by_cases ht : i.val+1 < q
  · right
    change i.val < (i.val+1)%q
    rw [Nat.mod_eq_of_lt ht]
    omega
  · left
    change (i.val+1)%q=0
    have he : i.val+1=q := by have hi:=i.isLt;omega
    rw [he,Nat.mod_self]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `tree_mark_transport` -/

section

/-! # Literal enriched-mark maps for arbitrary ordered leading trees

The leading piece is a genuine generated zero-deficit word. The actual
exterior minimum, its enriched attachments and all tagged original ports
are transported through the inverse old-root chart and the literal glued
exterior embedding. M0 is the true identity operation.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

@[simp] theorem gramEndpointLengthEquiv_apply {j k : ℕ} (h : j=k)
    (x : GramSampleEndpoint j) : gramEndpointLengthEquiv h x=(Fin.cast h x.1,x.2) := by
  cases h
  rfl

/-- The leading exterior endpoint chart, with both original sides. -/
def gramOrderedLeadingRetainedEndpoint {k n : ℕ} (hk : 0< k) (hn : n≤ k)
    (hn0 : 0< n) (hq : 0< k-n) (i : Fin (k-n)) :
    GramSampleEndpoint (k-n)↪GramSampleEndpoint k :=
  ((gramSampleEndpointCyclicEquiv (finCycle i)).symm.toEmbedding).trans
    (gramLocalCyclicEndpoint hk
      (gramChronologicalEdgeAt hk (gramOrderedLeadingStart hk hn hn0 hq i) n) (Nat.sub_le k n))

@[simp] theorem gramOrderedLeadingRetainedEndpoint_source {k n : ℕ} (hk : 0< k)
    (hn : n≤ k) (hn0 : 0< n) (hq : 0< k-n) (i j : Fin (k-n)) :
    gramOrderedLeadingRetainedEndpoint hk hn hn0 hq i (j,0)=
      (gramOrderedLeadingRetainedEdge hk hn hn0 hq i j,0) := rfl

@[simp] theorem gramOrderedLeadingRetainedEndpoint_side {k n : ℕ} (hk : 0< k)
    (hn : n≤ k) (hn0 : 0< n) (hq : 0< k-n) (i : Fin (k-n))
    (x : GramSampleEndpoint (k-n)) :
    (gramOrderedLeadingRetainedEndpoint hk hn hn0 hq i x).2=x.2 := rfl

noncomputable def gramOrderedLeadingCoreMarkTransport {k n : ℕ} (hk : 0< k)
    (hn : n≤ k) (hn0 : 0< n) (hq : 0< k-n) (i : Fin (k-n))
    (P : GramZeroDefectSlice n) (Q : GramMinimalConfiguration (k-n)) :
    GramCoreMarkTransport Q.1 (gramOrderedLeadingInsert hk hn hn0 hq i P Q).1
      (gramOrderedLeadingRetainedEndpoint hk hn hn0 hq i) := by
  let e := finCycle i
  let R := gramMinimalConfigurationReindex Q e (finCycle_nextIndex i)
  let T0 := GramCoreMarkTransport.inverseEquiv (gramSampleEndpointCyclicEquiv e)
    (gramCyclicCoreMarkTransport Q.1 Q.2.val e (finCycle_nextIndex i))
  let T1 := gramLeadingCoreMarkTransport hk (gramOrderedLeadingStart hk hn hn0 hq i)
    hn hn0 hq P.val.1 R.1 P.val.2.val R.2.val P.property
  exact T0.trans (T1.congrSource R.2.property)

def gramOrderedLeadingExtendRetainedEndpoint {q n : ℕ} (hq : 0< q) (hn : 0< n)
    (i : Fin q) : GramSampleEndpoint q↪GramSampleEndpoint (q+n) :=
  (gramEndpointLengthEquiv (Nat.add_sub_cancel q n).symm).toEmbedding.trans
    (gramOrderedLeadingRetainedEndpoint (by omega : 0< q+n) (by omega : n≤ q+n)
      hn (by omega : 0< q+n-n) (Fin.cast (Nat.add_sub_cancel q n).symm i))

noncomputable def gramOrderedLeadingExtendCoreMarkTransport {q n : ℕ}
    (hq : 0< q) (hn : 0< n) (i : Fin q)
    (P : GramZeroDefectSlice n) (Q : GramMinimalConfiguration q) :
    GramCoreMarkTransport Q.1 (gramOrderedLeadingExtend hq hn i P Q).1
      (gramOrderedLeadingExtendRetainedEndpoint hq hn i) :=
  (gramLengthCoreMarkTransport (Nat.add_sub_cancel q n).symm Q).trans
    (gramOrderedLeadingCoreMarkTransport (by omega : 0< q+n) (by omega : n≤ q+n)
      hn (by omega : 0< q+n-n) (Fin.cast (Nat.add_sub_cancel q n).symm i) P
        (gramMinimalConfigurationLengthEquiv (Nat.add_sub_cancel q n).symm Q))

/-- The true M0 endpoint map is identity. Positive trees use their literal
ordered leading exterior map, including its actual length chart. -/
def gramOrderedTreeRetainedEndpoint {q : ℕ} (hq : 0< q) (i : Fin q) :
    (n : ℕ) → GramSampleEndpoint q↪GramSampleEndpoint (q+n)
  | 0 => Function.Embedding.refl _
  | n+1 => gramOrderedLeadingExtendRetainedEndpoint hq (by omega) i

@[simp] theorem gramOrderedTreeRetainedEndpoint_source {q : ℕ} (hq : 0< q)
    (i : Fin q) (n : ℕ) (j : Fin q) :
    gramOrderedTreeRetainedEndpoint hq i n (j,0)=(gramOrderedTreeRetainedEdge hq i n j,0) := by
  cases n with
  | zero => rfl
  | succ n =>
    change gramOrderedLeadingRetainedEndpoint (by omega : 0< q+(n+1))
      (by omega : n+1≤ q+(n+1)) (by omega : 0< n+1) (by omega : 0< q+(n+1)-(n+1))
      (Fin.cast (Nat.add_sub_cancel q (n+1)).symm i)
      (gramEndpointLengthEquiv (Nat.add_sub_cancel q (n+1)).symm (j,0))=_
    rw [gramEndpointLengthEquiv_apply,gramOrderedLeadingRetainedEndpoint_source]
    rfl

/-- Arbitrary actual attachments and their original tags are transported
through every genuine ordered leading tree; no selected cover is needed. -/
noncomputable def gramOrderedTreeCoreMarkTransport {q : ℕ} (hq : 0< q) (i : Fin q) :
    (n : ℕ) → (P : GramRootedLeadingWord n) → (Q : GramMinimalConfiguration q) →
      GramCoreMarkTransport Q.1 (gramOrderedTreeInsert hq i n P Q).1
        (gramOrderedTreeRetainedEndpoint hq i n)
  | 0,_,Q => GramCoreMarkTransport.refl Q.1
  | n+1,P,Q => gramOrderedLeadingExtendCoreMarkTransport hq (by omega) i P Q

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `decoration_covered_transport` -/

section

/-! # Genuine covered-edge source transport for arbitrary marked words

Reflected selected coverage is unconditional. Conditional source-value
transport uses the actual selected old edge being covered, and propagates
that fact through the actual recursive tail. No empty-attachment or global
family/decoder premise is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem decorationCovered_cast {k l : ℕ} (h : k=l) (Q : GramMinimalConfiguration k)
    (a : Fin k) (b : Fin l) (hab : b.val=a.val) :
    b∈gramIntrinsicCoveredEdges (gramMinimalConfigurationLengthEquiv h Q).1 ↔
      a∈gramIntrinsicCoveredEdges Q.1 := by
  have hb : b=Fin.cast h a := Fin.ext hab
  rw [hb]
  exact gramMinimalConfigurationLengthEquiv_covered_iff h Q a

/-- The retained selected edge has the same literal position in the
fresh extension; its clean status is reflected without any hypothesis. -/
theorem gramOrderedFreshExtend_selected_covered_iff {q : ℕ} (hq : 0 < q) (i : Fin q)
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration q) :
    Fin.castLE (by omega : q ≤ q+1) i∈gramIntrinsicCoveredEdges (gramOrderedFreshExtend hq i π Q).1 ↔
      i∈gramIntrinsicCoveredEdges Q.1 := by
  cases q with
  | zero => omega
  | succ q =>
    have h := gramOrderedFreshInsert_covered_retained i π Q i
    have he : gramOrderedFreshRetainedEdge i i=Fin.castLE (by omega : q+1 ≤ (q+1)+1) i := by
      apply Fin.ext
      rw [gramOrderedFreshRetainedEdge_val]
      exact ite_eq_left (le_refl i.val)
    rw [he] at h
    exact h

theorem gramOrderedFreshExtend_sourceValues_of_covered {q : ℕ} (hq : 0 < q) (i : Fin q)
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration q)
    (hcovered : i∈gramIntrinsicCoveredEdges Q.1) :
    gramIntrinsicCoreSourceValues (gramOrderedFreshExtend hq i π Q).1=
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift i.val 1) := by
  cases q with
  | zero => omega
  | succ q => exact gramOrderedFreshInsert_sourceValues_of_covered i π Q hcovered

/-- Unconditional recovery of selected OLD coverage from an actual
complete-unit output. The output index is the literal old i, with only
its Fin bound enlarged. -/
theorem gramOrderedUnitInsert_selected_covered_iff {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (C : GramCompleteOffcoreUnit n) (Q : GramMinimalConfiguration q) :
    Fin.castLE (by omega : q ≤ q+n) i∈gramIntrinsicCoveredEdges (gramOrderedUnitInsert hq i n C Q).1 ↔
      i∈gramIntrinsicCoveredEdges Q.1 := by
  cases n with
  | zero => exact Empty.elim C
  | succ n =>
    let F := gramOrderedFreshExtend hq i C.1 Q
    let j : Fin (q+1) := Fin.castLE (by omega : q ≤ q+1) i
    let a : Fin (q+1) := ⟨i.val+1,by have hi:=i.isLt;omega⟩
    have ht := gramOrderedTreeInsert_before_covered_iff (by omega : 0 < q+1) a n C.2 F j
      (Or.inr (by change i.val < i.val+1;omega))
    have hf := gramOrderedFreshExtend_selected_covered_iff hq i C.1 Q
    rw [gramOrderedUnitInsert]
    exact (decorationCovered_cast (by omega : (q+1)+n=q+(n+1))
      (gramOrderedTreeInsert (by omega : 0 < q+1) a n C.2 F)
      (Fin.castLE (by omega : q+1 ≤ (q+1)+n) j)
      (Fin.castLE (by omega : q ≤ q+(n+1)) i) rfl).trans (ht.trans hf)

theorem gramOrderedUnitInsert_sourceValues_of_covered {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (C : GramCompleteOffcoreUnit n) (Q : GramMinimalConfiguration q)
    (hcovered : i∈gramIntrinsicCoveredEdges Q.1) :
    gramIntrinsicCoreSourceValues (gramOrderedUnitInsert hq i n C Q).1=
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift i.val n) := by
  cases n with
  | zero => exact Empty.elim C
  | succ n =>
    rw [gramOrderedUnitInsert,gramMinimalConfigurationLengthEquiv_sourceValues,
      gramOrderedTreeInsert_sourceValues,gramOrderedFreshExtend_sourceValues_of_covered hq i C.1 Q hcovered,
      Finset.image_image]
    apply Finset.image_congr
    intro x _
    change gramSourceBeforeShift (i.val+1) n (gramSourceAfterShift i.val 1 x)=_
    dsimp [gramSourceBeforeShift,gramSourceAfterShift]
    split_ifs <;> omega

/-- Every genuine ordered unit list reflects coverage at the retained
selected OLD edge, independently of the actual recursive unit lengths. -/
theorem gramOrderedUnitListInsert_selected_covered_iff (n : ℕ) {q : ℕ} (hq : 0 < q)
    (i : Fin q) (C : GramOrderedOffcoreUnitList n) (Q : GramMinimalConfiguration q) :
    Fin.castLE (by omega : q ≤ q+n) i∈gramIntrinsicCoveredEdges (gramOrderedUnitListInsert n hq i C Q).1 ↔
      i∈gramIntrinsicCoveredEdges Q.1 := by
  induction n using Nat.strong_induction_on with
  | ind N ih =>
    cases N with
    | zero =>
      rw [gramOrderedUnitListInsert]
      rfl
    | succ n =>
      let U := gramOrderedUnitListSuccEquiv n C
      let t := n-U.1.val
      let R := gramOrderedUnitListInsert t hq i U.2.2 Q
      let j : Fin (q+t) := Fin.castLE (by omega : q ≤ q+t) i
      have hu := gramOrderedUnitInsert_selected_covered_iff (by omega : 0 < q+t) j
        (U.1.val+1) U.2.1 R
      have ht := ih t (by dsimp [t];omega) U.2.2
      rw [gramOrderedUnitListInsert]
      exact (decorationCovered_cast (by have hU:=U.1.isLt;dsimp [t];omega :
          (q+t)+(U.1.val+1)=q+(n+1))
        (gramOrderedUnitInsert (by omega : 0 < q+t) j (U.1.val+1) U.2.1 R)
        (Fin.castLE (by omega : q+t ≤ (q+t)+(U.1.val+1)) j)
        (Fin.castLE (by omega : q ≤ q+(n+1)) i) rfl).trans (hu.trans ht)

theorem gramOrderedUnitListInsert_sourceValues_of_covered (n : ℕ) {q : ℕ} (hq : 0 < q)
    (i : Fin q) (C : GramOrderedOffcoreUnitList n) (Q : GramMinimalConfiguration q)
    (hcovered : i∈gramIntrinsicCoveredEdges Q.1) :
    gramIntrinsicCoreSourceValues (gramOrderedUnitListInsert n hq i C Q).1=
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift i.val n) := by
  induction n using Nat.strong_induction_on with
  | ind N ih =>
    cases N with
    | zero =>
      have hf : gramSourceAfterShift i.val 0=id := by
        funext x;dsimp [gramSourceAfterShift];split_ifs <;> omega
      rw [gramOrderedUnitListInsert,hf,Finset.image_id]
    | succ n =>
      let U := gramOrderedUnitListSuccEquiv n C
      have ht := (gramOrderedUnitListInsert_selected_covered_iff (n-U.1.val) hq i U.2.2 Q).mpr hcovered
      rw [gramOrderedUnitListInsert,gramMinimalConfigurationLengthEquiv_sourceValues,
        gramOrderedUnitInsert_sourceValues_of_covered _ _ _ _ _ ht,
        ih (n-U.1.val) (by omega),Finset.image_image]
      apply Finset.image_congr
      intro x _
      change gramSourceAfterShift i.val (U.1.val+1) (gramSourceAfterShift i.val (n-U.1.val) x)=_
      have hU := U.1.isLt
      dsimp [gramSourceAfterShift]
      split_ifs <;> omega

theorem gramOrderedGapInsert_selected_covered_iff {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (C : GramIndependentGapDecoration n) (Q : GramMinimalConfiguration q) :
    Fin.castLE (by omega : q ≤ q+n) i∈gramIntrinsicCoveredEdges (gramOrderedGapInsert hq i n C Q).1 ↔
      i∈gramIntrinsicCoveredEdges Q.1 := by
  let t := n-C.1.val
  let R := gramOrderedTreeInsert hq (nextIndex i) t C.2.2 Q
  let j : Fin (q+t) := Fin.castLE (by omega : q ≤ q+t) i
  have hl := gramOrderedUnitListInsert_selected_covered_iff C.1.val (by omega : 0 < q+t) j C.2.1 R
  have ht := gramOrderedTreeInsert_next_selected_covered_iff hq i t C.2.2 Q
  unfold gramOrderedGapInsert
  exact (decorationCovered_cast (by have hC:=C.1.isLt;dsimp [t];omega : (q+t)+C.1.val=q+n)
    (gramOrderedUnitListInsert C.1.val (by omega : 0 < q+t) j C.2.1 R)
    (Fin.castLE (by omega : q+t ≤ (q+t)+C.1.val) j)
    (Fin.castLE (by omega : q ≤ q+n) i) rfl).trans (hl.trans ht)

/-- Exact source-value transport under the actual selected OLD covered
edge condition; the rest of the word may have arbitrary attachments. -/
theorem gramOrderedGapInsert_sourceValues_of_covered {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (C : GramIndependentGapDecoration n) (Q : GramMinimalConfiguration q)
    (hcovered : i∈gramIntrinsicCoveredEdges Q.1) :
    gramIntrinsicCoreSourceValues (gramOrderedGapInsert hq i n C Q).1=
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift i.val n) := by
  have ht := (gramOrderedTreeInsert_next_selected_covered_iff hq i (n-C.1.val) C.2.2 Q).mpr hcovered
  unfold gramOrderedGapInsert
  rw [gramMinimalConfigurationLengthEquiv_sourceValues,
    gramOrderedUnitListInsert_sourceValues_of_covered _ _ _ _ _ ht,
    gramOrderedTreeInsert_next_sourceValues,Finset.image_image]
  apply Finset.image_congr
  intro x _
  change gramSourceAfterShift i.val C.1.val (gramSourceAfterShift i.val (n-C.1.val) x)=_
  have hc := C.1.isLt
  dsimp [gramSourceAfterShift]
  split_ifs <;> omega

end EllipsoidFitting.Graph.CompressedLiftGram

end
