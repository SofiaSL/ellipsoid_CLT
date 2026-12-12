import graph.offdiag.gram.ordered.decoration_covered_transport
import graph.offdiag.gram.decoration_retained_coverage

/-!
# Gap mark transport

This module collects the following parts, each in its own section:

- `unit_mark_transport`: Literal enriched marks through actual complete units and unit lists
- `gap_mark_transport`: Actual enriched marks through an admissible original source gap
-/

/-! ## `unit_mark_transport` -/

section

/-! # Literal enriched marks through actual complete units and unit lists

Covered status is propagated through the actual retained selected edge.
All endpoint maps are the same literal fresh/tree/length charts as the
raw decoder, including the incoming endpoint movement. A zero unit list
is the identity and requires no old covered-edge hypothesis.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

def gramOrderedFreshExtendRetainedEndpoint {q : ℕ} (hq : 0< q) (i : Fin q) :
    GramSampleEndpoint q↪GramSampleEndpoint (q+1) := by
  cases q with
  | zero => omega
  | succ q => exact gramOrderedFreshRetainedEndpoint i

@[simp] theorem gramOrderedFreshExtendRetainedEndpoint_source {q : ℕ} (hq : 0< q)
    (i j : Fin q) : gramOrderedFreshExtendRetainedEndpoint hq i (j,0)=
      (gramGapRetainedEdge i 1 j,0) := by
  cases q with
  | zero => omega
  | succ q =>
    rw [show gramOrderedFreshExtendRetainedEndpoint hq i=gramOrderedFreshRetainedEndpoint i from rfl,
      gramOrderedFreshRetainedEndpoint_source]
    apply Prod.ext
    · apply Fin.ext
      rw [gramOrderedFreshRetainedEdge_val]
      rfl
    · rfl

noncomputable def gramOrderedFreshExtendCoreMarkTransport {q : ℕ} (hq : 0< q)
    (i : Fin q) (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration q)
    (hcovered : i∈gramIntrinsicCoveredEdges Q.1) :
    GramCoreMarkTransport Q.1 (gramOrderedFreshExtend hq i π Q).1
      (gramOrderedFreshExtendRetainedEndpoint hq i) := by
  cases q with
  | zero => omega
  | succ q => exact gramOrderedFreshCoreMarkTransport_of_covered i π Q hcovered

def gramOrderedUnitRetainedEndpoint {q : ℕ} (hq : 0< q) (i : Fin q) :
    (n : ℕ) → GramCompleteOffcoreUnit n → GramSampleEndpoint q↪GramSampleEndpoint (q+n)
  | 0,C => nomatch C
  | n+1,_ =>
    (gramOrderedFreshExtendRetainedEndpoint hq i).trans
      ((gramOrderedTreeRetainedEndpoint (by omega : 0< q+1)
        (⟨i.val+1,by have hi:=i.isLt;omega⟩ : Fin (q+1)) n).trans
          (gramEndpointLengthEquiv (by omega : (q+1)+n=q+(n+1))).toEmbedding)

@[simp] theorem gramOrderedUnitRetainedEndpoint_source {q : ℕ} (hq : 0< q)
    (i : Fin q) (n : ℕ) (C : GramCompleteOffcoreUnit n) (j : Fin q) :
    gramOrderedUnitRetainedEndpoint hq i n C (j,0)=(gramGapRetainedEdge i n j,0) := by
  cases n with
  | zero => exact Empty.elim C
  | succ n =>
    change gramEndpointLengthEquiv (by omega : (q+1)+n=q+(n+1))
      (gramOrderedTreeRetainedEndpoint (by omega : 0< q+1)
        (⟨i.val+1,by have hi:=i.isLt;omega⟩ : Fin (q+1)) n
          (gramOrderedFreshExtendRetainedEndpoint hq i (j,0)))=_
    rw [gramOrderedFreshExtendRetainedEndpoint_source,gramOrderedTreeRetainedEndpoint_source,
      gramEndpointLengthEquiv_apply]
    apply Prod.ext
    · apply Fin.ext
      change (gramOrderedTreeRetainedEdge (by omega : 0< q+1)
        (⟨i.val+1,by have hi:=i.isLt;omega⟩ : Fin (q+1)) n (gramGapRetainedEdge i 1 j)).val=_
      rw [gramOrderedTreeRetainedEdge_val]
      change gramSourceBeforeShift (i.val+1) n (gramSourceAfterShift i.val 1 j.val)=
        gramSourceAfterShift i.val (n+1) j.val
      dsimp [gramSourceBeforeShift,gramSourceAfterShift]
      split_ifs <;> omega
    · rfl

noncomputable def gramOrderedUnitCoreMarkTransport {q : ℕ} (hq : 0< q) (i : Fin q) :
    (n : ℕ) → (C : GramCompleteOffcoreUnit n) → (Q : GramMinimalConfiguration q) →
      (hcovered : i∈gramIntrinsicCoveredEdges Q.1) →
      GramCoreMarkTransport Q.1 (gramOrderedUnitInsert hq i n C Q).1
        (gramOrderedUnitRetainedEndpoint hq i n C)
  | 0,C,_,_ => nomatch C
  | n+1,C,Q,hcovered =>
    (gramOrderedFreshExtendCoreMarkTransport hq i C.1 Q hcovered).trans
      ((gramOrderedTreeCoreMarkTransport (by omega : 0< q+1)
        (⟨i.val+1,by have hi:=i.isLt;omega⟩ : Fin (q+1)) n C.2
          (gramOrderedFreshExtend hq i C.1 Q)).trans
        (gramLengthCoreMarkTransport (by omega : (q+1)+n=q+(n+1))
          (gramOrderedTreeInsert (by omega : 0< q+1)
            (⟨i.val+1,by have hi:=i.isLt;omega⟩ : Fin (q+1)) n C.2
              (gramOrderedFreshExtend hq i C.1 Q))))

noncomputable def gramOrderedUnitListRetainedEndpoint : (n : ℕ) → {q : ℕ} → (hq : 0< q) →
    (i : Fin q) → (C : GramOrderedOffcoreUnitList n) →
      GramSampleEndpoint q↪GramSampleEndpoint (q+n)
  | 0,_,_,_,_ => Function.Embedding.refl _
  | n+1,q,hq,i,C =>
    let U := gramOrderedUnitListSuccEquiv n C
    let t := n-U.1.val
    let a : Fin (q+t) := Fin.castLE (by omega : q≤ q+t) i
    ((gramOrderedUnitListRetainedEndpoint t hq i U.2.2).trans
      (gramOrderedUnitRetainedEndpoint (by omega : 0< q+t) a (U.1.val+1) U.2.1)).trans
        (gramEndpointLengthEquiv (by have hU:=U.1.isLt;dsimp [t];omega :
          (q+t)+(U.1.val+1)=q+(n+1))).toEmbedding
 termination_by n => n

@[simp] theorem gramOrderedUnitListRetainedEndpoint_source (n : ℕ) {q : ℕ}
    (hq : 0< q) (i : Fin q) (C : GramOrderedOffcoreUnitList n) (j : Fin q) :
    gramOrderedUnitListRetainedEndpoint n hq i C (j,0)=(gramGapRetainedEdge i n j,0) := by
  induction n using Nat.strong_induction_on with
  | ind N ih =>
    cases N with
    | zero =>
      rw [gramOrderedUnitListRetainedEndpoint]
      apply Prod.ext
      · apply Fin.ext
        change j.val=gramSourceAfterShift i.val 0 j.val
        dsimp [gramSourceAfterShift]
        split_ifs <;> omega
      · rfl
    | succ n =>
      let U := gramOrderedUnitListSuccEquiv n C
      let t := n-U.1.val
      let a : Fin (q+t) := Fin.castLE (by omega : q≤ q+t) i
      rw [gramOrderedUnitListRetainedEndpoint]
      change gramEndpointLengthEquiv
        (by have hU:=U.1.isLt;dsimp [t];omega : (q+t)+(U.1.val+1)=q+(n+1))
        (gramOrderedUnitRetainedEndpoint (by omega : 0< q+t) a (U.1.val+1) U.2.1
          (gramOrderedUnitListRetainedEndpoint t hq i U.2.2 (j,0)))=_
      rw [ih t (by dsimp [t];omega) U.2.2,gramOrderedUnitRetainedEndpoint_source,
        gramEndpointLengthEquiv_apply]
      apply Prod.ext
      · apply Fin.ext
        change gramSourceAfterShift i.val (U.1.val+1) (gramSourceAfterShift i.val t j.val)=
          gramSourceAfterShift i.val (n+1) j.val
        have hU:=U.1.isLt
        dsimp [gramSourceAfterShift,t]
        split_ifs <;> omega
      · rfl

noncomputable def gramOrderedUnitListCoreMarkTransport_of_covered : (n : ℕ) → {q : ℕ} →
    (hq : 0< q) → (i : Fin q) → (C : GramOrderedOffcoreUnitList n) →
    (Q : GramMinimalConfiguration q) → (hcovered : i∈gramIntrinsicCoveredEdges Q.1) →
      GramCoreMarkTransport Q.1 (gramOrderedUnitListInsert n hq i C Q).1
        (gramOrderedUnitListRetainedEndpoint n hq i C)
  | 0,_,_,_,_,Q,_ => by
    rw [gramOrderedUnitListInsert,gramOrderedUnitListRetainedEndpoint]
    exact GramCoreMarkTransport.refl Q.1
  | n+1,q,hq,i,C,Q,hcovered => by
    let U := gramOrderedUnitListSuccEquiv n C
    let t := n-U.1.val
    let R := gramOrderedUnitListInsert t hq i U.2.2 Q
    let a : Fin (q+t) := Fin.castLE (by omega : q≤ q+t) i
    let hR := (gramOrderedUnitListInsert_selected_covered_iff t hq i U.2.2 Q).mpr hcovered
    rw [gramOrderedUnitListInsert,gramOrderedUnitListRetainedEndpoint]
    exact ((gramOrderedUnitListCoreMarkTransport_of_covered t hq i U.2.2 Q hcovered).trans
      (gramOrderedUnitCoreMarkTransport (by omega : 0< q+t) a (U.1.val+1) U.2.1 R hR)).trans
        (gramLengthCoreMarkTransport (by have hU:=U.1.isLt;dsimp [t];omega :
          (q+t)+(U.1.val+1)=q+(n+1))
          (gramOrderedUnitInsert (by omega : 0< q+t) a (U.1.val+1) U.2.1 R))
 termination_by n => n

/-- The genuine empty list has no covered-edge premise. Positive lists
use the actual selected covered OLD edge, not a separate kind choice. -/
noncomputable def gramOrderedUnitListCoreMarkTransport (n : ℕ) {q : ℕ}
    (hq : 0< q) (i : Fin q) (C : GramOrderedOffcoreUnitList n) (Q : GramMinimalConfiguration q)
    (hadmissible : n=0 ∨ i∈gramIntrinsicCoveredEdges Q.1) :
    GramCoreMarkTransport Q.1 (gramOrderedUnitListInsert n hq i C Q).1
      (gramOrderedUnitListRetainedEndpoint n hq i C) := by
  by_cases hz : n=0
  · subst n
    rw [gramOrderedUnitListInsert,gramOrderedUnitListRetainedEndpoint]
    exact GramCoreMarkTransport.refl Q.1
  · exact gramOrderedUnitListCoreMarkTransport_of_covered n hq i C Q
      (hadmissible.resolve_left hz)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `gap_mark_transport` -/

section

/-! # Actual enriched marks through an admissible original source gap

Every source permits its genuine leading corner. A positive unit list
requires the selected retained source to be covered; a zero list needs no
such premise. This is the actual terminal-kind condition proved by the
marked gap inverse. All maps below compose literal primitive charts.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramOrderedGapRetainedEndpoint {q : ℕ} (hq : 0< q) (i : Fin q)
    (n : ℕ) (C : GramIndependentGapDecoration n) :
    GramSampleEndpoint q↪GramSampleEndpoint (q+n) :=
  let t := n-C.1.val
  let a : Fin (q+t) := Fin.castLE (by omega : q≤ q+t) i
  ((gramOrderedTreeRetainedEndpoint hq (nextIndex i) t).trans
    (gramOrderedUnitListRetainedEndpoint C.1.val (by omega : 0< q+t) a C.2.1)).trans
      (gramEndpointLengthEquiv (by have hC:=C.1.isLt;dsimp [t];omega :
        (q+t)+C.1.val=q+n)).toEmbedding

@[simp] theorem gramOrderedGapRetainedEndpoint_source {q : ℕ} (hq : 0< q)
    (i : Fin q) (n : ℕ) (C : GramIndependentGapDecoration n) (j : Fin q) :
    gramOrderedGapRetainedEndpoint hq i n C (j,0)=(gramGapRetainedEdge i n j,0) := by
  let t := n-C.1.val
  let a : Fin (q+t) := Fin.castLE (by omega : q≤ q+t) i
  change gramEndpointLengthEquiv (by have hC:=C.1.isLt;dsimp [t];omega : (q+t)+C.1.val=q+n)
    (gramOrderedUnitListRetainedEndpoint C.1.val (by omega : 0< q+t) a C.2.1
      (gramOrderedTreeRetainedEndpoint hq (nextIndex i) t (j,0)))=_
  rw [gramOrderedTreeRetainedEndpoint_source,gramOrderedTreeRetainedEdge_next,
    gramOrderedUnitListRetainedEndpoint_source,gramEndpointLengthEquiv_apply]
  apply Prod.ext
  · apply Fin.ext
    change gramSourceAfterShift i.val C.1.val (gramSourceAfterShift i.val t j.val)=
      gramSourceAfterShift i.val n j.val
    have hC:=C.1.isLt
    dsimp [gramSourceAfterShift,t]
    split_ifs <;> omega
  · rfl

/-- Actual core, enriched attachment and attachment-tagged original port
maps through a genuine gap. Dirty sources allow precisely the zero-list
branch of this local condition. -/
noncomputable def gramOrderedGapCoreMarkTransport {q : ℕ} (hq : 0< q) (i : Fin q)
    (n : ℕ) (C : GramIndependentGapDecoration n) (Q : GramMinimalConfiguration q)
    (hadmissible : C.1.val=0 ∨ i∈gramIntrinsicCoveredEdges Q.1) :
    GramCoreMarkTransport Q.1 (gramOrderedGapInsert hq i n C Q).1
      (gramOrderedGapRetainedEndpoint hq i n C) := by
  let t := n-C.1.val
  let R := gramOrderedTreeInsert hq (nextIndex i) t C.2.2 Q
  let a : Fin (q+t) := Fin.castLE (by omega : q≤ q+t) i
  have hR : C.1.val=0 ∨ a∈gramIntrinsicCoveredEdges R.1 := by
    rcases hadmissible with hz|hcovered
    · exact Or.inl hz
    · exact Or.inr ((gramOrderedTreeInsert_next_selected_covered_iff hq i t C.2.2 Q).mpr hcovered)
  exact ((gramOrderedTreeCoreMarkTransport hq (nextIndex i) t C.2.2 Q).trans
    (gramOrderedUnitListCoreMarkTransport C.1.val (by omega : 0< q+t) a C.2.1 R hR)).trans
      (gramLengthCoreMarkTransport (by have hC:=C.1.isLt;dsimp [t];omega :
        (q+t)+C.1.val=q+n)
        (gramOrderedUnitListInsert C.1.val (by omega : 0< q+t) a C.2.1 R))

/-- A literal actual reconstruction transports the same genuine maps
through its explicit length chart and pattern equality. No new graph or
mark-stability hypothesis is supplied. -/
noncomputable def gramMarkedGapRebuildCoreMarkTransport {k q n : ℕ}
    (A : GramMinimalConfiguration k) (hq : 0< q) (i : Fin q)
    (C : GramIndependentGapDecoration n) (Q : GramMinimalConfiguration q)
    (hlen : q+n=k)
    (hrec : gramMinimalConfigurationLengthEquiv hlen (gramOrderedGapInsert hq i n C Q)=A)
    (hadmissible : C.1.val=0 ∨ i∈gramIntrinsicCoveredEdges Q.1) :
    GramCoreMarkTransport Q.1 A.1
      ((gramOrderedGapRetainedEndpoint hq i n C).trans (gramEndpointLengthEquiv hlen).toEmbedding) :=
  ((gramOrderedGapCoreMarkTransport hq i n C Q hadmissible).trans
    (gramLengthCoreMarkTransport hlen (gramOrderedGapInsert hq i n C Q))).congrTarget
      (congrArg (fun U : GramMinimalConfiguration k => U.1) hrec)

end EllipsoidFitting.Graph.CompressedLiftGram

end
