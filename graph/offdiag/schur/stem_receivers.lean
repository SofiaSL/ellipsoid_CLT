import graph.offdiag.schur.row.network
import graph.finite.incidence
import graph.offdiag.schur.normal.incidence_equiv
import graph.vertical.stem.row_depth_split
import graph.projection_obstruction
import graph.vertical.root.pair.stem.receivers

/-!
# Stem receivers

This module collects the following parts, each in its own section:

- `multicolor_source_row_charge`: Every old source row in a multicolor row class is genuinely paid
- `stem_receivers`: Real source/free receivers after original-budget diagonal cuts
-/

/-! ## `multicolor_source_row_charge` -/

section

/-! # Every old source row in a multicolor row class is genuinely paid

Old source rows are literal loops in the actual connected endpoint-color
network. Its loop bound and exact row branching capacity charge all such
source rows by twice the actual continuation cost. No independent source
status word or source Euler inequality is assumed.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport FiniteIncidence
variable {I : Type*} [Fintype I]

noncomputable local instance schurMultiSourceQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

noncomputable def rowClassSourceRows (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) (R : Quotient (rowSetoid τ l (fun _=>0) P)) :
    Finset (VerticalRootPairGramWick.SourceRows τ):=
  Finset.univ.filter (fun q=>Quotient.mk (rowSetoid τ l (fun _=>0) P) (.inl q)=R)

 theorem rowClassSourceRows_le_network_loops
    (τ : I→ FramedShape) (l : I→ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing τ l (fun _=>0)) (R : Quotient (rowSetoid τ l (fun _=>0) P)) :
    (rowClassSourceRows τ l P R).card≤
      (loopEdges (rowClassNetworkEndpoint τ l hshape P R 0)
        (rowClassNetworkEndpoint τ l hshape P R 1)).card:=by
  classical
  let : DecidableEq (rowClassConstraintColors τ l hshape P R):=
    fun a b=>Classical.propDecidable (a=b)
  let f : rowClassSourceRows τ l P R→
      loopEdges (rowClassNetworkEndpoint τ l hshape P R 0)
        (rowClassNetworkEndpoint τ l hshape P R 1):=fun q=>
    ⟨⟨.inl q.val,(Finset.mem_filter.mp q.property).2⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by
        apply Subtype.ext
        change rowEndpointColor τ l hshape P (.inl q.val) 0=
          rowEndpointColor τ l hshape P (.inl q.val) 1
        exact (rowEndpointColor_source τ l hshape P q.val.1 q.val.2 0).trans
          (rowEndpointColor_source τ l hshape P q.val.1 q.val.2 1).symm⟩⟩
  have hf : Function.Injective f:=by
    intro a b he
    apply Subtype.ext
    exact Sum.inl.inj (congrArg (fun e : loopEdges (rowClassNetworkEndpoint τ l hshape P R 0)
      (rowClassNetworkEndpoint τ l hshape P R 1)=>e.val.val) he)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective f hf

 theorem rowClassSourceRows_card_le_continuation_of_multicolor {d m : ℕ}
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hD : ∀b e,(D b e).1≠(D b e).2)
    (R : Quotient (rowSetoid τ l (fun _=>0) W.val))
    (hcolors : 2≤(rowClassConstraintColors τ l hshape W.val R).card) :
    (rowClassSourceRows τ l W.val R).card≤
      2*(Nat.card (RowClassPhysicalRows τ l W.val R)-2):=by
  have hc:=rowClassNetwork_connected τ l hshape W.val R
  have hv : 2≤ Nat.card (rowClassConstraintColors τ l hshape W.val R):=by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hcolors
  exact (rowClassSourceRows_le_network_loops τ l hshape W.val R).trans
    ((loopEdges_card_le_branchCost_of_connected _ _ hc hv).trans
      (rowClassNetwork_branch_capacity τ l S C A D X W hshape hD R hcolors))

noncomputable def multiColorSourceRows (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l (fun _=>0)) : Finset (VerticalRootPairGramWick.SourceRows τ):=
  Finset.univ.filter (fun q=>2≤(rowClassConstraintColors τ l hshape P
    (Quotient.mk (rowSetoid τ l (fun _=>0) P) (.inl q))).card)

 theorem multiColorSourceRows_card_le_rowContinuation {d m : ℕ}
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hD : ∀b e,(D b e).1≠(D b e).2) :
    (multiColorSourceRows τ l hshape W.val).card≤
      2*quotientContinuationCost (rowSetoid τ l (fun _=>0) W.val):=by
  classical
  let B:=multiColorSourceRows τ l hshape W.val
  have hpoint (R : Quotient (rowSetoid τ l (fun _=>0) W.val)) :
      (B.filter (fun q=>Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (.inl q)=R)).card≤
        2*((quotientPhysicalSupport (rowSetoid τ l (fun _=>0) W.val) R).card-2):=by
    by_cases hcolors : 2≤(rowClassConstraintColors τ l hshape W.val R).card
    · have hs : B.filter (fun q=>Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (.inl q)=R)⊆
          rowClassSourceRows τ l W.val R:=by
        intro q hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hq).2⟩
      have he : Nat.card (RowClassPhysicalRows τ l W.val R)=
          (quotientPhysicalSupport (rowSetoid τ l (fun _=>0) W.val) R).card:=by
        simp only [RowClassPhysicalRows,Nat.card_eq_fintype_card,Fintype.card_subtype,quotientPhysicalSupport]
      have hb:=rowClassSourceRows_card_le_continuation_of_multicolor τ l S C A D X W hshape hD R hcolors
      exact (Finset.card_le_card hs).trans (hb.trans_eq (congrArg (fun n : ℕ=>2*(n-2)) he))
    · have he : B.filter (fun q=>Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (.inl q)=R)=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro q hq
        obtain ⟨hqB,hqR⟩:=Finset.mem_filter.mp hq
        have hm:=(Finset.mem_filter.mp hqB).2
        apply hcolors
        exact hm.trans_eq (congrArg (fun T : Quotient (rowSetoid τ l (fun _=>0) W.val)=>
          (rowClassConstraintColors τ l hshape W.val T).card) hqR)
      rw [he,Finset.card_empty]
      exact Nat.zero_le _
  have hs:=Finset.sum_card_fiberwise_eq_card_filter B
    (Finset.univ : Finset (Quotient (rowSetoid τ l (fun _=>0) W.val)))
    (fun q=>Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (.inl q))
  simp only [Finset.mem_univ,Finset.filter_true] at hs
  change B.card≤_
  rw [←hs]
  exact (Finset.sum_le_sum (fun R _=>hpoint R)).trans_eq (by
    simp only [quotientContinuationCost,Finset.mul_sum])

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `stem_receivers` -/

section

/-! # Real source/free receivers after original-budget diagonal cuts

Protected numerical classes are the original horizontal source rows and
actual H₂ outputs A0 in every copy. Their number is independent of both
introduced stem lengths and free Gram lengths. Every retained normal row
has one genuine receiver, derived from its original Wick mate.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite VerticalRepeatedRowSplit
open VerticalRootPairGramWick (normalFiberPartner normalFiberPartner_spec)
variable {I : Type*} [Fintype I] {d m : ℕ}

abbrev StemReceiverRow (r l : I→ℕ):=(Σb : I,Fin (r b+1)) ⊕ (Σb : I,Fin (l b))

def stemReceiverPhysical (σ : I→ FramedShape) (r l : I→ℕ) :
    StemReceiverRow r l→ Row (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l:=
  Sum.elim (fun a=>.inl ⟨a.1,stemBackboneRow (σ a.1) (r a.1) a.2⟩)
    (fun a=>.inr ⟨a.1,a.2.succ⟩)

noncomputable def protectedSourceSampleLabels (σ : I→ FramedShape) (r l : I→ℕ)
    (S : ∀b,Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).squares ↪ Fin m)
    (A : ∀b,Fin (l b+1)→ Fin m) : Finset (Fin m):=
  (Finset.univ.image (fun b=>A b 0)) ∪
    (Finset.univ.image (fun a : Σb : I,Fin (σ b).squares=>
      S a.1 (stemOriginalSourceRow (σ a.1) (r a.1) a.2)))

theorem output_mem_protectedSourceSampleLabels (σ : I→ FramedShape) (r l : I→ℕ)
    (S : ∀b,Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).squares ↪ Fin m)
    (A : ∀b,Fin (l b+1)→ Fin m) (b : I) :
    A b 0∈protectedSourceSampleLabels σ r l S A:=by
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩

theorem original_mem_protectedSourceSampleLabels (σ : I→ FramedShape) (r l : I→ℕ)
    (S : ∀b,Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).squares ↪ Fin m)
    (A : ∀b,Fin (l b+1)→ Fin m) (b : I) (q : Fin (σ b).squares) :
    S b (stemOriginalSourceRow (σ b) (r b) q)∈protectedSourceSampleLabels σ r l S A:=by
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨⟨b,q⟩,Finset.mem_univ _,rfl⟩

theorem protectedSourceSampleLabels_card_le (σ : I→ FramedShape) (r l : I→ℕ)
    (S : ∀b,Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).squares ↪ Fin m)
    (A : ∀b,Fin (l b+1)→ Fin m) :
    (protectedSourceSampleLabels σ r l S A).card≤ Fintype.card I+∑b : I,(σ b).squares:=by
  unfold protectedSourceSampleLabels
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · exact (Finset.card_image_le).trans_eq (Finset.card_univ)
  · exact (Finset.card_image_le).trans_eq (by simp only [Finset.card_univ,Fintype.card_sigma,Fintype.card_fin])

theorem unprotected_row_eq_stemReceiver (σ : I→ FramedShape) (r l : I→ℕ)
    (S : ∀b,Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).squares ↪ Fin m)
    (A : ∀b,Fin (l b+1)→ Fin m) (a : Row (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l)
    (ha : rowLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A a∉protectedSourceSampleLabels σ r l S A) :
    ∃y : StemReceiverRow r l,stemReceiverPhysical σ r l y=a:=by
  cases a with
  | inl a=>
    rcases a with ⟨b,q⟩
    cases he : (stemRowSplitEquiv (σ b) (r b)).symm q with
    | inl y=>
      have hq:=congrArg (stemRowSplitEquiv (σ b) (r b)) he
      rw [Equiv.apply_symm_apply] at hq
      change q=stemBackboneRow (σ b) (r b) y at hq
      exact ⟨.inl ⟨b,y⟩,by change (Sum.inl (⟨b,stemBackboneRow (σ b) (r b) y⟩ : EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceRows (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r)) : Row (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l)=.inl ⟨b,q⟩;rw [←hq]⟩
    | inr y=>
      have hq:=congrArg (stemRowSplitEquiv (σ b) (r b)) he
      rw [Equiv.apply_symm_apply] at hq
      change q=stemOriginalSourceRow (σ b) (r b) y at hq
      apply False.elim
      apply ha
      change S b q∈protectedSourceSampleLabels σ r l S A
      rw [hq]
      exact original_mem_protectedSourceSampleLabels σ r l S A b y
  | inr a=>
    rcases a with ⟨b,q⟩
    induction q using Fin.cases with
    | zero=>exact False.elim (ha (output_mem_protectedSourceSampleLabels σ r l S A b))
    | succ q=>exact ⟨.inr ⟨b,q⟩,rfl⟩

/-- The retained row has one actual target for all original slots, without
storing an auxiliary receiver address or assuming a whole-wrap injection. -/
theorem exists_normal_stem_row_receiver (σ : I→ FramedShape) (r l : I→ℕ)
    (S : ∀b,Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).squares ↪ Fin m)
    (C : ∀b,Fin ((EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S C A D x)
    (b : I) (q : Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).squares)
    (hq : Nat.card {a : Row (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l // rowLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A a=S b q}=2)
    (hprotect : S b q∉protectedSourceSampleLabels σ r l S A) :
    ∃y : StemReceiverRow r l,∀u : VerticalRootPairGramWick.SourceRowSlots (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b) q,
      factorRow (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l (W.val.val (sourceSlot (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l x b q u)).1=
        stemReceiverPhysical σ r l y:=by
  let z:=normalFiberPartner (rowLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A) (Sum.inl ⟨b,q⟩)
  have hz:=normalFiberPartner_spec (rowLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A) (Sum.inl ⟨b,q⟩) hq
  have hzp : rowLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A z∉protectedSourceSampleLabels σ r l S A:=by
    rw [hz.1]
    exact hprotect
  obtain ⟨y,hy⟩:=unprotected_row_eq_stemReceiver σ r l S A z hzp
  refine ⟨y,?_⟩
  intro u
  rw [hy]
  exact source_row_mate_of_twoFiber (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S C A D x W b q z
    ⟨hz.1.symm,Ne.symm hz.2.1,hz.2.2⟩ u

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
