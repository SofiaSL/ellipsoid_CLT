import graph.offdiag.schur.receiver.run_orientation
import graph.finite.exceptional_count
import graph.offdiag.schur.normal.incidence_equiv
import graph.offdiag.schur.projected_label_bound

/-!
# Wick regroup

This module collects the following parts, each in its own section:

- `neighbor_transport`: Original source incidences of a normal interior-circle receiver
- `row_cut_capacity`: Genuine source-row cut mixing consumes generated continuation
- `wick_regroup`: Exact regrouping of genuine source-response Wick configurations
-/

/-! ## `neighbor_transport` -/

section

/-! # Original source incidences of a normal interior-circle receiver

The target copy and target source rows are computed from the genuine mate
factors. Positive target incidences follow from the actual slot ordinals;
no independently chosen target backbone or path is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type*} {d m : ℕ}

theorem interior_source_mate_to_source_incidence
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing τ l S C A D x)
    (b : I) (q : Fin (τ b).squares) (v : VerticalRootPairGramWick.SourceRowSlots (τ b) q) (hv : 2≤ v.1.val)
    (b' : I) (c' : Fin ((τ b').interior+2)) (hc' : 2≤ c'.val)
    (hcircle : TwoCircleFiber τ l C D x (.inl ⟨b,v.1⟩) (.inl ⟨b',c'⟩)) :
    ∃r : Fin (τ b').squares,
      factorRow τ l (W.val.val (sourceSlot τ l x b q v)).1=.inl ⟨b',r⟩ ∧
        0<(τ b').edge r c':=by
  have hcol:=source_interior_circle_mate_of_twoFiber τ l S C A D x W b q v hv _ hcircle
  obtain ⟨r,hr⟩:=factor_source_of_interior_circle τ l _ b' c' hc' hcol
  refine ⟨r,?_,?_⟩
  · rw [hr]
    rfl
  · have hd:=congrArg (sectorDegree τ l (fun b=>(x b).1)) hr
    have hh:=lt_of_lt_of_eq (W.val.val (sourceSlot τ l x b q v)).2.isLt hd
    change (W.val.val (sourceSlot τ l x b q v)).2.val<(τ b').edge r c' at hh
    exact lt_of_le_of_lt (Nat.zero_le _) hh

/-- A shared normal source circle maps to two DISTINCT source rows with
actual positive incidences in the same derived target copy. -/
theorem normal_source_neighbors_source_incidence
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing τ l S C A D x)
    (b : I) (q q' : Fin (τ b).squares) (hqq : q≠q')
    (c : Fin ((τ b).interior+2)) (hc : 2≤ c.val)
    (hqc : 0<(τ b).edge q c) (hq'c : 0<(τ b).edge q' c)
    (a a' : Row τ l) (hr : TwoRowFiber τ l S A (.inl ⟨b,q⟩) a)
    (hr' : TwoRowFiber τ l S A (.inl ⟨b,q'⟩) a')
    (b' : I) (c' : Fin ((τ b').interior+2)) (hc' : 2≤ c'.val)
    (hcircle : TwoCircleFiber τ l C D x (.inl ⟨b,c⟩) (.inl ⟨b',c'⟩)) :
    ∃r r' : Fin (τ b').squares,a=.inl ⟨b',r⟩ ∧ a'=.inl ⟨b',r'⟩ ∧
      r≠r' ∧ 0<(τ b').edge r c' ∧ 0<(τ b').edge r' c':=by
  let v : VerticalRootPairGramWick.SourceRowSlots (τ b) q:=⟨c,⟨0,hqc⟩⟩
  let v' : VerticalRootPairGramWick.SourceRowSlots (τ b) q':=⟨c,⟨0,hq'c⟩⟩
  obtain ⟨r,hrrow,hredge⟩:=interior_source_mate_to_source_incidence τ l S C A D x W b q v hc b' c' hc' hcircle
  obtain ⟨r',hr'row,hr'edge⟩:=interior_source_mate_to_source_incidence τ l S C A D x W b q' v' hc b' c' hc' hcircle
  have ha : a=.inl ⟨b',r⟩:=
    (source_row_mate_of_twoFiber τ l S C A D x W b q a hr v).symm.trans hrrow
  have ha' : a'=.inl ⟨b',r'⟩:=
    (source_row_mate_of_twoFiber τ l S C A D x W b q' a' hr' v').symm.trans hr'row
  refine ⟨r,r',ha,ha',?_,hredge,hr'edge⟩
  intro he
  subst r'
  have heq : a=a':=ha.trans ha'.symm
  have hs : S b q=S b q':=
    hr.sameLabel.trans ((congrArg (rowLabel τ l S A) heq).trans hr'.sameLabel.symm)
  exact hqq ((S b).injective hs)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `row_cut_capacity` -/

section

/-! # Genuine source-row cut mixing consumes generated continuation

The cut is a Boolean function on literal copies. A source row whose
original mates reach both sides of the cut embeds in the mixed vertices
of its actual generated row fiber. Original source injectivity excludes
self mates. Thus normal two-row fibers have no cut mixing; larger fibers
pay their literal continuation excess. This is a local capacity theorem,
not a source Euler inequality.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite FiniteMateContinuation
variable {I : Type*} [Fintype I]

noncomputable local instance schurCutRowQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

def sourceRowMateCutMixed (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (cut : I→ Bool) (q : VerticalRootPairGramWick.SourceRows τ) : Prop:=
  ∃u v : VerticalRootPairGramWick.SourceRowSlots (τ q.1) q.2,
    cut (factorCopy τ l (P.val (sourceRawSlot τ l s q.1 q.2 u)).1)≠
      cut (factorCopy τ l (P.val (sourceRawSlot τ l s q.1 q.2 v)).1)

/-- Actual original source mates, not an assigned partner word, supply
all witnesses in the genuine generated fiber. -/
theorem sourceRowMateCutMixed_fiber_capacity {d m : ℕ}
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing τ l S C A D x)
    (cut : I→ Bool) (Q : Quotient (rowSetoid τ l (fun b=>(x b).1) W.val)) :
    Nat.card {q : VerticalRootPairGramWick.SourceRows τ //
      Quotient.mk (rowSetoid τ l (fun b=>(x b).1) W.val) (.inl q)=Q ∧
        sourceRowMateCutMixed τ l (fun b=>(x b).1) W.val cut q}≤
      2*(Nat.card {r : Row τ l //
        Quotient.mk (rowSetoid τ l (fun b=>(x b).1) W.val) r=Q}-2):=by
  classical
  let V:={r : Row τ l //
    Quotient.mk (rowSetoid τ l (fun b=>(x b).1) W.val) r=Q}
  let color : V→ Bool:=fun r=>cut (rowCopy τ l r.val)
  let M:={q : VerticalRootPairGramWick.SourceRows τ //
    Quotient.mk (rowSetoid τ l (fun b=>(x b).1) W.val) (.inl q)=Q ∧
      sourceRowMateCutMixed τ l (fun b=>(x b).1) W.val cut q}
  have hm (q : M) : SeesTwoOtherColors color (⟨.inl q.val,q.property.1⟩ : V):=by
    obtain ⟨u,v,huv⟩:=q.property.2
    let z:=sourceSlot τ l x q.val.1 q.val.2 u
    let w:=sourceSlot τ l x q.val.1 q.val.2 v
    have hz : Quotient.mk (rowSetoid τ l (fun b=>(x b).1) W.val)
        (factorRow τ l (W.val.val z).1)=Q:=
      (Quotient.sound (rowSetoid_mate τ l (fun b=>(x b).1) W.val z)).trans q.property.1
    have hw : Quotient.mk (rowSetoid τ l (fun b=>(x b).1) W.val)
        (factorRow τ l (W.val.val w).1)=Q:=
      (Quotient.sound (rowSetoid_mate τ l (fun b=>(x b).1) W.val w)).trans q.property.1
    refine ⟨⟨factorRow τ l (W.val.val z).1,hz⟩,
      ⟨factorRow τ l (W.val.val w).1,hw⟩,?_,?_,?_⟩
    · intro he
      exact source_slot_mate_row_ne τ l S C A D x W q.val.1 q.val.2 u
        (congrArg Subtype.val he)
    · intro he
      exact source_slot_mate_row_ne τ l S C A D x W q.val.1 q.val.2 v
        (congrArg Subtype.val he)
    · simp only [color,rowCopy_factorRow]
      change cut (factorCopy τ l (W.val.val z).1)≠cut (factorCopy τ l (W.val.val w).1) at huv
      exact huv
  let f : M→{r : V // SeesTwoOtherColors color r}:=
    fun q=>⟨⟨.inl q.val,q.property.1⟩,hm q⟩
  have hi : Function.Injective f:=by
    intro q r he
    apply Subtype.ext
    exact Sum.inl.inj (congrArg (fun a=>a.val.val) he)
  exact (Nat.card_le_card_of_injective f hi).trans (seesTwoOtherColors_card_le color)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `wick_regroup` -/

section

/-! # Exact regrouping of genuine source-response Wick configurations

The same original matching is retained by both inverse maps. There is no
independent matching factor per source or per added Gram step. Signed root
weights are regrouped before their genuine label-fiber bound is used.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite GramRankOne
variable {I : Type*} [Fintype I]

noncomputable local instance schurRegroupRawFintype
    (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) : Fintype (RawPairing τ l s):=
  Fintype.ofFinite _

noncomputable local instance schurRegroupQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

structure NumericalWord (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (d m : ℕ) where
  sourceRows : ∀b,Fin (τ b).squares ↪ Fin m
  sourceCircles : ∀b,Fin ((τ b).interior+2)↪Fin d
  walkRows : ∀b,Fin (l b+1)→ Fin m
  gramCircles : ∀b,Fin (l b)→ Fin d×Fin d
  rootCircle : I→ Fin d
  gram_distinct : ∀b e,(gramCircles b e).1≠(gramCircles b e).2
  pairing : SchurSourceProductPairing τ l sourceRows sourceCircles walkRows gramCircles
    (fun b=>(s b,rootCircle b))

section Fixed
variable {τ : I→ FramedShape} {l : I→ℕ} {s : I→ Fin 2} {d m : ℕ}

noncomputable def numericalWordSameRawEquiv : NumericalWord τ l s d m ≃
    ΣP : RawPairing τ l s,SameRawLabels τ l s P d m where
  toFun X:=⟨X.pairing.val,{
    sourceRows:=X.sourceRows
    sourceCircles:=X.sourceCircles
    walkRows:=X.walkRows
    gramCircles:=X.gramCircles
    rootCircle:=X.rootCircle
    gram_distinct:=X.gram_distinct
    preserving:=X.pairing.property}⟩
  invFun X:={
    sourceRows:=X.2.sourceRows
    sourceCircles:=X.2.sourceCircles
    walkRows:=X.2.walkRows
    gramCircles:=X.2.gramCircles
    rootCircle:=X.2.rootCircle
    gram_distinct:=X.2.gram_distinct
    pairing:=X.2.pairing}
  left_inv X:=by
    cases X with
    | mk S C A D root hD W=>cases W;rfl
  right_inv X:=by
    rcases X with ⟨P,X⟩
    cases X
    rfl

noncomputable instance numericalWordFintype : Fintype (NumericalWord τ l s d m):=
  Fintype.ofEquiv (ΣP : RawPairing τ l s,SameRawLabels τ l s P d m) numericalWordSameRawEquiv.symm

omit [Fintype I] in
@[simp] theorem numericalWordSameRawEquiv_raw (X : NumericalWord τ l s d m) :
    (numericalWordSameRawEquiv X).1=X.pairing.val:=rfl

omit [Fintype I] in
@[simp] theorem numericalWordSameRawEquiv_root (X : NumericalWord τ l s d m) :
    (numericalWordSameRawEquiv X).2.rootCircle=X.rootCircle:=rfl

omit [Fintype I] in
@[simp] theorem numericalWordSameRawEquiv_symm_root
    (X : ΣP : RawPairing τ l s,SameRawLabels τ l s P d m) :
    (numericalWordSameRawEquiv.symm X).rootCircle=X.2.rootCircle:=rfl

/-- This is a true finite sum over the original Gaussian witnesses, with
both source embeddings and actual unequal free Gram coordinates retained. -/
theorem numericalWord_signed_sum_eq_sameRaw (a : Fin d) :
    (∑X : NumericalWord τ l s d m,
      schurSourceProjectedCoefficient (fun _ : I=>some a) (fun b=>(s b,X.rootCircle b)))=
      ∑P : RawPairing τ l s,∑X : SameRawLabels τ l s P d m,
        schurSourceProjectedCoefficient (fun _ : I=>some a) (fun b=>(s b,X.rootCircle b)):=by
  have hh:=numericalWordSameRawEquiv.symm.sum_comp
    (fun X : NumericalWord τ l s d m=>
      schurSourceProjectedCoefficient (fun _ : I=>some a) (fun b=>(s b,X.rootCircle b)))
  simpa only [Fintype.sum_sigma,numericalWordSameRawEquiv_symm_root] using hh.symm

/-- No numerical label or root-sector relaxation is made before the signed
sum. The remaining sum is over actual original raw involutions. -/
theorem abs_numericalWord_projected_sum_le_class_powers (hd : d≠0) (a : Fin d) :
    |∑X : NumericalWord τ l s d m,
      schurSourceProjectedCoefficient (fun _ : I=>some a) (fun b=>(s b,X.rootCircle b))|≤
      ∑P : RawPairing τ l s,
        (m : ℝ)^(Nat.card (Quotient (rowSetoid τ l s P)))*
          (d : ℝ)^(Nat.card (ExternalCircleClass τ l s P)):=by
  rw [numericalWord_signed_sum_eq_sameRaw]
  calc
    _≤∑P : RawPairing τ l s,
        |∑X : SameRawLabels τ l s P d m,
          schurSourceProjectedCoefficient (fun _ : I=>some a) (fun b=>(s b,X.rootCircle b))|:=
      Finset.abs_sum_le_sum_abs _ _
    _≤_:=Finset.sum_le_sum (fun P _=>abs_sameRaw_projectedCoefficient_sum_le_class_powers hd a)

end Fixed
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
