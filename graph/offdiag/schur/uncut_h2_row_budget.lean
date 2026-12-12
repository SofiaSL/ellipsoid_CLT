import graph.offdiag.schur.source.h1_row_cut
import graph.offdiag.schur.source.only_circle
import graph.offdiag.schur.uncut_row_label
import graph.finite.uniform_coordinate_restriction
import graph.offdiag.schur.cut_h2_circle_budget

/-!
# Uncut h2 row budget

This module collects the following parts, each in its own section:

- `three_h2_row_circle`: The genuine three-H₂ row exception yields one three-circle class
- `three_h2_compensation`: Correlated compensation for genuine full three-H₂ row fibers
- `uncut_h2_row_budget`: Uncut abnormal-row source H₂ incidences fit the correlated row budget
-/

/-! ## `three_h2_row_circle` -/

section

/-! # The genuine three-H₂ row exception yields one three-circle class

A real generated row fiber has exactly three physical rows, all carrying
source H₂ factors. Its source H₂ circle classes are assumed uncut in the
computed original-slot sense. Actual uncut propagation and source-only
incidence force every such physical circle class to remain in these
three H₂ factors. Original factor properness excludes singleton classes;
the finite odd-three argument then makes the whole circle class size3.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*} [Fintype I] {d m : ℕ}

noncomputable local instance schurThreeH2QuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

 theorem three_sourceH2_row_uncut_circle_card_three
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (R : Quotient (rowSetoid τ l (fun _=>0) W.val))
    (hcard : Nat.card {r : Row τ l //Quotient.mk (rowSetoid τ l (fun _=>0) W.val) r=R}=3)
    (hfull : ∀r : Row τ l,Quotient.mk (rowSetoid τ l (fun _=>0) W.val) r=R→
      ∃a : SourceH2Incidence τ,sourceH2IncidenceRow τ l a=r)
    (huncut : ∀a : SourceH2Incidence τ,
      Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (sourceH2IncidenceRow τ l a)=R→
      ∀c : Circle τ l,Quotient.mk (circleSetoid τ l (fun _=>0) W.val) c=
        Quotient.mk (circleSetoid τ l (fun _=>0) W.val) (sourceH2IncidenceCircle τ l a)→
      ∀Q : Quotient (rowSetoid τ l (fun _=>0) W.val),
        circleRowSlotCount τ l (fun _=>0) W.val Q c≠1)
    (a0 : SourceH2Incidence τ)
    (ha0 : Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (sourceH2IncidenceRow τ l a0)=R) :
    (quotientPhysicalSupport (circleSetoid τ l (fun _=>0) W.val)
      (Quotient.mk (circleSetoid τ l (fun _=>0) W.val) (sourceH2IncidenceCircle τ l a0))).card=3:=by
  classical
  let H:={a : SourceH2Incidence τ //Quotient.mk (rowSetoid τ l (fun _=>0) W.val)
    (sourceH2IncidenceRow τ l a)=R}
  let V:={r : Row τ l //Quotient.mk (rowSetoid τ l (fun _=>0) W.val) r=R}
  let fRow : H→ V:=fun a=>⟨sourceH2IncidenceRow τ l a.val,a.property⟩
  have hRowBi : Function.Bijective fRow:=by
    constructor
    · intro a b he
      exact Subtype.ext (sourceH2IncidenceRow_injective τ l hshape (congrArg Subtype.val he))
    · intro r
      obtain ⟨a,ha⟩:=hfull r.val r.property
      refine ⟨⟨a,?_⟩,Subtype.ext ha⟩
      exact (congrArg (Quotient.mk (rowSetoid τ l (fun _=>0) W.val)) ha).trans r.property
  have hH3 : Nat.card H=3:=(Nat.card_congr (Equiv.ofBijective fRow hRowBi)).trans hcard
  let z (a : SourceH2Incidence τ) : GlobalSlots (sectorDegree τ l (fun _=>0)):=
    sourceH2IncidenceSlot τ l a 0
  let K (a : SourceH2Incidence τ):=Quotient.mk (circleSetoid τ l (fun _=>0) W.val)
    (sourceH2IncidenceCircle τ l a)
  have hmono (a : SourceH2Incidence τ)
      (ha : Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (sourceH2IncidenceRow τ l a)=R)
      (w : GlobalSlots (sectorDegree τ l (fun _=>0)))
      (hw : Quotient.mk (circleSetoid τ l (fun _=>0) W.val) (factorCircle τ l w.1)=K a) :
      Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (factorRow τ l w.1)=R:=by
    have he:=uncutCircleClass_original_slot_row_eq τ l hshape W.val (K a) (huncut a ha)
      (z a) w rfl hw
    exact he.symm.trans ha
  have hsource (r : Row τ l) (hr : Quotient.mk (rowSetoid τ l (fun _=>0) W.val) r=R) :
      ∃b : VerticalRootPairGramWick.SourceRows τ,r=.inl b:=by
    obtain ⟨a,ha⟩:=hfull r hr
    exact ⟨⟨a.1,a.2.val.1⟩,ha.symm⟩
  have hH2 (a : SourceH2Incidence τ)
      (ha : Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (sourceH2IncidenceRow τ l a)=R)
      (c : Circle τ l) (hc : Quotient.mk (circleSetoid τ l (fun _=>0) W.val) c=K a) :
      IsSourceH2Circle τ l c:=by
    apply source_only_monochromatic_circle_is_sourceH2 τ l S C A D X W hshape R c hsource
    intro w hw
    exact hmono a ha w ((congrArg (Quotient.mk (circleSetoid τ l (fun _=>0) W.val)) hw).trans hc)
  let rC : Setoid H:=Setoid.comap (fun a : H=>sourceH2IncidenceCircle τ l a.val)
    (circleSetoid τ l (fun _=>0) W.val)
  have hother (a : H) : ∃b : H,b≠a ∧rC.r b a:=by
    let w:=W.val.val (z a.val)
    have hwK : Quotient.mk (circleSetoid τ l (fun _=>0) W.val) (factorCircle τ l w.1)=K a.val:=
      Quotient.sound (circleSetoid_mate τ l (fun _=>0) W.val (z a.val))
    obtain ⟨b,hb⟩:=(isSourceH2Circle_iff_incidence τ l _).mp
      (hH2 a.val a.property (factorCircle τ l w.1) hwK)
    have hbK : K b=K a.val:=(congrArg (Quotient.mk (circleSetoid τ l (fun _=>0) W.val)) hb).trans hwK
    have hbR:=hmono a.val a.property (z b) hbK
    let bH : H:=⟨b,hbR⟩
    have hne : factorCircle τ l w.1≠sourceH2IncidenceCircle τ l a.val:=by
      intro he
      have hf:=source_h2_circle_port_factor τ l hshape a.val.1 a.val.2.val.1 a.val.2.val.2
        a.val.2.property w he
      exact W.val.property.2 (z a.val) hf
    refine ⟨bH,?_,?_⟩
    · intro he
      exact hne (hb.symm.trans (congrArg (fun v : H=>sourceH2IncidenceCircle τ l v.val) he))
    · change (circleSetoid τ l (fun _=>0) W.val).r (sourceH2IncidenceCircle τ l b)
        (sourceH2IncidenceCircle τ l a.val)
      rw [hb]
      exact circleSetoid_mate τ l (fun _=>0) W.val (z a.val)
  have hall (a b : H) : rC.r a b:=FiniteThreePoint.related_of_card_three rC hH3 hother a b
  let aH : H:=⟨a0,ha0⟩
  let F:={c : Circle τ l //Quotient.mk (circleSetoid τ l (fun _=>0) W.val) c=K a0}
  let fCircle : H→ F:=fun a=>⟨sourceH2IncidenceCircle τ l a.val,Quotient.sound
    (show (circleSetoid τ l (fun _=>0) W.val).r (sourceH2IncidenceCircle τ l a.val)
      (sourceH2IncidenceCircle τ l a0) from hall a aH)⟩
  have hCircleBi : Function.Bijective fCircle:=by
    constructor
    · intro a b he
      exact Subtype.ext (sourceH2IncidenceCircle_injective τ l hshape (congrArg Subtype.val he))
    · intro c
      obtain ⟨b,hb⟩:=(isSourceH2Circle_iff_incidence τ l c.val).mp (hH2 a0 ha0 c.val c.property)
      have hbK : K b=K a0:=(congrArg (Quotient.mk (circleSetoid τ l (fun _=>0) W.val)) hb).trans c.property
      have hbR:=hmono a0 ha0 (z b) hbK
      exact ⟨⟨b,hbR⟩,Subtype.ext hb⟩
  have hF3 : Nat.card F=3:=(Nat.card_congr (Equiv.ofBijective fCircle hCircleBi)).symm.trans hH3
  have hfin : (quotientPhysicalSupport (circleSetoid τ l (fun _=>0) W.val) (K a0)).card=Nat.card F:=by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,quotientPhysicalSupport,F]
  exact hfin.trans hF3

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `three_h2_compensation` -/

section

/-! # Correlated compensation for genuine full three-H₂ row fibers

The exceptional row classes and their uncut condition are computed from
original generated kernels. Each chooses an actual H₂ incidence already
inside it. Its actual circle class has size3; uncut row-label propagation
makes different row choices have different circle classes. Consequently
each exceptional row consumes one distinct continuation unit, with no
independent matching or selected-circle-address factor.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*} [Fintype I]

noncomputable local instance schurThreeCompensationQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

def FullThreeUncutSourceH2RowClass (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) (R : Quotient (rowSetoid τ l (fun _=>0) P)) : Prop:=
  Nat.card {r : Row τ l //Quotient.mk (rowSetoid τ l (fun _=>0) P) r=R}=3 ∧
  (∀r : Row τ l,Quotient.mk (rowSetoid τ l (fun _=>0) P) r=R→
    ∃a : SourceH2Incidence τ,sourceH2IncidenceRow τ l a=r) ∧
  (∀a : SourceH2Incidence τ,
    Quotient.mk (rowSetoid τ l (fun _=>0) P) (sourceH2IncidenceRow τ l a)=R→
    ∀c : Circle τ l,Quotient.mk (circleSetoid τ l (fun _=>0) P) c=
      Quotient.mk (circleSetoid τ l (fun _=>0) P) (sourceH2IncidenceCircle τ l a)→
    ∀Q : Quotient (rowSetoid τ l (fun _=>0) P),circleRowSlotCount τ l (fun _=>0) P Q c≠1)

 theorem fullThreeUncutSourceH2RowClasses_le_uncutContinuation {d m : ℕ}
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Nat.card {R : Quotient (rowSetoid τ l (fun _=>0) W.val) //
      FullThreeUncutSourceH2RowClass τ l W.val R}≤
        uncutCircleContinuationCost τ l W.val:=by
  classical
  let E:={R : Quotient (rowSetoid τ l (fun _=>0) W.val) //
    FullThreeUncutSourceH2RowClass τ l W.val R}
  let a (R : E) : SourceH2Incidence τ:=Classical.choose
    (R.property.2.1 (Quotient.out R.val) (Quotient.out_eq R.val))
  have ha (R : E) : sourceH2IncidenceRow τ l (a R)=Quotient.out R.val:=
    Classical.choose_spec (R.property.2.1 (Quotient.out R.val) (Quotient.out_eq R.val))
  have hrow (R : E) : Quotient.mk (rowSetoid τ l (fun _=>0) W.val)
      (sourceH2IncidenceRow τ l (a R))=R.val:=
    (congrArg (Quotient.mk (rowSetoid τ l (fun _=>0) W.val)) (ha R)).trans (Quotient.out_eq R.val)
  let K (R : E):=Quotient.mk (circleSetoid τ l (fun _=>0) W.val) (sourceH2IncidenceCircle τ l (a R))
  have hKcard (R : E) :
      (quotientPhysicalSupport (circleSetoid τ l (fun _=>0) W.val) (K R)).card=3:=
    three_sourceH2_row_uncut_circle_card_three τ l S C A D X W hshape R.val
      R.property.1 R.property.2.1 R.property.2.2 (a R) (hrow R)
  have hKinj : Function.Injective K:=by
    intro R T he
    have hm:=uncutCircleClass_original_slot_row_eq τ l hshape W.val (K R)
      (R.property.2.2 (a R) (hrow R))
      (sourceH2IncidenceSlot τ l (a R) 0) (sourceH2IncidenceSlot τ l (a T) 0)
      rfl he.symm
    apply Subtype.ext
    exact (hrow R).symm.trans (hm.trans (hrow T))
  have hKuncut (R : E) : ¬CircleClassHasRowCut τ l W.val (K R):=by
    rintro ⟨Q,c,hc⟩
    have hcK:=(Finset.mem_filter.mp hc).2.1
    have hc1:=(Finset.mem_filter.mp hc).2.2
    exact R.property.2.2 (a R) (hrow R) c hcK Q hc1
  let f : E→{K : Quotient (circleSetoid τ l (fun _=>0) W.val) //
      (quotientPhysicalSupport (circleSetoid τ l (fun _=>0) W.val) K).card=3 ∧
        ¬CircleClassHasRowCut τ l W.val K}:=
    fun R=>⟨K R,hKcard R,hKuncut R⟩
  have hf : Function.Injective f:=by
    intro R T he
    exact hKinj (congrArg Subtype.val he)
  have hbound:=Nat.card_le_card_of_injective f hf
  have hcost : Nat.card {K : Quotient (circleSetoid τ l (fun _=>0) W.val) //
      (quotientPhysicalSupport (circleSetoid τ l (fun _=>0) W.val) K).card=3 ∧
        ¬CircleClassHasRowCut τ l W.val K}≤ uncutCircleContinuationCost τ l W.val:=by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
    unfold uncutCircleContinuationCost
    apply Finset.sum_le_sum
    intro K _
    by_cases hc : CircleClassHasRowCut τ l W.val K
    · simp only [hc,not_true_eq_false,and_false,ite_true,ite_false]
      omega
    · by_cases h3 : (quotientPhysicalSupport (circleSetoid τ l (fun _=>0) W.val) K).card=3
      · simp only [hc,not_false_eq_true,and_true,h3,ite_true,ite_false]
        omega
      · simp only [hc,not_false_eq_true,and_true,h3,ite_false]
        exact Nat.zero_le _
  exact hbound.trans hcost


/-- Cut H₂ circles and exceptional full three-H₂ rows use disjoint
parts of the ONE actual circle-continuation budget. -/
theorem cutSourceH2_add_fullThreeRows_le_circleContinuation {d m : ℕ}
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    (cutSourceH2Circles τ l W.val).card+
      Nat.card {R : Quotient (rowSetoid τ l (fun _=>0) W.val) //
        FullThreeUncutSourceH2RowClass τ l W.val R}≤
          quotientContinuationCost (circleSetoid τ l (fun _=>0) W.val):=by
  have h:=add_le_add (cutSourceH2Circles_card_le_cutContinuation τ l hshape W.val)
    (fullThreeUncutSourceH2RowClasses_le_uncutContinuation τ l S C A D X W hshape)
  exact h.trans_eq (cut_uncut_circleContinuationCost τ l W.val)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `uncut_h2_row_budget` -/

section

/-! # Uncut abnormal-row source H₂ incidences fit the correlated row budget

The source-H₂ row map is injective. A true row fiber of size at least four
pays all its selected incidences by twice its continuation excess. Source
original mates exclude sizes zero/one; size2 is excluded by the computed
abnormal predicate. At size3 the only excess case fills the entire actual
row fiber with three uncut H₂ incidences, exactly the compensated class.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*} [Fintype I]

noncomputable local instance schurUncutH2RowBudgetQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

noncomputable def uncutAbnormalRowSourceH2 (τ : I→ FramedShape) (l : I→ℕ)
    (P : RawPairing τ l (fun _=>0)) : Finset (SourceH2Incidence τ):=
  Finset.univ.filter (fun a=>
    ¬CircleClassHasRowCut τ l P (Quotient.mk (circleSetoid τ l (fun _=>0) P) (sourceH2IncidenceCircle τ l a)) ∧
    (quotientPhysicalSupport (rowSetoid τ l (fun _=>0) P)
      (Quotient.mk (rowSetoid τ l (fun _=>0) P) (sourceH2IncidenceRow τ l a))).card≠2)

 theorem uncutAbnormalRowSourceH2_card_le_rowCost_add_three {d m : ℕ}
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    (uncutAbnormalRowSourceH2 τ l W.val).card≤
      2*quotientContinuationCost (rowSetoid τ l (fun _=>0) W.val)+
        Nat.card {R : Quotient (rowSetoid τ l (fun _=>0) W.val) //
          FullThreeUncutSourceH2RowClass τ l W.val R}:=by
  classical
  let B:=uncutAbnormalRowSourceH2 τ l W.val
  have hpoint (R : Quotient (rowSetoid τ l (fun _=>0) W.val)) :
      (B.filter (fun a=>Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (sourceH2IncidenceRow τ l a)=R)).card≤
      2*((quotientPhysicalSupport (rowSetoid τ l (fun _=>0) W.val) R).card-2)+
        if FullThreeUncutSourceH2RowClass τ l W.val R then 1 else 0:=by
    let F:=B.filter (fun a=>Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (sourceH2IncidenceRow τ l a)=R)
    let V:={r : Row τ l //Quotient.mk (rowSetoid τ l (fun _=>0) W.val) r=R}
    let n:=(quotientPhysicalSupport (rowSetoid τ l (fun _=>0) W.val) R).card
    change F.card ≤ 2*(n-2)+(if FullThreeUncutSourceH2RowClass τ l W.val R then 1 else 0)
    have hV : Nat.card V=n:=by
      simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,quotientPhysicalSupport,V,n]
    let f : F→ V:=fun a=>⟨sourceH2IncidenceRow τ l a.val,(Finset.mem_filter.mp a.property).2⟩
    have hi : Function.Injective f:=by
      intro a b he
      exact Subtype.ext (sourceH2IncidenceRow_injective τ l hshape (congrArg Subtype.val he))
    have hle : F.card≤ n:=by
      have h:=Nat.card_le_card_of_injective f hi
      simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h.trans_eq hV
    by_cases hempty : F=∅
    · rw [hempty,Finset.card_empty]
      exact Nat.zero_le _
    obtain ⟨a,ha⟩:=Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨haB,haR⟩:=Finset.mem_filter.mp ha
    have han:=(Finset.mem_filter.mp haB).2.2
    rw [haR] at han
    change n≠2 at han
    let z:=sourceH2IncidenceSlot τ l a 0
    have hne : factorRow τ l (W.val.val z).1≠sourceH2IncidenceRow τ l a:=
      source_slot_mate_row_ne τ l S C A D (fun b=>(0,X b)) W a.1 a.2.val.1
        ⟨a.2.val.2,Fin.cast a.2.property.symm 0⟩
    let v0 : V:=⟨sourceH2IncidenceRow τ l a,haR⟩
    let v1 : V:=⟨factorRow τ l (W.val.val z).1,
      (Quotient.sound (rowSetoid_mate τ l (fun _=>0) W.val z)).trans haR⟩
    have hvne : v0≠v1:=by intro he;exact hne (congrArg Subtype.val he).symm
    have hge : 2≤ n:=by
      have h:=Fintype.one_lt_card_iff.mpr ⟨v0,v1,hvne⟩
      rw [←Nat.card_eq_fintype_card,hV] at h
      omega
    by_cases hfour : 4≤ n
    · omega
    have hn3 : n=3:=by omega
    by_cases hsmall : F.card≤2
    · omega
    have hF3 : F.card=3:=by omega
    have hcardF : Fintype.card V=n:=by simpa only [Nat.card_eq_fintype_card] using hV
    have hbi : Function.Bijective f:=(Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hi,by simpa only [Fintype.card_coe,hcardF] using hF3.trans hn3.symm⟩
    have hfull (r : Row τ l) (hr : Quotient.mk (rowSetoid τ l (fun _=>0) W.val) r=R) :
        ∃a : SourceH2Incidence τ,sourceH2IncidenceRow τ l a=r:=by
      obtain ⟨a,ha⟩:=hbi.2 ⟨r,hr⟩
      exact ⟨a.val,congrArg Subtype.val ha⟩
    have huncut (a : SourceH2Incidence τ)
        (ha : Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (sourceH2IncidenceRow τ l a)=R) :
        ¬CircleClassHasRowCut τ l W.val
          (Quotient.mk (circleSetoid τ l (fun _=>0) W.val) (sourceH2IncidenceCircle τ l a)):=by
      obtain ⟨b,hb⟩:=hbi.2 ⟨sourceH2IncidenceRow τ l a,ha⟩
      have hba : b.val=a:=sourceH2IncidenceRow_injective τ l hshape (congrArg Subtype.val hb)
      have hgood:=((Finset.mem_filter.mp (Finset.mem_filter.mp b.property).1).2).1
      simpa only [hba] using hgood
    have hexc : FullThreeUncutSourceH2RowClass τ l W.val R:=by
      refine ⟨hV.trans hn3,hfull,?_⟩
      intro a ha c hc Q hc1
      apply huncut a ha
      refine ⟨Q,c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,hc1⟩⟩
    rw [ite_eq_left hexc]
    omega
  have hs:=Finset.sum_card_fiberwise_eq_card_filter B
    (Finset.univ : Finset (Quotient (rowSetoid τ l (fun _=>0) W.val)))
    (fun a=>Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (sourceH2IncidenceRow τ l a))
  simp only [Finset.mem_univ,Finset.filter_true] at hs
  change B.card≤_
  rw [←hs]
  calc
    _≤∑R : Quotient (rowSetoid τ l (fun _=>0) W.val),
        (2*((quotientPhysicalSupport (rowSetoid τ l (fun _=>0) W.val) R).card-2)+
          if FullThreeUncutSourceH2RowClass τ l W.val R then 1 else 0):=
      Finset.sum_le_sum (fun R _=>hpoint R)
    _=2*quotientContinuationCost (rowSetoid τ l (fun _=>0) W.val)+
        Nat.card {R : Quotient (rowSetoid τ l (fun _=>0) W.val) //
          FullThreeUncutSourceH2RowClass τ l W.val R}:=by
      simp only [Finset.sum_add_distrib,←Finset.mul_sum,quotientContinuationCost,
        Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
