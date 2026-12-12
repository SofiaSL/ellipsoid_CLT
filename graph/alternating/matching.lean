import graph.alternating.matching_canonical_recovery
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Data.Vector.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Matching

This module collects the following parts, each in its own section:

- `matching_anchor_row_closure`: Canonical row-path closure before any circle exploration
- `matching_anchor_continuation_count`: One original address per anchored row-continuation cell
- `matching_profile_count`: Exact profile factors for canonical alternating original-slot records
- `matching_entered_packet_count`: The relative row decoder records one target list and one bit for  each entered row class. The lengths form ONE weak composition.
- `matching_mixed_queue_count`: Three complete queue profiles suffice: one H2 prefix, one final row, and one final circle profile. The number of profiles is independent of the number of components. All four address queues share a to
-/

/-! ## `matching_anchor_row_closure` -/

section

/-! # Canonical row-path closure before any circle exploration

Only an actual incomplete physical row is selected. All initial anchor
mates are retained; one opposite-angle mate completes each selected
quartic row. The terminal known domain is precisely the generated row
components meeting the anchors. It is computed before any Q frontier,
so every subsequently unseen row component is disjoint from the anchors.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical
open MatchingFiber FiniteIncidence
variable {X R : Type*} [Fintype X] [Fintype R]

def RowClosed (D : Data X R) (K : Finset X) : Prop:=
  ∀x∈K,∀y,D.row x=D.row y→ y∈K

def HasRowFrontier (D : Data X R) (K : Finset X) : Prop:=
  ∃x∈K,∃y∉K,D.row x=D.row y

noncomputable def rowFrontier (D : Data X R) (K : Finset X) (h : HasRowFrontier D K) : X×X:=
  (Classical.choose h,Classical.choose (Classical.choose_spec h).2)

 theorem rowFrontier_spec (D : Data X R) (K : Finset X) (h : HasRowFrontier D K) :
    (rowFrontier D K h).1∈K ∧ (rowFrontier D K h).2∉K ∧
      D.row (rowFrontier D K h).1=D.row (rowFrontier D K h).2:=
  ⟨(Classical.choose_spec h).1,Classical.choose_spec (Classical.choose_spec h).2⟩

private theorem selected_not_bad (D : Data X R) (K : Finset X) (hA : anchors D⊆K)
    (h : HasRowFrontier D K) : D.row (rowFrontier D K h).1∉D.badRows:=by
  intro hb
  have hp:=rowFrontier_spec D K h
  exact hp.2.1 (hA (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp.2.2 ▸ hb⟩))

noncomputable def closeRows (D : Data X R) : (fuel : ℕ)→(P : Wick.Pairing (id : X→ X))→
    (K : Finset X)→ anchors D⊆K→ MateClosed P K→ Finset X×List X
  | 0,_,K,_,_=>(K,[])
  | fuel+1,P,K,hA,hKP=>
    if h : HasRowFrontier D K then
      let xy:=rowFrontier D K h
      let hb:=selected_not_bad D K hA h
      let Z:=closeRows D fuel P (rowUpdate P D.row K (D.row xy.1))
        (hA.trans (rowUpdate_contains P D.row K _)) (rowUpdate_mateClosed P D.row K hKP _)
      (Z.1,P.val (otherEntry D xy.1 hb)::Z.2)
    else (K,[])

 theorem closeRows_contains (D : Data X R) (fuel : ℕ) (P : Wick.Pairing (id : X→ X))
    (K : Finset X) (hA : anchors D⊆K) (hKP : MateClosed P K) :
    K⊆(closeRows D fuel P K hA hKP).1:=by
  induction fuel generalizing K with
  | zero=>exact Finset.Subset.refl _
  | succ fuel ih=>
    by_cases h : HasRowFrontier D K
    · simpa only [closeRows,dite_eq_left h] using
        (rowUpdate_contains P D.row K (D.row (rowFrontier D K h).1)).trans
          (ih _ _ (rowUpdate_mateClosed P D.row K hKP _))
    · simp only [closeRows,dite_eq_right h]
      exact Finset.Subset.refl _

 theorem closeRows_mateClosed (D : Data X R) (fuel : ℕ) (P : Wick.Pairing (id : X→ X))
    (K : Finset X) (hA : anchors D⊆K) (hKP : MateClosed P K) :
    MateClosed P (closeRows D fuel P K hA hKP).1:=by
  induction fuel generalizing K with
  | zero=>exact hKP
  | succ fuel ih=>
    by_cases h : HasRowFrontier D K
    · simpa only [closeRows,dite_eq_left h] using
        ih _ _ (rowUpdate_mateClosed P D.row K hKP _)
    · simpa only [closeRows,dite_eq_right h] using hKP

 theorem closeRows_rowClosed (D : Data X R) (fuel : ℕ) (P : Wick.Pairing (id : X→ X))
    (K : Finset X) (hA : anchors D⊆K) (hKP : MateClosed P K)
    (hcap : Fintype.card X≤ K.card+fuel) :
    RowClosed D (closeRows D fuel P K hA hKP).1:=by
  induction fuel generalizing K with
  | zero=>
    have hKU : K=Finset.univ:=by
      apply Finset.eq_univ_of_card
      have hu:=Finset.card_le_univ K
      omega
    intro x hx y hxy
    simpa only [closeRows,hKU] using Finset.mem_univ y
  | succ fuel ih=>
    by_cases h : HasRowFrontier D K
    · have hp:=rowFrontier_spec D K h
      have hlt:=rowUpdate_card_gt P D.row K (D.row (rowFrontier D K h).1)
        (rowFrontier D K h).2 hp.2.1 hp.2.2.symm
      simpa only [closeRows,dite_eq_left h] using
        ih _ _ (rowUpdate_mateClosed P D.row K hKP _) (by omega)
    · intro x hx y hxy
      have hx' : x∈K:=by simpa only [closeRows,dite_eq_right h] using hx
      have hy : y∈K:=by
        by_contra hn
        exact h ⟨x,hx',y,hn,hxy⟩
      simpa only [closeRows,dite_eq_right h] using hy

 theorem closeRows_recovery (D : Data X R) (fuel : ℕ)
    (P G : Wick.Pairing (id : X→ X)) (hP : Valid D P) (hG : Valid D G)
    (K : Finset X) (hA : anchors D⊆K) (hKP : MateClosed P K) (hKG : MateClosed G K)
    (hknown : ∀z∈K,P.val z=G.val z)
    (hcode : (closeRows D fuel P K hA hKP).2=(closeRows D fuel G K hA hKG).2) :
    (closeRows D fuel P K hA hKP).1=(closeRows D fuel G K hA hKG).1 ∧
      ∀z∈(closeRows D fuel P K hA hKP).1,P.val z=G.val z:=by
  induction fuel generalizing K with
  | zero=>exact ⟨rfl,hknown⟩
  | succ fuel ih=>
    by_cases h : HasRowFrontier D K
    · have hp:=rowFrontier_spec D K h
      let hb:=selected_not_bad D K hA h
      have hc:=hcode
      simp only [closeRows,dite_eq_left h,List.cons.injEq] at hc
      have hother : P.val (otherEntry D (rowFrontier D K h).1 hb)=G.val (otherEntry D (rowFrontier D K h).1 hb):=hc.1
      have hall : ∀z,D.row z=D.row (rowFrontier D K h).1→ P.val z=G.val z:=
        row_extension D P G hP hG (rowFrontier D K h).1 hb (hknown _ hp.1) hother
      have hupdate:=row_update_eq P G D.row K (D.row (rowFrontier D K h).1) hall
      have hm:=row_update_mates_eq P G D.row K (D.row (rowFrontier D K h).1) hknown hall
      have hKG' : MateClosed G (rowUpdate P D.row K (D.row (rowFrontier D K h).1)):=by
        rw [hupdate]
        exact rowUpdate_mateClosed G D.row K hKG _
      have htail : (closeRows D fuel P (rowUpdate P D.row K (D.row (rowFrontier D K h).1))
          (hA.trans (rowUpdate_contains P D.row K _)) (rowUpdate_mateClosed P D.row K hKP _)).2=
        (closeRows D fuel G (rowUpdate P D.row K (D.row (rowFrontier D K h).1))
          (hA.trans (rowUpdate_contains P D.row K _))
          hKG').2:=by
        simpa only [hupdate] using hc.2
      have hi:=ih _ (hA.trans (rowUpdate_contains P D.row K _))
        (rowUpdate_mateClosed P D.row K hKP _)
        hKG' hm htail
      simpa only [closeRows,dite_eq_left h,hupdate] using hi
    · exact ⟨by simp only [closeRows,dite_eq_right h],by simpa only [closeRows,dite_eq_right h] using hknown⟩

noncomputable def anchoredRowDomain (D : Data X R) (P : Wick.Pairing (id : X→ X)) : Finset X:=
  Finset.univ.filter (fun z=>∃r∈D.badRows,(imageSetoid P D.row).r (D.row z) r)

private theorem anchoredRowDomain_mate_iff (D : Data X R) (P : Wick.Pairing (id : X→ X)) (z : X) :
    P.val z∈anchoredRowDomain D P ↔ z∈anchoredRowDomain D P:=by
  have hm : (imageSetoid P D.row).r (D.row (P.val z)) (D.row z):=
    Relation.EqvGen.rel _ _ (EdgeStep.edge z)
  simp only [anchoredRowDomain,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun ⟨r,hr,h⟩=>⟨r,hr,(imageSetoid P D.row).trans ((imageSetoid P D.row).symm hm) h⟩,
    fun ⟨r,hr,h⟩=>⟨r,hr,(imageSetoid P D.row).trans hm h⟩⟩

 theorem closeRows_le_anchoredDomain (D : Data X R) (fuel : ℕ) (P : Wick.Pairing (id : X→ X))
    (K : Finset X) (hA : anchors D⊆K) (hKP : MateClosed P K)
    (hK : K⊆anchoredRowDomain D P) :
    (closeRows D fuel P K hA hKP).1⊆anchoredRowDomain D P:=by
  induction fuel generalizing K with
  | zero=>exact hK
  | succ fuel ih=>
    by_cases h : HasRowFrontier D K
    · have hp:=rowFrontier_spec D K h
      have hm:=Finset.mem_filter.mp (hK hp.1)
      have hnext : rowUpdate P D.row K (D.row (rowFrontier D K h).1)⊆anchoredRowDomain D P:=by
        intro z hz
        rcases Finset.mem_union.mp hz with hz|hz
        · exact hK hz
        · rcases Finset.mem_union.mp hz with hz|hz
          · have he:=(Finset.mem_filter.mp hz).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he];exact hm.2⟩
          · obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hz
            apply (anchoredRowDomain_mate_iff D P y).mpr
            have he:=(Finset.mem_filter.mp hy).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he];exact hm.2⟩
      simpa only [closeRows,dite_eq_left h] using ih _ _ (rowUpdate_mateClosed P D.row K hKP _) hnext
    · simpa only [closeRows,dite_eq_right h] using hK

 theorem anchoredDomain_le_of_closed (D : Data X R) (P : Wick.Pairing (id : X→ X))
    (K : Finset X) (hA : anchors D⊆K) (hKP : MateClosed P K) (hrow : RowClosed D K) :
    anchoredRowDomain D P⊆K:=by
  let L : R→ Prop:=fun r=>∀z,D.row z=r→ z∈K
  have hL (z : X) : L (D.row z) ↔ z∈K:=by
    constructor
    · exact fun h=>h z rfl
    · exact fun hz y hy=>hrow z hz y hy.symm
  have hmate (z : X) : P.val z∈K ↔ z∈K:=by
    refine ⟨fun hz=>?_,hKP z⟩
    simpa only [P.property.1] using hKP (P.val z) hz
  have hset : imageSetoid P D.row≤ Setoid.ker L:=by
    apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | edge z=>exact propext ((hL (P.val z)).trans ((hmate z).trans (hL z).symm))
  intro z hz
  obtain ⟨r,hr,hzr⟩:=(Finset.mem_filter.mp hz).2
  have hroot : L r:=fun y hy=>hA (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy.symm ▸ hr⟩)
  have hh:=hset hzr
  change L (D.row z)=L r at hh
  exact ((hL z).mp (hh.mpr hroot))

 theorem initial_closeRows_domain (D : Data X R) (P : Wick.Pairing (id : X→ X)) :
    (closeRows D (Fintype.card X) P (initial P (anchors D))
      (initial_contains P _) (initial_mateClosed P _)).1=anchoredRowDomain D P:=by
  apply Finset.Subset.antisymm
  · apply closeRows_le_anchoredDomain
    intro z hz
    rcases Finset.mem_union.mp hz with hz|hz
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨D.row z,(Finset.mem_filter.mp hz).2,(imageSetoid P D.row).refl _⟩⟩
    · obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hz
      apply (anchoredRowDomain_mate_iff D P y).mpr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨D.row y,(Finset.mem_filter.mp hy).2,(imageSetoid P D.row).refl _⟩⟩
  · apply anchoredDomain_le_of_closed
    · exact (initial_contains P _).trans (closeRows_contains D _ P _ _ _)
    · exact closeRows_mateClosed D _ P _ _ _
    · exact closeRows_rowClosed D _ P _ _ _ (by omega)


noncomputable def incompleteRows (D : Data X R) (U K : Finset X) : Finset R:=
  Finset.univ.filter (fun r=>∃z∈U,D.row z=r ∧ z∉K)

private theorem incompleteRows_step_lt (D : Data X R) (P : Wick.Pairing (id : X→ X))
    (U K : Finset X) (hK : K⊆U) (hU : RowClosed D U) (x y : X)
    (hx : x∈K) (hy : y∉K) (hxy : D.row x=D.row y) :
    (incompleteRows D U (rowUpdate P D.row K (D.row x))).card<(incompleteRows D U K).card:=by
  have hsub : incompleteRows D U (rowUpdate P D.row K (D.row x))⊆incompleteRows D U K:=by
    intro r hr
    obtain ⟨z,hz,hzr,hzn⟩:=(Finset.mem_filter.mp hr).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨z,hz,hzr,fun hzK=>hzn (rowUpdate_contains P D.row K _ hzK)⟩⟩
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨hsub,?_⟩
  intro heq
  have hr : D.row x∈incompleteRows D U K:=Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,⟨y,hU x (hK hx) y hxy,hxy.symm,hy⟩⟩
  have hn : D.row x∈incompleteRows D U (rowUpdate P D.row K (D.row x)):=heq.symm ▸ hr
  obtain ⟨z,hz,hzr,hzn⟩:=(Finset.mem_filter.mp hn).2
  apply hzn
  exact Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzr⟩))

 theorem closeRows_word_length_le (D : Data X R) (fuel : ℕ) (P : Wick.Pairing (id : X→ X))
    (U K : Finset X) (hA : anchors D⊆K) (hKP : MateClosed P K)
    (hUP : MateClosed P U) (hUrow : RowClosed D U) (hK : K⊆U) :
    (closeRows D fuel P K hA hKP).2.length≤(incompleteRows D U K).card:=by
  induction fuel generalizing K with
  | zero=>simp only [closeRows,List.length_nil];exact Nat.zero_le _
  | succ fuel ih=>
    by_cases h : HasRowFrontier D K
    · have hp:=rowFrontier_spec D K h
      have hlt:=incompleteRows_step_lt D P U K hK hUrow _ _ hp.1 hp.2.1 hp.2.2
      have hnext : rowUpdate P D.row K (D.row (rowFrontier D K h).1)⊆U:=by
        intro z hz
        rcases Finset.mem_union.mp hz with hz|hz
        · exact hK hz
        · rcases Finset.mem_union.mp hz with hz|hz
          · exact hUrow _ (hK hp.1) z (Finset.mem_filter.mp hz).2.symm
          · obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hz
            exact hUP y (hUrow _ (hK hp.1) y (Finset.mem_filter.mp hy).2.symm)
      have hi:=ih _ (hA.trans (rowUpdate_contains P D.row K _))
        (rowUpdate_mateClosed P D.row K hKP _) hnext
      simp only [closeRows,dite_eq_left h,List.length_cons]
      omega
    · simp only [closeRows,dite_eq_right h,List.length_nil];exact Nat.zero_le _

 theorem initial_closeRows_word_length_le (D : Data X R) (P : Wick.Pairing (id : X→ X)) :
    (closeRows D (Fintype.card X) P (initial P (anchors D))
      (initial_contains P _) (initial_mateClosed P _)).2.length≤
      (((anchoredRowDomain D P).image D.row)\D.badRows).card:=by
  have hUrow : RowClosed D (anchoredRowDomain D P):=by
    intro x hx y hxy
    have hm:=(Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxy ▸ hm⟩
  have hUP : MateClosed P (anchoredRowDomain D P):=
    fun z hz=>(anchoredRowDomain_mate_iff D P z).mpr hz
  have hK : initial P (anchors D)⊆anchoredRowDomain D P:=by
    have h:=closeRows_contains D (Fintype.card X) P (initial P (anchors D))
      (initial_contains P _) (initial_mateClosed P _)
    rw [initial_closeRows_domain] at h
    exact h
  apply (closeRows_word_length_le D _ P _ _ _ _ hUP hUrow hK).trans
  apply Finset.card_le_card
  intro r hr
  obtain ⟨z,hz,hzr,hzn⟩:=(Finset.mem_filter.mp hr).2
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_image.mpr ⟨z,hz,hzr⟩,?_⟩
  intro hb
  apply hzn
  exact initial_contains P _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzr.symm ▸ hb⟩)

/-- The later circle phase cannot newly reach an anchor-containing row class. -/
 theorem unseen_row_class_avoids_bad (D : Data X R) (P : Wick.Pairing (id : X→ X))
    (K : Finset X) (hK : anchoredRowDomain D P⊆K) (x : X) (hx : x∉K)
    (r : R) (hr : (imageSetoid P D.row).r r (D.row x)) : r∉D.badRows:=by
  intro hb
  apply hx
  apply hK
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨r,hb,(imageSetoid P D.row).symm hr⟩⟩

end Canonical
end EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots

end

/-! ## `matching_anchor_continuation_count` -/

section

/-! # One original address per anchored row-continuation cell

In a row class with a anchor rows and m other rows, m is paid by the
actual continuation plus one exception only when a=1. The canonical
row-closure word therefore has this genuine generated-class bound.
The one-anchor exceptions are retained, not assumed defect-funded.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical
variable {R X : Type*} [Fintype R] [Fintype X]
noncomputable local instance (s : Setoid R) : Fintype (Quotient s):=Fintype.ofFinite _

noncomputable def singleAnchorClasses (s : Setoid R) (B : Finset R) : Finset (Quotient s):=
  Finset.univ.filter (fun C=>(B.filter (fun r=>Quotient.mk s r=C)).card=1)

noncomputable def anchoredNonanchorRows (s : Setoid R) (B : Finset R) : Finset R:=
  (Finset.univ.filter (fun r=>∃b∈B,s.r r b))\B

 theorem anchored_nonanchor_card_le (s : Setoid R) (B : Finset R) :
    (anchoredNonanchorRows s B).card≤ quotientContinuationCost s+(singleAnchorClasses s B).card:=by
  let H:=anchoredNonanchorRows s B
  have hp (C : Quotient s) : (H.filter (fun r=>Quotient.mk s r=C)).card≤
      (quotientPhysicalSupport s C).card-2+
        (if (B.filter (fun r=>Quotient.mk s r=C)).card=1 then 1 else 0):=by
    let U:=H.filter (fun r=>Quotient.mk s r=C)
    let A:=B.filter (fun r=>Quotient.mk s r=C)
    let T:=quotientPhysicalSupport s C
    by_cases hu : U.Nonempty
    · have ha : A.Nonempty:=by
        obtain ⟨r,hr⟩:=hu
        obtain ⟨hrH,hrC⟩:=Finset.mem_filter.mp hr
        obtain ⟨b,hb,hrb⟩:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hrH).1).2
        exact ⟨b,Finset.mem_filter.mpr ⟨hb,(Quotient.sound hrb).symm.trans hrC⟩⟩
      have hd : Disjoint U A:=by
        apply Finset.disjoint_left.mpr
        intro r hrU hrA
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hrU).1).2 (Finset.mem_filter.mp hrA).1
      have hsub : U∪A⊆T:=by
        intro r hr
        rcases Finset.mem_union.mp hr with hr|hr
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hr).2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hr).2⟩
      have hle:=Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd] at hle
      have hapos:=Finset.card_pos.mpr ha
      by_cases h1 : A.card=1
      · change U.card≤ T.card-2+(if A.card=1 then 1 else 0)
        rw [ite_eq_left h1]
        omega
      · change U.card≤ T.card-2+(if A.card=1 then 1 else 0)
        rw [ite_eq_right h1]
        omega
    · have hz : U.card=0:=Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hu)
      change U.card≤_
      rw [hz]
      exact Nat.zero_le _
  have hsum:=Finset.sum_le_sum (fun C (_ : C∈(Finset.univ : Finset (Quotient s)))=>hp C)
  have hleft : (∑C : Quotient s,(H.filter (fun r=>Quotient.mk s r=C)).card)=H.card:=by
    simpa only [Finset.mem_univ,Finset.filter_true] using
      Finset.sum_card_fiberwise_eq_card_filter H (Finset.univ : Finset (Quotient s)) (Quotient.mk s)
  have hsingle : (∑C : Quotient s,if (B.filter (fun r=>Quotient.mk s r=C)).card=1 then (1 : ℕ) else 0)=
      (singleAnchorClasses s B).card:=by
    simpa only [singleAnchorClasses,Nat.cast_id] using Finset.sum_boole (R:=ℕ)
      (fun C : Quotient s=>(B.filter (fun r=>Quotient.mk s r=C)).card=1) Finset.univ
  simpa only [Finset.sum_add_distrib,hleft,hsingle,quotientContinuationCost] using hsum

 theorem initial_closeRows_word_le_continuation (D : Data X R) (P : Wick.Pairing (id : X→ X)) :
    (closeRows D (Fintype.card X) P (initial P (anchors D))
      (initial_contains P _) (initial_mateClosed P _)).2.length≤
      quotientContinuationCost (MatchingFiber.imageSetoid P D.row)+
        (singleAnchorClasses (MatchingFiber.imageSetoid P D.row) D.badRows).card:=by
  apply (initial_closeRows_word_length_le D P).trans
  apply (Finset.card_le_card (show ((anchoredRowDomain D P).image D.row)\D.badRows⊆
      anchoredNonanchorRows (MatchingFiber.imageSetoid P D.row) D.badRows from ?_)).trans
    (anchored_nonanchor_card_le _ _)
  intro r hr
  obtain ⟨hrI,hrB⟩:=Finset.mem_sdiff.mp hr
  obtain ⟨x,hx,hxr⟩:=Finset.mem_image.mp hrI
  obtain ⟨b,hb,hxb⟩:=(Finset.mem_filter.mp hx).2
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,⟨b,hb,hxr ▸ hxb⟩⟩,hrB⟩

end Canonical
end EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots

end

/-! ## `matching_profile_count` -/

section

/-! # Exact profile factors for canonical alternating original-slot records

The row and circle queues are separate: no independent choice of packet
kinds is counted. Circle continuation lengths cost one stars-and-bars
factor, retaining its factorial denominator. No bound on the computed
address profile or on the original root seed alphabet is assumed here.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical
variable {X R Z : Type*} [Fintype X] [Fintype R]

abbrev FixedList (A : Type*) (n : ℕ):={L : List A //L.length=n}
abbrev LengthProfile (p a : ℕ):={v : Fin p→ℕ //∑i,v i=a}
abbrev ListLengthProfile (p a : ℕ):={L : List ℕ //L.length=p ∧ L.sum=a}

noncomputable instance lengthProfileFinite (p a : ℕ) : Finite (LengthProfile p a):=
  Finite.of_equiv (Sym (Fin p) a) (Sym.equivNatSumOfFintype (Fin p) a)

 theorem lengthProfile_card (p a : ℕ) : Nat.card (LengthProfile p a)=(p+a-1).choose a:=by
  rw [Nat.card_congr (Sym.equivNatSumOfFintype (Fin p) a).symm,
    Nat.card_eq_fintype_card,Sym.card_sym_eq_choose,Fintype.card_fin]

noncomputable def listProfileMap (p a : ℕ) (L : ListLengthProfile p a) : LengthProfile p a:=by
  let e:=Equiv.vectorEquivFin ℕ p
  let v : List.Vector ℕ p:=⟨L.val,L.property.1⟩
  refine ⟨e v,?_⟩
  have h : List.ofFn (e v)=L.val:=by
    calc
      _=(List.Vector.ofFn (e v)).toList:=(List.Vector.toList_ofFn _).symm
      _=v.toList:=congrArg List.Vector.toList (e.symm_apply_apply v)
      _=L.val:=rfl
  have hs:=congrArg List.sum h
  rw [List.sum_ofFn] at hs
  exact hs.trans L.property.2

 theorem listProfileMap_injective (p a : ℕ) : Function.Injective (listProfileMap p a):=by
  intro L M h
  have hh:=congrArg Subtype.val h
  dsimp only [listProfileMap] at hh
  have hv:=(Equiv.vectorEquivFin ℕ p).injective hh
  have hval : L.val=M.val:=congrArg (fun v : List.Vector ℕ p=>v.val) hv
  exact Subtype.ext hval

noncomputable instance listLengthProfileFinite (p a : ℕ) : Finite (ListLengthProfile p a):=
  Finite.of_injective (listProfileMap p a) (listProfileMap_injective p a)

 theorem listLengthProfile_card_le (p a : ℕ) : Nat.card (ListLengthProfile p a)≤(p+a-1).choose a:=by
  have h:=Nat.card_le_card_of_injective (listProfileMap p a) (listProfileMap_injective p a)
  simpa only [lengthProfile_card] using h

noncomputable instance fixedListFinite (A : Type*) [Finite A] (n : ℕ) : Finite (FixedList A n):=
  Finite.of_equiv (Fin n→ A) (Equiv.vectorEquivFin A n).symm

 theorem fixedList_card (A : Type*) [Finite A] (n : ℕ) : Nat.card (FixedList A n)=Nat.card A^n:=by
  change Nat.card (List.Vector A n)=Nat.card A^n
  rw [Nat.card_congr (Equiv.vectorEquivFin A n),Nat.card_fun,Nat.card_fin]

abbrev ProfileRecord (X : Type*) (r p a : ℕ):=
  FixedList X r × (ListLengthProfile p a × FixedList X a)

 theorem profileRecord_card_le (r p a : ℕ) :
    Nat.card (ProfileRecord X r p a)≤ Nat.card X^(r+a)*(p+a-1).choose a:=by
  rw [Nat.card_prod,Nat.card_prod,fixedList_card,fixedList_card]
  calc
    Nat.card X^r*(Nat.card (ListLengthProfile p a)*Nat.card X^a)≤
        Nat.card X^r*((p+a-1).choose a*Nat.card X^a):=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (listLengthProfile_card_le p a))
    _=Nat.card X^(r+a)*(p+a-1).choose a:=by rw [pow_add];ring

/-- The factorial in the profile count is retained for joint geometric sums. -/
 theorem lengthProfile_choose_factorial_le (p a : ℕ) :
    (p+a-1).choose a*a.factorial≤(p+a)^a:=by
  calc
    (p+a-1).choose a*a.factorial=p.ascFactorial a:=by
      simpa only [Nat.mul_comm] using (Nat.ascFactorial_eq_factorial_mul_choose' p a).symm
    _≤(p+1).ascFactorial a:=Nat.ascFactorial_le a (Nat.le_succ p)
    _≤(p+a)^a:=Nat.ascFactorial_le_pow_add p a

 theorem profileRecord_card_mul_factorial_le (r p a : ℕ) :
    Nat.card (ProfileRecord X r p a)*a.factorial≤ Nat.card X^(r+a)*(p+a)^a:=by
  calc
    Nat.card (ProfileRecord X r p a)*a.factorial≤
        (Nat.card X^(r+a)*(p+a-1).choose a)*a.factorial:=
      Nat.mul_le_mul_right _ (profileRecord_card_le (X:=X) r p a)
    _=Nat.card X^(r+a)*((p+a-1).choose a*a.factorial):=by ring
    _≤ Nat.card X^(r+a)*(p+a)^a:=Nat.mul_le_mul_left _ (lengthProfile_choose_factorial_le p a)

 theorem encode_statistics (D : Data X R) (hD : Covered D) (fuel : ℕ)
    (P : Wick.Pairing (id : X→ X)) (K : Finset X) (hA : anchors D⊆K) (hKP : MateClosed P K) :
    (circleTargets (encode D hD fuel P K hA hKP)).length=
      (circleLengths (encode D hD fuel P K hA hKP)).sum ∧
    (rowTargets (encode D hD fuel P K hA hKP)).length+
      (circleLengths (encode D hD fuel P K hA hKP)).length≤ fuel:=by
  induction fuel generalizing K with
  | zero=>
    change (0 : ℕ)=0 ∧ 0+0≤0
    exact ⟨rfl,Nat.le_refl _⟩
  | succ fuel ih=>
    by_cases hK : K=Finset.univ
    · simpa only [encode,dite_eq_left hK,circleTargets,circleLengths,rowTargets,List.length_nil,List.sum_nil] using
        (show (0 : ℕ)=0 ∧ (0 : ℕ)+0≤ fuel+1 from ⟨rfl,by omega⟩)
    · simp only [encode,dite_eq_right hK]
      split_ifs with hr
      · have hi:=ih (rowUpdate P D.row K (D.row (frontier D hD K hA hK).1))
          (hA.trans (rowUpdate_contains P D.row K _)) (rowUpdate_mateClosed P D.row K hKP _)
        simp only [circleTargets,circleLengths,rowTargets,List.length_cons]
        exact ⟨hi.1,by omega⟩
      · have hi:=ih (circleUpdate P D.circle K (frontier D hD K hA hK).1)
          (hA.trans Finset.subset_union_left) (circleUpdate_mateClosed P D.circle K hKP _)
        simp only [circleTargets,circleLengths,rowTargets,List.length_cons,List.length_append,
          originalCircleTargets_length,List.sum_cons]
        exact ⟨by omega,by omega⟩

noncomputable def runRecord (D : Data X R) (hD : Covered D) (P : Wick.Pairing (id : X→ X)) :
    List X×(List ℕ×List X):=
  record (encode D hD (Fintype.card X) P (initial P (anchors D))
    (initial_contains P _) (initial_mateClosed P _))

def HasProfile (D : Data X R) (hD : Covered D) (P : Wick.Pairing (id : X→ X)) (r p a : ℕ) : Prop:=
  (runRecord D hD P).1.length=r ∧ (runRecord D hD P).2.1.length=p ∧
    (runRecord D hD P).2.1.sum=a ∧ (runRecord D hD P).2.2.length=a

 theorem runRecord_has_computed_profile (D : Data X R) (hD : Covered D)
    (P : Wick.Pairing (id : X→ X)) :
    HasProfile D hD P (runRecord D hD P).1.length (runRecord D hD P).2.1.length
      (runRecord D hD P).2.1.sum:=by
  refine ⟨rfl,rfl,rfl,?_⟩
  exact (encode_statistics D hD (Fintype.card X) P (initial P (anchors D))
    (initial_contains P _) (initial_mateClosed P _)).1

 theorem runRecord_packet_count_le (D : Data X R) (hD : Covered D)
    (P : Wick.Pairing (id : X→ X)) :
    (runRecord D hD P).1.length+(runRecord D hD P).2.1.length≤ Fintype.card X:=
  (encode_statistics D hD (Fintype.card X) P (initial P (anchors D))
    (initial_contains P _) (initial_mateClosed P _)).2

def ProfileFamily (D : Data X R) (hD : Covered D) (r p a : ℕ):=
  {P : Wick.Pairing (id : X→ X) //Valid D P ∧ HasProfile D hD P r p a}

noncomputable def profileFamilyRecord (D : Data X R) (hD : Covered D) (r p a : ℕ)
    (seed : Wick.Pairing (id : X→ X)→ Z) (P : ProfileFamily D hD r p a) : Z×ProfileRecord X r p a:=
  (seed P.val,⟨(runRecord D hD P.val).1,P.property.2.1⟩,
    ⟨(runRecord D hD P.val).2.1,P.property.2.2.1,P.property.2.2.2.1⟩,
    ⟨(runRecord D hD P.val).2.2,P.property.2.2.2.2⟩)

 theorem profileFamilyRecord_injective (D : Data X R) (hD : Covered D) (r p a : ℕ)
    (seed : Wick.Pairing (id : X→ X)→ Z)
    (hseed : ∀P G,Valid D P→ Valid D G→ seed P=seed G→∀x∈anchors D,P.val x=G.val x) :
    Function.Injective (profileFamilyRecord D hD r p a seed):=by
  intro P G h
  have hs : seed P.val=seed G.val:=congrArg Prod.fst h
  have hr : (runRecord D hD P.val).1=(runRecord D hD G.val).1:=
    congrArg (fun v : Z×ProfileRecord X r p a=>v.2.1.val) h
  have hp : (runRecord D hD P.val).2.1=(runRecord D hD G.val).2.1:=
    congrArg (fun v : Z×ProfileRecord X r p a=>v.2.2.1.val) h
  have ha : (runRecord D hD P.val).2.2=(runRecord D hD G.val).2.2:=
    congrArg (fun v : Z×ProfileRecord X r p a=>v.2.2.2.val) h
  apply Subtype.ext
  apply initial_encode_injective D hD P.val G.val P.property.1 G.property.1
    (hseed P.val G.val P.property.1 G.property.1 hs)
  exact Prod.ext hr (Prod.ext hp ha)

/-- A computed-profile bound; it supplies no unproved defect-to-profile estimate. -/
 theorem profileFamily_card_le (D : Data X R) (hD : Covered D) (r p a : ℕ)
    [Finite Z] (seed : Wick.Pairing (id : X→ X)→ Z)
    (hseed : ∀P G,Valid D P→ Valid D G→ seed P=seed G→∀x∈anchors D,P.val x=G.val x) :
    Nat.card (ProfileFamily D hD r p a)≤
      Nat.card Z*Nat.card X^(r+a)*(p+a-1).choose a:=by
  have h:=Nat.card_le_card_of_injective (profileFamilyRecord D hD r p a seed)
    (profileFamilyRecord_injective D hD r p a seed hseed)
  rw [Nat.card_prod] at h
  calc
    _≤ Nat.card Z*Nat.card (ProfileRecord X r p a):=h
    _≤ Nat.card Z*(Nat.card X^(r+a)*(p+a-1).choose a):=
      Nat.mul_le_mul_left _ (profileRecord_card_le (X:=X) r p a)
    _=Nat.card Z*Nat.card X^(r+a)*(p+a-1).choose a:=by ring

 theorem profileFamily_card_mul_factorial_le (D : Data X R) (hD : Covered D) (r p a : ℕ)
    [Finite Z] (seed : Wick.Pairing (id : X→ X)→ Z)
    (hseed : ∀P G,Valid D P→ Valid D G→ seed P=seed G→∀x∈anchors D,P.val x=G.val x) :
    Nat.card (ProfileFamily D hD r p a)*a.factorial≤
      Nat.card Z*Nat.card X^(r+a)*(p+a)^a:=by
  have h:=Nat.mul_le_mul_right a.factorial (profileFamily_card_le D hD r p a seed hseed)
  calc
    _≤(Nat.card Z*Nat.card X^(r+a)*(p+a-1).choose a)*a.factorial:=h
    _=(Nat.card Z*Nat.card X^(r+a))*((p+a-1).choose a*a.factorial):=by ring
    _≤ Nat.card Z*Nat.card X^(r+a)*(p+a)^a:=
      Nat.mul_le_mul_left _ (lengthProfile_choose_factorial_le p a)

end Canonical
end EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots

end

/-! ## `matching_entered_packet_count` -/

section

/-! The relative row decoder records one target list and one bit for
 each entered row class. The lengths form ONE weak composition. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical
variable {X : Type*}

abbrev EnteredPackets (X : Type*) (r a : ℕ) :=
  {L : List (List X×Fin 2) //L.length=r ∧(L.flatMap Prod.fst).length=a}
abbrev EnteredPacketRecord (X : Type*) (r a : ℕ) :=
  ListLengthProfile r a×(FixedList (Fin 2) r×FixedList X a)

private theorem entered_flat_length (L : List (List X×Fin 2)) :
    (L.flatMap Prod.fst).length=(L.map (fun p=>p.1.length)).sum := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,ih]

def enteredPacketRecord {r a : ℕ} (L : EnteredPackets X r a) : EnteredPacketRecord X r a :=
  (⟨L.val.map (fun p=>p.1.length),by simpa only [List.length_map] using L.property.1,
    (entered_flat_length L.val).symm.trans L.property.2⟩,
    (⟨L.val.map Prod.snd,by simpa only [List.length_map] using L.property.1⟩,
      ⟨L.val.flatMap Prod.fst,L.property.2⟩))

private theorem enteredPackets_ext (L M : List (List X×Fin 2))
    (hlen : L.map (fun p=>p.1.length)=M.map (fun p=>p.1.length))
    (hbits : L.map Prod.snd=M.map Prod.snd)
    (htargets : L.flatMap Prod.fst=M.flatMap Prod.fst) : L=M := by
  induction L generalizing M with
  | nil => cases M with
    | nil => rfl
    | cons q M => cases hlen
  | cons p L ih => cases M with
    | nil => cases hlen
    | cons q M =>
      have hl := List.cons.inj hlen
      have hb := List.cons.inj hbits
      have ht : p.1++L.flatMap Prod.fst=q.1++M.flatMap Prod.fst := htargets
      have hs := List.append_inj ht hl.1
      have hp : p=q := Prod.ext hs.1 hb.1
      subst q
      exact congrArg (List.cons p) (ih M hl.2 hb.2 hs.2)

theorem enteredPacketRecord_injective (r a : ℕ) :
    Function.Injective (enteredPacketRecord (X:=X) (r:=r) (a:=a)) := by
  intro L M h
  apply Subtype.ext
  exact enteredPackets_ext L.val M.val
    (congrArg (fun z : EnteredPacketRecord X r a=>z.1.val) h)
    (congrArg (fun z : EnteredPacketRecord X r a=>z.2.1.val) h)
    (congrArg (fun z : EnteredPacketRecord X r a=>z.2.2.val) h)

noncomputable instance enteredPacketsFinite [Finite X] (r a : ℕ) : Finite (EnteredPackets X r a) :=
  Finite.of_injective (enteredPacketRecord (X:=X)) (enteredPacketRecord_injective r a)

theorem enteredPacketRecord_card_le [Finite X] (r a : ℕ) :
    Nat.card (EnteredPacketRecord X r a)≤
      (r+a-1).choose a*2^r*Nat.card X^a := by
  rw [Nat.card_prod,Nat.card_prod,fixedList_card,fixedList_card,Nat.card_fin]
  calc
    _≤(r+a-1).choose a*(2^r*Nat.card X^a) :=
      Nat.mul_le_mul_right _ (listLengthProfile_card_le r a)
    _=_ := by ring

theorem enteredPackets_card_le [Finite X] (r a : ℕ) :
    Nat.card (EnteredPackets X r a)≤2^(a+2*r)*Nat.card X^a := by
  have hc : (r+a-1).choose a≤2^(r+a) :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _≤ Nat.card (EnteredPacketRecord X r a) :=
      Nat.card_le_card_of_injective _ (enteredPacketRecord_injective r a)
    _≤(r+a-1).choose a*2^r*Nat.card X^a := enteredPacketRecord_card_le r a
    _≤2^(r+a)*2^r*Nat.card X^a := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _=_ := by rw [←pow_add];congr 2;omega
end EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical

end

/-! ## `matching_mixed_queue_count` -/

section

/-! Three complete queue profiles suffice: one H2 prefix, one final row,
and one final circle profile. The number of profiles is independent of
the number of components. All four address queues share a total cap. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical
variable {X : Type*}

abbrev MixedQueueRecord (X : Type*) (rb rf cf aA aB aR aC : ℕ) :=
  FixedList X aA × (EnteredPacketRecord X rb aB ×
    (EnteredPacketRecord X rf aR × (ListLengthProfile cf aC × FixedList X aC)))

theorem enteredPacketRecord_card_exp_le [Finite X] (r a : ℕ) :
    Nat.card (EnteredPacketRecord X r a) ≤ 2^(a+2*r)*Nat.card X^a := by
  have hc : (r+a-1).choose a ≤ 2^(r+a) :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ (r+a-1).choose a*2^r*Nat.card X^a := enteredPacketRecord_card_le r a
    _ ≤ 2^(r+a)*2^r*Nat.card X^a := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _ = _ := by rw [← pow_add]; congr 2; omega

theorem listLengthProfile_card_exp_le (r a : ℕ) :
    Nat.card (ListLengthProfile r a) ≤ 2^(r+a) :=
  (listLengthProfile_card_le r a).trans
    ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem mixedQueueRecord_card_le [Finite X] (rb rf cf aA aB aR aC : ℕ) :
    Nat.card (MixedQueueRecord X rb rf cf aA aB aR aC) ≤
      2^(aB+aR+aC+2*rb+2*rf+cf)*Nat.card X^(aA+aB+aR+aC) := by
  change Nat.card (FixedList X aA × (EnteredPacketRecord X rb aB ×
    (EnteredPacketRecord X rf aR × (ListLengthProfile cf aC × FixedList X aC)))) ≤ _
  rw [Nat.card_prod (FixedList X aA) _,Nat.card_prod (EnteredPacketRecord X rb aB) _,
    Nat.card_prod (EnteredPacketRecord X rf aR) _,Nat.card_prod (ListLengthProfile cf aC) _,
    fixedList_card,fixedList_card]
  calc
    _ ≤ Nat.card X^aA * ((2^(aB+2*rb)*Nat.card X^aB) *
        ((2^(aR+2*rf)*Nat.card X^aR) * (2^(cf+aC)*Nat.card X^aC))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (enteredPacketRecord_card_exp_le rb aB)
        (Nat.mul_le_mul (enteredPacketRecord_card_exp_le rf aR)
          (Nat.mul_le_mul_right _ (listLengthProfile_card_exp_le cf aC))))
    _ = _ := by simp only [pow_add,pow_mul]; ring

abbrev BoundedQueueIndex (B A : ℕ) :=
  {v : (Fin 3 → Fin (B+1)) × (Fin 4 → Fin (A+1)) //
    ∑i : Fin 4, (v.2 i).val ≤ A}

noncomputable instance boundedQueueIndexFintype (B A : ℕ) : Fintype (BoundedQueueIndex B A) :=
  Fintype.ofFinite _

theorem boundedQueueIndex_card_le (B A : ℕ) :
    Nat.card (BoundedQueueIndex B A) ≤ (B+1)^3*(A+1)^4 := by
  have h := Nat.card_le_card_of_injective
    (Subtype.val : BoundedQueueIndex B A → (Fin 3 → Fin (B+1)) × (Fin 4 → Fin (A+1)))
    Subtype.val_injective
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_fin] using h

abbrev BoundedMixedQueueRecord (X : Type*) (B A : ℕ) :=
  Σv : BoundedQueueIndex B A,
    MixedQueueRecord X (v.val.1 0).val (v.val.1 1).val (v.val.1 2).val
      (v.val.2 0).val (v.val.2 1).val (v.val.2 2).val (v.val.2 3).val

theorem boundedMixedQueueRecord_card_le [Finite X] (B A : ℕ) (hX : 1 ≤ Nat.card X) :
    Nat.card (BoundedMixedQueueRecord X B A) ≤
      ((B+1)^3*(A+1)^4)*2^(A+5*B)*Nat.card X^A := by
  have hterm (v : BoundedQueueIndex B A) :
      Nat.card (MixedQueueRecord X (v.val.1 0).val (v.val.1 1).val (v.val.1 2).val
        (v.val.2 0).val (v.val.2 1).val (v.val.2 2).val (v.val.2 3).val) ≤
      2^(A+5*B)*Nat.card X^A := by
    have ha : (v.val.2 0).val+(v.val.2 1).val+(v.val.2 2).val+(v.val.2 3).val ≤ A := by
      simpa [Fin.sum_univ_succ,add_assoc] using v.property
    have h0 := (v.val.1 0).isLt
    have h1 := (v.val.1 1).isLt
    have h2 := (v.val.1 2).isLt
    apply (mixedQueueRecord_card_le _ _ _ _ _ _ _).trans
    apply Nat.mul_le_mul
    · exact Nat.pow_le_pow_right (by decide) (by omega)
    · exact Nat.pow_le_pow_right hX (by omega)
  change Nat.card (Σv : BoundedQueueIndex B A,
    MixedQueueRecord X (v.val.1 0).val (v.val.1 1).val (v.val.1 2).val
      (v.val.2 0).val (v.val.2 1).val (v.val.2 2).val (v.val.2 3).val) ≤ _
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑_v : BoundedQueueIndex B A, 2^(A+5*B)*Nat.card X^A :=
      Finset.sum_le_sum (fun v _ => hterm v)
    _ = Nat.card (BoundedQueueIndex B A)*(2^(A+5*B)*Nat.card X^A) := by
      simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]
    _ ≤ ((B+1)^3*(A+1)^4)*(2^(A+5*B)*Nat.card X^A) :=
      Nat.mul_le_mul_right _ (boundedQueueIndex_card_le B A)
    _ = _ := by ring

private theorem queue_succ_le_two_pow (N : ℕ) : N+1 ≤ 2^N := by
  induction N with
  | zero => norm_num
  | succ N ih => rw [pow_succ]; omega

/-- Even seven scalar counters cost only a constant to the total size.
No component receives a separate size-dependent profile factor. -/
theorem mixedQueue_control_le (N A : ℕ) (hN : 1 ≤ N) (hA : A ≤ 329*N) :
    (((4*N+1)^3*(A+1)^4)*2^(A+5*(4*N))) ≤ 2^(398*N) := by
  have hB : 4*N+1 ≤ 2^(3*N) := by
    calc
      _ ≤ 4*(N+1) := by omega
      _ ≤ 4*2^N := Nat.mul_le_mul_left _ (queue_succ_le_two_pow N)
      _ = 2^(N+2) := by rw [pow_add]; norm_num; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hAc : A+1 ≤ 2^(10*N) := by
    calc
      _ ≤ 512*(N+1) := by omega
      _ ≤ 512*2^N := Nat.mul_le_mul_left _ (queue_succ_le_two_pow N)
      _ = 2^(N+9) := by rw [pow_add]; norm_num; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ ((2^(3*N))^3*(2^(10*N))^4)*2^(349*N) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hB _)
        (Nat.pow_le_pow_left hAc _))
        (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by rw [←pow_mul,←pow_mul,←pow_add,←pow_add]; congr 1; ring

end EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical

end
