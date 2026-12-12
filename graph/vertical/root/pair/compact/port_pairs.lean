import graph.vertical.root.pair.source.partial_collision
import graph.vertical.root.pair.structural.source_at_length
import graph.vertical.root.pair.selected.clean_circle_classes
import graph.stationary.two_walk_clean

/-! The properness retained by the exact partial source-collision sum
is the literal full compact Gram/outer predicate. Its selected two-walk
chart has explicit retained circle-pair constraints, including every
unselected source and response walk. No numerical source injection is
asserted after coalescence. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite CompressedLiftGram HorizontalSpaceSupport FiniteCollision
open CompressedLiftGram.SchurSourcePhysical.TwoWalk
  (setLengths setLengths_left setLengths_right setLengths_other)
variable {B : Type} [Fintype B] {d : ℕ}

def CompactPortProperAt (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ)
    (next : B→ B) (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)
    (g : Quotient (circleSetoidAt σ κ L next P)→ Fin d) : Prop:=
  (∀b,g (Quotient.mk _ (.inl (.inr (b,0))))≠g (Quotient.mk _ (.inl (.inr (b,1)))))∧
  ∀t : B⊕B,∀e : Fin (L t),g (Quotient.mk _ (.inr ⟨t,e,0⟩))≠g (Quotient.mk _ (.inr ⟨t,e,1⟩))

theorem compactPortProperAt_actual_iff
    (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (hσ : ∀b,ProperHorizontalShape (σ b)) (next : B→ B)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l))
    (g : SourceCollision.CircleLabels (stemFamily σ r) κ l next
      (rawPairingEquiv σ r κ l hσ P) d) :
    CompactPortProperAt σ κ (walkLength r l) next P
      (fun q=>g (circleAtActualQuotientEquiv σ r κ l hσ next P q))↔
      SourceCollision.FullCompactPortProper σ r κ l next
        (rawPairingEquiv σ r κ l hσ P) g:=Iff.rfl

namespace SelectedCircles
abbrev PortPairIndex (L : B⊕B→ℕ) (b c : B⊕B):=
  B⊕(Σj : {j : B⊕B //j≠b∧j≠c},Fin (L j.val))

def retainedPortPairEnds (σ : B→ FramedShape) (L : B⊕B→ℕ) (b c : B⊕B) :
    PortPairIndex L b c→ RetainedCircle σ L b c×RetainedCircle σ L b c
  | .inl j=>(.inl (.inr (j,0)),.inl (.inr (j,1)))
  | .inr ⟨j,e⟩=>(.inr ⟨j,e,0⟩,.inr ⟨j,e,1⟩)

noncomputable def retainedPortPairs (σ : B→ FramedShape) (L : B⊕B→ℕ) (b c : B⊕B):=
  indexedEdges (retainedPortPairEnds σ L b c)

theorem retainedPortPair_mem (σ : B→ FramedShape) (L : B⊕B→ℕ) (b c : B⊕B)
    (z : PortPairIndex L b c) :
    retainedPortPairEnds σ L b c z∈retainedPortPairs σ L b c:=by
  unfold retainedPortPairs indexedEdges
  apply List.mem_ofFn.mpr
  exact ⟨(Fintype.equivFin (PortPairIndex L b c)) z,by rw [Equiv.symm_apply_apply]⟩

theorem mem_retainedPortPairs_iff (σ : B→ FramedShape) (L : B⊕B→ℕ) (b c : B⊕B)
    (z : RetainedCircle σ L b c×RetainedCircle σ L b c) :
    z∈retainedPortPairs σ L b c↔∃i : PortPairIndex L b c,retainedPortPairEnds σ L b c i=z:=by
  constructor
  · intro h
    obtain ⟨i,hi⟩:=List.mem_ofFn.mp h
    exact ⟨(Fintype.equivFin (PortPairIndex L b c)).symm i,hi⟩
  · rintro ⟨i,rfl⟩
    exact retainedPortPair_mem σ L b c i

section Chart
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ)
  (b c : B⊕B) (hbc : b≠c) (n k : ℕ) (next : B→ B)
  (P : StationaryTwoWalkSource.RawPairing
    (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c) n k)
local notation "D"=>MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) L b c
local notation "fc"=>retainedFactorCircle σ L b c
local notation "U"=>retainedTrace σ L b c next
local notation "Q"=>MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) L b c hbc n k P
local notation "E"=>circleQuotientChartEquiv σ κ L b c hbc n k next P

theorem compactPortProperAt_chart_iff
    (g : Quotient (circleSetoidAt σ κ (setLengths L b c n k) next Q)→ Fin d) :
    CompactPortProperAt σ κ (setLengths L b c n k) next Q g↔
      StationaryTwoWalkSource.CirclePortPairs D fc U n k P
        (retainedPortPairs σ L b c) (fun q=>g (E q)):=by
  constructor
  · rintro ⟨ho,hg⟩
    refine ⟨?_,?_⟩
    · intro z hz
      obtain ⟨i,rfl⟩:=(mem_retainedPortPairs_iff σ L b c z).mp hz
      cases i with
      | inl j=>exact ho j
      | inr i=>
        rcases i with ⟨j,e⟩
        let e' : Fin (setLengths L b c n k j.val):=⟨e.val,by
          simpa only [setLengths_other L b c j.val n k j.property.1 j.property.2] using e.isLt⟩
        have hh:=hg j.val e'
        simpa [circleQuotientChartEquiv_mk,circleEquiv,circleForward,retainedPortPairEnds,e'] using hh
    · intro ed
      cases ed with
      | inl e=>exact hg b ⟨e.val,by simpa only [setLengths_left L b c hbc n k] using e.isLt⟩
      | inr e=>exact hg c ⟨e.val,by simpa only [setLengths_right L b c n k] using e.isLt⟩
  · rintro ⟨hr,hs⟩
    refine ⟨?_,?_⟩
    · intro j
      exact hr (retainedPortPairEnds σ L b c (.inl j)) (retainedPortPair_mem σ L b c (.inl j))
    · intro j e
      by_cases hjb : j=b
      · subst j
        exact hs (.inl ⟨e.val,by simpa only [setLengths_left L b c hbc n k] using e.isLt⟩)
      · by_cases hjc : j=c
        · subst j
          exact hs (.inr ⟨e.val,by simpa only [setLengths_right L b c n k] using e.isLt⟩)
        · let e' : Fin (L j):=⟨e.val,by simpa only [setLengths_other L b c j n k hjb hjc] using e.isLt⟩
          have hh:=hr (retainedPortPairEnds σ L b c (.inr ⟨⟨j,hjb,hjc⟩,e'⟩))
            (retainedPortPair_mem σ L b c (.inr ⟨⟨j,hjb,hjc⟩,e'⟩))
          simpa [circleQuotientChartEquiv_mk,circleEquiv,circleForward,retainedPortPairEnds,e'] using hh
end Chart
end SelectedCircles
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
