import graph.vertical.root.pair.fixed.source_walk_no_leading
import graph.multi.walk.clean.stopped_last
import graph.finite.collision.terminal_kernel_order
import graph.vertical.root.pair.source.collision_expansion

/-!
# Partial collision

This module collects the following parts, each in its own section:

- `walk_clean_loop_exclusion`: Injected original source-row classes exclude every clean cell whose  two edges lie in the same source walk. This holds for every clean pair,  including zero-unit strands; no primitive stability or sig
- `partial_collision`: Complete original source injections with only EXTERNAL circle collisions expanded. The literal two coordinate ports of every source Gram edge remain unequal in the kernel. This is the complete interna
-/

/-! ## `walk_clean_loop_exclusion` -/

section

/-! Injected original source-row classes exclude every clean cell whose
 two edges lie in the same source walk. This holds for every clean pair,
 including zero-unit strands; no primitive stability or signed-family
 factorization is claimed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]

 omit [Fintype R] [Fintype I] in
 theorem cleanPartner_same_walk_impossible (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (P : RawPairing r l) (b : I)
    (hinj : Function.Injective (fun v : Fin (l b+1)=>Quotient.mk (rowSetoid r α l P)
      (.inr ⟨b,v⟩))) (e f : Fin (l b)) :
    ¬CleanPartner r l P ⟨b,e⟩ ⟨b,f⟩ := by
  rintro ⟨hne,π,η,hm⟩
  have heq (t : Fin 2) : (endpointRow l ⟨b,e⟩ t : Row R I l)=endpointRow l ⟨b,f⟩ (η t) := by
    have hg:=rowSetoid_mate r α l P (gramSlot r l ⟨b,e⟩ 0 t)
    rw [hm 0 t,gramSlot_row,gramSlot_row] at hg
    have hv : (if η t=0 then f.castSucc else f.succ)=(if t=0 then e.castSucc else e.succ):=
      hinj (Quotient.sound hg)
    exact congrArg (fun v : Fin (l b+1)=>(.inr ⟨b,v⟩ : Row R I l)) hv.symm
  have hη0:=(endpointRow_eq_other_edge l (⟨b,e⟩ : Edge l) ⟨b,f⟩ 0 (η 0) (heq 0) hne).2
  have hη1:=(endpointRow_eq_other_edge l (⟨b,e⟩ : Edge l) ⟨b,f⟩ 1 (η 1) (heq 1) hne).2
  have h0:=heq 0
  have h1:=heq 1
  rw [hη0] at h0
  rw [hη1] at h1
  have hv0:=congrArg (fun z : Row R I l=>match z with | .inl _=>0 | .inr w=>w.2.val) h0
  have hv1:=congrArg (fun z : Row R I l=>match z with | .inl _=>0 | .inr w=>w.2.val) h1
  change e.val=f.val+1 at hv0
  change e.val+1=f.val at hv1
  omega
end EllipsoidFitting.Graph.MultiWalkSource

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite VerticalRepeatedRowSplit HorizontalSpaceSupport
variable {B : Type} [Fintype B] {d m : ℕ} {next : B→ B}
variable (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
  (hσ : ∀b,ProperHorizontalShape (σ b))
  (P : MultiWalkSource.RawPairing (retainedDegree σ κ) (walkLength r l))
  (X : SameRawNumericLabels (stemFamily σ r) κ l next (rawPairingEquiv σ r κ l hσ P) d m)

include X in
 theorem sourceWalk_cleanPartner_impossible (b : B) (e f : Fin (r b)) :
    ¬MultiWalkSource.CleanPartner (retainedDegree σ κ) (walkLength r l) P
      ⟨.inr b,e⟩ ⟨.inr b,f⟩ :=
  MultiWalkSource.cleanPartner_same_walk_impossible (retainedDegree σ κ) (retainedAttachment σ)
    (walkLength r l) P (.inr b) (sourceWalk_rowClass_injective σ r κ l hσ P X b) e f
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `partial_collision` -/

section

/-! Complete original source injections with only EXTERNAL circle
collisions expanded. The literal two coordinate ports of every source
Gram edge remain unequal in the kernel. This is the complete internal
signed re-summation, not an assertion about individual full-code terms. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceCollision
open InitialWrapHermite FiniteCollision VerticalRepeatedRowSplit
variable {B : Type} [Fintype B]
noncomputable local instance partialSourceQuotientFintype {A : Type} [Finite A]
    (s : Setoid A) : Fintype (Quotient s):=Fintype.ofFinite _

noncomputable def sourceGramCircle (σ : B→ FramedShape) (r l : B→ℕ)
    (b : B) (e : Fin (r b)) (u : Fin 2) : PhysicalCircle (stemFamily σ r) l:=
  .inl ⟨b,FixedSourceWalk.sourceCircleSplitEquiv (σ b) (r b) (.inr (e,u))⟩

omit [Fintype B] in
theorem sourceGramCircle_ne (σ : B→ FramedShape) (r l : B→ℕ)
    (b : B) (e : Fin (r b)) : sourceGramCircle σ r l b e 0≠sourceGramCircle σ r l b e 1:=by
  intro h
  have hv:=congrArg (fun z : SourceCircles (stemFamily σ r)=>z.2.val) (Sum.inl.inj h)
  have hc : FixedSourceWalk.sourceCircleSplitEquiv (σ b) (r b) (.inr (e,0))=
      FixedSourceWalk.sourceCircleSplitEquiv (σ b) (r b) (.inr (e,1)):=Fin.ext hv
  have hp:=(FixedSourceWalk.sourceCircleSplitEquiv (σ b) (r b)).injective hc
  have h01:=congrArg Prod.snd (Sum.inr.inj hp)
  exact (by decide : (0 : Fin 2)≠1) h01

def InternalSourceCirclePair (σ : B→ FramedShape) (r l : B→ℕ)
    (z : PhysicalCircle (stemFamily σ r) l×PhysicalCircle (stemFamily σ r) l) : Prop:=
  ∃b : B,∃e : Fin (r b),
    z=(sourceGramCircle σ r l b e 0,sourceGramCircle σ r l b e 1)∨
      z=(sourceGramCircle σ r l b e 1,sourceGramCircle σ r l b e 0)

noncomputable def internalSourceCircleFlag (σ : B→ FramedShape) (r l : B→ℕ) :
    PhysicalCircle (stemFamily σ r) l×PhysicalCircle (stemFamily σ r) l→ Bool:=
  fun z=>decide (InternalSourceCirclePair σ r l z)

noncomputable abbrev internalCircleForbiddenPairs (σ : B→ FramedShape) (r l : B→ℕ):=
  (circleForbiddenPairs (stemFamily σ r) l).filter (internalSourceCircleFlag σ r l)
noncomputable abbrev externalCircleForbiddenPairs (σ : B→ FramedShape) (r l : B→ℕ):=
  (circleForbiddenPairs (stemFamily σ r) l).filter (fun z=>!(internalSourceCircleFlag σ r l z))

def SourceGramProper (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing (stemFamily σ r) κ l) {d : ℕ}
    (g : CircleLabels (stemFamily σ r) κ l next P d) : Prop:=
  ∀b : B,∀e : Fin (r b),g (Quotient.mk _ (sourceGramCircle σ r l b e 0))≠
    g (Quotient.mk _ (sourceGramCircle σ r l b e 1))

theorem sourceGramPair_mem_forbidden (σ : B→ FramedShape) (r l : B→ℕ)
    (b : B) (e : Fin (r b)) :
    (sourceGramCircle σ r l b e 0,sourceGramCircle σ r l b e 1)∈
      circleForbiddenPairs (stemFamily σ r) l:=by
  let z : CirclePairIndex (stemFamily σ r):=⟨b,⟨
    (FixedSourceWalk.sourceCircleSplitEquiv (σ b) (r b) (.inr (e,0)),
      FixedSourceWalk.sourceCircleSplitEquiv (σ b) (r b) (.inr (e,1))),by
        intro h
        exact sourceGramCircle_ne σ r l b e (congrArg
          (fun c=>Sum.inl (⟨b,c⟩ : SourceCircles (stemFamily σ r))) h)⟩⟩
  change circlePairEnds (stemFamily σ r) l z∈_
  unfold circleForbiddenPairs indexedEdges
  apply List.mem_ofFn.mpr
  exact ⟨(Fintype.equivFin (CirclePairIndex (stemFamily σ r))) z,by rw [Equiv.symm_apply_apply]⟩

theorem internalCircleForbiddenPairs_avoids_iff
    (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing (stemFamily σ r) κ l) {d : ℕ}
    (g : CircleLabels (stemFamily σ r) κ l next P d) :
    Avoids (generatedCircleSetoid (stemFamily σ r) κ l next P)
      (internalCircleForbiddenPairs σ r l) g↔SourceGramProper σ r κ l next P g:=by
  constructor
  · intro h b e
    apply h (sourceGramCircle σ r l b e 0,sourceGramCircle σ r l b e 1)
    apply List.mem_filter.mpr
    refine ⟨sourceGramPair_mem_forbidden σ r l b e,?_⟩
    change decide (InternalSourceCirclePair σ r l
      (sourceGramCircle σ r l b e 0,sourceGramCircle σ r l b e 1))=true
    exact decide_eq_true (show InternalSourceCirclePair σ r l
      (sourceGramCircle σ r l b e 0,sourceGramCircle σ r l b e 1) from ⟨b,e,Or.inl rfl⟩)
  · intro h z hz
    have hh:=(List.mem_filter.mp hz).2
    change decide (InternalSourceCirclePair σ r l z)=true at hh
    obtain ⟨b,e,hz|hz⟩:=of_decide_eq_true hh
    · subst z;exact h b e
    · subst z;exact Ne.symm (h b e)

/-- Literal full compact Gram properness: the source half is represented
by the SAME original source-C colors, rather than an invented condition. -/
def FullCompactPortProper (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing (stemFamily σ r) κ l) {d : ℕ}
    (g : CircleLabels (stemFamily σ r) κ l next P d) : Prop:=
  (∀b,g (Quotient.mk _ (.inr (.inl (b,0))))≠g (Quotient.mk _ (.inr (.inl (b,1)))))∧
  ∀t : B⊕B,∀e : Fin (FixedSourceWalk.walkLength r l t),
    g (Quotient.mk _ (FixedSourceWalk.circleEquiv σ r l (.inr (.inr ⟨t,e,0⟩))))≠
      g (Quotient.mk _ (FixedSourceWalk.circleEquiv σ r l (.inr (.inr ⟨t,e,1⟩))))

omit [Fintype B] in
theorem fullCompactPortProper_iff (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing (stemFamily σ r) κ l) {d : ℕ}
    (g : CircleLabels (stemFamily σ r) κ l next P d) :
    FullCompactPortProper σ r κ l next P g↔
      PortProper (stemFamily σ r) κ l next P g∧SourceGramProper σ r κ l next P g:=by
  constructor
  · rintro ⟨ho,hg⟩
    exact ⟨⟨ho,fun b e=>hg (.inl b) e⟩,fun b e=>hg (.inr b) e⟩
  · rintro ⟨⟨ho,hf⟩,hs⟩
    refine ⟨ho,?_⟩
    intro t e
    cases t with
    | inl b=>exact hf b e
    | inr b=>exact hs b e

abbrev ExternalCircleCodes (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing (stemFamily σ r) κ l):=
  Code (PhysicalCircle (stemFamily σ r) l)
    (generatedCircleSetoid (stemFamily σ r) κ l next P) (externalCircleForbiddenPairs σ r l)

noncomputable def partialSourceCollisionTerm
    (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing (stemFamily σ r) κ l) (d m : ℕ)
    (F : RowLabels (stemFamily σ r) κ l P m→ CircleLabels (stemFamily σ r) κ l next P d→ℝ)
    (c : RowCodes (stemFamily σ r) κ l P) : ℝ:=
  (-1 : ℝ)^rank c*∑f : Quotient (terminal c)→ Fin m,
    ∑e : ExternalCircleCodes σ r κ l next P,(-1 : ℝ)^rank e*∑g : Quotient (terminal e)→ Fin d,
      if FullCompactPortProper σ r κ l next P (g∘classMap e)
      then F (f∘classMap c) (g∘classMap e) else 0

theorem circle_restrictedSum_eq_external_codes
    (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing (stemFamily σ r) κ l) (d : ℕ)
    (F : CircleLabels (stemFamily σ r) κ l next P d→ℝ) :
    restrictedSum (generatedCircleSetoid (stemFamily σ r) κ l next P)
      (circleForbiddenPairs (stemFamily σ r) l)
      (fun g=>if PortProper (stemFamily σ r) κ l next P g then F g else 0)=
      ∑e : ExternalCircleCodes σ r κ l next P,(-1 : ℝ)^rank e*∑g : Quotient (terminal e)→ Fin d,
        if FullCompactPortProper σ r κ l next P (g∘classMap e) then F (g∘classMap e) else 0:=by
  rw [restrictedSum_eq_partial_signed_codes _ _ (internalSourceCircleFlag σ r l)]
  apply Finset.sum_congr rfl
  intro e _
  unfold signedTerm
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [fullCompactPortProper_iff σ r κ l next P (g∘classMap e)]
  change (if Avoids _ (internalCircleForbiddenPairs σ r l) (g∘classMap e) then _ else 0)=_
  rw [internalCircleForbiddenPairs_avoids_iff σ r κ l next P (g∘classMap e)]
  split_ifs <;> simp_all

theorem generated_source_partial_collision_expansion
    (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing (stemFamily σ r) κ l) (d m : ℕ)
    (F : RowLabels (stemFamily σ r) κ l P m→ CircleLabels (stemFamily σ r) κ l next P d→ℝ) :
    (∑X : GeneratedClassLabels (stemFamily σ r) κ l next P d m,F X.row X.circle)=
      ∑c : RowCodes (stemFamily σ r) κ l P,partialSourceCollisionTerm σ r κ l next P d m F c:=by
  rw [generated_label_sum_eq_restricted,restrictedSum_eq_signed_codes]
  apply Finset.sum_congr rfl
  intro c _
  unfold signedTerm partialSourceCollisionTerm
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  exact circle_restrictedSum_eq_external_codes σ r κ l next P d (fun g=>F (f∘classMap c) g)

/-- The COMPLETE original signed collision expansion equals this partial
one. Internal cancellation is already finished before later estimates. -/
theorem complete_source_collision_sum_eq_partial
    (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing (stemFamily σ r) κ l) (d m : ℕ)
    (F : RowLabels (stemFamily σ r) κ l P m→ CircleLabels (stemFamily σ r) κ l next P d→ℝ) :
    (∑c : RowCodes (stemFamily σ r) κ l P,
      sourceCollisionTerm (stemFamily σ r) κ l next P d m F c)=
      ∑c : RowCodes (stemFamily σ r) κ l P,partialSourceCollisionTerm σ r κ l next P d m F c:=by
  rw [←generated_source_collision_expansion]
  exact generated_source_partial_collision_expansion σ r κ l next P d m F

end EllipsoidFitting.Graph.VerticalRootPairGramWick.SourceCollision

end
