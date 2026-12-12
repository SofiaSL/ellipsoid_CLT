import graph.vertical.root.pair.open.protected
import graph.vertical.root.pair.compact.port_pairs

/-!
# Clean compact port transport

This module collects the following parts, each in its own section:

- `structural_stability`: Exact original structural source domain through an ordinary-Gram OPEN unit. The protected source injections, true outer trace, all ghosts and actual original Gram-port inequalities are transported, no
- `clean_compact_port_transport`: The full numerical compact-port predicate through a genuine OPEN clean insertion. Every old source, response, ghost and outer constraint is retained, and the two new physical edges impose exactly one 
-/

/-! ## `structural_stability` -/

section

/-! Exact original structural source domain through an ordinary-Gram
OPEN unit. The protected source injections, true outer trace, all ghosts
and actual original Gram-port inequalities are transported, not assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.OpenCircles
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.Stationary
  (setLength setLength_same setLength_other openCleanOldEdge openCleanOldEdge_selected openCleanOldEdge_other
    openCleanFreshEdge openCleanOriginalEdgeEquiv openCleanOriginalEdgeEquiv_old openCleanOriginalEdgeEquiv_new)
variable {B : Type} [Fintype B] {n : ℕ}

 omit [Fintype B] in
 theorem cleanOldCircle_gram (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B⊕B)
    (G : FiniteOpenDoubleGap.Layout n) (a : MultiWalkSource.Edge (setLength L b n)) (u : Fin 2) :
    cleanOldCircle σ L b G (.inr ⟨a.1,a.2,u⟩)=
      .inr ⟨(openCleanOldEdge L b G a).1,(openCleanOldEdge L b G a).2,u⟩ := by
  rcases a with ⟨j,e⟩
  by_cases hj : j=b
  · subst j
    let e0 : Fin n:=⟨e.val,by simpa only [setLength_same] using e.isLt⟩
    have ha : (⟨b,e⟩ : MultiWalkSource.Edge (setLength L b n))=
        ⟨b,⟨e0.val,by simpa only [setLength_same] using e0.isLt⟩⟩:=rfl
    change cleanOldCircle σ L b G (.inr ⟨(⟨b,e⟩ : MultiWalkSource.Edge _).1,(⟨b,e⟩ : MultiWalkSource.Edge _).2,u⟩)=_
    rw [ha,openCleanOldEdge_selected]
    change cleanOldCircle σ L b G (circleEquiv σ L b n (.inr (e0,u)))=_
    unfold cleanOldCircle
    rw [Equiv.symm_apply_apply]
    rfl
  · let e0 : Fin (L j):=⟨e.val,by simpa only [setLength_other L b j n hj] using e.isLt⟩
    have ha : (⟨j,e⟩ : MultiWalkSource.Edge (setLength L b n))=
        ⟨j,⟨e0.val,by simpa only [setLength_other L b j n hj] using e0.isLt⟩⟩:=rfl
    change cleanOldCircle σ L b G (.inr ⟨(⟨j,e⟩ : MultiWalkSource.Edge _).1,(⟨j,e⟩ : MultiWalkSource.Edge _).2,u⟩)=_
    rw [ha,openCleanOldEdge_other L b G j hj e0]
    change cleanOldCircle σ L b G (circleEquiv σ L b n (.inl (.inr ⟨⟨j,hj⟩,e0,u⟩)))=_
    unfold cleanOldCircle
    rw [Equiv.symm_apply_apply]
    rfl

 omit [Fintype B] in
 theorem cleanFreshCircle_gram (σ : B→ FramedShape) (L : B⊕B→ℕ) (b : B⊕B)
    (G : FiniteOpenDoubleGap.Layout n) (j u : Fin 2) :
    cleanFreshCircle σ L b G j u=
      .inr ⟨(openCleanFreshEdge L b G j).1,(openCleanFreshEdge L b G j).2,u⟩:=rfl

section CircleKernel
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ) (b : B⊕B) (next : B→ B)
  (G : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b) n)
local notation "D" => MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b
local notation "P₀" => MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P
local notation "Q₀" => StationaryGramSource.OpenClean.cleanRawInsert D G side π P
local notation "Q" => MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b (n+2) Q₀

 omit [Fintype B] in
 theorem inserted_oldCircle_ne_iff (x y : CircleAt σ (setLength L b n)) :
    (Quotient.mk (circleSetoidAt σ κ (setLength L b (n+2)) next Q) (cleanOldCircle σ L b G x))≠
      Quotient.mk _ (cleanOldCircle σ L b G y) ↔
    (Quotient.mk (circleSetoidAt σ κ (setLength L b n) next P₀) x)≠Quotient.mk _ y := by
  constructor
  · intro h he
    apply h
    apply (insertedCircleQuotientEquiv σ κ L b next G side π P).injective
    rw [insertedCircleQuotientEquiv_old,insertedCircleQuotientEquiv_old,he]
  · intro h he
    have hh:=congrArg (insertedCircleQuotientEquiv σ κ L b next G side π P) he
    rw [insertedCircleQuotientEquiv_old,insertedCircleQuotientEquiv_old] at hh
    exact h (Sum.inl.inj hh)

 omit [Fintype B] in
 theorem inserted_freshCircle_ne (j : Fin 2) :
    (Quotient.mk (circleSetoidAt σ κ (setLength L b (n+2)) next Q) (cleanFreshCircle σ L b G j 0))≠
      Quotient.mk _ (cleanFreshCircle σ L b G j 1) := by
  intro he
  have hh:=congrArg (insertedCircleQuotientEquiv σ κ L b next G side π P) he
  rw [insertedCircleQuotientEquiv_fresh,insertedCircleQuotientEquiv_fresh] at hh
  exact (by decide : (0 : Fin 2)≠1)
    (SelectedCircles.fresh_coordinate_label_injective π j (Sum.inr.inj hh))

 omit [Fintype B] in
 theorem inserted_allGramProper_iff :
    AllGramProperAt σ κ (setLength L b (n+2)) next Q ↔ AllGramProperAt σ κ (setLength L b n) next P₀ := by
  constructor
  · intro h j e
    have hh:=h (openCleanOldEdge L b G ⟨j,e⟩).1 (openCleanOldEdge L b G ⟨j,e⟩).2
    rw [←cleanOldCircle_gram,←cleanOldCircle_gram] at hh
    exact (inserted_oldCircle_ne_iff σ κ L b next G side π P _ _).mp hh
  · intro h j e
    have hh : ∀a : MultiWalkSource.Edge (setLength L b (n+2)),
        (Quotient.mk (circleSetoidAt σ κ (setLength L b (n+2)) next Q) (.inr ⟨a.1,a.2,0⟩))≠
          Quotient.mk _ (.inr ⟨a.1,a.2,1⟩) := by
      intro a
      obtain ⟨z,rfl⟩:=(openCleanOriginalEdgeEquiv L b G).surjective a
      cases z with
      | inl z=>
        rw [openCleanOriginalEdgeEquiv_old,←cleanOldCircle_gram,←cleanOldCircle_gram]
        exact (inserted_oldCircle_ne_iff σ κ L b next G side π P _ _).mpr (h z.1 z.2)
      | inr z=>
        rw [openCleanOriginalEdgeEquiv_new,←cleanFreshCircle_gram,←cleanFreshCircle_gram]
        exact inserted_freshCircle_ne σ κ L b next G side π P z
    exact hh ⟨j,e⟩

 omit [Fintype B] in
 theorem inserted_outerProper_iff :
    (∀a,(Quotient.mk (circleSetoidAt σ κ (setLength L b (n+2)) next Q) (.inl (.inr (a,0))))≠
      Quotient.mk _ (.inl (.inr (a,1)))) ↔
    ∀a,(Quotient.mk (circleSetoidAt σ κ (setLength L b n) next P₀) (.inl (.inr (a,0))))≠
      Quotient.mk _ (.inl (.inr (a,1))) := by
  constructor
  · intro h a
    have hh:=(inserted_oldCircle_ne_iff σ κ L b next G side π P (.inl (.inr (a,0))) (.inl (.inr (a,1))))
    rw [cleanOldCircle_metadata,cleanOldCircle_metadata] at hh
    exact hh.mp (h a)
  · intro h a
    have hh:=(inserted_oldCircle_ne_iff σ κ L b next G side π P (.inl (.inr (a,0))) (.inl (.inr (a,1))))
    rw [cleanOldCircle_metadata,cleanOldCircle_metadata] at hh
    exact hh.mpr (h a)
end CircleKernel

section OrdinaryStructural
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ) (b : B) (next : B→ B)
  (A : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L (.inl b)) n)
  (hP : StationaryGramSource.OpenClean.CrossMates
    (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L (.inl b)) A P)
local notation "D" => MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L (Sum.inl b)
local notation "P₀" => MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L (Sum.inl b) n P
local notation "Q₀" => StationaryGramSource.OpenClean.cleanRawInsert D A.layout A.side π P
local notation "Q" => MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L (Sum.inl b) (n+2) Q₀
include hP

 omit [Fintype B] in
 theorem inserted_ordinary_structurallyAdmissibleAt_iff :
    StructurallyAdmissibleAt σ κ (setLength L (.inl b) (n+2)) next Q ↔
      StructurallyAdmissibleAt σ κ (setLength L (.inl b) n) next P₀ := by
  constructor
  · intro h
    refine ⟨fun a=>(inserted_ordinary_sourceRow_injective_iff σ κ L b A π P hP a).mp (h.1 a),
      fun a=>(inserted_ordinary_sourceCircle_injective_iff σ κ L b next A.layout A.side π P a).mp (h.2.1 a),
      (inserted_outerProper_iff σ κ L (.inl b) next A.layout A.side π P).mp h.2.2.1,?_⟩
    exact fun a d=>(inserted_allGramProper_iff σ κ L (.inl b) next A.layout A.side π P).mp
      (structurallyAdmissibleAt_allGramProper σ κ _ next Q h) (.inl a) d
  · intro h
    refine ⟨fun a=>(inserted_ordinary_sourceRow_injective_iff σ κ L b A π P hP a).mpr (h.1 a),
      fun a=>(inserted_ordinary_sourceCircle_injective_iff σ κ L b next A.layout A.side π P a).mpr (h.2.1 a),
      (inserted_outerProper_iff σ κ L (.inl b) next A.layout A.side π P).mpr h.2.2.1,?_⟩
    exact fun a d=>(inserted_allGramProper_iff σ κ L (.inl b) next A.layout A.side π P).mpr
      (structurallyAdmissibleAt_allGramProper σ κ _ next P₀ h) (.inl a) d
end OrdinaryStructural
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.OpenCircles

end

/-! ## `clean_compact_port_transport` -/

section

/-! The full numerical compact-port predicate through a genuine OPEN
clean insertion. Every old source, response, ghost and outer constraint
is retained, and the two new physical edges impose exactly one fresh
injective coordinate pair. Both receiver ports use the actual permutation. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.OpenCircles
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.Stationary
  (setLength openCleanOldEdge openCleanFreshEdge openCleanOriginalEdgeEquiv
    openCleanOriginalEdgeEquiv_old openCleanOriginalEdgeEquiv_new)
variable {B : Type} [Fintype B] {n d : ℕ}
section Proper
variable (σ : B → FramedShape) (κ : B → Fin 3) (L : B ⊕ B → ℕ)
  (b : B ⊕ B) (next : B → B) (G : FiniteOpenDoubleGap.Layout n)
  (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing
    (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b) n)
local notation "D" => MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b
local notation "lo" => setLength L b n
local notation "up" => setLength L b (n + 2)
local notation "P₀" => MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P
local notation "Q" => MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b (n + 2)
  (StationaryGramSource.OpenClean.cleanRawInsert D G side π P)
local notation "E" => insertedCircleQuotientEquiv σ κ L b next G side π P

omit [Fintype B] in
theorem clean_compact_port_proper_iff
    (g : Quotient (circleSetoidAt σ κ up next Q) → Fin d) :
    CompactPortProperAt σ κ up next Q g ↔
      CompactPortProperAt σ κ lo next P₀ (fun z => g ((E).symm (.inl z))) ∧
      Function.Injective (fun u : Fin 2 => g ((E).symm (.inr u))) := by
  let old : Quotient (circleSetoidAt σ κ lo next P₀) → Fin d :=
    fun z => g ((E).symm (.inl z))
  let fresh : Fin 2 → Fin d := fun u => g ((E).symm (.inr u))
  have hold (a : CircleAt σ lo) :
      old (Quotient.mk _ a) = g (Quotient.mk _ (cleanOldCircle σ L b G a)) := by
    change g ((E).symm (.inl (Quotient.mk _ a))) = _
    rw [←insertedCircleQuotientEquiv_old σ κ L b next G side π P a,
      Equiv.symm_apply_apply]
  have houter (a : B) (u : Fin 2) :
      old (Quotient.mk _ (.inl (.inr (a,u)))) =
        g (Quotient.mk _ (.inl (.inr (a,u)))) := by
    simpa only [cleanOldCircle_metadata] using hold (.inl (.inr (a,u)))
  have hedge (a : MultiWalkSource.Edge lo) (u : Fin 2) :
      old (Quotient.mk _ (.inr ⟨a.1,a.2,u⟩)) =
        g (Quotient.mk _ (.inr ⟨(openCleanOldEdge L b G a).1,
          (openCleanOldEdge L b G a).2,u⟩)) := by
    simpa only [cleanOldCircle_gram] using hold (.inr ⟨a.1,a.2,u⟩)
  have hnew (j u : Fin 2) :
      fresh (gramCorePathNewCoordinateLabel π (j,u)) =
        g (Quotient.mk _ (.inr ⟨(openCleanFreshEdge L b G j).1,
          (openCleanFreshEdge L b G j).2,u⟩)) := by
    change g ((E).symm (.inr (gramCorePathNewCoordinateLabel π (j,u)))) = _
    rw [←insertedCircleQuotientEquiv_fresh σ κ L b next G side π P j u,
      Equiv.symm_apply_apply,cleanFreshCircle_gram]
  constructor
  · rintro ⟨ho,hg⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a h
      exact ho a ((houter a 0).symm.trans (h.trans (houter a 1)))
    · intro j e h
      exact hg (openCleanOldEdge L b G ⟨j,e⟩).1 (openCleanOldEdge L b G ⟨j,e⟩).2
        ((hedge ⟨j,e⟩ 0).symm.trans (h.trans (hedge ⟨j,e⟩ 1)))
    · intro u v h
      have hh : fresh (gramCorePathNewCoordinateLabel π (0,u)) =
          fresh (gramCorePathNewCoordinateLabel π (0,v)) := h
      rw [hnew 0 u,hnew 0 v] at hh
      fin_cases u <;> fin_cases v
      · rfl
      · exact False.elim (hg (openCleanFreshEdge L b G 0).1
          (openCleanFreshEdge L b G 0).2 hh)
      · exact False.elim (hg (openCleanFreshEdge L b G 0).1
          (openCleanFreshEdge L b G 0).2 hh.symm)
      · rfl
  · rintro ⟨⟨ho,hg⟩,hf⟩
    refine ⟨?_,?_⟩
    · intro a h
      exact ho a ((houter a 0).trans (h.trans (houter a 1).symm))
    · intro j e h
      obtain ⟨z,hz⟩ := (openCleanOriginalEdgeEquiv L b G).surjective
        (⟨j,e⟩ : MultiWalkSource.Edge up)
      cases z with
      | inl a =>
        rw [openCleanOriginalEdgeEquiv_old] at hz
        have hh : g (Quotient.mk _ (.inr ⟨(openCleanOldEdge L b G a).1,
            (openCleanOldEdge L b G a).2,0⟩)) =
            g (Quotient.mk _ (.inr ⟨(openCleanOldEdge L b G a).1,
            (openCleanOldEdge L b G a).2,1⟩)) := by rw [hz]; exact h
        exact hg a.1 a.2 ((hedge a 0).trans (hh.trans (hedge a 1).symm))
      | inr a =>
        rw [openCleanOriginalEdgeEquiv_new] at hz
        have hh : g (Quotient.mk _ (.inr ⟨(openCleanFreshEdge L b G a).1,
            (openCleanFreshEdge L b G a).2,0⟩)) =
            g (Quotient.mk _ (.inr ⟨(openCleanFreshEdge L b G a).1,
            (openCleanFreshEdge L b G a).2,1⟩)) := by rw [hz]; exact h
        have he := hf (show fresh (gramCorePathNewCoordinateLabel π (a,0)) =
            fresh (gramCorePathNewCoordinateLabel π (a,1)) by rw [hnew a 0,hnew a 1]; exact hh)
        exact (by decide : (0 : Fin 2) ≠ 1)
          (SelectedCircles.fresh_coordinate_label_injective π a he)
end Proper
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.OpenCircles

end
