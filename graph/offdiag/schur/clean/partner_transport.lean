import graph.offdiag.schur.normal.clean

/-!
# Partner transport

This module collects the following parts, each in its own section:

- `gram_partner`: The actual two-edge cells underlying a paired-run parser. The receiver edge is read from an original mate, both port and endpoint permutations are uniquely determined, and exchanging the two original 
- `cell_ends`: Typed actual endpoint incidences of the paired cells. Both literal ends survive even when they attach to the same generated row class. The actual partner permutation pairs endpoints involutively; a ge
- `partner_transport`: Exact original-slot transport of paired-cell data. The shared pointwise statement is independent of source degrees, row/circle kernels and numerical labels. Actual source charts supply the literal slo
-/

/-! ## `gram_partner` -/

section

/-! The actual two-edge cells underlying a paired-run parser. The
receiver edge is read from an original mate, both port and endpoint
permutations are uniquely determined, and exchanging the two original
edges is a genuine fixed-point-free involution. This is local cell
structure, not a claim of maximal-run coverage or independent fibers. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type} [Fintype I]

abbrev OriginalGramEdge (l : I→ℕ) := Σb : I,Fin (l b)

def gramEdgeSlot (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (a : OriginalGramEdge l) (u t : Fin 2) : GlobalSlots (sectorDegree τ l s) :=
  gramCircleSlot τ l s a.1 a.2 u t

def gramEdgeOfFactor (τ : I→ FramedShape) (l : I→ℕ) : Factor τ l→ Option (OriginalGramEdge l)
  | .inl ⟨b,.inr (e,_)⟩=>some ⟨b,e⟩
  | _=>none

/-- The receiver is an actual computed original address, not metadata. -/
noncomputable def gramMateTarget (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (a : OriginalGramEdge l) : Option (OriginalGramEdge l) :=
  gramEdgeOfFactor τ l (P.val (gramEdgeSlot τ l s a 0 0)).1

def CleanGramPartner (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (a b : OriginalGramEdge l) : Prop :=
  a≠b ∧ ∃π η : Equiv.Perm (Fin 2),∀u t : Fin 2,
    P.val (gramEdgeSlot τ l s a u t)=gramEdgeSlot τ l s b (π u) (η t)

omit [Fintype I] in
theorem gramMateTarget_of_mates (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (a b : OriginalGramEdge l) (π η : Equiv.Perm (Fin 2))
    (h : ∀u t : Fin 2,P.val (gramEdgeSlot τ l s a u t)=gramEdgeSlot τ l s b (π u) (η t)) :
    gramMateTarget τ l s P a=some b := by
  unfold gramMateTarget
  rw [h 0 0]
  rfl

omit [Fintype I] in
theorem CleanGramPartner.target (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) {a b : OriginalGramEdge l} (h : CleanGramPartner τ l s P a b) :
    gramMateTarget τ l s P a=some b := by
  obtain ⟨hne,π,η,hm⟩:=h
  exact gramMateTarget_of_mates τ l s P a b π η hm

omit [Fintype I] in
theorem CleanGramPartner.symm (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) {a b : OriginalGramEdge l} (h : CleanGramPartner τ l s P a b) :
    CleanGramPartner τ l s P b a := by
  obtain ⟨hne,π,η,hm⟩:=h
  refine ⟨hne.symm,π.symm,η.symm,?_⟩
  intro u t
  have hh:=congrArg P.val (hm (π.symm u) (η.symm t))
  rw [P.property.1,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hh
  exact hh.symm

omit [Fintype I] in
theorem CleanGramPartner.unique (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) {a b c : OriginalGramEdge l}
    (hab : CleanGramPartner τ l s P a b) (hac : CleanGramPartner τ l s P a c) : b=c :=
  Option.some.inj ((CleanGramPartner.target τ l s P hab).symm.trans
    (CleanGramPartner.target τ l s P hac))

omit [Fintype I] in
private theorem gramEdgeSlot_port_eq (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (a : OriginalGramEdge l) (u v t r : Fin 2)
    (h : gramEdgeSlot τ l s a u t=gramEdgeSlot τ l s a v r) : u=v := by
  have hh:=congrArg (fun z : GlobalSlots (sectorDegree τ l s)=>factorCircle τ l z.1) h
  simp only [gramEdgeSlot,gramCircleSlot_circle] at hh
  exact congrArg (fun z : VerticalRootPairGramWick.GramCircles l=>z.2.2) (Sum.inl.inj (Sum.inr.inj hh))

omit [Fintype I] in
theorem cleanGramPartner_data_unique (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (a b c : OriginalGramEdge l) (π η σ θ : Equiv.Perm (Fin 2))
    (h : ∀u t : Fin 2,P.val (gramEdgeSlot τ l s a u t)=gramEdgeSlot τ l s b (π u) (η t))
    (h' : ∀u t : Fin 2,P.val (gramEdgeSlot τ l s a u t)=gramEdgeSlot τ l s c (σ u) (θ t)) :
    b=c ∧ π=σ ∧ η=θ := by
  have hbc : b=c:=Option.some.inj ((gramMateTarget_of_mates τ l s P a b π η h).symm.trans
    (gramMateTarget_of_mates τ l s P a c σ θ h'))
  subst c
  have hs (u t : Fin 2) : gramEdgeSlot τ l s b (π u) (η t)=gramEdgeSlot τ l s b (σ u) (θ t):=
    (h u t).symm.trans (h' u t)
  have hp : π=σ:=Equiv.ext (fun u=>gramEdgeSlot_port_eq τ l s b _ _ _ _ (hs u 0))
  subst σ
  have he : η=θ:=by
    apply Equiv.ext
    intro t
    exact gramCircleSlot_injective τ l s b.1 b.2 (π 0) (hs 0 t)
  exact ⟨rfl,rfl,he⟩

/-- Genuine normal input constructs a cell from its original entered mate. -/
theorem cleanGramPartner_of_normal_entered
    (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing τ l s)
    (hPT : ∀z,(rawSlotMatching τ l s P).val z≠(mixedAngularMatching τ l s hshape).val z)
    (b c : I) (e : Fin (l b)) (f : Fin (l c))
    (hEdge : (⟨b,e⟩ : OriginalGramEdge l)≠⟨c,f⟩) (u v t r : Fin 2)
    (hn : gramCircleSlot τ l s b e u t∉largePairSlots (rawSlotMatching τ l s P)
      (mixedAngularMatching τ l s hshape))
    (hC : ∀w : Fin 2,(quotientPhysicalSupport (circleSetoid τ l s P)
      (Quotient.mk _ (.inr (.inl ⟨b,(e,w)⟩)))).card=2)
    (hm : P.val (gramCircleSlot τ l s b e u t)=gramCircleSlot τ l s c f v r) :
    CleanGramPartner τ l s P ⟨b,e⟩ ⟨c,f⟩ := by
  have h8:=normal_gram_entered_clean_cell τ l s hshape P hPT b c e f hEdge u v t r hn hC hm
  refine ⟨hEdge,Equiv.swap u v,(gramCorePathSidePerm t).symm.trans (gramCorePathSidePerm r),?_⟩
  intro w z
  have hh:=h8.1 w ((gramCorePathSidePerm t).symm z)
  simpa only [gramEdgeSlot,Equiv.trans_apply,Equiv.apply_symm_apply] using hh

abbrev CleanGramEdge (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s) :=
  {a : OriginalGramEdge l //∃b,CleanGramPartner τ l s P a b}

noncomputable def cleanGramEdgeMate (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (a : CleanGramEdge τ l s P) : CleanGramEdge τ l s P :=
  ⟨Classical.choose a.property,⟨a.val,CleanGramPartner.symm τ l s P (Classical.choose_spec a.property)⟩⟩

omit [Fintype I] in
theorem cleanGramEdgeMate_relation (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (a : CleanGramEdge τ l s P) :
    CleanGramPartner τ l s P a.val (cleanGramEdgeMate τ l s P a).val :=
  Classical.choose_spec a.property

omit [Fintype I] in
theorem cleanGramEdgeMate_target (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (a : CleanGramEdge τ l s P) :
    gramMateTarget τ l s P a.val=some (cleanGramEdgeMate τ l s P a).val :=
  CleanGramPartner.target τ l s P (cleanGramEdgeMate_relation τ l s P a)

omit [Fintype I] in
theorem cleanGramEdgeMate_ne (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (a : CleanGramEdge τ l s P) : cleanGramEdgeMate τ l s P a≠a := by
  intro h
  exact (cleanGramEdgeMate_relation τ l s P a).1 (congrArg Subtype.val h).symm

omit [Fintype I] in
theorem cleanGramEdgeMate_involutive (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : Function.Involutive (cleanGramEdgeMate τ l s P) := by
  intro a
  apply Subtype.ext
  exact CleanGramPartner.unique τ l s P
    (cleanGramEdgeMate_relation τ l s P (cleanGramEdgeMate τ l s P a))
    (CleanGramPartner.symm τ l s P (cleanGramEdgeMate_relation τ l s P a))

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `cell_ends` -/

section

/-! Typed actual endpoint incidences of the paired cells. Both literal
ends survive even when they attach to the same generated row class.
The actual partner permutation pairs endpoints involutively; a genuinely
regular end has an exact two-physical-row support, not a supplied fiber. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type} [Fintype I]
section Ends
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)

noncomputable def cleanGramCellData (a : CleanGramEdge τ l s P) :
    Equiv.Perm (Fin 2)×Equiv.Perm (Fin 2) :=
  Classical.choose (show ∃z : Equiv.Perm (Fin 2)×Equiv.Perm (Fin 2),∀u t : Fin 2,
    P.val (gramEdgeSlot τ l s a.val u t)=
      gramEdgeSlot τ l s (cleanGramEdgeMate τ l s P a).val (z.1 u) (z.2 t) from by
        obtain ⟨π,η,h⟩:=(cleanGramEdgeMate_relation τ l s P a).2
        exact ⟨(π,η),h⟩)

omit [Fintype I] in
theorem cleanGramCellData_spec (a : CleanGramEdge τ l s P) (u t : Fin 2) :
    P.val (gramEdgeSlot τ l s a.val u t)=
      gramEdgeSlot τ l s (cleanGramEdgeMate τ l s P a).val
        ((cleanGramCellData τ l s P a).1 u) ((cleanGramCellData τ l s P a).2 t) :=
  Classical.choose_spec (show ∃z : Equiv.Perm (Fin 2)×Equiv.Perm (Fin 2),∀u t : Fin 2,
    P.val (gramEdgeSlot τ l s a.val u t)=
      gramEdgeSlot τ l s (cleanGramEdgeMate τ l s P a).val (z.1 u) (z.2 t) from by
        obtain ⟨π,η,h⟩:=(cleanGramEdgeMate_relation τ l s P a).2
        exact ⟨(π,η),h⟩) u t

omit [Fintype I] in
theorem cleanGramCellData_reverse (a : CleanGramEdge τ l s P) :
    (cleanGramCellData τ l s P (cleanGramEdgeMate τ l s P a)).1=(cleanGramCellData τ l s P a).1.symm ∧
    (cleanGramCellData τ l s P (cleanGramEdgeMate τ l s P a)).2=(cleanGramCellData τ l s P a).2.symm := by
  let b:=cleanGramEdgeMate τ l s P a
  let π:=(cleanGramCellData τ l s P a).1
  let η:=(cleanGramCellData τ l s P a).2
  have hrev (u t : Fin 2) : P.val (gramEdgeSlot τ l s b.val u t)=
      gramEdgeSlot τ l s a.val (π.symm u) (η.symm t) := by
    have hh:=congrArg P.val (cleanGramCellData_spec τ l s P a (π.symm u) (η.symm t))
    rw [P.property.1,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hh
    exact hh.symm
  have hdata (u t : Fin 2) : P.val (gramEdgeSlot τ l s b.val u t)=
      gramEdgeSlot τ l s a.val ((cleanGramCellData τ l s P b).1 u) ((cleanGramCellData τ l s P b).2 t) := by
    have h:=cleanGramCellData_spec τ l s P b u t
    have hi:=congrArg Subtype.val (cleanGramEdgeMate_involutive τ l s P a)
    change (cleanGramEdgeMate τ l s P b).val=a.val at hi
    rw [hi] at h
    exact h
  exact (cleanGramPartner_data_unique τ l s P b.val a.val a.val
    (cleanGramCellData τ l s P b).1 (cleanGramCellData τ l s P b).2 π.symm η.symm hdata hrev).2

abbrev CleanGramCellEnd := CleanGramEdge τ l s P×Fin 2

noncomputable def cleanGramCellEndMate (z : CleanGramCellEnd τ l s P) : CleanGramCellEnd τ l s P :=
  (cleanGramEdgeMate τ l s P z.1,(cleanGramCellData τ l s P z.1).2 z.2)

omit [Fintype I] in
theorem cleanGramCellEndMate_involutive : Function.Involutive (cleanGramCellEndMate τ l s P) := by
  rintro ⟨a,t⟩
  apply Prod.ext
  · exact cleanGramEdgeMate_involutive τ l s P a
  · change (cleanGramCellData τ l s P (cleanGramEdgeMate τ l s P a)).2
      ((cleanGramCellData τ l s P a).2 t)=t
    rw [(cleanGramCellData_reverse τ l s P a).2,Equiv.symm_apply_apply]

omit [Fintype I] in
theorem cleanGramCellEndMate_ne (z : CleanGramCellEnd τ l s P) : cleanGramCellEndMate τ l s P z≠z := by
  intro h
  exact cleanGramEdgeMate_ne τ l s P z.1 (congrArg Prod.fst h)

def gramEdgeEndpointRow (a : OriginalGramEdge l) (t : Fin 2) : Row τ l :=
  .inr ⟨a.1,if t=0 then a.2.castSucc else a.2.succ⟩

def cleanGramCellEndRow (z : CleanGramCellEnd τ l s P) : Row τ l :=gramEdgeEndpointRow τ l z.1.val z.2

omit [Fintype I] in
theorem cleanGramCellEndRow_related (z : CleanGramCellEnd τ l s P) :
    (rowSetoid τ l s P).r (cleanGramCellEndRow τ l s P (cleanGramCellEndMate τ l s P z))
      (cleanGramCellEndRow τ l s P z) := by
  have h:=rowSetoid_mate τ l s P (gramEdgeSlot τ l s z.1.val 0 z.2)
  rw [cleanGramCellData_spec] at h
  by_cases h0 : z.2=0 <;>
    by_cases h1 : (cleanGramCellData τ l s P z.1).2 z.2=0
  all_goals
    simpa only [cleanGramCellEndRow,cleanGramCellEndMate,gramEdgeEndpointRow,
      gramEdgeSlot,gramCircleSlot_row,h0,h1,ite_true,ite_false] using h

def CleanGramCellEndRegular (z : CleanGramCellEnd τ l s P) : Prop :=
  (quotientPhysicalSupport (rowSetoid τ l s P) (Quotient.mk _ (cleanGramCellEndRow τ l s P z))).card=2 ∧
    cleanGramCellEndRow τ l s P (cleanGramCellEndMate τ l s P z)≠cleanGramCellEndRow τ l s P z

theorem cleanGramCellEndRegular_mate_iff (z : CleanGramCellEnd τ l s P) :
    CleanGramCellEndRegular τ l s P (cleanGramCellEndMate τ l s P z)↔CleanGramCellEndRegular τ l s P z := by
  have hq:=Quotient.sound (cleanGramCellEndRow_related τ l s P z)
  have hs:=congrArg (quotientPhysicalSupport (rowSetoid τ l s P)) hq
  unfold CleanGramCellEndRegular
  rw [hs,cleanGramCellEndMate_involutive]
  exact and_congr Iff.rfl ne_comm

theorem cleanGramCellEnd_support_pair (z : CleanGramCellEnd τ l s P)
    (h : CleanGramCellEndRegular τ l s P z) :
    quotientPhysicalSupport (rowSetoid τ l s P) (Quotient.mk _ (cleanGramCellEndRow τ l s P z))=
      {cleanGramCellEndRow τ l s P z,cleanGramCellEndRow τ l s P (cleanGramCellEndMate τ l s P z)} := by
  have hsub : ({cleanGramCellEndRow τ l s P z,
      cleanGramCellEndRow τ l s P (cleanGramCellEndMate τ l s P z)} : Finset _)⊆
      quotientPhysicalSupport (rowSetoid τ l s P) (Quotient.mk _ (cleanGramCellEndRow τ l s P z)) := by
    intro a ha
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using ha) with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.sound (cleanGramCellEndRow_related τ l s P z)⟩
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [h.1,Finset.card_pair h.2.symm])).symm
end Ends
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `partner_transport` -/

section

/-! Exact original-slot transport of paired-cell data. The shared
pointwise statement is independent of source degrees, row/circle
kernels and numerical labels. Actual source charts supply the literal
slot and mate identities when the parser is instantiated. -/
namespace EllipsoidFitting.Graph

theorem eightMates_transport_iff {A B E F : Type}
    (P : A→ A) (Q : B→ B) (slot : E→ Fin 2→ Fin 2→ A) (slot' : F→ Fin 2→ Fin 2→ B)
    (H : A↪B) (edge : E→ F)
    (hslot : ∀a u t,H (slot a u t)=slot' (edge a) u t)
    (hmate : ∀z,Q (H z)=H (P z)) (a b : E) (π η : Equiv.Perm (Fin 2)) :
    (∀u t,Q (slot' (edge a) u t)=slot' (edge b) (π u) (η t))↔
      (∀u t,P (slot a u t)=slot b (π u) (η t)) := by
  constructor
  · intro h u t
    apply H.injective
    calc
      H (P (slot a u t))=Q (H (slot a u t)):=(hmate _).symm
      _=Q (slot' (edge a) u t):=congrArg Q (hslot a u t)
      _=slot' (edge b) (π u) (η t):=h u t
      _=H (slot b (π u) (η t)):=(hslot b (π u) (η t)).symm
  · intro h u t
    calc
      Q (slot' (edge a) u t)=Q (H (slot a u t)):=congrArg Q (hslot a u t).symm
      _=H (P (slot a u t)):=hmate _
      _=H (slot b (π u) (η t)):=congrArg H (h u t)
      _=slot' (edge b) (π u) (η t):=hslot b (π u) (η t)

end EllipsoidFitting.Graph

namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type} [Fintype I]

omit [Fintype I] in
theorem cleanGramPartner_transport_iff (τ : I→ FramedShape) (l L : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (Q : RawPairing τ L s)
    (H : GlobalSlots (sectorDegree τ l s)↪GlobalSlots (sectorDegree τ L s))
    (edge : OriginalGramEdge l↪OriginalGramEdge L)
    (hslot : ∀a u t,H (gramEdgeSlot τ l s a u t)=gramEdgeSlot τ L s (edge a) u t)
    (hmate : ∀z,Q.val (H z)=H (P.val z)) (a b : OriginalGramEdge l) :
    CleanGramPartner τ L s Q (edge a) (edge b)↔CleanGramPartner τ l s P a b := by
  constructor
  · rintro ⟨hne,π,η,h⟩
    exact ⟨fun he=>hne (congrArg edge he),π,η,
      (eightMates_transport_iff P.val Q.val (gramEdgeSlot τ l s) (gramEdgeSlot τ L s)
        H edge hslot hmate a b π η).mp h⟩
  · rintro ⟨hne,π,η,h⟩
    exact ⟨fun he=>hne (edge.injective he),π,η,
      (eightMates_transport_iff P.val Q.val (gramEdgeSlot τ l s) (gramEdgeSlot τ L s)
        H edge hslot hmate a b π η).mpr h⟩

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
