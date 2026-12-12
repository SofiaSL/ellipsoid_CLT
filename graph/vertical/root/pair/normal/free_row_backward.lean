import graph.vertical.root.pair.pretrace.ghost_budget
import graph.vertical.root.pair.source.circle_degree_two
import graph.vertical.root.pair.outer.transfer_matching

/-!
# Free row backward

This module collects the following parts, each in its own section:

- `circle_crossing`: Every actual nontrivial two-slot root-pair circle crosses physically
- `circle_outer_exclusion`: A genuine two-slot normal circle cannot have an outer one-slot partner
- `cross_copy_gram_mates`: Normal original Gram circles propagate the opposite endpoint mate
- `free_row_backward`: A paired normal free row forces its previous original port pair
-/

/-! ## `circle_crossing` -/

section

/-! # Every actual nontrivial two-slot root-pair circle crosses physically

The exact original-slot degree is at most two at every physical circle.
An internal Wick edge at a two-slot circle closes that entire physical
circle, so any nontrivial generated class forces both original ports to
cross. This applies to literal free Gram circles, including tadpoles.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]

 omit [Fintype B] in
 theorem physicalCircleSlotFiber_card_le_two (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (c : PhysicalCircle τ l) :
    Nat.card (CircleSlotFiber τ k l c) ≤ 2 := by
  cases c with
  | inl c =>
    rcases c with ⟨b,c⟩
    rw [sourceCircleSlots_card_eq_two_or_zero τ k l b (hτ b) c]
    split_ifs <;> omega
  | inr c =>
    cases c with
    | inl c => rw [outerCircleSlotFiber_card];omega
    | inr c => rcases c with ⟨b,e,u⟩;rw [gramCircleSlotFiber_card]

 omit [Fintype B] in
 theorem two_slot_circle_internal_mate_closed (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (P : RawPairing τ k l) (c : PhysicalCircle τ l)
    (hcard : Nat.card (CircleSlotFiber τ k l c)=2)
    (z : GlobalSlots (productDegree τ k l)) (hz : factorCircle τ l z.1=c)
    (hp : factorCircle τ l (P.val z).1=c) :
    ∀w : GlobalSlots (productDegree τ k l),factorCircle τ l w.1=c→
      factorCircle τ l (P.val w).1=c := by
  let z0 : CircleSlotFiber τ k l c := ⟨z,hz⟩
  let z1 : CircleSlotFiber τ k l c := ⟨P.val z,hp⟩
  have hn : z1≠z0 := by
    intro h
    exact P.property.2 z (congrArg Sigma.fst (congrArg Subtype.val h))
  obtain ⟨u,hu,hunique⟩ := (Nat.card_eq_two_iff' z0).mp hcard
  intro w hw
  let w0 : CircleSlotFiber τ k l c := ⟨w,hw⟩
  by_cases he : w0=z0
  · have he' : w=z := congrArg Subtype.val he
    rw [he']
    exact hp
  · have he' : w0=z1 := (hunique w0 he).trans (hunique z1 hn).symm
    have he'' : w=P.val z := congrArg Subtype.val he'
    rw [he'',P.property.1]
    exact hz

 omit [Fintype B] in
 theorem pretrace_preserves_closed_circle (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (P : RawPairing τ k l) (c : PhysicalCircle τ l)
    (hclosed : ∀w : GlobalSlots (productDegree τ k l),factorCircle τ l w.1=c→
      factorCircle τ l (P.val w).1=c) :
    pretraceCircleSetoid τ k l P ≤ Setoid.ker (fun x : PhysicalCircle τ l => x=c) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate w =>
    apply propext
    constructor
    · intro hw
      have hh := hclosed (P.val w) hw
      rw [P.property.1] at hh
      exact hh
    · exact hclosed w

 omit [Fintype B] in
 theorem nontrivial_pretrace_circle_mate_ne (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (P : RawPairing τ k l) (c c' : PhysicalCircle τ l)
    (hcard : Nat.card (CircleSlotFiber τ k l c)=2)
    (hne : c'≠c) (hrel : (pretraceCircleSetoid τ k l P).r c' c)
    (z : GlobalSlots (productDegree τ k l)) (hz : factorCircle τ l z.1=c) :
    factorCircle τ l (P.val z).1≠c := by
  intro hp
  have hclosed := two_slot_circle_internal_mate_closed τ k l P c hcard z hz hp
  have he := pretrace_preserves_closed_circle τ k l P c hclosed hrel
  exact hne ((Iff.of_eq he).mpr rfl)

 theorem normal_pretrace_circle_mate_ne (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (P : RawPairing τ k l) (c : PhysicalCircle τ l)
    (hcard : Nat.card (CircleSlotFiber τ k l c)=2)
    (hnormal : (quotientPhysicalSupport (pretraceCircleSetoid τ k l P)
      (Quotient.mk _ c)).card=2)
    (z : GlobalSlots (productDegree τ k l)) (hz : factorCircle τ l z.1=c) :
    factorCircle τ l (P.val z).1≠c := by
  obtain ⟨c',hc',hne⟩ := Finset.exists_mem_ne (by omega :
    1<(quotientPhysicalSupport (pretraceCircleSetoid τ k l P) (Quotient.mk _ c)).card) c
  have hr := Quotient.exact (Finset.mem_filter.mp hc').2
  exact nontrivial_pretrace_circle_mate_ne τ k l P c c' hcard hne hr z hz

 theorem normal_gram_circle_mate_ne (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (P : RawPairing τ k l) (b : B) (e : Fin (l b)) (u : Fin 2)
    (hnormal : (quotientPhysicalSupport (pretraceCircleSetoid τ k l P)
      (Quotient.mk _ (Sum.inr (Sum.inr ⟨b,e,u⟩)))).card=2)
    (z : GlobalSlots (productDegree τ k l))
    (hz : factorCircle τ l z.1=Sum.inr (Sum.inr ⟨b,e,u⟩)) :
    factorCircle τ l (P.val z).1≠Sum.inr (Sum.inr ⟨b,e,u⟩) :=
  normal_pretrace_circle_mate_ne τ k l P _ (gramCircleSlotFiber_card τ k l b e u) hnormal z hz

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `circle_outer_exclusion` -/

section

/-! # A genuine two-slot normal circle cannot have an outer one-slot partner

The actual mate-generated two-point support forces both original ports to
cross to its other physical circle. An outer circle has one literal slot,
so injectivity of the SAME original involution excludes such a partner.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite OuterTransfer
variable {B : Type} [Fintype B]

 theorem two_slot_normal_circle_ne_outer_class
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (P : RawPairing τ k l)
    (c : PhysicalCircle τ l) (hslots : Nat.card (CircleSlotFiber τ k l c)=2)
    (hnormal : (quotientPhysicalSupport (pretraceCircleSetoid τ k l P) (Quotient.mk _ c)).card=2)
    (b : B) (u : Fin 2) (hne : c≠Sum.inr (Sum.inl (b,u))) :
    Quotient.mk (pretraceCircleSetoid τ k l P) c≠
      Quotient.mk (pretraceCircleSetoid τ k l P) (Sum.inr (Sum.inl (b,u))) := by
  intro hclass
  let r:=pretraceCircleSetoid τ k l P
  let d : PhysicalCircle τ l:=Sum.inr (Sum.inl (b,u))
  have hd : Quotient.mk r d=Quotient.mk r c:=hclass.symm
  have hsub : ({c,d} : Finset (PhysicalCircle τ l))⊆quotientPhysicalSupport r (Quotient.mk r c):=by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · have hx' : x=d:=Finset.mem_singleton.mp hx
      subst x
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩
  have heq : ({c,d} : Finset (PhysicalCircle τ l))=quotientPhysicalSupport r (Quotient.mk r c):=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne,hnormal])
  have hm (z : CircleSlotFiber τ k l c) : P.val z.val=outerSlot τ k l b u := by
    have hp : factorCircle τ l (P.val z.val).1∈quotientPhysicalSupport r (Quotient.mk r c):=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Quotient.sound (pretraceCircleSetoid_mate τ k l P z.val)).trans
        (congrArg (Quotient.mk r) z.property)⟩
    rw [←heq] at hp
    have hcases : factorCircle τ l (P.val z.val).1=c ∨factorCircle τ l (P.val z.val).1=d:=by
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hp
    have hnot:=nontrivial_pretrace_circle_mate_ne τ k l P c d hslots hne.symm (Quotient.exact hd) z.val z.property
    exact outerPhysicalCircle_slot_unique τ k l b u _ (hcases.resolve_left hnot)
  have hi : Function.Injective (fun z : CircleSlotFiber τ k l c=>
      (⟨P.val z.val,by rw [hm z];exact outerSlot_circle τ k l b u⟩ : CircleSlotFiber τ k l d)):=by
    intro z w h
    exact Subtype.ext (P.val.injective (congrArg Subtype.val h))
  have hh:=Nat.card_le_card_of_injective _ hi
  rw [hslots,outerCircleSlotFiber_card] at hh
  omega

 theorem normalGramCircle_ne_outer_class
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (P : RawPairing τ k l)
    (a : B) (e : Fin (l a)) (v : Fin 2)
    (hnormal : (quotientPhysicalSupport (pretraceCircleSetoid τ k l P)
      (Quotient.mk _ (Sum.inr (Sum.inr ⟨a,e,v⟩)))).card=2) (b : B) (u : Fin 2) :
    Quotient.mk (pretraceCircleSetoid τ k l P) (Sum.inr (Sum.inr ⟨a,e,v⟩))≠
      Quotient.mk (pretraceCircleSetoid τ k l P) (Sum.inr (Sum.inl (b,u))) := by
  apply two_slot_normal_circle_ne_outer_class τ k l P _ (gramCircleSlotFiber_card τ k l a e v) hnormal b u
  intro h
  cases h

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `cross_copy_gram_mates` -/

section

/-! # Normal original Gram circles propagate the opposite endpoint mate

The same actual original involution and the true two-physical-circle
support force the second mate across copies. Both endpoint orientations
are retained, so paired backward walks use no supplied terminal matching.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite OuterTransfer
variable {B : Type} [Fintype B]

private theorem normal_circle_complement_mate
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (P : RawPairing τ k l)
    (c d : PhysicalCircle τ l) (hne : c≠d)
    (hslots : Nat.card (CircleSlotFiber τ k l c)=2)
    (hnormal : (quotientPhysicalSupport (pretraceCircleSetoid τ k l P) (Quotient.mk _ c)).card=2)
    (x₀ x₁ y₀ y₁ : GlobalSlots (productDegree τ k l))
    (hx₀ : factorCircle τ l x₀.1=c) (hx₁ : factorCircle τ l x₁.1=c)
    (hy₀ : factorCircle τ l y₀.1=d)
    (hycover : ∀z : GlobalSlots (productDegree τ k l),factorCircle τ l z.1=d→ z=y₀ ∨ z=y₁)
    (hxx : x₁≠x₀) (hm : P.val x₀=y₀) : P.val x₁=y₁ := by
  let r:=pretraceCircleSetoid τ k l P
  have hd : Quotient.mk r d=Quotient.mk r c:=by
    have h:=Quotient.sound (pretraceCircleSetoid_mate τ k l P x₀)
    rw [hm,hy₀,hx₀] at h
    exact h
  have hsub : ({c,d} : Finset (PhysicalCircle τ l))⊆quotientPhysicalSupport r (Quotient.mk r c):=by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · have hx' : x=d:=Finset.mem_singleton.mp hx
      subst x
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩
  have heq : ({c,d} : Finset (PhysicalCircle τ l))=quotientPhysicalSupport r (Quotient.mk r c):=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne,hnormal])
  have hp : factorCircle τ l (P.val x₁).1∈quotientPhysicalSupport r (Quotient.mk r c):=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Quotient.sound (pretraceCircleSetoid_mate τ k l P x₁)).trans
      (congrArg (Quotient.mk r) hx₁)⟩
  rw [←heq] at hp
  have hcases : factorCircle τ l (P.val x₁).1=c ∨factorCircle τ l (P.val x₁).1=d:=by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hp
  have hnot:=normal_pretrace_circle_mate_ne τ k l P c hslots hnormal x₁ hx₁
  rcases hycover (P.val x₁) (hcases.resolve_left hnot) with hy|hy
  · exact False.elim (hxx (P.val.injective (hy.trans hm.symm)))
  · exact hy

 theorem normal_gram_right_pair_forces_left_pair
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (P : RawPairing τ k l)
    (b g : B) (hbg : b≠g) (e : Fin (l b)) (f : Fin (l g)) (u v : Fin 2)
    (hnormal : (quotientPhysicalSupport (pretraceCircleSetoid τ k l P)
      (Quotient.mk _ (Sum.inr (Sum.inr ⟨b,e,u⟩)))).card=2)
    (hm : P.val (gramEdgeRightSlot τ k l b e u)=gramEdgeRightSlot τ k l g f v) :
    P.val (freeOutgoingSlot τ k l b e u)=freeOutgoingSlot τ k l g f v := by
  apply normal_circle_complement_mate τ k l P
    (Sum.inr (Sum.inr ⟨b,e,u⟩)) (Sum.inr (Sum.inr ⟨g,f,v⟩))
    (fun h=>hbg (congrArg (physicalCircleCopy τ l) h))
    (gramCircleSlotFiber_card τ k l b e u) hnormal
    (gramEdgeRightSlot τ k l b e u) (freeOutgoingSlot τ k l b e u)
    (gramEdgeRightSlot τ k l g f v) (freeOutgoingSlot τ k l g f v)
    (gramEdgeRightSlot_circle τ k l b e u) (freeOutgoingSlot_circle τ k l b e u)
    (gramEdgeRightSlot_circle τ k l g f v)
  · intro z hz
    exact (gramPhysicalCircle_slots τ k l g f v z hz).symm
  · exact (gramEdgeRightSlot_ne_left τ k l b e u u).symm
  · exact hm

 theorem normal_gram_left_pair_forces_right_pair
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (P : RawPairing τ k l)
    (b g : B) (hbg : b≠g) (e : Fin (l b)) (f : Fin (l g)) (u v : Fin 2)
    (hnormal : (quotientPhysicalSupport (pretraceCircleSetoid τ k l P)
      (Quotient.mk _ (Sum.inr (Sum.inr ⟨b,e,u⟩)))).card=2)
    (hm : P.val (freeOutgoingSlot τ k l b e u)=freeOutgoingSlot τ k l g f v) :
    P.val (gramEdgeRightSlot τ k l b e u)=gramEdgeRightSlot τ k l g f v := by
  apply normal_circle_complement_mate τ k l P
    (Sum.inr (Sum.inr ⟨b,e,u⟩)) (Sum.inr (Sum.inr ⟨g,f,v⟩))
    (fun h=>hbg (congrArg (physicalCircleCopy τ l) h))
    (gramCircleSlotFiber_card τ k l b e u) hnormal
    (freeOutgoingSlot τ k l b e u) (gramEdgeRightSlot τ k l b e u)
    (freeOutgoingSlot τ k l g f v) (gramEdgeRightSlot τ k l g f v)
    (freeOutgoingSlot_circle τ k l b e u) (gramEdgeRightSlot_circle τ k l b e u)
    (freeOutgoingSlot_circle τ k l g f v)
  · exact gramPhysicalCircle_slots τ k l g f v
  · exact gramEdgeRightSlot_ne_left τ k l b e u u
  · exact hm

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `free_row_backward` -/

section

/-! # A paired normal free row forces its previous original port pair

After both outgoing original slots have crossed to the other free row,
the actual two-row generated support and unequal incoming coordinates
force the remaining incoming slots to cross as well. The resulting Fin2
permutation is computed from the SAME original Wick matching.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram OuterTransfer
variable {B : Type} [Fintype B]

omit [Fintype B] in
private theorem normalFreeSlot_ext {τ : B→ FramedShape} {k : B→ Fin 3} {l : B→ℕ}
    (x y : GlobalSlots (productDegree τ k l)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨f,a⟩
  rcases y with ⟨g,c⟩
  change f=g at hf
  subst g
  have h : a=c:=Fin.ext hv
  subst c
  rfl

 omit [Fintype B] in
 theorem freeIncomingSlot_row (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (q : Fin (l b)) (u : Fin 2) :
    factorRow τ l (freeIncomingSlot τ k l b q u).1=Sum.inr ⟨b,q.castSucc⟩ :=
  freeRowSlot_row τ k l b q _

 omit [Fintype B] in
 theorem freeIncomingSlot_ne_outgoing (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (q : Fin (l b)) (u v : Fin 2) :
    freeIncomingSlot τ k l b q u≠freeOutgoingSlot τ k l b q v := by
  intro h
  rw [freeOutgoingSlot_chart] at h
  have hv:=congrArg Fin.val (freeRowSlot_injective τ k l b q h)
  change u.val=v.val+2 at hv
  have hu:=u.isLt
  omega

 omit [Fintype B] in
 theorem freeRowSlots_incoming_or_outgoing (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (q : Fin (l b)) (z : GlobalSlots (productDegree τ k l))
    (hz : factorRow τ l z.1=Sum.inr ⟨b,q.castSucc⟩) :
    (∃u : Fin 2,z=freeIncomingSlot τ k l b q u) ∨
      (∃u : Fin 2,z=freeOutgoingSlot τ k l b q u) := by
  obtain ⟨v,hv⟩:=freeRowSlot_covers τ k l b q z hz
  fin_cases v
  · exact Or.inl ⟨0,hv.symm⟩
  · exact Or.inl ⟨1,hv.symm⟩
  · exact Or.inr ⟨0,hv.symm.trans (freeOutgoingSlot_chart τ k l b q 0).symm⟩
  · exact Or.inr ⟨1,hv.symm.trans (freeOutgoingSlot_chart τ k l b q 1).symm⟩

section Actual
variable {d m : ℕ}
  (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)

 omit [Fintype B] in
 theorem freeIncomingSlot_coordinate_injective (b : B) (q : Fin (l b))
    (hij : i b≠j b) (hD : ∀e,(D b e).1≠(D b e).2) :
    Function.Injective (fun u : Fin 2=>
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))
        (freeIncomingSlot τ k l b q u).1).2) := by
  intro u v h
  dsimp only at h
  by_cases hq : q.val=0
  · have he (w : Fin 2) : freeIncomingSlot τ k l b q w=outerSlot τ k l b w := by
      refine Fin.cases ?_ (fun t=>?_) w
      · apply normalFreeSlot_ext
        · simp [freeIncomingSlot,freeRowSlot,freeRowFactor,hq,outerSlot]
        · rfl
      · have ht : t=0:=Subsingleton.elim _ _
        subst t
        apply normalFreeSlot_ext
        · simp [freeIncomingSlot,freeRowSlot,freeRowFactor,hq,outerSlot]
          rfl
        · rfl
    rw [he u,he v,outerSlot_coordinate,outerSlot_coordinate] at h
    fin_cases u <;> fin_cases v <;> simp at h ⊢
    · exact (hij h).elim
    · exact (hij h.symm).elim
  · have hpos : 0< q.val:=by omega
    rw [freeIncomingSlot_eq_preceding τ k l b q hpos,
      freeIncomingSlot_eq_preceding τ k l b q hpos] at h
    have hd:=hD (freePrecedingEdge l b q hpos)
    fin_cases u <;> fin_cases v <;>
      simp [gramEdgeRightSlot,productCoordinate,coordinate,gramTraceCoordinate,pathLabels] at h ⊢
    · exact (hd h).elim
    · exact (hd h.symm).elim

 omit [Fintype B] in
 theorem freeIncoming_mate_ne_incoming
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : B) (q : Fin (l b)) (hij : i b≠j b) (hD : ∀e,(D b e).1≠(D b e).2)
    (u v : Fin 2) :
    W.val.val (freeIncomingSlot τ k l b q u)≠freeIncomingSlot τ k l b q v := by
  intro hm
  have hc:=congrArg Prod.snd (W.property (freeIncomingSlot τ k l b q u))
  rw [hm] at hc
  have he:=freeIncomingSlot_coordinate_injective τ k l S C A D i j b q hij hD hc
  subst v
  exact W.val.property.2 (freeIncomingSlot τ k l b q u) (congrArg Sigma.fst hm)

 theorem normal_free_rows_backward_port_pair
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b g : B) (hbg : b≠g) (q : Fin (l b)) (f : Fin (l g))
    (hrow : (quotientPhysicalSupport (generatedRowSetoid τ k l W.val)
      (Quotient.mk _ (Sum.inr ⟨b,q.castSucc⟩))).card=2)
    (π : Equiv.Perm (Fin 2))
    (hout : ∀u,W.val.val (freeOutgoingSlot τ k l b q u)=freeOutgoingSlot τ k l g f (π u))
    (hij : i b≠j b) (hD : ∀e,(D b e).1≠(D b e).2) :
    ∃ρ : Equiv.Perm (Fin 2),
      (∀u,W.val.val (freeIncomingSlot τ k l b q u)=freeIncomingSlot τ k l g f (ρ u)) ∧
      (∀v,W.val.val (freeIncomingSlot τ k l g f v)=freeIncomingSlot τ k l b q (ρ.symm v)) := by
  let r:=generatedRowSetoid τ k l W.val
  let a : PhysicalRow τ l:=Sum.inr ⟨b,q.castSucc⟩
  let c : PhysicalRow τ l:=Sum.inr ⟨g,f.castSucc⟩
  have hne : a≠c:=fun h=>hbg (congrArg (physicalRowCopy τ l) h)
  have hc : Quotient.mk r c=Quotient.mk r a:=by
    have h:=Quotient.sound (generatedRowSetoid_mate τ k l W.val (freeOutgoingSlot τ k l b q 0))
    rw [hout,freeOutgoingSlot_row,freeOutgoingSlot_row] at h
    exact h
  have hsub : ({a,c} : Finset (PhysicalRow τ l))⊆quotientPhysicalSupport r (Quotient.mk r a):=by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · have hx' : x=c:=Finset.mem_singleton.mp hx
      subst x
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
  have heq : ({a,c} : Finset (PhysicalRow τ l))=quotientPhysicalSupport r (Quotient.mk r a):=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne];exact hrow.le)
  have hprevious (u : Fin 2) :
      ∃v,W.val.val (freeIncomingSlot τ k l b q u)=freeIncomingSlot τ k l g f v:=by
    have hp : factorRow τ l (W.val.val (freeIncomingSlot τ k l b q u)).1∈
        quotientPhysicalSupport r (Quotient.mk r a):=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Quotient.sound
        (generatedRowSetoid_mate τ k l W.val (freeIncomingSlot τ k l b q u))).trans
          (congrArg (Quotient.mk r) (freeIncomingSlot_row τ k l b q u))⟩
    rw [←heq] at hp
    have hh : factorRow τ l (W.val.val (freeIncomingSlot τ k l b q u)).1=a ∨
        factorRow τ l (W.val.val (freeIncomingSlot τ k l b q u)).1=c:=by
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hp
    rcases hh with hh|hh
    · rcases freeRowSlots_incoming_or_outgoing τ k l b q _ hh with ⟨v,hv⟩|⟨v,hv⟩
      · exact False.elim (freeIncoming_mate_ne_incoming τ k l S C A D i j W b q hij hD u v hv)
      · have hm:=congrArg W.val.val hv
        rw [W.val.property.1,hout] at hm
        have hrc:=congrArg (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1) hm
        rw [freeIncomingSlot_row,freeOutgoingSlot_row] at hrc
        exact False.elim (hne hrc)
    · rcases freeRowSlots_incoming_or_outgoing τ k l g f _ hh with ⟨v,hv⟩|⟨v,hv⟩
      · exact ⟨v,hv⟩
      · have hout':=hout (π.symm v)
        rw [π.apply_symm_apply] at hout'
        have hbad:=W.val.val.injective (hv.trans hout'.symm)
        exact False.elim (freeIncomingSlot_ne_outgoing τ k l b q u (π.symm v) hbad)
  let F : Fin 2→ Fin 2:=fun u=>Classical.choose (hprevious u)
  have hF (u : Fin 2) : W.val.val (freeIncomingSlot τ k l b q u)=freeIncomingSlot τ k l g f (F u):=
    Classical.choose_spec (hprevious u)
  have hFi : Function.Injective F:=by
    intro u v h
    apply freeIncomingSlot_injective τ k l b q
    apply W.val.val.injective
    exact (hF u).trans ((congrArg (freeIncomingSlot τ k l g f) h).trans (hF v).symm)
  let ρ : Equiv.Perm (Fin 2):=Equiv.ofBijective F
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hFi,rfl⟩)
  refine ⟨ρ,hF,?_⟩
  intro v
  have h:=hF (ρ.symm v)
  change W.val.val (freeIncomingSlot τ k l b q (ρ.symm v))=freeIncomingSlot τ k l g f (ρ (ρ.symm v)) at h
  rw [ρ.apply_symm_apply] at h
  rw [←h]
  exact W.val.property.1 _
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
