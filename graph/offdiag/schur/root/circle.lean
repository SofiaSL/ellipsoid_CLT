import graph.offdiag.schur.source.label_equiv

/-!
# Circle

This module collects the following parts, each in its own section:

- `circle_slots`: Actual output-root circle slots and their forced cross-circle mate
- `circle_deficit`: Genuine output-root loss in the physical circle quotient
-/

/-! ## `circle_slots` -/

section

/-! # Actual output-root circle slots and their forced cross-circle mate

A second-Hermite output is ONE original factor color with two slots.
Thus neither slot can be paired within that physical root circle. This
uses the actual Wick color prohibition, not numerical label injectivity.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type*}

/-- The literal root circle contains only its one original Hermite color. -/
theorem factor_eq_root_of_circle (τ : I→ FramedShape) (l : I→ℕ)
    (f : Factor τ l) (b : I) (h : factorCircle τ l f=.inr (.inr b)) : f=.inr b:=by
  cases f with
  | inr b'=>exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj h))
  | inl f=>
    rcases f with ⟨b',f⟩
    cases f with
    | inl f=>cases f <;> cases h
    | inr f=>cases h

def rootCircleSlot (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
    (u : Fin (VerticalDiagonalMixedRootWick.rootDegree (s b))) : GlobalSlots (sectorDegree τ l s):=
  ⟨.inr b,u⟩

@[simp] theorem rootCircleSlot_circle (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
    (u : Fin (VerticalDiagonalMixedRootWick.rootDegree (s b))) :
    factorCircle τ l (rootCircleSlot τ l s b u).1=.inr (.inr b):=rfl

theorem rootCircleSlot_injective (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I) :
    Function.Injective (rootCircleSlot τ l s b):=by
  intro u v h
  exact Fin.ext (congrArg (fun z : GlobalSlots (sectorDegree τ l s)=>z.2.val) h)

theorem rootCircleSlot_covers (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
    (z : GlobalSlots (sectorDegree τ l s)) (hz : factorCircle τ l z.1=.inr (.inr b)) :
    ∃u,rootCircleSlot τ l s b u=z:=by
  rcases z with ⟨f,u⟩
  have hf:=factor_eq_root_of_circle τ l f b hz
  subst f
  exact ⟨u,rfl⟩

noncomputable def rootCircleSlotsEquiv (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I) :
    Fin (VerticalDiagonalMixedRootWick.rootDegree (s b))≃
      {z : GlobalSlots (sectorDegree τ l s) // factorCircle τ l z.1=.inr (.inr b)}:=
  Equiv.ofBijective (fun u=>⟨rootCircleSlot τ l s b u,rfl⟩) (by
    constructor
    · intro u v h
      exact rootCircleSlot_injective τ l s b (congrArg Subtype.val h)
    · intro z
      obtain ⟨u,hu⟩:=rootCircleSlot_covers τ l s b z.val z.property
      exact ⟨u,Subtype.ext hu⟩)

theorem rootCircleSlots_card (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I) :
    Nat.card {z : GlobalSlots (sectorDegree τ l s) // factorCircle τ l z.1=.inr (.inr b)}=
      VerticalDiagonalMixedRootWick.rootDegree (s b):=by
  rw [←Nat.card_congr (rootCircleSlotsEquiv τ l s b),Nat.card_fin]

/-- Genuine original root mates leave the root's physical circle,
including every numerical source/path coincidence. -/
theorem rootCircleSlot_mate_circle_ne (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (b : I)
    (u : Fin (VerticalDiagonalMixedRootWick.rootDegree (s b))) :
    factorCircle τ l (P.val (rootCircleSlot τ l s b u)).1≠.inr (.inr b):=by
  intro h
  have hf:=factor_eq_root_of_circle τ l _ b h
  exact P.property.2 (rootCircleSlot τ l s b u) hf

/-- Every active second-Hermite output class contains a second literal
physical circle. Constant scalar sectors have no false forced mate. -/
theorem active_root_circle_class_not_singleton (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (b : I) (hb : s b=0) :
    ∃c : Circle τ l,c≠.inr (.inr b) ∧
      (circleSetoid τ l s P).r c (.inr (.inr b)):=by
  let u : Fin (VerticalDiagonalMixedRootWick.rootDegree (s b)):=⟨0,by
    simp only [VerticalDiagonalMixedRootWick.rootDegree,hb,ite_true]
    omega⟩
  exact ⟨factorCircle τ l (P.val (rootCircleSlot τ l s b u)).1,
    rootCircleSlot_mate_circle_ne τ l s P b u,circleSetoid_mate τ l s P _⟩

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `circle_deficit` -/

section

/-! # Genuine output-root loss in the physical circle quotient

Each active original second-Hermite circle has a mate in another physical
circle. Counting actual finite fibers charges at least half a circle-class
loss per root. This is only the circle ledger, not a full mixed deficit
or a source-response moment bound.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph

private theorem flag_fiber_card_ledger {α β J : Type*} [Fintype α] [Fintype β] [Fintype J]
    (f : α→β) (hf : Function.Surjective f) (r : J→α) (hr : Function.Injective r)
    (hother : ∀j,∃a,a≠r j ∧ f a=f (r j)) :
    2*Fintype.card β+Fintype.card J≤2*Fintype.card α:=by
  classical
  have hlocal (b : β) :
      2+Fintype.card {j : J // f (r j)=b}≤2*Fintype.card {a : α // f a=b}:=by
    have hi : Fintype.card {j : J // f (r j)=b}≤ Fintype.card {a : α // f a=b}:=
      Fintype.card_le_of_injective
        (fun j : {j : J // f (r j)=b}=>(⟨r j.val,j.property⟩ : {a : α // f a=b})) (by
          intro i j h
          exact Subtype.ext (hr (congrArg Subtype.val h)))
    by_cases h0 : Fintype.card {j : J // f (r j)=b}=0
    · obtain ⟨a,ha⟩:=hf b
      have hn : 0< Fintype.card {a : α // f a=b}:=Fintype.card_pos_iff.mpr ⟨⟨a,ha⟩⟩
      omega
    · have hj : Nonempty {j : J // f (r j)=b}:=
        Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h0)
      obtain ⟨j,hj⟩:=hj
      obtain ⟨a,hne,ha⟩:=hother j
      have hn : 1< Fintype.card {a : α // f a=b}:=Fintype.one_lt_card_iff.mpr
        ⟨⟨a,ha.trans hj⟩,⟨r j,hj⟩,fun h=>hne (congrArg Subtype.val h)⟩
      omega
  have hα : (∑b : β,Fintype.card {a : α // f a=b})=Fintype.card α:=by
    simpa only [Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  have hJ : (∑b : β,Fintype.card {j : J // f (r j)=b})=Fintype.card J:=by
    simpa only [Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv (fun j=>f (r j)))
  have hs:=Finset.sum_le_sum (fun b (_ : b∈(Finset.univ : Finset β))=>hlocal b)
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Nat.cast_id,←Finset.mul_sum,hα,hJ,Nat.mul_comm] using hs

namespace CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type*} [Fintype I]
noncomputable local instance schurRootLedgerQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

/-- The root charge follows from literal original-color mate exclusion;
it does not impose injectivity on arbitrary free path positions. -/
theorem active_root_circle_quotient_card_ledger
    (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (hs : ∀b,s b=0) :
    2*Nat.card (Quotient (circleSetoid τ l s P))+Nat.card I≤2*Nat.card (Circle τ l):=by
  have hh:=flag_fiber_card_ledger (Quotient.mk (circleSetoid τ l s P))
    (fun C=>Quotient.exists_rep C) (fun b : I=>(Sum.inr (.inr b) : Circle τ l))
      (fun _ _ h=>Sum.inr.inj (Sum.inr.inj h)) (by
        intro b
        obtain ⟨c,hne,hc⟩:=active_root_circle_class_not_singleton τ l s P b (hs b)
        exact ⟨c,hne,Quotient.sound hc⟩)
  simpa only [Nat.card_eq_fintype_card] using hh

end CompressedLiftGram.SchurSourcePhysical
end EllipsoidFitting.Graph

end
