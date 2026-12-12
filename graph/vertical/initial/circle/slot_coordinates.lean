import graph.vertical.initial.root.skeleton_sample
import graph.vertical.initial.local.source

/-! # Physical source-circle Q pairs and the two exposed outer slots

Each proper horizontal source circle has two literal local slots, including
its wrap endpoint factor when it is a source endpoint. Pairing those slots
leaves exactly the two original outer root factors per copy exposed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

abbrev OuterSlots (K : ℕ) := Fin K × Fin 2
abbrev SourceCircleIndex {K : ℕ} (τ : Fin K → FramedShape) :=
  Σ b : Fin K,Fin ((τ b).interior+2)
abbrev LocalCircleSlotPacket {K : ℕ} (τ : Fin K → FramedShape) :=
  Σ z : SourceCircleIndex τ,LocalSourceSlots (τ z.1) z.2

def outerFullSlot {K : ℕ} (τ : Fin K → FramedShape) (r : OuterSlots K) : FullSlots τ :=
  fullRootSlot τ r.1 (outerRootIndex r.2)

def physicalCircleSlot {K : ℕ} (τ : Fin K → FramedShape) :
    OuterSlots K ⊕ LocalCircleSlotPacket τ → FullSlots τ
  | Sum.inl r => outerFullSlot τ r
  | Sum.inr ⟨⟨b,e⟩,x⟩ => localSourceSlot τ (fun _ => 0) b (Or.inl rfl) e x

@[simp] theorem physicalCircleSlot_outer_circle {K : ℕ} (τ : Fin K → FramedShape)
    (b : Fin K) (u : Fin 2) :
    factorCircle τ (physicalCircleSlot τ (Sum.inl (b,u))).1=outerCircle τ b u := by
  change (⟨b,rootCircle (τ b) (outerRootIndex u)⟩ : CircleOccurrence τ)=outerCircle τ b u
  rw [rootCircle_outerRootIndex]
  rfl

@[simp] theorem physicalCircleSlot_source_circle {K : ℕ} (τ : Fin K → FramedShape)
    (b : Fin K) (e : Fin ((τ b).interior+2)) (x : LocalSourceSlots (τ b) e) :
    factorCircle τ (physicalCircleSlot τ (Sum.inr ⟨⟨b,e⟩,x⟩)).1=sourceCircle τ b e :=
  localSourceSlot_circle τ (fun _ => 0) b (Or.inl rfl) e x

theorem physicalCircleSlot_injective {K : ℕ} (τ : Fin K → FramedShape) :
    Function.Injective (physicalCircleSlot τ) := by
  intro x y h
  have hc := congrArg (fun z : FullSlots τ => factorCircle τ z.1) h
  cases x with
  | inl x =>
    rcases x with ⟨b,u⟩
    cases y with
    | inl y =>
      rcases y with ⟨c,v⟩
      rw [physicalCircleSlot_outer_circle,physicalCircleSlot_outer_circle] at hc
      have hbc : b=c := congrArg Sigma.fst hc
      subst c
      have huv : u=v := Sum.inr.inj (eq_of_heq (Sigma.mk.inj hc).2)
      subst v
      rfl
    | inr y =>
      rcases y with ⟨⟨c,e⟩,z⟩
      rw [physicalCircleSlot_outer_circle,physicalCircleSlot_source_circle] at hc
      have hbc : b=c := congrArg Sigma.fst hc
      subst c
      have he := eq_of_heq (Sigma.mk.inj hc).2
      cases he
  | inr x =>
    rcases x with ⟨⟨b,e⟩,x⟩
    cases y with
    | inl y =>
      rcases y with ⟨c,v⟩
      rw [physicalCircleSlot_source_circle,physicalCircleSlot_outer_circle] at hc
      have hbc : b=c := congrArg Sigma.fst hc
      subst c
      have he := eq_of_heq (Sigma.mk.inj hc).2
      cases he
    | inr y =>
      rcases y with ⟨⟨c,f⟩,y⟩
      rw [physicalCircleSlot_source_circle,physicalCircleSlot_source_circle] at hc
      have hbc : b=c := congrArg Sigma.fst hc
      subst c
      have hef : e=f := Sum.inl.inj (eq_of_heq (Sigma.mk.inj hc).2)
      subst f
      have hxy : x=y := localSourceSlot_injective τ (fun _ => 0) b (Or.inl rfl) e h
      subst y
      rfl

theorem physicalCircleSlot_surjective {K : ℕ} (τ : Fin K → FramedShape) :
    Function.Surjective (physicalCircleSlot τ) := by
  rintro ⟨⟨b,f⟩,r⟩
  cases f with
  | inl z =>
    rcases z with ⟨q,e⟩
    exact ⟨Sum.inr ⟨⟨b,e⟩,Sum.inl ⟨q,r⟩⟩,rfl⟩
  | inr u =>
    have hr := rootSlot_ordinal_zero τ (fun _ => 0) b (Or.inl rfl) u r
    change rootSlot τ (fun _ => 0) b u r=fullRootSlot τ b u at hr
    fin_cases u
    · exact ⟨Sum.inl (b,0),hr.symm⟩
    · exact ⟨Sum.inl (b,1),hr.symm⟩
    · exact ⟨Sum.inr ⟨⟨b,(τ b).toShape.left⟩,Sum.inr ⟨2,rfl⟩⟩,hr.symm⟩
    · exact ⟨Sum.inr ⟨⟨b,(τ b).toShape.right⟩,Sum.inr ⟨3,rfl⟩⟩,hr.symm⟩

/-- Exact literal partition; every original slot appears once. -/
noncomputable def physicalCircleSlotEquiv {K : ℕ} (τ : Fin K → FramedShape) :
    OuterSlots K ⊕ LocalCircleSlotPacket τ ≃ FullSlots τ :=
  Equiv.ofBijective (physicalCircleSlot τ)
    ⟨physicalCircleSlot_injective τ,physicalCircleSlot_surjective τ⟩

/-- Fixed coordinates chosen from the physical circle alone, before the
pattern and Wick matching are supplied. -/
noncomputable def localCircleCoordinates (σ : FramedShape)
    (hσ : ProperHorizontalShape σ) (e : Fin (σ.interior+2)) :
    LocalSourceSlots σ e ≃ Bool :=
  Fintype.equivOfCardEq (by rw [localSourceSlots_card σ e hσ];decide)

noncomputable def localCirclePacketCoordinates {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) :
    LocalCircleSlotPacket τ ≃ SourceCircleIndex τ × Bool where
  toFun z := (z.1,localCircleCoordinates (τ z.1.1) (hshape z.1.1) z.1.2 z.2)
  invFun z := ⟨z.1,(localCircleCoordinates (τ z.1.1) (hshape z.1.1) z.1.2).symm z.2⟩
  left_inv z := by
    rcases z with ⟨⟨b,e⟩,x⟩
    simp only [Equiv.symm_apply_apply]
  right_inv z := by
    rcases z with ⟨⟨b,e⟩,x⟩
    simp only [Equiv.apply_symm_apply]

noncomputable def fullCirclePairCoordinates {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) :
    FullSlots τ ≃ OuterSlots K ⊕ (SourceCircleIndex τ × Bool) :=
  (physicalCircleSlotEquiv τ).symm.trans
    (Equiv.sumCongr (Equiv.refl _) (localCirclePacketCoordinates τ hshape))

@[simp] theorem fullCirclePairCoordinates_outer {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (r : OuterSlots K) :
    fullCirclePairCoordinates τ hshape (outerFullSlot τ r)=Sum.inl r := by
  change (Equiv.sumCongr (Equiv.refl _) (localCirclePacketCoordinates τ hshape))
    ((physicalCircleSlotEquiv τ).symm (physicalCircleSlotEquiv τ (Sum.inl r)))=Sum.inl r
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem fullCirclePairCoordinates_local {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (b : Fin K)
    (e : Fin ((τ b).interior+2)) (x : LocalSourceSlots (τ b) e) :
    fullCirclePairCoordinates τ hshape
      (localSourceSlot τ (fun _ => 0) b (Or.inl rfl) e x)=
      Sum.inr (⟨b,e⟩,localCircleCoordinates (τ b) (hshape b) e x) := by
  change (Equiv.sumCongr (Equiv.refl _) (localCirclePacketCoordinates τ hshape))
    ((physicalCircleSlotEquiv τ).symm
      (physicalCircleSlotEquiv τ (Sum.inr ⟨⟨b,e⟩,x⟩)))=_
  rw [Equiv.symm_apply_apply]
  rfl

noncomputable def sourceCircleQSlot {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (b : Fin K)
    (e : Fin ((τ b).interior+2)) (x : LocalSourceSlots (τ b) e) : FullSlots τ :=
  localSourceSlot τ (fun _ => 0) b (Or.inl rfl) e
    ((localCircleCoordinates (τ b) (hshape b) e).symm
      (!(localCircleCoordinates (τ b) (hshape b) e x)))

theorem fullCirclePairCoordinates_Q {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (b : Fin K)
    (e : Fin ((τ b).interior+2)) (x : LocalSourceSlots (τ b) e) :
    fullCirclePairCoordinates τ hshape (sourceCircleQSlot τ hshape b e x)=
      Sum.inr (⟨b,e⟩,!(localCircleCoordinates (τ b) (hshape b) e x)) := by
  rw [sourceCircleQSlot,fullCirclePairCoordinates_local,Equiv.apply_symm_apply]

end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton
