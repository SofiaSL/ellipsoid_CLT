import graph.vertical.initial.global.pairing
import graph.vertical.initial.fresh.survival

/-!
# Pairing inflation

This module collects the following parts, each in its own section:

- `inflation`: Restoring the original four first-Hermite root slots
- `pairing_inflation`: Actual mixed-sector pairings inject into the original full-root array
-/

/-! ## `inflation` -/

section

/-! # Restoring the original four first-Hermite root slots

Higher Hermite factors retain their actual slots. At a matched boundary,
their two slots correspond to two distinct original root colors. The two
missing slots of sectors2/3 are restored as one actual internal pair.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootInflation
open InitialWrapHermite FreshBoundaryPairContractions

abbrev ActiveRoot (k : Fin 5) := Σ u : Fin 4,Fin (extraDegree k u)
def missingCount (k : Fin 5) : ℕ := if k=2 ∨ k=3 then 2 else 0
abbrev MissingRoot (k : Fin 5) := Fin (missingCount k)
abbrev CompletedRoot (k : Fin 5) := ActiveRoot k ⊕ MissingRoot k

def matchingPort (flip : Bool) (first : Bool) : Fin 4 :=
  if first then if flip then 3 else 2 else if flip then 2 else 3

def rootAddress (k : Fin 5) (flip : Bool) : CompletedRoot k → Fin 4
  | Sum.inl x =>
    if k=0 ∨ k=4 then x.1 else
      if x.2.val=0 then x.1 else matchingPort flip (decide (x.1=0))
  | Sum.inr x =>
    if k=2 then if x.val=0 then 1 else matchingPort flip false
    else if x.val=0 then 0 else matchingPort flip true

theorem rootAddress_bijective (k : Fin 5) (flip : Bool) :
    Function.Bijective (rootAddress k flip) := by
  fin_cases k <;> cases flip <;> decide

noncomputable def completedRootEquiv (k : Fin 5) (flip : Bool) : CompletedRoot k ≃ Fin 4 :=
  Equiv.ofBijective (rootAddress k flip) (rootAddress_bijective k flip)

theorem rootAddress_active_color_reflect (k : Fin 5) (flip : Bool) :
    ∀ x y : ActiveRoot k,
      rootAddress k flip (Sum.inl x)=rootAddress k flip (Sum.inl y) → x.1=y.1 := by
  fin_cases k <;> cases flip <;> decide

def missingSwap (k : Fin 5) : MissingRoot k ≃ MissingRoot k := Fin.revPerm

theorem missingSwap_involutive (k : Fin 5) (x : MissingRoot k) :
    missingSwap k (missingSwap k x)=x := Fin.rev_rev x

theorem missingSwap_address_ne (k : Fin 5) (flip : Bool) :
    ∀ x : MissingRoot k,
      rootAddress k flip (Sum.inr (missingSwap k x)) ≠ rootAddress k flip (Sum.inr x) := by
  fin_cases k <;> cases flip <;> decide

def BoundaryOrientation {d : ℕ} (τ : FramedShape)
    (c : Fin (τ.interior+2) ↪ Fin d) (i j : Fin d) (flip : Bool) : Prop :=
  if flip then c τ.toShape.left=j ∧ c τ.toShape.right=i
  else c τ.toShape.left=i ∧ c τ.toShape.right=j

theorem exists_boundaryOrientation {d : ℕ} (τ : FramedShape)
    (c : Fin (τ.interior+2) ↪ Fin d) (i j : Fin d)
    (h : boundaryPairMatch τ c i j) : ∃ flip,BoundaryOrientation τ c i j flip := by
  rcases h with h | h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

theorem rootAddress_active_coordinate {d m : ℕ} (τ : FramedShape)
    (k : Fin 5) (flip : Bool) (a : Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) (i j : Fin d)
    (h : k=0 ∨ k=4 ∨ BoundaryOrientation τ c i j flip)
    (x : ActiveRoot k) :
    extraCoordinate τ a c i j (rootAddress k flip (Sum.inl x))=
      extraCoordinate τ a c i j x.1 := by
  rcases h with h | h | h
  · subst k
    rfl
  · subst k
    rfl
  · rcases x with ⟨u,r⟩
    have hr := r.isLt
    fin_cases k <;> fin_cases u <;> cases flip <;>
      simp [extraDegree] at hr <;>
      simp_all [BoundaryOrientation,rootAddress,matchingPort,extraCoordinate] <;>
      fin_cases r <;> simp_all []

theorem missingSwap_coordinate {d m : ℕ} (τ : FramedShape)
    (k : Fin 5) (flip : Bool) (a : Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) (i j : Fin d)
    (h : k=0 ∨ k=4 ∨ BoundaryOrientation τ c i j flip)
    (x : MissingRoot k) :
    extraCoordinate τ a c i j (rootAddress k flip (Sum.inr (missingSwap k x)))=
      extraCoordinate τ a c i j (rootAddress k flip (Sum.inr x)) := by
  change extraCoordinate τ a c i j (rootAddress k flip (Sum.inr x.rev))=
    extraCoordinate τ a c i j (rootAddress k flip (Sum.inr x))
  have hx := x.isLt
  fin_cases k <;> cases flip <;>
    simp [missingCount] at hx <;>
    simp_all [BoundaryOrientation] <;>
    fin_cases x <;> simp_all [rootAddress,matchingPort,missingCount,Fin.rev,extraCoordinate]

abbrev OldSlots (τ : FramedShape) :=
  Σ x : Fin τ.squares × Fin (τ.interior+2),Fin (τ.edge x.1 x.2)

def oldRootSlotsEquiv (τ : FramedShape) (k : Fin 5) :
    GlobalSlots (degree τ k) ≃ OldSlots τ ⊕ ActiveRoot k :=
  Equiv.sumSigmaDistrib (fun x => Fin (degree τ k x))

def rootZeroSlotsEquiv : ActiveRoot 0 ≃ Fin 4 where
  toFun x := x.1
  invFun u := ⟨u,⟨0,by simp [extraDegree]⟩⟩
  left_inv x := by
    rcases x with ⟨u,r⟩
    have hr : r=(⟨0,by simp [extraDegree]⟩ : Fin (extraDegree 0 u)) := by
      apply Fin.ext
      have hh := r.isLt
      simp [extraDegree] at hh
      omega
    cases hr
    rfl
  right_inv _ := rfl

noncomputable def completedSlotsEquiv (τ : FramedShape) (k : Fin 5) (flip : Bool) :
    GlobalSlots (degree τ k) ⊕ MissingRoot k ≃ GlobalSlots (degree τ 0) :=
  (Equiv.sumCongr (oldRootSlotsEquiv τ k) (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans
      ((Equiv.sumCongr (Equiv.refl _) (completedRootEquiv k flip)).trans
        ((Equiv.sumCongr (Equiv.refl _) rootZeroSlotsEquiv.symm).trans
          (oldRootSlotsEquiv τ 0).symm)))

@[simp] theorem completedSlotsEquiv_old (τ : FramedShape) (k : Fin 5) (flip : Bool)
    (x : OldSlots τ) :
    completedSlotsEquiv τ k flip (Sum.inl ⟨Sum.inl x.1,x.2⟩)=⟨Sum.inl x.1,x.2⟩ := rfl

@[simp] theorem completedSlotsEquiv_root (τ : FramedShape) (k : Fin 5) (flip : Bool)
    (x : ActiveRoot k) :
    completedSlotsEquiv τ k flip (Sum.inl ⟨Sum.inr x.1,x.2⟩)=
      ⟨Sum.inr (rootAddress k flip (Sum.inl x)),⟨0,by simp [degree,extraDegree]⟩⟩ := rfl

@[simp] theorem completedSlotsEquiv_missing (τ : FramedShape) (k : Fin 5) (flip : Bool)
    (x : MissingRoot k) :
    completedSlotsEquiv τ k flip (Sum.inr x)=
      ⟨Sum.inr (rootAddress k flip (Sum.inr x)),⟨0,by simp [degree,extraDegree]⟩⟩ := rfl

theorem completedSlotsEquiv_active_color_reflect (τ : FramedShape) (k : Fin 5) (flip : Bool)
    (x y : GlobalSlots (degree τ k))
    (h : (completedSlotsEquiv τ k flip (Sum.inl x)).1=
      (completedSlotsEquiv τ k flip (Sum.inl y)).1) : x.1=y.1 := by
  rcases x with ⟨x,r⟩
  rcases y with ⟨y,s⟩
  cases x with
  | inl x =>
    cases y with
    | inl y => exact h
    | inr y => cases h
  | inr x =>
    cases y with
    | inl y => cases h
    | inr y =>
      exact congrArg Sum.inr (rootAddress_active_color_reflect k flip ⟨x,r⟩ ⟨y,s⟩ (Sum.inr.inj h))

theorem completedSlotsEquiv_active_coordinate {d m : ℕ} (τ : FramedShape)
    (k : Fin 5) (flip : Bool) (a : Fin m)
    (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) (i j : Fin d)
    (h : k=0 ∨ k=4 ∨ BoundaryOrientation τ c i j flip)
    (x : GlobalSlots (degree τ k)) :
    coordinate τ a s c i j (completedSlotsEquiv τ k flip (Sum.inl x)).1=
      coordinate τ a s c i j x.1 := by
  rcases x with ⟨x,r⟩
  cases x with
  | inl x => rfl
  | inr x => exact rootAddress_active_coordinate τ k flip a c i j h ⟨x,r⟩

end EllipsoidFitting.Graph.InitialRootInflation

end

/-! ## `pairing_inflation` -/

section

/-! # Actual mixed-sector pairings inject into the original full-root array -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootInflation
open InitialWrapHermite InitialWrapSurvival

/-- Splitting a Hermite color is allowed: equal completed colors must reflect
equal original colors, so every old forbidden contraction remains excluded. -/
def completeColoredPairing {A M T I J : Type*} (E : A ⊕ M ≃ T)
    (color : A → I) (out : T → J)
    (hc : ∀ x y,out (E (Sum.inl x))=out (E (Sum.inl y)) → color x=color y)
    (Q : Wick.Pairing (fun z : M => out (E (Sum.inr z))))
    (P : Wick.Pairing color) : Wick.Pairing out :=
  Wick.slotPairingEquiv E out
    ⟨Equiv.sumCongr P.val Q.val,by
      intro x
      cases x <;> simp only [Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,
        P.property.1,Q.property.1],by
      intro x hx
      cases x with
      | inl x => exact P.property.2 x (hc _ _ hx)
      | inr x => exact Q.property.2 x hx⟩

theorem completeColoredPairing_active {A M T I J : Type*} (E : A ⊕ M ≃ T)
    (color : A → I) (out : T → J)
    (hc : ∀ x y,out (E (Sum.inl x))=out (E (Sum.inl y)) → color x=color y)
    (Q : Wick.Pairing (fun z : M => out (E (Sum.inr z))))
    (P : Wick.Pairing color) (x : A) :
    (completeColoredPairing E color out hc Q P).val (E (Sum.inl x))=
      E (Sum.inl (P.val x)) := by
  exact Wick.slotPairingEquiv_apply E out _ (Sum.inl x)

theorem completeColoredPairing_missing {A M T I J : Type*} (E : A ⊕ M ≃ T)
    (color : A → I) (out : T → J)
    (hc : ∀ x y,out (E (Sum.inl x))=out (E (Sum.inl y)) → color x=color y)
    (Q : Wick.Pairing (fun z : M => out (E (Sum.inr z))))
    (P : Wick.Pairing color) (x : M) :
    (completeColoredPairing E color out hc Q P).val (E (Sum.inr x))=
      E (Sum.inr (Q.val x)) := by
  exact Wick.slotPairingEquiv_apply E out _ (Sum.inr x)

theorem completeColoredPairing_injective {A M T I J : Type*} (E : A ⊕ M ≃ T)
    (color : A → I) (out : T → J)
    (hc : ∀ x y,out (E (Sum.inl x))=out (E (Sum.inl y)) → color x=color y)
    (Q : Wick.Pairing (fun z : M => out (E (Sum.inr z)))) :
    Function.Injective (completeColoredPairing E color out hc Q) := by
  intro P R h
  apply Subtype.ext
  apply Equiv.ext
  intro x
  have hx := congrArg (fun W : Wick.Pairing out => W.val (E (Sum.inl x))) h
  rw [completeColoredPairing_active,completeColoredPairing_active] at hx
  exact Sum.inl.inj (E.injective hx)

noncomputable def completedCopiesSlotsEquiv {B : Type*} (τ : B → FramedShape)
    (k : B → Fin 5) (flip : B → Bool) :
    GlobalSlots (copyDegree τ k) ⊕ (Σ b : B,MissingRoot (k b)) ≃
      GlobalSlots (copyDegree τ (fun _ => 0)) :=
  (Equiv.sumCongr
    (Equiv.sigmaAssoc (fun b (x : Factor (τ b)) => Fin (degree (τ b) (k b) x)))
    (Equiv.refl _)).trans
      ((Equiv.sigmaSumDistrib (fun b => GlobalSlots (degree (τ b) (k b)))
        (fun b => MissingRoot (k b))).symm.trans
        ((Equiv.sigmaCongrRight (fun b => completedSlotsEquiv (τ b) (k b) (flip b))).trans
          (Equiv.sigmaAssoc (fun b (x : Factor (τ b)) => Fin (degree (τ b) 0 x))).symm))

theorem completedCopiesSlotsEquiv_active_color_reflect {B : Type*}
    (τ : B → FramedShape) (k : B → Fin 5) (flip : B → Bool)
    (x y : GlobalSlots (copyDegree τ k))
    (h : (completedCopiesSlotsEquiv τ k flip (Sum.inl x)).1=
      (completedCopiesSlotsEquiv τ k flip (Sum.inl y)).1) : x.1=y.1 := by
  rcases x with ⟨⟨b,x⟩,r⟩
  rcases y with ⟨⟨e,y⟩,s⟩
  have hb : b=e := congrArg Sigma.fst h
  subst e
  have hh : (completedSlotsEquiv (τ b) (k b) (flip b) (Sum.inl ⟨x,r⟩)).1=
      (completedSlotsEquiv (τ b) (k b) (flip b) (Sum.inl ⟨y,s⟩)).1 :=
    eq_of_heq (Sigma.mk.inj h).2
  exact congrArg (Sigma.mk b)
    (completedSlotsEquiv_active_color_reflect (τ b) (k b) (flip b) ⟨x,r⟩ ⟨y,s⟩ hh)

theorem completedCopiesSlotsEquiv_active_coordinate {B : Type*} {d m : ℕ}
    (τ : B → FramedShape) (k : B → Fin 5) (flip : B → Bool) (a : B → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m) (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d)
    (i j : B → Fin d)
    (h : ∀ b,k b=0 ∨ k b=4 ∨ BoundaryOrientation (τ b) (c b) (i b) (j b) (flip b))
    (x : GlobalSlots (copyDegree τ k)) :
    copyCoordinate τ a s c i j (completedCopiesSlotsEquiv τ k flip (Sum.inl x)).1=
      copyCoordinate τ a s c i j x.1 := by
  rcases x with ⟨⟨b,x⟩,r⟩
  exact completedSlotsEquiv_active_coordinate (τ b) (k b) (flip b) (a b)
    (s b) (c b) (i b) (j b) (h b) ⟨x,r⟩

noncomputable def missingCopiesPairing {B : Type*}
    (τ : B → FramedShape) (k : B → Fin 5) (flip : B → Bool) :
    Wick.Pairing (fun x : (Σ b : B,MissingRoot (k b)) =>
      (completedCopiesSlotsEquiv τ k flip (Sum.inr x)).1) :=
  ⟨Equiv.sigmaCongrRight (fun b => missingSwap (k b)),by
    rintro ⟨b,x⟩
    change (⟨b,missingSwap (k b) (missingSwap (k b) x)⟩ : Σ e : B,MissingRoot (k e))=⟨b,x⟩
    rw [missingSwap_involutive],by
    rintro ⟨b,x⟩ h
    have hh : rootAddress (k b) (flip b) (Sum.inr (missingSwap (k b) x))=
        rootAddress (k b) (flip b) (Sum.inr x) :=
      Sum.inr.inj (eq_of_heq (Sigma.mk.inj h).2)
    exact missingSwap_address_ne (k b) (flip b) x hh⟩

theorem missingCopiesPairing_coordinate {B : Type*} {d m : ℕ}
    (τ : B → FramedShape) (k : B → Fin 5) (flip : B → Bool) (a : B → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m) (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d)
    (i j : B → Fin d)
    (h : ∀ b,k b=0 ∨ k b=4 ∨ BoundaryOrientation (τ b) (c b) (i b) (j b) (flip b))
    (x : Σ b : B,MissingRoot (k b)) :
    copyCoordinate τ a s c i j
        (completedCopiesSlotsEquiv τ k flip (Sum.inr ((missingCopiesPairing τ k flip).val x))).1=
      copyCoordinate τ a s c i j (completedCopiesSlotsEquiv τ k flip (Sum.inr x)).1 := by
  rcases x with ⟨b,x⟩
  exact missingSwap_coordinate (τ b) (k b) (flip b) (a b) (c b) (i b) (j b) (h b) x

/-- The actual mixed-sector witness, not a supplied surrogate, is completed
to all four original h1 root factors of every copy. -/
noncomputable def inflateGlobalPairing {B : Type*} {d m : ℕ}
    (τ : B → FramedShape) (k : B → Fin 5) (flip : B → Bool) (a : B → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m) (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d)
    (i j : B → Fin d)
    (h : ∀ b,k b=0 ∨ k b=4 ∨ BoundaryOrientation (τ b) (c b) (i b) (j b) (flip b))
    (P : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j)) :
    GlobalNumericPairing (copyDegree τ (fun _ => 0)) (copyCoordinate τ a s c i j) := by
  let E := completedCopiesSlotsEquiv τ k flip
  let hc := completedCopiesSlotsEquiv_active_color_reflect τ k flip
  let Q := missingCopiesPairing τ k flip
  refine ⟨completeColoredPairing E (fun x => x.1) (fun x => x.1) hc Q P.val,?_⟩
  intro z
  obtain ⟨x,rfl⟩ := E.surjective z
  cases x with
  | inl x =>
    rw [completeColoredPairing_active]
    change copyCoordinate τ a s c i j
        (completedCopiesSlotsEquiv τ k flip (Sum.inl (P.val.val x))).1=
      copyCoordinate τ a s c i j (completedCopiesSlotsEquiv τ k flip (Sum.inl x)).1
    exact (completedCopiesSlotsEquiv_active_coordinate τ k flip a s c i j h (P.val.val x)).trans
      ((P.property x).trans (completedCopiesSlotsEquiv_active_coordinate τ k flip a s c i j h x).symm)
  | inr x =>
    rw [completeColoredPairing_missing]
    exact missingCopiesPairing_coordinate τ k flip a s c i j h x

theorem inflateGlobalPairing_active_mate {B : Type*} {d m : ℕ}
    (τ : B → FramedShape) (k : B → Fin 5) (flip : B → Bool) (a : B → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m) (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d)
    (i j : B → Fin d)
    (h : ∀ b,k b=0 ∨ k b=4 ∨ BoundaryOrientation (τ b) (c b) (i b) (j b) (flip b))
    (P : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (x : GlobalSlots (copyDegree τ k)) :
    (inflateGlobalPairing τ k flip a s c i j h P).val.val
      (completedCopiesSlotsEquiv τ k flip (Sum.inl x))=
      completedCopiesSlotsEquiv τ k flip (Sum.inl (P.val.val x)) :=
  completeColoredPairing_active (completedCopiesSlotsEquiv τ k flip) _ _
    (completedCopiesSlotsEquiv_active_color_reflect τ k flip) (missingCopiesPairing τ k flip) P.val x

theorem inflateGlobalPairing_injective {B : Type*} {d m : ℕ}
    (τ : B → FramedShape) (k : B → Fin 5) (flip : B → Bool) (a : B → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m) (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d)
    (i j : B → Fin d)
    (h : ∀ b,k b=0 ∨ k b=4 ∨ BoundaryOrientation (τ b) (c b) (i b) (j b) (flip b)) :
    Function.Injective (inflateGlobalPairing τ k flip a s c i j h) := by
  intro P Q he
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro x
  have hx := congrArg (fun W : GlobalNumericPairing (copyDegree τ (fun _ => 0))
      (copyCoordinate τ a s c i j) =>
    W.val.val (completedCopiesSlotsEquiv τ k flip (Sum.inl x))) he
  rw [inflateGlobalPairing_active_mate,inflateGlobalPairing_active_mate] at hx
  exact Sum.inl.inj ((completedCopiesSlotsEquiv τ k flip).injective hx)

end EllipsoidFitting.Graph.InitialRootInflation

end
