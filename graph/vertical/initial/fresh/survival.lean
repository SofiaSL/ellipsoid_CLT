import graph.vertical.initial.global.pairing

/-! # Actual external mates in the fresh initial-collision sectors

The original Hermite factor colors are retained. A fresh source row cannot
contract with its own old source; the excluded leading boundary matching
forces two distinct external root slots in the remaining four-h1 sector.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialWrapSurvival
open InitialWrapHermite FreshBoundaryPairContractions

variable {B : Type*} {d m : ℕ}

abbrev CopyFactor (τ : B → FramedShape) := Σ b : B,Factor (τ b)

def copyDegree (τ : B → FramedShape) (k : B → Fin 5) : CopyFactor τ → ℕ :=
  fun x => degree (τ x.1) (k x.1) x.2

def copyCoordinate (τ : B → FramedShape) (a : B → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d) :
    CopyFactor τ → Fin m × Fin d :=
  fun x => coordinate (τ x.1) (a x.1) (s x.1) (c x.1) (i x.1) (j x.1) x.2

def rootSlot (τ : B → FramedShape) (k : B → Fin 5) (b : B) (u : Fin 4)
    (r : Fin (extraDegree (k b) u)) : GlobalSlots (copyDegree τ k) :=
  ⟨⟨b,Sum.inr u⟩,r⟩

def ExternalRootFactor (τ : B → FramedShape) (k : B → Fin 5)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (b : B) (u : Fin 4) : Prop :=
  ∃ r : Fin (extraDegree (k b) u),(W.val.val (rootSlot τ k b u r)).1.1 ≠ b

theorem extraCoordinate_fst (τ : FramedShape) (a : Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) (i j : Fin d) (u : Fin 4) :
    (extraCoordinate τ a c i j u).1=a := by
  fin_cases u <;> rfl

/-- Numerical-coordinate uniqueness among the positive root factors forces
an actual mate outside the copy. No pattern injectivity for the root is used. -/
theorem fresh_root_mate_copy_ne (τ : B → FramedShape) (k : B → Fin 5)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (b : B) (hfresh : a b ∉ Set.range (s b)) (u : Fin 4)
    (hu : ∀ v : Fin 4,0 < extraDegree (k b) v →
      extraCoordinate (τ b) (a b) (c b) (i b) (j b) v=
        extraCoordinate (τ b) (a b) (c b) (i b) (j b) u → v=u)
    (r : Fin (extraDegree (k b) u)) :
    (W.val.val (rootSlot τ k b u r)).1.1 ≠ b := by
  intro hcopy
  have hcoord := W.property (rootSlot τ k b u r)
  have hcolor := W.val.property.2 (rootSlot τ k b u r)
  rcases hm : W.val.val (rootSlot τ k b u r) with ⟨⟨b',f⟩,z⟩
  rw [hm] at hcopy hcoord hcolor
  change b'=b at hcopy
  subst b'
  cases f with
  | inl x =>
    have hs : s b x.1=a b := by
      have hh := congrArg Prod.fst hcoord
      change s b x.1=(extraCoordinate (τ b) (a b) (c b) (i b) (j b) u).1 at hh
      simpa only [extraCoordinate_fst] using hh
    exact hfresh ⟨x.1,hs⟩
  | inr v =>
    have hvpos : 0 < extraDegree (k b) v := Nat.zero_lt_of_lt z.isLt
    have hv : v=u := hu v hvpos hcoord
    subst v
    exact hcolor rfl

private theorem positive_higher_root_index (k : Fin 5)
    (hk : k=1 ∨ k=2 ∨ k=3) (u : Fin 4) (hu : 0 < extraDegree k u) :
    u=0 ∨ u=1 := by
  rcases hk with rfl | rfl | rfl <;> fin_cases u <;> norm_num [extraDegree] at *

/-- Every positive higher-Hermite root factor in sectors1,2,3 has no other
same-copy color at its numerical coordinate. -/
theorem higher_root_coordinate_unique (τ : FramedShape) (k : Fin 5)
    (hk : k=1 ∨ k=2 ∨ k=3) (a : Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) (i j : Fin d) (hij : i ≠ j)
    (u v : Fin 4) (hu : 0 < extraDegree k u) (hv : 0 < extraDegree k v)
    (hcoord : extraCoordinate τ a c i j v=extraCoordinate τ a c i j u) : v=u := by
  rcases positive_higher_root_index k hk u hu with rfl | rfl <;>
    rcases positive_higher_root_index k hk v hv with rfl | rfl
  · rfl
  · exact False.elim (hij (congrArg Prod.snd hcoord).symm)
  · exact False.elim (hij (congrArg Prod.snd hcoord))
  · rfl

/-- Both slots of each retained h2 factor must leave the current copy. -/
theorem higher_fresh_root_mates_external (τ : B → FramedShape) (k : B → Fin 5)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (b : B) (hk : k b=1 ∨ k b=2 ∨ k b=3)
    (hfresh : a b ∉ Set.range (s b)) (hij : i b ≠ j b)
    (u : Fin 4) (hu : 0 < extraDegree (k b) u)
    (r : Fin (extraDegree (k b) u)) :
    (W.val.val (rootSlot τ k b u r)).1.1 ≠ b := by
  apply fresh_root_mate_copy_ne τ k a s c i j W b hfresh u
  intro v hv hcoord
  exact higher_root_coordinate_unique (τ b) (k b) hk (a b) (c b) (i b) (j b)
    hij u v hu hv hcoord

private theorem extraCoordinate_snd (τ : FramedShape) (a : Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) (i j : Fin d) (u : Fin 4) :
    (extraCoordinate τ a c i j u).2=![i,j,c τ.toShape.left,c τ.toShape.right] u := by
  fin_cases u <;> rfl

private theorem two_unique_of_not_pair {α : Type*} (x₀ x₁ x₂ x₃ : α)
    (h01 : x₀ ≠ x₁) (h23 : x₂ ≠ x₃)
    (hpair : ¬((x₀=x₂ ∧ x₁=x₃) ∨ (x₀=x₃ ∧ x₁=x₂))) :
    ∃ u v : Fin 4,u ≠ v ∧
      (∀ w : Fin 4,![x₀,x₁,x₂,x₃] w=![x₀,x₁,x₂,x₃] u → w=u) ∧
      (∀ w : Fin 4,![x₀,x₁,x₂,x₃] w=![x₀,x₁,x₂,x₃] v → w=v) := by
  classical
  by_cases h02 : x₀=x₂
  · have h13 : x₁ ≠ x₃ := fun h => hpair (Or.inl ⟨h02,h⟩)
    refine ⟨1,3,by decide,?_,?_⟩ <;> intro w hw <;> fin_cases w <;> simp_all
  · by_cases h03 : x₀=x₃
    · have h12 : x₁ ≠ x₂ := fun h => hpair (Or.inr ⟨h03,h⟩)
      refine ⟨1,2,by decide,?_,?_⟩ <;> intro w hw <;> fin_cases w <;> simp_all
    · by_cases h12 : x₁=x₂
      · refine ⟨0,3,by decide,?_,?_⟩ <;> intro w hw <;> fin_cases w <;> simp_all
      · by_cases h13 : x₁=x₃
        · refine ⟨0,2,by decide,?_,?_⟩ <;> intro w hw <;> fin_cases w <;> simp_all
        · refine ⟨0,1,by decide,?_,?_⟩ <;> intro w hw <;> fin_cases w <;> simp_all

/-- In the genuinely nonleading fresh-coordinate sector at least two root
coordinates are unique among the four original h1 factor colors. -/
theorem otherFresh_two_unique_root_coordinates (τ : FramedShape) (a : Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) (i j : Fin d) (hij : i ≠ j)
    (hpair : ¬boundaryPairMatch τ c i j) :
    ∃ u v : Fin 4,u ≠ v ∧
      (∀ w : Fin 4,extraCoordinate τ a c i j w=extraCoordinate τ a c i j u → w=u) ∧
      (∀ w : Fin 4,extraCoordinate τ a c i j w=extraCoordinate τ a c i j v → w=v) := by
  have hLR : c τ.toShape.left ≠ c τ.toShape.right :=
    fun h => τ.boundary_distinct (c.injective h)
  have hp : ¬((i=c τ.toShape.left ∧ j=c τ.toShape.right) ∨
      (i=c τ.toShape.right ∧ j=c τ.toShape.left)) := by
    rintro (h | h)
    · exact hpair (Or.inl ⟨h.1.symm,h.2.symm⟩)
    · exact hpair (Or.inr ⟨h.2.symm,h.1.symm⟩)
  obtain ⟨u,v,huv,hu,hv⟩ := two_unique_of_not_pair i j
    (c τ.toShape.left) (c τ.toShape.right) hij hLR hp
  refine ⟨u,v,huv,?_,?_⟩
  · intro w hw
    apply hu w
    simpa only [extraCoordinate_snd] using congrArg Prod.snd hw
  · intro w hw
    apply hv w
    simpa only [extraCoordinate_snd] using congrArg Prod.snd hw

/-- The nonleading four-h1 sector supplies two distinct actual root slots
whose mates lie in other copies. One internal root contraction is allowed. -/
theorem otherFresh_two_external_root_factors (τ : B → FramedShape) (k : B → Fin 5)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (b : B) (hk : k b=4) (hij : i b ≠ j b)
    (hmarked : Marked (τ b) (k b) (a b) (s b) (c b) (i b) (j b)) :
    ∃ u v : Fin 4,u ≠ v ∧ExternalRootFactor τ k a s c i j W b u ∧
      ExternalRootFactor τ k a s c i j W b v := by
  have hm : a b ∉ Set.range (s b) ∧
      (i b ∈ Set.range (c b) ∨ j b ∈ Set.range (c b)) ∧
      ¬boundaryPairMatch (τ b) (c b) (i b) (j b) := by
    simpa only [Marked,hk,show (4 : Fin 5) ≠ 0 by decide,ite_false,ite_true] using hmarked
  obtain ⟨u,v,huv,hu,hv⟩ := otherFresh_two_unique_root_coordinates
    (τ b) (a b) (c b) (i b) (j b) hij hm.2.2
  refine ⟨u,v,huv,?_,?_⟩
  · refine ⟨⟨0,by simp [extraDegree,hk]⟩,?_⟩
    apply fresh_root_mate_copy_ne τ k a s c i j W b hm.1 u
    exact fun w _ hw => hu w hw
  · refine ⟨⟨0,by simp [extraDegree,hk]⟩,?_⟩
    apply fresh_root_mate_copy_ne τ k a s c i j W b hm.1 v
    exact fun w _ hw => hv w hw

end EllipsoidFitting.Graph.InitialWrapSurvival
