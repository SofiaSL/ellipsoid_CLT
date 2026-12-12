import graph.vertical.root.pair.normal.source_boundary_copy
import graph.vertical.root.pair.moving_slot_chart

/-!
# Root internal mate exclusion

This module collects the following parts, each in its own section:

- `anchored_root_slot_card`: Exact original Gaussian slot cardinality of an anchored mixed root
- `root_internal_mate_exclusion`: Literal incoming distinctness completes root mate exclusion
-/

/-! ## `anchored_root_slot_card` -/

section

/-! # Exact original Gaussian slot cardinality of an anchored mixed root

The literal incoming pair contributes two slots, also for an empty walk.
The four retained root factors contribute six slots in sector zero and
four in either nonzero sector. The resulting physical root fiber is
therefore exactly eight or six; no normality or numerical labels enter.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type} [Fintype B]

omit [Fintype B] in
abbrev AnchoredRootFixedSlots (k : Fin 3) :=
  Σu : Fin 4,Fin (VerticalRootPairWick.extraDegree k ⟨u.val+2,by omega⟩)

 def anchoredRootFixedSlot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (x : AnchoredRootFixedSlots (k b)) : GlobalSlots (productDegree τ k l):=
  ⟨⟨b,Sum.inl (Sum.inr ⟨x.1.val+2,by have h:=x.1.isLt;omega⟩)⟩,x.2⟩

 omit [Fintype B] in
 theorem anchoredRootFixedSlot_row (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (x : AnchoredRootFixedSlots (k b)) :
    factorRow τ l (anchoredRootFixedSlot τ k l b x).1=Sum.inr ⟨b,Fin.last (l b)⟩ := by
  simp only [anchoredRootFixedSlot,factorRow,show ¬x.1.val+2<2 by omega,ite_false]

 omit [Fintype B] in
 theorem anchoredRootFixedSlot_not_moving (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (x : AnchoredRootFixedSlots (k b)) : ¬MovingFactor τ l (anchoredRootFixedSlot τ k l b x).1 := by
  change ¬x.1.val+2<2
  omega

 omit [Fintype B] in
 theorem anchoredRootFixedSlot_injective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) :
    Function.Injective (anchoredRootFixedSlot τ k l b) := by
  rintro ⟨u,a⟩ ⟨v,c⟩ h
  have huv:=congrArg (fun z : GlobalSlots (productDegree τ k l)=>match z.1.2 with
    | Sum.inl (Sum.inr x)=>x.val | _=>0) h
  change u.val+2=v.val+2 at huv
  have he : u=v:=Fin.ext (by omega)
  subst v
  have hac : a=c:=Fin.ext (congrArg (fun z : GlobalSlots (productDegree τ k l)=>z.2.val) h)
  subst c
  rfl

 omit [Fintype B] in
 theorem anchoredRootFixedSlot_covers (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (z : GlobalSlots (productDegree τ k l)) (hm : ¬MovingFactor τ l z.1)
    (hr : factorRow τ l z.1=Sum.inr ⟨b,Fin.last (l b)⟩) :
    ∃x : AnchoredRootFixedSlots (k b),anchoredRootFixedSlot τ k l b x=z := by
  have hb:=congrArg (physicalRowCopy τ l) hr
  rw [physicalRowCopy_factorRow] at hb
  rcases z with ⟨⟨a,f⟩,v⟩
  change a=b at hb
  subst a
  cases f with
  | inr f=>exact (hm trivial).elim
  | inl f=>cases f with
    | inl f=>cases hr
    | inr u=>
      change ¬u.val<2 at hm
      fin_cases u
      · exact (hm (by decide)).elim
      · exact (hm (by decide)).elim
      · exact ⟨⟨0,v⟩,rfl⟩
      · exact ⟨⟨1,v⟩,rfl⟩
      · exact ⟨⟨2,v⟩,rfl⟩
      · exact ⟨⟨3,v⟩,rfl⟩

abbrev AnchoredRootSlots (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B):=
  {z : GlobalSlots (productDegree τ k l) //factorRow τ l z.1=Sum.inr ⟨b,Fin.last (l b)⟩}

 def anchoredRootSlot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) :
    Fin 2⊕AnchoredRootFixedSlots (k b)→ AnchoredRootSlots τ k l b
  | Sum.inl u=>⟨lastIncomingSlot τ k l b u,lastIncomingSlot_row τ k l b u⟩
  | Sum.inr x=>⟨anchoredRootFixedSlot τ k l b x,anchoredRootFixedSlot_row τ k l b x⟩

 omit [Fintype B] in
 theorem anchoredRootSlot_bijective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) :
    Function.Bijective (anchoredRootSlot τ k l b) := by
  constructor
  · intro x y h
    have hh:=congrArg Subtype.val h
    cases x with
    | inl u=>cases y with
      | inl v=>exact congrArg Sum.inl (lastIncomingSlot_injective τ k l b hh)
      | inr v=>
        have hm : MovingFactor τ l (lastIncomingSlot τ k l b u).1:=lastIncomingFactor_moving τ l b u
        change lastIncomingSlot τ k l b u=anchoredRootFixedSlot τ k l b v at hh
        rw [hh] at hm
        exact (anchoredRootFixedSlot_not_moving τ k l b v hm).elim
    | inr u=>cases y with
      | inl v=>
        have hm : MovingFactor τ l (lastIncomingSlot τ k l b v).1:=lastIncomingFactor_moving τ l b v
        change anchoredRootFixedSlot τ k l b u=lastIncomingSlot τ k l b v at hh
        rw [←hh] at hm
        exact (anchoredRootFixedSlot_not_moving τ k l b u hm).elim
      | inr v=>exact congrArg Sum.inr (anchoredRootFixedSlot_injective τ k l b hh)
  · intro z
    by_cases hm : MovingFactor τ l z.val.1
    · obtain ⟨u,hu⟩:=lastIncomingSlot_covers τ k l b z.val hm z.property
      exact ⟨Sum.inl u,Subtype.ext hu⟩
    · obtain ⟨x,hx⟩:=anchoredRootFixedSlot_covers τ k l b z.val hm z.property
      exact ⟨Sum.inr x,Subtype.ext hx⟩

 omit [Fintype B] in
 theorem anchoredRootSlots_card (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) :
    Nat.card (AnchoredRootSlots τ k l b)=if k b=0 then 8 else 6 := by
  rw [←Nat.card_congr (Equiv.ofBijective (anchoredRootSlot τ k l b) (anchoredRootSlot_bijective τ k l b))]
  rw [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  generalize hk : k b=t
  fin_cases t <;> norm_num [AnchoredRootFixedSlots,VerticalRootPairWick.extraDegree,Fin.sum_univ_succ]

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `root_internal_mate_exclusion` -/

section

/-! # Literal incoming distinctness completes root mate exclusion

The incoming root pair is the original outer pair for length zero and the
last Gram coordinate pair otherwise. Its actual labels are distinct. If
the retained fixed root factors already have genuine external mates, the
original involution therefore excludes every root-internal mate, including
those on the incoming pair. No degree comparison is supplied as a premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type} [Fintype B]
section Actual
variable {d m : ℕ}
  (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)

 omit [Fintype B] in
 theorem lastIncomingSlot_coordinate_injective (b : B) (hij : i b≠j b)
    (hD : ∀e,(D b e).1≠(D b e).2) :
    Function.Injective (fun u : Fin 2=>
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))
        (lastIncomingSlot τ k l b u).1).2) := by
  intro u v h
  dsimp only [lastIncomingSlot] at h
  by_cases hl : l b=0
  · simp only [lastIncomingFactor,dite_eq_left hl] at h
    fin_cases u <;> fin_cases v <;>
      simp [productCoordinate,coordinate,movingRootCoordinate,movingExtraCoordinate] at h ⊢
    · exact (hij h).elim
    · exact (hij h.symm).elim
  · have hd:=hD ⟨l b-1,by omega⟩
    simp only [lastIncomingFactor,dite_eq_right hl] at h
    fin_cases u <;> fin_cases v <;>
      simp [productCoordinate,coordinate,gramTraceCoordinate,pathLabels] at h ⊢
    · exact (hd h).elim
    · exact (hd h.symm).elim

 omit [Fintype B] in
 theorem anchoredRoot_no_internal_mates_of_fixed_outside
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : B) (hij : i b≠j b) (hD : ∀e,(D b e).1≠(D b e).2)
    (hfixed : ∀x : AnchoredRootFixedSlots (k b),
      factorRow τ l (W.val.val (anchoredRootFixedSlot τ k l b x)).1≠Sum.inr ⟨b,Fin.last (l b)⟩)
    (z : GlobalSlots (productDegree τ k l))
    (hz : factorRow τ l z.1=Sum.inr ⟨b,Fin.last (l b)⟩) :
    factorRow τ l (W.val.val z).1≠Sum.inr ⟨b,Fin.last (l b)⟩ := by
  by_cases hm : MovingFactor τ l z.1
  · obtain ⟨u,hu⟩:=lastIncomingSlot_covers τ k l b z hm hz
    subst z
    intro hroot
    by_cases hmove : MovingFactor τ l (W.val.val (lastIncomingSlot τ k l b u)).1
    · obtain ⟨v,hv⟩:=lastIncomingSlot_covers τ k l b _ hmove hroot
      have hc:=congrArg Prod.snd (W.property (lastIncomingSlot τ k l b u))
      dsimp only at hc
      rw [←hv] at hc
      have he:=lastIncomingSlot_coordinate_injective τ k l S C A D i j b hij hD hc
      subst v
      exact W.val.property.2 (lastIncomingSlot τ k l b u) (congrArg Sigma.fst hv.symm)
    · obtain ⟨x,hx⟩:=anchoredRootFixedSlot_covers τ k l b _ hmove hroot
      have hh:=hfixed x
      rw [hx,W.val.property.1,lastIncomingSlot_row] at hh
      exact hh rfl
  · obtain ⟨x,hx⟩:=anchoredRootFixedSlot_covers τ k l b z hm hz
    rw [←hx]
    exact hfixed x
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
