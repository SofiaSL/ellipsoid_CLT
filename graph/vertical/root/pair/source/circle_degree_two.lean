import graph.vertical.root.pair.protected.circle_survival
import graph.vertical.initial.structural_inflation

/-!
# Circle degree two

This module collects the following parts, each in its own section:

- `ghost_circles`: The exact inactive protected circles of the original Hermite sectors
- `circle_slots`: Exact original-slot fibers at a protected source circle
- `circle_degree_two`: Every active protected source circle has exactly two original slots
-/

/-! ## `ghost_circles` -/

section

/-! # The exact inactive protected circles of the original Hermite sectors

Only sector one's C1 and sector two's C0 have no original factor slot.
Every other proper source circle is active and has another physical circle
in its generated class. The inactive circles are genuinely isolated in the
mate/trace generated kernel, not merely assigned an independent label.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport
variable {B : Type*} {d m : ℕ}

def sourceCircleGhost (τ : FramedShape) (k : Fin 3) (c : Fin (τ.interior+4)) : Prop:=
  (k=1 ∧ c.val=1) ∨ (k=2 ∧ c.val=0)

 theorem protectedSourceFactor_circle (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (x : ProtectedSourceFactor (τ b)) :
    factorCircle τ l (protectedSourceFactor τ l b x)=
      Sum.inl ⟨b,match x with
        | .inl x=>x.2.succ.succ
        | .inr u=>protectedSourcePort (τ b) u⟩:=by
  cases x with
  | inl x=>rfl
  | inr u=>fin_cases u <;> rfl

 theorem sourceCircleGhost_has_no_original_slot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (c : Fin ((τ b).interior+4)) (hghost : sourceCircleGhost (τ b) (k b) c)
    (a : GlobalSlots (productDegree τ k l)) :
    factorCircle τ l a.1≠Sum.inl ⟨b,c⟩:=by
  intro ha
  obtain ⟨x,hx⟩:=exists_protectedSourceFactor_of_circle τ l a.1 b c ha
  have hc:=protectedSourceFactor_circle τ l b x
  rw [hx,ha] at hc
  have hval:=congrArg (fun z : PhysicalCircle τ l=>
    match z with
    | .inl z=>z.2.val
    | .inr _=>0) hc
  have hp : 0 < productDegree τ k l a.1:=
    lt_of_le_of_lt (Nat.zero_le a.2.val) a.2.isLt
  rw [←hx] at hp
  cases x with
  | inl x=>
    change c.val=x.2.val+1+1 at hval
    rcases hghost with ⟨_,hh⟩|⟨_,hh⟩ <;> omega
  | inr u=>
    change c.val=u.val at hval
    rcases hghost with ⟨hk,hh⟩|⟨hk,hh⟩
    · have hu : u=(1 : Fin 4):=Fin.ext (by omega)
      rw [hu] at hp
      change 0 < VerticalRootPairWick.extraDegree (k b) (3 : Fin 6) at hp
      rw [hk] at hp
      norm_num [VerticalRootPairWick.extraDegree] at hp
    · have hu : u=(0 : Fin 4):=Fin.ext (by omega)
      rw [hu] at hp
      change 0 < VerticalRootPairWick.extraDegree (k b) (2 : Fin 6) at hp
      rw [hk] at hp
      norm_num [VerticalRootPairWick.extraDegree] at hp

 theorem sourceCircle_has_original_slot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (hτ : ProperHorizontalShape (τ b)) (c : Fin ((τ b).interior+4))
    (hactive : ¬sourceCircleGhost (τ b) (k b) c) :
    ∃a : GlobalSlots (productDegree τ k l),factorCircle τ l a.1=Sum.inl ⟨b,c⟩:=by
  by_cases hc:c.val < 2
  · let u : Fin 6:=⟨c.val+2,by omega⟩
    have hdeg : 0 < VerticalRootPairWick.extraDegree (k b) u:=by
      by_cases hc0:c.val=0
      · have hu : u=(2 : Fin 6):=Fin.ext (by dsimp [u];omega)
        have hk : k b≠2:=fun hk=>hactive (Or.inr ⟨hk,hc0⟩)
        rw [hu]
        simp [VerticalRootPairWick.extraDegree,hk]
      · have hc1:c.val=1:=by omega
        have hu : u=(3 : Fin 6):=Fin.ext (by dsimp [u];omega)
        have hk : k b≠1:=fun hk=>hactive (Or.inl ⟨hk,hc1⟩)
        rw [hu]
        simp [VerticalRootPairWick.extraDegree,hk]
    refine ⟨⟨⟨b,Sum.inl (Sum.inr u)⟩,⟨0,hdeg⟩⟩,?_⟩
    dsimp only [factorCircle]
    rw [dite_eq_right (show ¬u.val < 2 by dsimp [u];omega)]
    apply congrArg Sum.inl
    apply congrArg (fun z : Fin ((τ b).interior+4)=>(⟨b,z⟩ : SourceCircles τ))
    apply Fin.ext
    dsimp [u]
    omega
  · let e : Fin ((τ b).interior+2):=⟨c.val-2,by have hh:=c.isLt;omega⟩
    obtain ⟨q,hq⟩:=InitialRootedWick.source_circle_has_positive_incidence hτ e
    let a : GlobalSlots (productDegree τ k l):=sourceSlot τ k l b q ⟨e,⟨0,hq⟩⟩
    refine ⟨a,?_⟩
    change (Sum.inl (⟨b,e.succ.succ⟩ : SourceCircles τ) : PhysicalCircle τ l)=Sum.inl ⟨b,c⟩
    apply congrArg Sum.inl
    apply congrArg (fun z : Fin ((τ b).interior+4)=>(⟨b,z⟩ : SourceCircles τ))
    apply Fin.ext
    dsimp [e]
    omega

 theorem generated_sourceGhost_class_singleton (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (b : B) (c : Fin ((τ b).interior+4))
    (hghost : sourceCircleGhost (τ b) (k b) c) (x : PhysicalCircle τ l) :
    (generatedCircleSetoid τ k l next P).r x (Sum.inl ⟨b,c⟩) ↔ x=Sum.inl ⟨b,c⟩:=by
  have hker : generatedCircleSetoid τ k l next P≤ Setoid.ker
      (fun x : PhysicalCircle τ l=>x=Sum.inl ⟨b,c⟩):=by
    apply Setoid.eqvGen_le
    intro u v h
    cases h with
    | mate a=>
      apply propext
      exact iff_of_false
        (sourceCircleGhost_has_no_original_slot τ k l b c hghost (P.val a))
        (sourceCircleGhost_has_no_original_slot τ k l b c hghost a)
    | trace b'=>
      apply propext
      constructor <;> intro he <;> cases he
  constructor
  · intro h
    exact (iff_of_eq (hker h)).mpr rfl
  · intro h
    subst x
    exact (generatedCircleSetoid τ k l next P).refl _

 theorem active_source_circle_has_other_generated (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (next : B→ B) (b : B) (hτ : ProperHorizontalShape (τ b)) (c : Fin ((τ b).interior+4))
    (hactive : ¬sourceCircleGhost (τ b) (k b) c) :
    ∃y : PhysicalCircle τ l,y≠Sum.inl ⟨b,c⟩ ∧
      (generatedCircleSetoid τ k l next W.val).r y (Sum.inl ⟨b,c⟩):=by
  obtain ⟨a,ha⟩:=sourceCircle_has_original_slot τ k l b hτ c hactive
  exact active_protected_circle_has_other_generated τ k l S C A D i j W next a b c ha

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `circle_slots` -/

section

/-! # Exact original-slot fibers at a protected source circle

The chart retains the complete original factor color and its original
Hermite slot index. It includes the two marked H₂ slots at C0/C1 and the
one source-root H₁ slot added at each original source boundary.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport
variable {B : Type*} [Fintype B]

omit [Fintype B] in
def protectedSourceCircleIndex (τ : FramedShape) : ProtectedSourceFactor τ→ Fin (τ.interior+4)
  | .inl x=>x.2.succ.succ
  | .inr u=>protectedSourcePort τ u

 omit [Fintype B] in
 theorem protectedSourceFactor_circle_index (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (x : ProtectedSourceFactor (τ b)) :
    factorCircle τ l (protectedSourceFactor τ l b x)=
      Sum.inl ⟨b,protectedSourceCircleIndex (τ b) x⟩:=by
  cases x with
  | inl x=>rfl
  | inr u=>fin_cases u <;> rfl

omit [Fintype B] in
def protectedSourceDegree (τ : FramedShape) (k : Fin 3) : ProtectedSourceFactor τ→ℕ
  | .inl x=>τ.edge x.1 x.2
  | .inr u=>VerticalRootPairWick.extraDegree k ⟨u.val+2,by have h:=u.isLt;omega⟩

 omit [Fintype B] in
 theorem protectedSourceFactor_degree (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (x : ProtectedSourceFactor (τ b)) :
    productDegree τ k l (protectedSourceFactor τ l b x)=protectedSourceDegree (τ b) (k b) x:=by
  cases x <;> rfl

omit [Fintype B] in
abbrev ProtectedCircleSlots (τ : FramedShape) (k : Fin 3) (c : Fin (τ.interior+4)):=
  Σx : ProtectedSourceFactor τ,{_u : Fin (protectedSourceDegree τ k x) // protectedSourceCircleIndex τ x=c}

 omit [Fintype B] in
 theorem protectedSourceFactor_injective (τ : B→ FramedShape) (l : B→ℕ) (b : B) :
    Function.Injective (protectedSourceFactor τ l b):=by
  intro x y h
  cases x with
  | inl x=>
    cases y with
    | inl y=>simpa only [protectedSourceFactor,Sigma.mk.inj_iff,heq_eq_eq,true_and,Sum.inl.injEq] using h
    | inr y=>simp only [protectedSourceFactor,Sigma.mk.inj_iff,heq_eq_eq,true_and,Sum.inl.injEq,reduceCtorEq] at h
  | inr x=>
    cases y with
    | inl y=>simp only [protectedSourceFactor,Sigma.mk.inj_iff,heq_eq_eq,true_and,Sum.inl.injEq,reduceCtorEq] at h
    | inr y=>
      have hh:=congrArg (fun f : ProductFactor τ l=>match f.2 with
        | .inl (.inr u)=>u.val
        | _=>0) h
      apply congrArg Sum.inr
      exact Fin.ext (by change x.val+2=y.val+2 at hh;omega)

def protectedCircleSlotMap (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (c : Fin ((τ b).interior+4)) (a : ProtectedCircleSlots (τ b) (k b) c) :
    {z : GlobalSlots (productDegree τ k l) //factorCircle τ l z.1=Sum.inl ⟨b,c⟩}:=by
  refine ⟨⟨protectedSourceFactor τ l b a.1,⟨a.2.val.val,?_⟩⟩,?_⟩
  · rw [protectedSourceFactor_degree]
    exact a.2.val.isLt
  · rw [protectedSourceFactor_circle_index]
    exact congrArg (fun e : Fin ((τ b).interior+4)=>(Sum.inl (⟨b,e⟩ : SourceCircles τ) : PhysicalCircle τ l)) a.2.property

 omit [Fintype B] in
 theorem protectedCircleSlotMap_injective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (c : Fin ((τ b).interior+4)) : Function.Injective (protectedCircleSlotMap τ k l b c):=by
  rintro ⟨x,u⟩ ⟨y,v⟩ h
  have hf:=congrArg (fun z=>z.val.1) h
  change protectedSourceFactor τ l b x=protectedSourceFactor τ l b y at hf
  have hxy:=protectedSourceFactor_injective τ l b hf
  subst y
  refine Sigma.ext ?_ ?_
  · rfl
  apply heq_of_eq
  apply Subtype.ext
  apply Fin.ext
  exact congrArg (fun z=>z.val.2.val) h

 omit [Fintype B] in
 theorem protectedCircleSlotMap_surjective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (c : Fin ((τ b).interior+4)) : Function.Surjective (protectedCircleSlotMap τ k l b c):=by
  rintro ⟨⟨f,u⟩,hf⟩
  obtain ⟨x,hx⟩:=exists_protectedSourceFactor_of_circle τ l f b c hf
  cases hx
  have hc : protectedSourceCircleIndex (τ b) x=c:=by
    rw [protectedSourceFactor_circle_index] at hf
    exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj hf)).2
  let v : Fin (protectedSourceDegree (τ b) (k b) x):=⟨u.val,by
    rw [←protectedSourceFactor_degree τ k l b x]
    exact u.isLt⟩
  exact ⟨⟨x,⟨v,hc⟩⟩,rfl⟩

noncomputable def protectedCircleSlotsEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (c : Fin ((τ b).interior+4)) :
    ProtectedCircleSlots (τ b) (k b) c ≃
      {z : GlobalSlots (productDegree τ k l) //factorCircle τ l z.1=Sum.inl ⟨b,c⟩}:=
  Equiv.ofBijective (protectedCircleSlotMap τ k l b c)
    ⟨protectedCircleSlotMap_injective τ k l b c,protectedCircleSlotMap_surjective τ k l b c⟩

 theorem protectedCircleSlots_card (τ : FramedShape) (k : Fin 3) (c : Fin (τ.interior+4)) :
    Nat.card (ProtectedCircleSlots τ k c)=
      ∑x : ProtectedSourceFactor τ,if protectedSourceCircleIndex τ x=c then protectedSourceDegree τ k x else 0:=by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h:protectedSourceCircleIndex τ x=c <;> simp [h]

 omit [Fintype B] in
 theorem sourceCircleSlots_card_formula (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (c : Fin ((τ b).interior+4)) :
    Nat.card {z : GlobalSlots (productDegree τ k l) //factorCircle τ l z.1=Sum.inl ⟨b,c⟩}=
      ∑x : ProtectedSourceFactor (τ b),if protectedSourceCircleIndex (τ b) x=c
        then protectedSourceDegree (τ b) (k b) x else 0:=by
  rw [←Nat.card_congr (protectedCircleSlotsEquiv τ k l b c),protectedCircleSlots_card]

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `circle_degree_two` -/

section

/-! # Every active protected source circle has exactly two original slots -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport
variable {B : Type*} [Fintype B]

 theorem protectedSource_extra_circle_degree (τ : FramedShape) (k : Fin 3) (c : Fin (τ.interior+4)) :
    (∑u : Fin 4,if protectedSourcePort τ u=c then
      VerticalRootPairWick.extraDegree k ⟨u.val+2,by have h:=u.isLt;omega⟩ else 0)=
      if c.val=0 then (if k=2 then 0 else 2) else
        if c.val=1 then (if k=1 then 0 else 2) else
          if c.val=2 ∨ c.val=3 then 1 else 0:=by
  classical
  by_cases hc:c.val<4
  · let u : Fin 4:=⟨c.val,hc⟩
    rw [Finset.sum_eq_single u]
    · have hu:protectedSourcePort τ u=c:=Fin.ext rfl
      rw [ite_eq_left hu]
      dsimp only [u]
      by_cases h0:c.val=0
      · simp [VerticalRootPairWick.extraDegree,h0]
      · by_cases h1:c.val=1
        · simp [VerticalRootPairWick.extraDegree,h1]
        · by_cases h2:c.val=2
          · simp [VerticalRootPairWick.extraDegree,h2]
          · have h3:c.val=3:=by omega
            simp [VerticalRootPairWick.extraDegree,h3]
    · intro v _ hv
      have hn:protectedSourcePort τ v≠c:=by
        intro h
        apply hv
        have hh : v.val=c.val:=congrArg (fun z : Fin (τ.interior+4)=>z.val) h
        exact Fin.ext hh
      rw [ite_eq_right hn]
    · simp
  · have hz : (∑u : Fin 4,if protectedSourcePort τ u=c then
        VerticalRootPairWick.extraDegree k ⟨u.val+2,by have h:=u.isLt;omega⟩ else 0)=0:=by
      apply Finset.sum_eq_zero
      intro u _
      have hn:protectedSourcePort τ u≠c:=by
        intro h
        have hh:=congrArg Fin.val h
        have hu:=u.isLt
        change u.val=c.val at hh
        omega
      rw [ite_eq_right hn]
    rw [hz]
    split_ifs <;> omega

 theorem protectedCircleSlots_card_fresh (τ : FramedShape) (k : Fin 3)
    (c : Fin (τ.interior+4)) (hc : c.val<2) :
    Nat.card (ProtectedCircleSlots τ k c)=if sourceCircleGhost τ k c then 0 else 2:=by
  classical
  rw [protectedCircleSlots_card,Fintype.sum_sum_type]
  have hold : (∑x : Fin τ.squares×Fin (τ.interior+2),
      if protectedSourceCircleIndex τ (Sum.inl x)=c then protectedSourceDegree τ k (Sum.inl x) else 0)=0:=by
    apply Finset.sum_eq_zero
    intro x _
    have hn : protectedSourceCircleIndex τ (Sum.inl x)≠c:=by
      intro h
      have hv:=congrArg Fin.val h
      change x.2.val+1+1=c.val at hv
      omega
    rw [ite_eq_right hn]
  rw [hold,zero_add]
  change (∑u : Fin 4,if protectedSourcePort τ u=c then
    VerticalRootPairWick.extraDegree k ⟨u.val+2,by have h:=u.isLt;omega⟩ else 0)=_
  rw [protectedSource_extra_circle_degree]
  by_cases h0:c.val=0
  · simp [sourceCircleGhost,h0]
  · have h1:c.val=1:=by omega
    simp [sourceCircleGhost,h1]

 theorem protectedCircleSlots_card_old (τ : FramedShape) (k : Fin 3)
    (hτ : ProperHorizontalShape τ) (e : Fin (τ.interior+2)) :
    Nat.card (ProtectedCircleSlots τ k e.succ.succ)=2:=by
  classical
  rw [protectedCircleSlots_card,Fintype.sum_sum_type]
  have hold : (∑x : Fin τ.squares×Fin (τ.interior+2),
      if protectedSourceCircleIndex τ (Sum.inl x)=e.succ.succ
      then protectedSourceDegree τ k (Sum.inl x) else 0)=∑q : Fin τ.squares,τ.edge q e:=by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_eq_single e]
    · simp only [protectedSourceCircleIndex,protectedSourceDegree,ite_true]
    · intro f _ hfe
      have hf : protectedSourceCircleIndex τ (Sum.inl (q,f))≠e.succ.succ:=by
        intro h
        exact hfe (Fin.succ_injective _ (Fin.succ_injective _ h))
      rw [ite_eq_right hf]
    · simp
  rw [hold]
  change (∑q : Fin τ.squares,τ.edge q e)+
    (∑u : Fin 4,if protectedSourcePort τ u=e.succ.succ then
      VerticalRootPairWick.extraDegree k ⟨u.val+2,by have h:=u.isLt;omega⟩ else 0)=2
  rw [protectedSource_extra_circle_degree]
  have hreg:=InitialRootedWick.horizontal_source_regularColumns hτ e
  have hcol : τ.column e=∑q : Fin τ.squares,τ.edge q e:=by
    unfold FramedShape.column
    apply Finset.sum_congr rfl
    intro q _
    simp only [FramedShape.value,q.isLt,e.isLt,and_self,ite_true]
  have hrows : (∑q : Fin τ.squares,τ.edge q e)=if e.val<2 then 1 else 2:=by
    rw [←hcol]
    simpa only [e.isLt,ite_true] using hreg
  rw [hrows]
  simp only [Fin.val_succ]
  have he0 : ¬e.val+1+1=0:=by omega
  have he1 : ¬e.val+1+1=1:=by omega
  have he2 : (e.val+1+1=2 ∨ e.val+1+1=3)↔e.val<2:=by omega
  simp only [ite_eq_right he0,ite_eq_right he1,he2]
  by_cases he:e.val<2 <;> simp [he]

 omit [Fintype B] in
 theorem sourceCircleSlots_card_eq_two_or_zero (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (hτ : ProperHorizontalShape (τ b)) (c : Fin ((τ b).interior+4)) :
    Nat.card {z : GlobalSlots (productDegree τ k l) //factorCircle τ l z.1=Sum.inl ⟨b,c⟩}=
      if sourceCircleGhost (τ b) (k b) c then 0 else 2:=by
  rw [←Nat.card_congr (protectedCircleSlotsEquiv τ k l b c)]
  by_cases hc:c.val<2
  · exact protectedCircleSlots_card_fresh (τ b) (k b) c hc
  · let e : Fin ((τ b).interior+2):=⟨c.val-2,by have h:=c.isLt;omega⟩
    have he : e.succ.succ=c:=Fin.ext (by dsimp only [e,Fin.val_succ];omega)
    have hg : ¬sourceCircleGhost (τ b) (k b) c:=by
      rintro (⟨_,h⟩|⟨_,h⟩) <;> omega
    rw [ite_eq_right hg,←he]
    exact protectedCircleSlots_card_old (τ b) (k b) hτ e

 omit [Fintype B] in
 theorem sourceCircleSlots_card_two (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (hτ : ProperHorizontalShape (τ b)) (c : Fin ((τ b).interior+4))
    (hactive : ¬sourceCircleGhost (τ b) (k b) c) :
    Nat.card {z : GlobalSlots (productDegree τ k l) //factorCircle τ l z.1=Sum.inl ⟨b,c⟩}=2:=by
  rw [sourceCircleSlots_card_eq_two_or_zero τ k l b hτ c,ite_eq_right hactive]

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
