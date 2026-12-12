import graph.vertical.root.pair.gram.generated_kernels

/-! # No active protected source circle can pair with itself

At a fixed original source circle, the injective original sample labels
separate all original factor colors, including the marked-root factors.
Consequently every active source-circle occurrence has a different physical
circle in its true mate-generated class. Free Gram positions may repeat.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} {d m : ℕ}

abbrev ProtectedSourceFactor (τ : FramedShape):=
  (Fin τ.squares×Fin (τ.interior+2))⊕Fin 4

def protectedSourcePort (τ : FramedShape) (u : Fin 4) : Fin (τ.interior+4):=
  ⟨u.val,by have hu:=u.isLt;omega⟩

def protectedSourceFactor (τ : B→ FramedShape) (l : B→ℕ) (b : B) :
    ProtectedSourceFactor (τ b)→ ProductFactor τ l
  | .inl x=>⟨b,Sum.inl (Sum.inl x)⟩
  | .inr u=>⟨b,Sum.inl (Sum.inr ⟨u.val+2,by have hu:=u.isLt;omega⟩)⟩

 theorem protectedSourceFactor_coordinate (τ : B→ FramedShape) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (b : B) (x : ProtectedSourceFactor (τ b)) :
    productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))
      (protectedSourceFactor τ l b x)=
      match x with
      | .inl x=>((S b) x.1.succ,(C b) x.2.succ.succ)
      | .inr u=>((S b) 0,(C b) (protectedSourcePort (τ b) u)):=by
  cases x with
  | inl x=>rfl
  | inr u=>fin_cases u <;> rfl

 theorem protectedSourceFactor_coordinate_injective (τ : B→ FramedShape) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (b : B) : Function.Injective (fun x=>
      productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))
        (protectedSourceFactor τ l b x)):=by
  intro x y h
  dsimp only at h
  rw [protectedSourceFactor_coordinate,protectedSourceFactor_coordinate] at h
  cases x with
  | inl x=>
    cases y with
    | inl y=>
      have hr:=(S b).injective (congrArg Prod.fst h)
      have hc:=(C b).injective (congrArg Prod.snd h)
      have hx : x.1=y.1:=by
        apply Fin.ext
        have hh:=congrArg Fin.val hr
        change x.1.val+1=y.1.val+1 at hh
        omega
      have hy : x.2=y.2:=by
        apply Fin.ext
        have hh:=congrArg Fin.val hc
        change x.2.val+1+1=y.2.val+1+1 at hh
        omega
      exact congrArg Sum.inl (Prod.ext hx hy)
    | inr y=>
      have hr:=(S b).injective (congrArg Prod.fst h)
      have hh:=congrArg Fin.val hr
      change x.1.val+1=0 at hh
      omega
  | inr x=>
    cases y with
    | inl y=>
      have hr:=(S b).injective (congrArg Prod.fst h)
      have hh:=congrArg Fin.val hr
      change 0=y.1.val+1 at hh
      omega
    | inr y=>
      apply congrArg Sum.inr
      apply Fin.ext
      simpa only [protectedSourcePort] using congrArg Fin.val ((C b).injective (congrArg Prod.snd h))

 theorem exists_protectedSourceFactor_of_circle (τ : B→ FramedShape) (l : B→ℕ)
    (f : ProductFactor τ l) (b : B) (c : Fin ((τ b).interior+4))
    (hf : factorCircle τ l f=Sum.inl ⟨b,c⟩) :
    ∃x : ProtectedSourceFactor (τ b),protectedSourceFactor τ l b x=f:=by
  have hb:=congrArg (physicalCircleCopy τ l) hf
  rw [physicalCircleCopy_factorCircle] at hb
  rcases f with ⟨b',f⟩
  change b'=b at hb
  subst b'
  cases f with
  | inr x=>
    change (Sum.inr _ : PhysicalCircle τ l)=Sum.inl _ at hf
    cases hf
  | inl x=>
    cases x with
    | inl x=>exact ⟨Sum.inl x,rfl⟩
    | inr u=>
      by_cases hu:u.val < 2
      · simp only [factorCircle,dite_eq_left hu] at hf
        cases hf
      · refine ⟨Sum.inr ⟨u.val-2,by have hh:=u.isLt;omega⟩,?_⟩
        unfold protectedSourceFactor
        apply congrArg (fun z : Fin 6=>(⟨b,Sum.inl (Sum.inr z)⟩ : ProductFactor τ l))
        apply Fin.ext
        dsimp
        have hh:=u.isLt
        omega

 theorem protected_source_slot_mate_circle_ne (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (a : GlobalSlots (productDegree τ k l)) (b : B) (c : Fin ((τ b).interior+4))
    (ha : factorCircle τ l a.1=Sum.inl ⟨b,c⟩) :
    factorCircle τ l (W.val.val a).1≠Sum.inl ⟨b,c⟩:=by
  intro hm
  obtain ⟨x,hx⟩:=exists_protectedSourceFactor_of_circle τ l a.1 b c ha
  obtain ⟨y,hy⟩:=exists_protectedSourceFactor_of_circle τ l (W.val.val a).1 b c hm
  have hxy : x=y:=by
    apply protectedSourceFactor_coordinate_injective τ l S C A D i j b
    dsimp only
    rw [hx,hy]
    exact (W.property a).symm
  apply W.val.property.2 a
  exact hy.symm.trans ((congrArg (protectedSourceFactor τ l b) hxy.symm).trans hx)

 theorem active_protected_circle_has_other_generated (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (next : B→ B) (a : GlobalSlots (productDegree τ k l)) (b : B)
    (c : Fin ((τ b).interior+4)) (ha : factorCircle τ l a.1=Sum.inl ⟨b,c⟩) :
    ∃y : PhysicalCircle τ l,y≠Sum.inl ⟨b,c⟩ ∧
      (generatedCircleSetoid τ k l next W.val).r y (Sum.inl ⟨b,c⟩):=by
  refine ⟨factorCircle τ l (W.val.val a).1,
    protected_source_slot_mate_circle_ne τ k l S C A D i j W a b c ha,?_⟩
  rw [←ha]
  exact generatedCircleSetoid_mate τ k l next W.val a

end EllipsoidFitting.Graph.VerticalRootPairGramWick
