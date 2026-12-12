import graph.vertical.root.pair.gram.normal_trace_circles
import graph.vertical.initial.source.row_pruning

/-! # One actual receiver copy per normal physical source component

The cut is computed from the full numerical fibers in the augmented domain.
Canonical partner vertices are selected from those literal two-point fibers.
Wick incidence preservation makes their copy constant on every actual retained
source path, including when the receiver is part of a free Gram walk.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite BipartiteShape

variable {B : Type*} [Fintype B] {d m : ℕ}

private theorem other_of_fiber_card_two {X Y : Type*} [Fintype X] (f : X→ Y) (a : X)
    (h : Nat.card {x : X // f x=f a}=2) :
    ∃b : X,f b=f a ∧ b≠a ∧ ∀x : X,f x=f a→ x=a ∨ x=b := by
  classical
  have hc : (Finset.univ.filter (fun x : X=>f x=f a)).card=2 := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using h
  obtain ⟨b,c,hbc,he⟩:=Finset.card_eq_two.mp hc
  have ha : a∈({b,c} : Finset X) := by rw [←he];simp
  have hb : f b=f a := by
    have hh : b∈({b,c} : Finset X):=by simp
    rw [←he] at hh
    simpa using hh
  have hc : f c=f a := by
    have hh : c∈({b,c} : Finset X):=by simp
    rw [←he] at hh
    simpa using hh
  have ha' : a=b ∨ a=c := by simpa only [Finset.mem_insert,Finset.mem_singleton] using ha
  rcases ha' with ha|ha
  · subst a
    refine ⟨c,hc,Ne.symm hbc,?_⟩
    intro x hx
    have hm : x∈({b,c} : Finset X) := by rw [←he];simp [hx]
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  · subst a
    refine ⟨b,hb,hbc,?_⟩
    intro x hx
    have hm : x∈({b,c} : Finset X) := by rw [←he];simp [hx]
    have hh : x=b ∨ x=c := by simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
    exact hh.symm

noncomputable def normalFiberPartner {X Y : Type*} [Fintype X] (f : X→ Y) (a : X) : X:=
  if h : Nat.card {x : X // f x=f a}=2 then Classical.choose (other_of_fiber_card_two f a h) else a

theorem normalFiberPartner_spec {X Y : Type*} [Fintype X] (f : X→ Y) (a : X)
    (h : Nat.card {x : X // f x=f a}=2) :
    f (normalFiberPartner f a)=f a ∧ normalFiberPartner f a≠a ∧
      ∀x : X,f x=f a→ x=a ∨ x=normalFiberPartner f a := by
  rw [normalFiberPartner,dite_eq_left h]
  exact Classical.choose_spec (other_of_fiber_card_two f a h)

noncomputable def normalSourceDeleted (τ : B→ FramedShape) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d) (b : B) :
    Finset (τ b).toShape.Vertex:=
  Finset.univ.filter (fun x=>¬match x with
    | Sum.inl q=>Nat.card {r : PhysicalRow τ l // rowLabel τ l S A r=rowLabel τ l S A (Sum.inl ⟨b,q⟩)}=2
    | Sum.inr c=>Nat.card {t : PhysicalCircle τ l // circleLabel τ l C D i j t=
        circleLabel τ l C D i j (sourcePhysicalCircle τ l ⟨b,c⟩)}=2)

noncomputable def normalSourcePartnerCopy (τ : B→ FramedShape) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d) (b : B) :
    (τ b).toShape.Vertex→ B:=
  Sum.elim
    (fun q=>physicalRowCopy τ l (normalFiberPartner (rowLabel τ l S A) (Sum.inl ⟨b,q⟩)))
    (fun c=>physicalCircleCopy τ l (normalFiberPartner (circleLabel τ l C D i j)
      (sourcePhysicalCircle τ l ⟨b,c⟩)))

private theorem normalSourcePartnerCopy_incidence (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : B) (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2))
    (hq : (Sum.inl q : (τ b).toShape.Vertex)∉normalSourceDeleted τ l S C A D i j b)
    (hc : (Sum.inr c : (τ b).toShape.Vertex)∉normalSourceDeleted τ l S C A D i j b)
    (hpos : 0<(τ b).edge q c) :
    normalSourcePartnerCopy τ l S C A D i j b (Sum.inl q)=
      normalSourcePartnerCopy τ l S C A D i j b (Sum.inr c) := by
  have hqcard : Nat.card {r : PhysicalRow τ l // rowLabel τ l S A r=rowLabel τ l S A (Sum.inl ⟨b,q⟩)}=2 := by
    simpa only [normalSourceDeleted,Finset.mem_filter,Finset.mem_univ,true_and,not_not] using hq
  have hccard : Nat.card {t : PhysicalCircle τ l // circleLabel τ l C D i j t=
      circleLabel τ l C D i j (sourcePhysicalCircle τ l ⟨b,c⟩)}=2 := by
    simpa only [normalSourceDeleted,Finset.mem_filter,Finset.mem_univ,true_and,not_not] using hc
  have hqr:=normalFiberPartner_spec (rowLabel τ l S A) (Sum.inl ⟨b,q⟩) hqcard
  have hcr:=normalFiberPartner_spec (circleLabel τ l C D i j) (sourcePhysicalCircle τ l ⟨b,c⟩) hccard
  exact normal_source_incidence_partner_copy τ k l S C A D i j hanchor W b q c _ _
    ⟨hqr.1.symm,Ne.symm hqr.2.1,hqr.2.2⟩ ⟨hcr.1.symm,Ne.symm hcr.2.1,hcr.2.2⟩ hpos

/-- Adjacent retained source vertices derive the SAME receiver address from
actual full numerical fibers; no target-copy consistency is assumed. -/
theorem normalSourcePartnerCopy_adjacent (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : B) (x y : TraceCut.Retained (normalSourceDeleted τ l S C A D i j b))
    (hxy : (τ b).toShape.Adjacent x.val y.val) :
    normalSourcePartnerCopy τ l S C A D i j b x.val=
      normalSourcePartnerCopy τ l S C A D i j b y.val := by
  rcases x with ⟨x,hx⟩
  rcases y with ⟨y,hy⟩
  cases x with
  | inl q=>
    cases y with
    | inl r=>exact hxy.elim
    | inr c=>
      exact normalSourcePartnerCopy_incidence τ k l S C A D i j hanchor W b q c hx hy
        (Nat.pos_of_ne_zero hxy)
  | inr c=>
    cases y with
    | inr e=>exact hxy.elim
    | inl q=>exact (normalSourcePartnerCopy_incidence τ k l S C A D i j hanchor W b q c hy hx
        (Nat.pos_of_ne_zero hxy)).symm

/-- An entire actual normal source component needs one common receiver copy,
including components that pair with a true Gram path segment. -/
theorem normalSourcePartnerCopy_path (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : B) (x y : TraceCut.Retained (normalSourceDeleted τ l S C A D i j b))
    (hxy : Relation.ReflTransGen (TraceCut.retainedStep (τ b).toShape.Adjacent
      (normalSourceDeleted τ l S C A D i j b)) x y) :
    normalSourcePartnerCopy τ l S C A D i j b x.val=
      normalSourcePartnerCopy τ l S C A D i j b y.val := by
  induction hxy with
  | refl=>rfl
  | tail _ hstep ih=>exact ih.trans (normalSourcePartnerCopy_adjacent τ k l S C A D i j hanchor W b _ _ hstep)

/-- This component address is extracted from the actual Wick witness. -/
noncomputable def normalSourceComponentCopy (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : B) : PhysicalCut.Component (τ b).toShape (normalSourceDeleted τ l S C A D i j b)→ B:=
  Quotient.lift (fun x=>normalSourcePartnerCopy τ l S C A D i j b x.val)
    (fun x y h=>normalSourcePartnerCopy_path τ k l S C A D i j hanchor W b x y h)

end EllipsoidFitting.Graph.VerticalRootPairGramWick
