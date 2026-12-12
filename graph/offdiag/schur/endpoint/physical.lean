import graph.offdiag.schur.random.centered_norm_moment
import Mathlib.Tactic.FinCases
import graph.two.slot_row_mate_recovery

/-!
# Physical

This module collects the following parts, each in its own section:

- `physical_slots`: Literal physical carriers for the genuine centered cyclic Schur endpoints. Zero-length blocks retain TWO H2 factor colors/circles on the SAME physical row. No framed source or label-injection assumpti
- `physical_matchings`: Actual Q/T matchings on the original centered-Schur slots. Numeric Gram properness forbids a common P/T mate; each original H2 factor keeps its own color. No centered-group crossing or half-order gap 
- `physical_faces`: Exact genuine QT faces: every original Gram edge is one four-slot face and every original H2 endpoint is one two-slot face. Zero-length blocks still have both endpoint faces.
-/

/-! ## `physical_slots` -/

section

/-! Literal physical carriers for the genuine centered cyclic Schur
endpoints. Zero-length blocks retain TWO H2 factor colors/circles on the
SAME physical row. No framed source or label-injection assumption occurs. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite OriginalEstimatesProof
variable {j : ℕ}

abbrev Row (l : Fin j→ℕ) := Σb : Fin j,Fin (l b+1)
abbrev Circle (l : Fin j→ℕ) := (Σb : Fin j,Fin (l b)×Fin 2) ⊕ SchurCyclicRoot j
abbrev Angle (l : Fin j→ℕ) := Circle l
abbrev Slot (l : Fin j→ℕ) := GlobalSlots (schurEndpointDegree l)

def gramSlot (l : Fin j→ℕ) (b : Fin j) (e : Fin (l b)) (u t : Fin 2) : Slot l :=
  ⟨Sum.inl ⟨b,e,(finProdFinEquiv : Fin 2×Fin 2≃Fin 4) (t,u)⟩,(0 : Fin 1)⟩

def endpointSlot (l : Fin j→ℕ) (b : Fin j) (t v : Fin 2) : Slot l :=
  ⟨Sum.inr (b,t),v⟩

def factorRow (l : Fin j→ℕ) : SchurEndpointFactor l→ Row l
  | Sum.inl ⟨b,e,a⟩=>⟨b,if ((finProdFinEquiv : Fin 2×Fin 2≃Fin 4).symm a).1=0
      then e.castSucc else e.succ⟩
  | Sum.inr (b,t)=>⟨b,if t=0 then 0 else Fin.last (l b)⟩

def factorCircle (l : Fin j→ℕ) : SchurEndpointFactor l→ Circle l
  | Sum.inl ⟨b,e,a⟩=>Sum.inl ⟨b,e,((finProdFinEquiv : Fin 2×Fin 2≃Fin 4).symm a).2⟩
  | Sum.inr a=>Sum.inr a

def slotRow (l : Fin j→ℕ) (z : Slot l) : Row l:=factorRow l z.1
def slotCircle (l : Fin j→ℕ) (z : Slot l) : Circle l:=factorCircle l z.1

def slotCopy (l : Fin j→ℕ) (z : Slot l) : Fin j:=
  match z.1 with | Sum.inl f=>f.1 | Sum.inr f=>f.1

def angleRow (l : Fin j→ℕ) : Angle l→ Row l
  | Sum.inl ⟨b,e,t⟩=>⟨b,if t=0 then e.castSucc else e.succ⟩
  | Sum.inr (b,t)=>⟨b,if t=0 then 0 else Fin.last (l b)⟩

@[simp] theorem slotRow_gramSlot (l : Fin j→ℕ) (b : Fin j) (e : Fin (l b)) (u t : Fin 2) :
    slotRow l (gramSlot l b e u t)=⟨b,if t=0 then e.castSucc else e.succ⟩ := by
  fin_cases u <;> fin_cases t <;> rfl

@[simp] theorem slotRow_endpointSlot (l : Fin j→ℕ) (b : Fin j) (t v : Fin 2) :
    slotRow l (endpointSlot l b t v)=⟨b,if t=0 then 0 else Fin.last (l b)⟩:=rfl

@[simp] theorem slotCircle_gramSlot (l : Fin j→ℕ) (b : Fin j) (e : Fin (l b)) (u t : Fin 2) :
    slotCircle l (gramSlot l b e u t)=Sum.inl ⟨b,e,u⟩ := by
  fin_cases u <;> fin_cases t <;> rfl

@[simp] theorem slotCircle_endpointSlot (l : Fin j→ℕ) (b : Fin j) (t v : Fin 2) :
    slotCircle l (endpointSlot l b t v)=Sum.inr (b,t):=rfl

@[simp] theorem slotCopy_gramSlot (l : Fin j→ℕ) (b : Fin j) (e : Fin (l b)) (u t : Fin 2) :
    slotCopy l (gramSlot l b e u t)=b:=rfl

@[simp] theorem slotCopy_endpointSlot (l : Fin j→ℕ) (b : Fin j) (t v : Fin 2) :
    slotCopy l (endpointSlot l b t v)=b:=rfl

/-- The true two-slot circle fibers: Gram sides or one H2 factor. -/
def circleSlotEquiv (l : Fin j→ℕ) : Circle l×Fin 2≃Slot l where
  toFun p:=match p with
    | (Sum.inl ⟨b,e,u⟩,t)=>gramSlot l b e u t
    | (Sum.inr (b,t),v)=>endpointSlot l b t v
  invFun z:=match z with
    | ⟨Sum.inl ⟨b,e,a⟩,_⟩=>(Sum.inl ⟨b,e,((finProdFinEquiv : Fin 2×Fin 2≃Fin 4).symm a).2⟩,
        ((finProdFinEquiv : Fin 2×Fin 2≃Fin 4).symm a).1)
    | ⟨Sum.inr (b,t),v⟩=>(Sum.inr (b,t),v)
  left_inv p:=by
    rcases p with ⟨c,v⟩
    cases c with
    | inl c=>rcases c with ⟨b,e,u⟩;fin_cases u <;> fin_cases v <;> rfl
    | inr c=>rcases c with ⟨b,t⟩;rfl
  right_inv z:=by
    rcases z with ⟨f,v⟩
    cases f with
    | inl f=>
      rcases f with ⟨b,e,a⟩
      change Fin 1 at v
      have hv : v=0:=Subsingleton.elim _ _
      subst v
      fin_cases a <;> rfl
    | inr f=>rcases f with ⟨b,t⟩;rfl

/-- The true two-slot angular fibers: one Gram row-half or one H2 factor. -/
def angleSlotEquiv (l : Fin j→ℕ) : Angle l×Fin 2≃Slot l where
  toFun p:=match p with
    | (Sum.inl ⟨b,e,t⟩,u)=>gramSlot l b e u t
    | (Sum.inr (b,t),v)=>endpointSlot l b t v
  invFun z:=match z with
    | ⟨Sum.inl ⟨b,e,a⟩,_⟩=>(Sum.inl ⟨b,e,((finProdFinEquiv : Fin 2×Fin 2≃Fin 4).symm a).1⟩,
        ((finProdFinEquiv : Fin 2×Fin 2≃Fin 4).symm a).2)
    | ⟨Sum.inr (b,t),v⟩=>(Sum.inr (b,t),v)
  left_inv p:=by
    rcases p with ⟨c,v⟩
    cases c with
    | inl c=>rcases c with ⟨b,e,t⟩;fin_cases t <;> fin_cases v <;> rfl
    | inr c=>rcases c with ⟨b,t⟩;rfl
  right_inv z:=by
    rcases z with ⟨f,v⟩
    cases f with
    | inl f=>
      rcases f with ⟨b,e,a⟩
      change Fin 1 at v
      have hv : v=0:=Subsingleton.elim _ _
      subst v
      fin_cases a <;> rfl
    | inr f=>rcases f with ⟨b,t⟩;rfl

@[simp] theorem circleSlotEquiv_circle (l : Fin j→ℕ) (c : Circle l) (v : Fin 2) :
    slotCircle l (circleSlotEquiv l (c,v))=c := by
  cases c with
  | inl c=>rcases c with ⟨b,e,u⟩;fin_cases u <;> fin_cases v <;> rfl
  | inr c=>rcases c with ⟨b,t⟩;rfl

@[simp] theorem angleSlotEquiv_row (l : Fin j→ℕ) (a : Angle l) (v : Fin 2) :
    slotRow l (angleSlotEquiv l (a,v))=angleRow l a := by
  cases a with
  | inl a=>rcases a with ⟨b,e,t⟩;fin_cases t <;> fin_cases v <;> rfl
  | inr a=>rcases a with ⟨b,t⟩;rfl

theorem slotCircle_surjective (l : Fin j→ℕ) : Function.Surjective (slotCircle l) :=
  fun c=>⟨circleSlotEquiv l (c,0),circleSlotEquiv_circle l c 0⟩

theorem slotRow_surjective (l : Fin j→ℕ) : Function.Surjective (slotRow l) := by
  rintro ⟨b,q⟩
  by_cases h : q.val< l b
  · let e : Fin (l b):=⟨q.val,h⟩
    refine ⟨gramSlot l b e 0 0,?_⟩
    rw [slotRow_gramSlot]
    change (⟨b,e.castSucc⟩ : Row l)=⟨b,q⟩
    exact congrArg (fun q : Fin (l b+1)=>(⟨b,q⟩ : Row l)) (Fin.ext rfl)
  · refine ⟨endpointSlot l b 1 0,?_⟩
    rw [slotRow_endpointSlot]
    change (⟨b,Fin.last (l b)⟩ : Row l)=⟨b,q⟩
    apply congrArg (fun q : Fin (l b+1)=>(⟨b,q⟩ : Row l))
    apply Fin.ext
    have hq:=q.isLt
    change l b=q.val
    omega

def circleLabel {d : ℕ} (l : Fin j→ℕ) (D : SchurCyclicCoordinates l d)
    (c : SchurCyclicRoot j→ Fin d) : Circle l→ Fin d
  | Sum.inl ⟨b,e,u⟩=>![(D b e).1,(D b e).2] u
  | Sum.inr b=>c b

theorem coordinate_eq_row_circle_labels {d m : ℕ} (l : Fin j→ℕ)
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d)
    (c : SchurCyclicRoot j→ Fin d) (f : SchurEndpointFactor l) :
    schurEndpointCoordinate A D c f=
      (A (factorRow l f).1 (factorRow l f).2,circleLabel l D c (factorCircle l f)) := by
  cases f with
  | inl f=>rcases f with ⟨b,e,a⟩;fin_cases a <;> rfl
  | inr f=>rcases f with ⟨b,t⟩;fin_cases t <;> rfl

theorem row_card (l : Fin j→ℕ) : Nat.card (Row l)=(∑b,l b)+j := by
  rw [Nat.card_sigma]
  simp only [Nat.card_fin,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_id]

theorem circle_card (l : Fin j→ℕ) : Nat.card (Circle l)=2*((∑b,l b)+j) := by
  simp only [Circle,SchurCyclicRoot,Nat.card_sum,Nat.card_sigma,Nat.card_prod,Nat.card_fin]
  rw [←Finset.sum_mul]
  ring

theorem slot_card (l : Fin j→ℕ) : Nat.card (Slot l)=4*((∑b,l b)+j) := by
  have hc:=Nat.card_congr (circleSlotEquiv l)
  rw [Nat.card_prod,Nat.card_fin,circle_card] at hc
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `physical_matchings` -/

section

/-! Actual Q/T matchings on the original centered-Schur slots. Numeric
Gram properness forbids a common P/T mate; each original H2 factor keeps
its own color. No centered-group crossing or half-order gap is assumed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite OriginalEstimatesProof MatchingEdges
variable {j : ℕ}

private def chartMate {C X : Type*} (E : C×Fin 2≃X) (z : X) : X :=
  E ((E.symm z).1,(E.symm z).2.rev)

private theorem chartMate_involutive {C X : Type*} (E : C×Fin 2≃X) :
    Function.Involutive (chartMate E) := by
  intro z
  simp only [chartMate,Equiv.symm_apply_apply,Fin.rev_rev,Prod.mk.eta,Equiv.apply_symm_apply]

private theorem chartMate_ne {C X : Type*} (E : C×Fin 2≃X) (z : X) : chartMate E z≠z := by
  intro h
  have hh:=congrArg (fun x : X=>(E.symm x).2) h
  simp only [chartMate,Equiv.symm_apply_apply] at hh
  have hn (v : Fin 2) : v.rev≠v:=by fin_cases v <;> decide
  exact hn _ hh

private noncomputable def chartMatching {C X : Type*} (E : C×Fin 2≃X) :
    Wick.Pairing (id : X→ X) :=
  ⟨(chartMate_involutive E).toPerm (chartMate E),chartMate_involutive E,chartMate_ne E⟩

private theorem chartMatching_chart {C X : Type*} (E : C×Fin 2≃X) (a : C) (v : Fin 2) :
    (chartMatching E).val (E (a,v))=E (a,v.rev) := by
  change chartMate E (E (a,v))=_
  simp only [chartMate,Equiv.symm_apply_apply]

noncomputable def circleMatching (l : Fin j→ℕ) : Wick.Pairing (id : Slot l→ Slot l) :=
  chartMatching (circleSlotEquiv l)

noncomputable def angularMatching (l : Fin j→ℕ) : Wick.Pairing (id : Slot l→ Slot l) :=
  chartMatching (angleSlotEquiv l)

noncomputable def rawSlotMatching (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) :
    Wick.Pairing (id : Slot l→ Slot l) :=
  ⟨P.val,P.property.1,fun z h=>P.property.2 z (congrArg (fun x : Slot l=>x.1) h)⟩

@[simp] theorem rawSlotMatching_apply (l : Fin j→ℕ) (P : SchurEndpointRawPairing l) (z : Slot l) :
    (rawSlotMatching l P).val z=P.val z:=rfl

theorem circleMatching_chart (l : Fin j→ℕ) (a : Circle l) (v : Fin 2) :
    (circleMatching l).val (circleSlotEquiv l (a,v))=circleSlotEquiv l (a,v.rev) :=
  chartMatching_chart (circleSlotEquiv l) a v

theorem angularMatching_chart (l : Fin j→ℕ) (a : Angle l) (v : Fin 2) :
    (angularMatching l).val (angleSlotEquiv l (a,v))=angleSlotEquiv l (a,v.rev) :=
  chartMatching_chart (angleSlotEquiv l) a v

@[simp] theorem circleMatching_gramSlot (l : Fin j→ℕ) (b : Fin j) (e : Fin (l b)) (u t : Fin 2) :
    (circleMatching l).val (gramSlot l b e u t)=gramSlot l b e u t.rev :=
  circleMatching_chart l (Sum.inl ⟨b,e,u⟩) t

@[simp] theorem circleMatching_endpointSlot (l : Fin j→ℕ) (b : Fin j) (t v : Fin 2) :
    (circleMatching l).val (endpointSlot l b t v)=endpointSlot l b t v.rev :=
  circleMatching_chart l (Sum.inr (b,t)) v

@[simp] theorem angularMatching_gramSlot (l : Fin j→ℕ) (b : Fin j) (e : Fin (l b)) (u t : Fin 2) :
    (angularMatching l).val (gramSlot l b e u t)=gramSlot l b e u.rev t :=
  angularMatching_chart l (Sum.inl ⟨b,e,t⟩) u

@[simp] theorem angularMatching_endpointSlot (l : Fin j→ℕ) (b : Fin j) (t v : Fin 2) :
    (angularMatching l).val (endpointSlot l b t v)=endpointSlot l b t v.rev :=
  angularMatching_chart l (Sum.inr (b,t)) v

theorem circleMatching_circle (l : Fin j→ℕ) (z : Slot l) :
    slotCircle l ((circleMatching l).val z)=slotCircle l z := by
  obtain ⟨⟨a,v⟩,rfl⟩:=(circleSlotEquiv l).surjective z
  rw [circleMatching_chart,circleSlotEquiv_circle,circleSlotEquiv_circle]

theorem angularMatching_row (l : Fin j→ℕ) (z : Slot l) :
    slotRow l ((angularMatching l).val z)=slotRow l z := by
  obtain ⟨⟨a,v⟩,rfl⟩:=(angleSlotEquiv l).surjective z
  rw [angularMatching_chart,angleSlotEquiv_row,angleSlotEquiv_row]

theorem slotRow_copy (l : Fin j→ℕ) (z : Slot l) : (slotRow l z).1=slotCopy l z := by
  rcases z with ⟨f,v⟩
  cases f with
  | inl f=>rcases f with ⟨b,e,a⟩;rfl
  | inr f=>rcases f with ⟨b,t⟩;rfl

theorem circleMatching_copy (l : Fin j→ℕ) (z : Slot l) :
    slotCopy l ((circleMatching l).val z)=slotCopy l z := by
  obtain ⟨⟨a,v⟩,rfl⟩:=(circleSlotEquiv l).surjective z
  cases a with
  | inl a=>rcases a with ⟨b,e,u⟩;exact (congrArg (slotCopy l) (circleMatching_gramSlot l b e u v)).trans rfl
  | inr a=>rcases a with ⟨b,t⟩;exact (congrArg (slotCopy l) (circleMatching_endpointSlot l b t v)).trans rfl

theorem angularMatching_copy (l : Fin j→ℕ) (z : Slot l) :
    slotCopy l ((angularMatching l).val z)=slotCopy l z :=
  (slotRow_copy l _).symm.trans ((congrArg Sigma.fst (angularMatching_row l z)).trans (slotRow_copy l z))

theorem gramSlot_coordinate {d m : ℕ} (l : Fin j→ℕ) (A : SchurCyclicSamples l m)
    (D : SchurCyclicCoordinates l d) (c : SchurCyclicRoot j→ Fin d)
    (b : Fin j) (e : Fin (l b)) (u t : Fin 2) :
    schurEndpointCoordinate A D c (gramSlot l b e u t).1=
      (if t=0 then A b e.castSucc else A b e.succ,![(D b e).1,(D b e).2] u) := by
  fin_cases u <;> fin_cases t <;> rfl

theorem endpointSlot_coordinate {d m : ℕ} (l : Fin j→ℕ) (A : SchurCyclicSamples l m)
    (D : SchurCyclicCoordinates l d) (c : SchurCyclicRoot j→ Fin d) (b : Fin j) (t v : Fin 2) :
    schurEndpointCoordinate A D c (endpointSlot l b t v).1=
      (if t=0 then A b 0 else A b (Fin.last (l b)),c (b,t)) := by
  fin_cases t <;> rfl

/-- This uses ONLY actual numeric mate equalities and original Gram
port properness; endpoint centering is not a cross-copy hypothesis. -/
theorem raw_ne_angular {d m : ℕ} (l : Fin j→ℕ) (A : SchurCyclicSamples l m)
    (D : SchurCyclicCoordinates l d) (c : SchurCyclicRoot j→ Fin d)
    (P : SchurEndpointRawPairing l)
    (hnum : Wick.PreservesPartition (fun z : Slot l=>schurEndpointCoordinate A D c z.1) P)
    (hD : SchurCyclicCoordinateValid D) (z : Slot l) :
    (rawSlotMatching l P).val z≠(angularMatching l).val z := by
  obtain ⟨⟨a,v⟩,rfl⟩:=(angleSlotEquiv l).surjective z
  cases a with
  | inl a=>
    rcases a with ⟨b,e,t⟩
    change P.val (gramSlot l b e v t)≠(angularMatching l).val (gramSlot l b e v t)
    rw [angularMatching_gramSlot]
    intro he
    have hh:=congrArg Prod.snd (hnum (gramSlot l b e v t))
    rw [he] at hh
    change (schurEndpointCoordinate A D c (gramSlot l b e v.rev t).1).2=
      (schurEndpointCoordinate A D c (gramSlot l b e v t).1).2 at hh
    rw [gramSlot_coordinate l A D c b e v.rev t,gramSlot_coordinate l A D c b e v t] at hh
    change ![(D b e).1,(D b e).2] v.rev=![(D b e).1,(D b e).2] v at hh
    fin_cases v
    · exact (hD b e) hh.symm
    · exact (hD b e) hh
  | inr a=>
    rcases a with ⟨b,t⟩
    change P.val (endpointSlot l b t v)≠(angularMatching l).val (endpointSlot l b t v)
    rw [angularMatching_endpointSlot]
    intro he
    apply P.property.2 (endpointSlot l b t v)
    rw [he]
    rfl

theorem ptClasses_card_le {d m : ℕ} (l : Fin j→ℕ) (A : SchurCyclicSamples l m)
    (D : SchurCyclicCoordinates l d) (c : SchurCyclicRoot j→ Fin d)
    (P : SchurEndpointRawPairing l)
    (hnum : Wick.PreservesPartition (fun z : Slot l=>schurEndpointCoordinate A D c z.1) P)
    (hD : SchurCyclicCoordinateValid D) :
    Nat.card (Quotient (matchingSetoid (rawSlotMatching l P) ⊔ matchingSetoid (angularMatching l))) ≤
      (∑b,l b)+j := by
  have hh:=four_mul_matching_join_classes_le_slots (rawSlotMatching l P) (angularMatching l)
    (raw_ne_angular l A D c P hnum hD)
  change 4*Nat.card (Quotient (matchingSetoid (rawSlotMatching l P) ⊔
    matchingSetoid (angularMatching l))) ≤ Nat.card (Slot l) at hh
  rw [slot_card] at hh
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end

/-! ## `physical_faces` -/

section

/-! Exact genuine QT faces: every original Gram edge is one four-slot
face and every original H2 endpoint is one two-slot face. Zero-length
blocks still have both endpoint faces. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical
open InitialWrapHermite MatchingEdges
variable {j : ℕ}

abbrev Face (l : Fin j→ℕ) := (Σb : Fin j,Fin (l b)) ⊕ SchurCyclicRoot j

def slotFace (l : Fin j→ℕ) (z : Slot l) : Face l :=
  match z.1 with | Sum.inl ⟨b,e,_⟩=>Sum.inl ⟨b,e⟩ | Sum.inr a=>Sum.inr a

def faceSection (l : Fin j→ℕ) : Face l→ Slot l
  | Sum.inl ⟨b,e⟩=>gramSlot l b e 0 0
  | Sum.inr (b,t)=>endpointSlot l b t 0

theorem faceSection_spec (l : Fin j→ℕ) (a : Face l) : slotFace l (faceSection l a)=a := by
  cases a with
  | inl a=>rcases a with ⟨b,e⟩;rfl
  | inr a=>rcases a with ⟨b,t⟩;rfl

theorem circleMatching_face (l : Fin j→ℕ) (z : Slot l) :
    slotFace l ((circleMatching l).val z)=slotFace l z := by
  obtain ⟨⟨a,v⟩,rfl⟩:=(circleSlotEquiv l).surjective z
  cases a with
  | inl a=>rcases a with ⟨b,e,u⟩;exact (congrArg (slotFace l) (circleMatching_gramSlot l b e u v)).trans rfl
  | inr a=>rcases a with ⟨b,t⟩;exact (congrArg (slotFace l) (circleMatching_endpointSlot l b t v)).trans rfl

theorem angularMatching_face (l : Fin j→ℕ) (z : Slot l) :
    slotFace l ((angularMatching l).val z)=slotFace l z := by
  obtain ⟨⟨a,v⟩,rfl⟩:=(angleSlotEquiv l).surjective z
  cases a with
  | inl a=>rcases a with ⟨b,e,t⟩;exact (congrArg (slotFace l) (angularMatching_gramSlot l b e v t)).trans rfl
  | inr a=>rcases a with ⟨b,t⟩;exact (congrArg (slotFace l) (angularMatching_endpointSlot l b t v)).trans rfl

private theorem qt_le_face (l : Fin j→ℕ) :
    matchingSetoid (circleMatching l) ⊔ matchingSetoid (angularMatching l) ≤ Setoid.ker (slotFace l) := by
  apply sup_le
  · intro x y h
    rcases h with h|h
    · exact congrArg (slotFace l) h
    · rw [h]
      exact circleMatching_face l y
  · intro x y h
    rcases h with h|h
    · exact congrArg (slotFace l) h
    · rw [h]
      exact angularMatching_face l y

private theorem qt_section_related (l : Fin j→ℕ) (z : Slot l) :
    (matchingSetoid (circleMatching l) ⊔ matchingSetoid (angularMatching l)).r
      (faceSection l (slotFace l z)) z := by
  let S:=matchingSetoid (circleMatching l) ⊔ matchingSetoid (angularMatching l)
  have hrev0 : (0 : Fin 2).rev=1 := by decide
  have hQ (x : Slot l) : S.r ((circleMatching l).val x) x :=
    (le_sup_left : matchingSetoid (circleMatching l) ≤ S) (Or.inr rfl)
  have hT (x : Slot l) : S.r ((angularMatching l).val x) x :=
    (le_sup_right : matchingSetoid (angularMatching l) ≤ S) (Or.inr rfl)
  obtain ⟨⟨a,t⟩,rfl⟩:=(circleSlotEquiv l).surjective z
  cases a with
  | inl a=>
    rcases a with ⟨b,e,u⟩
    change S.r (gramSlot l b e 0 0) (gramSlot l b e u t)
    fin_cases u <;> fin_cases t
    · exact S.refl _
    · change S.r (gramSlot l b e 0 0) (gramSlot l b e 0 1)
      simpa only [circleMatching_gramSlot,hrev0] using S.symm (hQ (gramSlot l b e 0 0))
    · change S.r (gramSlot l b e 0 0) (gramSlot l b e 1 0)
      simpa only [angularMatching_gramSlot,hrev0] using S.symm (hT (gramSlot l b e 0 0))
    · have h0 : S.r (gramSlot l b e 0 0) (gramSlot l b e 1 0) := by
        simpa only [angularMatching_gramSlot,hrev0] using S.symm (hT (gramSlot l b e 0 0))
      have h1 : S.r (gramSlot l b e 1 0) (gramSlot l b e 1 1) := by
        simpa only [circleMatching_gramSlot,hrev0] using S.symm (hQ (gramSlot l b e 1 0))
      exact S.trans h0 h1
  | inr a=>
    rcases a with ⟨b,v⟩
    change S.r (endpointSlot l b v 0) (endpointSlot l b v t)
    fin_cases t
    · exact S.refl _
    · change S.r (endpointSlot l b v 0) (endpointSlot l b v 1)
      simpa only [circleMatching_endpointSlot,hrev0] using S.symm (hQ (endpointSlot l b v 0))

noncomputable def qtFaceQuotientEquiv (l : Fin j→ℕ) :
    Quotient (matchingSetoid (circleMatching l) ⊔ matchingSetoid (angularMatching l)) ≃ Face l where
  toFun:=Quotient.lift (slotFace l) (fun _ _ h=>qt_le_face l h)
  invFun a:=Quotient.mk _ (faceSection l a)
  left_inv q:=by
    induction q using Quotient.inductionOn with
    | h z=>exact Quotient.sound (qt_section_related l z)
  right_inv a:=faceSection_spec l a

theorem face_card (l : Fin j→ℕ) : Nat.card (Face l)=(∑b,l b)+2*j := by
  simp only [Face,SchurCyclicRoot,Nat.card_sum,Nat.card_sigma,Nat.card_prod,Nat.card_fin]
  omega

theorem qtClasses_card (l : Fin j→ℕ) :
    Nat.card (Quotient (matchingSetoid (circleMatching l) ⊔ matchingSetoid (angularMatching l)))=
      (∑b,l b)+2*j :=
  (Nat.card_congr (qtFaceQuotientEquiv l)).trans (face_card l)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical

end
