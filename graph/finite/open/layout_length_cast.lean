import graph.finite.surjection_anchors

/-!
# Layout length cast

This module collects the following parts, each in its own section:

- `double_gap_layout`: Two sorted genuine gaps of an OPEN n-edge walk. Gaps include 0 and n, and n=0 is permitted. This chart is separate from the cyclic Fin n chart.
- `removed_pair`: The two deleted original edges compute the two open insertion gaps. This chart includes adjacent deleted edges and both terminal positions.
- `removed_pair_recovery`: The two actual inserted indices recover the entire open layout.
- `layout_length_cast`: Literal width casts preserve actual inserted-position values.
-/

/-! ## `double_gap_layout` -/

section

/-! Two sorted genuine gaps of an OPEN n-edge walk. Gaps include 0 and n,
and n=0 is permitted. This chart is separate from the cyclic Fin n chart. -/
namespace EllipsoidFitting.Graph.FiniteOpenDoubleGap

structure Layout (n : ℕ) where
  leftGap : Fin (n+1)
  rightGap : Fin (n+1)
  ordered : leftGap ≤ rightGap

def oldValue {n : ℕ} (L : Layout n) (i : ℕ) : ℕ :=
  if i< L.leftGap.val then i else if i< L.rightGap.val then i+1 else i+2

def old {n : ℕ} (L : Layout n) (e : Fin n) : Fin (n+2) :=
  ⟨oldValue L e.val,by have he:=e.isLt;unfold oldValue;split_ifs <;> omega⟩
def left {n : ℕ} (L : Layout n) : Fin (n+2) :=
  ⟨L.leftGap.val,by have h:=L.leftGap.isLt;omega⟩
def right {n : ℕ} (L : Layout n) : Fin (n+2) :=
  ⟨L.rightGap.val+1,by have h:=L.rightGap.isLt;omega⟩

@[simp] theorem old_val {n : ℕ} (L : Layout n) (e : Fin n) :
    (old L e).val=oldValue L e.val := rfl
@[simp] theorem left_val {n : ℕ} (L : Layout n) : (left L).val=L.leftGap.val := rfl
@[simp] theorem right_val {n : ℕ} (L : Layout n) : (right L).val=L.rightGap.val+1 := rfl

theorem old_strictMono {n : ℕ} (L : Layout n) : StrictMono (old L) := by
  intro i j hij
  change oldValue L i.val< oldValue L j.val
  have h : i.val< j.val := hij
  unfold oldValue
  split_ifs <;> omega

theorem old_ne_left {n : ℕ} (L : Layout n) (e : Fin n) : old L e≠left L := by
  intro h
  have hv:=congrArg (fun z : Fin (n+2)=>z.val) h
  change oldValue L e.val=L.leftGap.val at hv
  unfold oldValue at hv
  split_ifs at hv <;> omega

theorem old_ne_right {n : ℕ} (L : Layout n) (e : Fin n) : old L e≠right L := by
  intro h
  have hv:=congrArg (fun z : Fin (n+2)=>z.val) h
  change oldValue L e.val=L.rightGap.val+1 at hv
  have hs : L.leftGap.val≤ L.rightGap.val := L.ordered
  unfold oldValue at hv
  split_ifs at hv <;> omega

theorem left_ne_right {n : ℕ} (L : Layout n) : left L≠right L := by
  intro h
  have hv:=congrArg (fun z : Fin (n+2)=>z.val) h
  have hs : L.leftGap.val≤ L.rightGap.val := L.ordered
  change L.leftGap.val=L.rightGap.val+1 at hv
  omega

def edge {n : ℕ} (L : Layout n) : Fin n⊕Fin 2→ Fin (n+2)
  | .inl e=>old L e
  | .inr j=>if j=0 then left L else right L

theorem edge_injective {n : ℕ} (L : Layout n) : Function.Injective (edge L) := by
  intro x y h
  cases x with
  | inl i=>
    cases y with
    | inl j=>exact congrArg Sum.inl ((old_strictMono L).injective h)
    | inr j=>
      fin_cases j
      · exact False.elim (old_ne_left L i h)
      · exact False.elim (old_ne_right L i h)
  | inr i=>
    cases y with
    | inl j=>
      fin_cases i
      · exact False.elim (old_ne_left L j h.symm)
      · exact False.elim (old_ne_right L j h.symm)
    | inr j=>
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (left_ne_right L h)
      · exact False.elim (left_ne_right L h.symm)
      · rfl

noncomputable def edgeEquiv {n : ℕ} (L : Layout n) : Fin n⊕Fin 2≃Fin (n+2) :=
  Equiv.ofBijective (edge L) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨edge_injective L,by simp⟩)
@[simp] theorem edgeEquiv_old {n : ℕ} (L : Layout n) (e : Fin n) :
    edgeEquiv L (.inl e)=old L e := rfl
@[simp] theorem edgeEquiv_left {n : ℕ} (L : Layout n) : edgeEquiv L (.inr (0 : Fin 2))=left L := rfl
@[simp] theorem edgeEquiv_right {n : ℕ} (L : Layout n) : edgeEquiv L (.inr (1 : Fin 2))=right L := rfl

def endpointIndex {n : ℕ} (a : Fin n×Fin 2) : Fin (n+1) :=
  if a.2=0 then a.1.castSucc else a.1.succ

def sideCode (s : Fin 2) : ℕ := if s=1 then 0 else 1
def endpointKey {n : ℕ} (a : Fin n×Fin 2) : ℕ := 2*(endpointIndex a).val+sideCode a.2

theorem sideCode_le_one (s : Fin 2) : sideCode s≤1 := by fin_cases s <;> decide

/-- A genuine pair of distinct original endpoint addresses, ordered by the
open sample position and incoming before outgoing in one sample gap. -/
structure Boundary (n : ℕ) where
  endpoint : Fin 2↪(Fin n×Fin 2)
  ordered : endpointKey (endpoint 0)< endpointKey (endpoint 1)

namespace Boundary
variable {n : ℕ}
def side (B : Boundary n) (j : Fin 2) : Fin 2 := (B.endpoint j).2

def layout (B : Boundary n) : Layout n where
  leftGap:=endpointIndex (B.endpoint 0)
  rightGap:=endpointIndex (B.endpoint 1)
  ordered:=by
    have h:=B.ordered
    have h0:=sideCode_le_one (B.endpoint 0).2
    have h1:=sideCode_le_one (B.endpoint 1).2
    unfold endpointKey at h
    change (endpointIndex (B.endpoint 0)).val≤(endpointIndex (B.endpoint 1)).val
    omega

theorem equal_gap_sides (B : Boundary n) (h : B.layout.leftGap=B.layout.rightGap) :
    B.side 0=1 ∧ B.side 1=0 := by
  have he:=congrArg (fun z : Fin (n+1)=>z.val) h
  have ho:=B.ordered
  change 2*(endpointIndex (B.endpoint 0)).val+sideCode (B.side 0)<
    2*(endpointIndex (B.endpoint 1)).val+sideCode (B.side 1) at ho
  change (endpointIndex (B.endpoint 0)).val=(endpointIndex (B.endpoint 1)).val at he
  have hc : sideCode (B.side 0)< sideCode (B.side 1) := by omega
  generalize hs0 : B.side 0=s0 at hc ⊢
  generalize hs1 : B.side 1=s1 at hc ⊢
  fin_cases s0 <;> fin_cases s1 <;> simp_all [sideCode]

end Boundary
end EllipsoidFitting.Graph.FiniteOpenDoubleGap

end

/-! ## `removed_pair` -/

section

/-! The two deleted original edges compute the two open insertion gaps.
This chart includes adjacent deleted edges and both terminal positions. -/
namespace EllipsoidFitting.Graph.FiniteOpenDoubleGap
variable {n : ℕ}

noncomputable def removedPairLayout (p q : Fin (n+2)) (hpq : p< q) : Layout n where
  leftGap:=⟨p.val,by have hq:=q.isLt;change p.val< q.val at hpq;omega⟩
  rightGap:=⟨q.val-1,by have hq:=q.isLt;omega⟩
  ordered:=by change p.val≤ q.val-1;change p.val< q.val at hpq;omega

@[simp] theorem removedPairLayout_left (p q : Fin (n+2)) (hpq : p< q) :
    edgeEquiv (removedPairLayout p q hpq) (.inr (0 : Fin 2))=p:=by
  apply Fin.ext
  rfl

@[simp] theorem removedPairLayout_right (p q : Fin (n+2)) (hpq : p< q) :
    edgeEquiv (removedPairLayout p q hpq) (.inr (1 : Fin 2))=q:=by
  apply Fin.ext
  change q.val-1+1=q.val
  change p.val< q.val at hpq
  omega

/-- Every other original edge belongs to the literal retained chart. -/
theorem removedPair_old_exists (p q e : Fin (n+2)) (hpq : p< q)
    (hep : e≠p) (heq : e≠q) :
    ∃a : Fin n,edgeEquiv (removedPairLayout p q hpq) (.inl a)=e:=by
  obtain ⟨x,hx⟩:=(edgeEquiv (removedPairLayout p q hpq)).surjective e
  cases x with
  | inl a=>exact ⟨a,hx⟩
  | inr j=>
    by_cases hj : j=0
    · subst j
      exact False.elim (hep ((removedPairLayout_left p q hpq).symm.trans hx).symm)
    · have hj1 : j=1:=by
        apply Fin.ext
        have hn : j.val≠0:=fun hv=>hj (Fin.ext hv)
        have hb:=j.isLt
        change j.val=1
        omega
      subst j
      exact False.elim (heq ((removedPairLayout_right p q hpq).symm.trans hx).symm)
end EllipsoidFitting.Graph.FiniteOpenDoubleGap

end

/-! ## `removed_pair_recovery` -/

section

/-! The two actual inserted indices recover the entire open layout. -/
namespace EllipsoidFitting.Graph.FiniteOpenDoubleGap
variable {n : ℕ}

private theorem layout_ext' {A B : Layout n}
    (hl : A.leftGap=B.leftGap) (hr : A.rightGap=B.rightGap) : A=B:=by
  cases A
  cases B
  cases hl
  cases hr
  rfl

theorem left_lt_right (L : Layout n) : left L< right L:=by
  change L.leftGap.val< L.rightGap.val+1
  have h : L.leftGap.val≤ L.rightGap.val:=L.ordered
  omega

theorem removedPairLayout_recovery (L : Layout n) :
    removedPairLayout (left L) (right L) (left_lt_right L)=L:=by
  apply layout_ext'
  · apply Fin.ext
    rfl
  · apply Fin.ext
    change (L.rightGap.val+1)-1=L.rightGap.val
    omega

theorem layout_eq_of_fresh {A B : Layout n}
    (hl : edgeEquiv A (.inr (0 : Fin 2))=edgeEquiv B (.inr (0 : Fin 2)))
    (hr : edgeEquiv A (.inr (1 : Fin 2))=edgeEquiv B (.inr (1 : Fin 2))) : A=B:=by
  apply layout_ext'
  · apply Fin.ext
    exact congrArg (fun p : Fin (n+2)=>p.val) hl
  · apply Fin.ext
    have h:=congrArg (fun p : Fin (n+2)=>p.val) hr
    change A.rightGap.val+1=B.rightGap.val+1 at h
    omega

end EllipsoidFitting.Graph.FiniteOpenDoubleGap

end

/-! ## `layout_length_cast` -/

section

/-! Literal width casts preserve actual inserted-position values. -/
namespace EllipsoidFitting.Graph.FiniteOpenDoubleGap
variable {n m : ℕ}

def layoutLengthCast (h : n=m) (L : Layout n) : Layout m:=by
  cases h
  exact L

theorem layoutLengthCast_fresh_val (h : n=m) (L : Layout n) (j : Fin 2) :
    (edgeEquiv (layoutLengthCast h L) (.inr j)).val=(edgeEquiv L (.inr j)).val:=by
  cases h
  rfl

end EllipsoidFitting.Graph.FiniteOpenDoubleGap

end
