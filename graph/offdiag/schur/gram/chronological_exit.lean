import graph.offdiag.schur.clean.partner_transport
import Mathlib.Data.Finset.Max

/-!
# Chronological exit

This module collects the following parts, each in its own section:

- `chronology`: Literal chronological neighbors on the original finite open Gram walks. Fixed-side continuation keeps the actual copy and changes its original index by exactly one at each step. A nonempty closed path
- `chronological_exit`: Every nonempty finite family of original Gram edges has a literal chronological exit on either fixed side. Thus no finite component can be closed under its actual open-walk continuation at every occur
-/

/-! ## `chronology` -/

section

/-! Literal chronological neighbors on the original finite open Gram
walks. Fixed-side continuation keeps the actual copy and changes its
original index by exactly one at each step. A nonempty closed path is
therefore impossible; no acyclicity assumption is supplied. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
variable {I : Type} {N : ℕ}

noncomputable def gramChronologicalNeighbor (l : I→ℕ) (a : OriginalGramEdge l)
    (t : Fin 2) : Option (OriginalGramEdge l) :=
  if t=0 then
    if h : 0< a.2.val then some ⟨a.1,⟨a.2.val-1,by have hh:=a.2.isLt;omega⟩⟩ else none
  else
    if h : a.2.val+1< l a.1 then some ⟨a.1,⟨a.2.val+1,h⟩⟩ else none

theorem gramChronologicalNeighbor_spec (l : I→ℕ) (a b : OriginalGramEdge l) (t : Fin 2)
    (h : gramChronologicalNeighbor l a t=some b) :
    b.1=a.1 ∧ if t=0 then b.2.val+1=a.2.val else b.2.val=a.2.val+1 := by
  by_cases ht : t=0
  · simp only [gramChronologicalNeighbor,ite_eq_left ht] at h
    split_ifs at h with hi
    · have he:=Option.some.inj h
      subst b
      refine ⟨rfl,?_⟩
      rw [ite_eq_left ht]
      dsimp only
      omega
  · simp only [gramChronologicalNeighbor,ite_eq_right ht] at h
    split_ifs at h with hi
    · have he:=Option.some.inj h
      subst b
      exact ⟨rfl,by rw [ite_eq_right ht]⟩

theorem gramChronologicalNeighbor_none_iff (l : I→ℕ) (a : OriginalGramEdge l) (t : Fin 2) :
    gramChronologicalNeighbor l a t=none ↔
      if t=0 then a.2.val=0 else a.2.val+1=l a.1 := by
  by_cases ht : t=0
  · by_cases hi : 0< a.2.val
    · simp only [gramChronologicalNeighbor,ite_eq_left ht,dite_eq_left hi,reduceCtorEq,false_iff]
      omega
    · simp only [gramChronologicalNeighbor,ite_eq_left ht,dite_eq_right hi,true_iff]
      omega
  · by_cases hi : a.2.val+1< l a.1
    · simp only [gramChronologicalNeighbor,ite_eq_right ht,dite_eq_left hi,reduceCtorEq,false_iff]
      omega
    · simp only [gramChronologicalNeighbor,ite_eq_right ht,dite_eq_right hi,true_iff]
      have hh:=a.2.isLt
      omega

theorem gramChronologicalNeighbor_ne (l : I→ℕ) (a b : OriginalGramEdge l) (t : Fin 2)
    (h : gramChronologicalNeighbor l a t=some b) : b≠a := by
  intro he
  subst b
  have hs:=(gramChronologicalNeighbor_spec l a a t h).2
  split_ifs at hs <;> omega

/-- Each finite prefix has its exact original index, including the two
physical boundary cases at original index zero and the last edge. -/
theorem gramChronologicalPath_spec (l : I→ℕ) (t : Fin 2)
    (f : Fin (N+1)→ OriginalGramEdge l)
    (h : ∀j : Fin N,gramChronologicalNeighbor l (f j.castSucc) t=some (f j.succ))
    (j : Fin (N+1)) :
    (f j).1=(f 0).1 ∧
      if t=0 then (f j).2.val+j.val=(f 0).2.val else (f j).2.val=(f 0).2.val+j.val := by
  induction j using Fin.induction with
  | zero=>
    refine ⟨rfl,?_⟩
    split_ifs <;> simp
  | succ j ih=>
    have hs:=gramChronologicalNeighbor_spec l (f j.castSucc) (f j.succ) t (h j)
    refine ⟨hs.1.trans ih.1,?_⟩
    by_cases ht : t=0
    · simp only [ite_eq_left ht,Fin.val_succ,Fin.val_castSucc] at hs ih ⊢
      omega
    · simp only [ite_eq_right ht,Fin.val_succ,Fin.val_castSucc] at hs ih ⊢
      omega

theorem gramChronologicalPath_injective (l : I→ℕ) (t : Fin 2)
    (f : Fin (N+1)→ OriginalGramEdge l)
    (h : ∀j : Fin N,gramChronologicalNeighbor l (f j.castSucc) t=some (f j.succ)) :
    Function.Injective f := by
  intro j k he
  have hj:=(gramChronologicalPath_spec l t f h j).2
  have hk:=(gramChronologicalPath_spec l t f h k).2
  have hv:=congrArg (fun a : OriginalGramEdge l=>a.2.val) he
  apply Fin.ext
  split_ifs at hj hk <;> omega

theorem gramChronologicalPath_length_lt (l : I→ℕ) (t : Fin 2)
    (f : Fin (N+1)→ OriginalGramEdge l)
    (h : ∀j : Fin N,gramChronologicalNeighbor l (f j.castSucc) t=some (f j.succ)) :
    N< l (f 0).1 := by
  have hs:=gramChronologicalPath_spec l t f h (Fin.last N)
  have hb : (f (Fin.last N)).2.val< l (f 0).1 := by
    rw [←hs.1]
    exact (f (Fin.last N)).2.isLt
  have h0:=(f 0).2.isLt
  simp only [Fin.val_last] at hs
  split_ifs at hs <;> omega

theorem gramChronologicalPath_no_closed (l : I→ℕ) (t : Fin 2)
    (f : Fin (N+1)→ OriginalGramEdge l)
    (h : ∀j : Fin N,gramChronologicalNeighbor l (f j.castSucc) t=some (f j.succ))
    (hN : 0< N) : f (Fin.last N)≠f 0 := by
  intro he
  have hs:=(gramChronologicalPath_spec l t f h (Fin.last N)).2
  rw [he] at hs
  simp only [Fin.val_last] at hs
  split_ifs at hs <;> omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `chronological_exit` -/

section

/-! Every nonempty finite family of original Gram edges has a literal
chronological exit on either fixed side. Thus no finite component can
be closed under its actual open-walk continuation at every occurrence. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
variable {I : Type}

theorem exists_gramChronologicalExit (l : I→ℕ) (S : Finset (OriginalGramEdge l))
    (hS : S.Nonempty) (t : Fin 2) :
    ∃a∈S,gramChronologicalNeighbor l a t=none ∨
      ∃b,gramChronologicalNeighbor l a t=some b ∧ b∉S := by
  classical
  by_cases ht : t=0
  · obtain ⟨a,ha,hmin⟩:=Finset.exists_min_image S (fun a=>a.2.val) hS
    refine ⟨a,ha,?_⟩
    cases he : gramChronologicalNeighbor l a t with
    | none=>exact Or.inl rfl
    | some b=>
      refine Or.inr ⟨b,rfl,?_⟩
      intro hb
      have hs:=(gramChronologicalNeighbor_spec l a b t he).2
      rw [ite_eq_left ht] at hs
      have hh:=hmin b hb
      omega
  · obtain ⟨a,ha,hmax⟩:=Finset.exists_max_image S (fun a=>a.2.val) hS
    refine ⟨a,ha,?_⟩
    cases he : gramChronologicalNeighbor l a t with
    | none=>exact Or.inl rfl
    | some b=>
      refine Or.inr ⟨b,rfl,?_⟩
      intro hb
      have hs:=(gramChronologicalNeighbor_spec l a b t he).2
      rw [ite_eq_right ht] at hs
      have hh:=hmax b hb
      omega

theorem not_gramChronologicalClosed (l : I→ℕ) (S : Finset (OriginalGramEdge l))
    (hS : S.Nonempty) (t : Fin 2) :
    ¬(∀a∈S,∃b∈S,gramChronologicalNeighbor l a t=some b) := by
  intro h
  obtain ⟨a,ha,he⟩:=exists_gramChronologicalExit l S hS t
  obtain ⟨b,hb,hstep⟩:=h a ha
  rcases he with he|⟨c,hc,hn⟩
  · rw [hstep] at he
    cases he
  · have heq : b=c:=Option.some.inj (hstep.symm.trans hc)
    exact hn (heq ▸ hb)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
