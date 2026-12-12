import graph.original.oriented_sector_assembly
import graph.actual.centered_collision_survivors
import graph.actual.mixed_collision
import graph.actual.local_middle_support

/-!
# Supported word equiv

This module collects the following parts, each in its own section:

- `centered_pair_support`: Actual external mates for the marked source/head pair in either orientation
- `supported_word_equiv`: The actual copy orientation is a bijection on the full supported word
-/

/-! ## `centered_pair_support` -/

section

/-! # Actual external mates for the marked source/head pair in either orientation -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open _root_.EllipsoidFitting.Graph.HorizontalJoin

theorem headPairGroup_none_iff {n : ℕ} (a : Fin (n+2)) :
    headPairGroup a=none ↔ a=0 ∨ a=1 := by
  refine Fin.cases ?_ (fun b => ?_) a
  · simp [headPairGroup]
  · refine Fin.cases ?_ (fun b => ?_) b
    · constructor
      · intro _
        exact Or.inr Fin.succ_zero_eq_one
      · intro _
        rfl
    · simp only [headPairGroup,Fin.cases_succ,Option.some_ne_none,false_iff]
      intro h
      rcases h with h | h <;> have hv := congrArg Fin.val h <;> simp only [Fin.val_succ,Fin.val_zero,Fin.val_one] at hv <;> omega

def orientedPairPosition {n : ℕ} (flip : Bool) (a : Fin (n+2)) : Fin (n+2) :=
  if flip then a.rev else a

theorem oriented_headPairGroup_none_iff {n : ℕ} (flip : Bool) (a : Fin (n+2)) :
    orientedGroup headPairGroup flip a=none ↔
      a=orientedPairPosition flip 0 ∨ a=orientedPairPosition flip 1 := by
  cases flip
  · exact headPairGroup_none_iff a
  · change headPairGroup a.rev=none ↔ a=(0 : Fin (n+2)).rev ∨ a=(1 : Fin (n+2)).rev
    rw [headPairGroup_none_iff]
    constructor
    · intro h
      rcases h with h | h
      · left; simpa only [Fin.rev_rev] using congrArg Fin.rev h
      · right; simpa only [Fin.rev_rev] using congrArg Fin.rev h
    · intro h
      rcases h with h | h
      · left; simpa only [Fin.rev_rev] using congrArg Fin.rev h
      · right; simpa only [Fin.rev_rev] using congrArg Fin.rev h

theorem uniformBlockGroup_place {c B : ℕ} {G : Type*} (group : Fin c → Fin B → G)
    (i : Fin c) (j : Fin B) :
    uniformBlockGroup group (finProdFinEquiv (i,j))=(i,group i j) := by
  unfold uniformBlockGroup
  rw [Equiv.symm_apply_apply]

theorem oriented_uniform_headPair_fiber {c n : ℕ} (flip : Fin c → Bool)
    (i : Fin c) (a : Fin (c*(n+2))) :
    uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i)) a=(i,none) ↔
      a=finProdFinEquiv (i,orientedPairPosition (flip i) 0) ∨
      a=finProdFinEquiv (i,orientedPairPosition (flip i) 1) := by
  let z : Fin c × Fin (n+2) := finProdFinEquiv.symm a
  have hz : finProdFinEquiv z=a := finProdFinEquiv.apply_symm_apply a
  constructor
  · intro h
    have hfst : z.1=i := congrArg Prod.fst h
    have hsnd : orientedGroup headPairGroup (flip i) z.2=none := by
      have hh := congrArg Prod.snd h
      change orientedGroup headPairGroup (flip z.1) z.2=none at hh
      simpa only [hfst] using hh
    have ht : a=finProdFinEquiv (i,z.2) := hz.symm.trans
      (congrArg (fun j => finProdFinEquiv (j,z.2)) hfst)
    rcases (oriented_headPairGroup_none_iff (flip i) z.2).mp hsnd with h | h
    · exact Or.inl (ht.trans (congrArg (fun j => finProdFinEquiv (i,j)) h))
    · exact Or.inr (ht.trans (congrArg (fun j => finProdFinEquiv (i,j)) h))
  · intro h
    rcases h with rfl | rfl
    · rw [uniformBlockGroup_place]
      exact congrArg (Prod.mk i) ((oriented_headPairGroup_none_iff _ _).mpr (Or.inl rfl))
    · rw [uniformBlockGroup_place]
      exact congrArg (Prod.mk i) ((oriented_headPairGroup_none_iff _ _).mpr (Or.inr rfl))

/-- A surviving centered marked group has a literal original slot outside
its actual source/head endpoints. This is the true CC* group predicate. -/
theorem oriented_centered_pair_crossing_slot {c n : ℕ}
    {τ : Fin (c*(n+2)) → BipartiteShape} {p : TraceOverlapPattern τ}
    (W : OverlapWickWitness p) (centered flip : Fin c → Bool)
    (hsurvives : Disjoint (uniformBlockMarks (fun i => if centered i then {none} else ∅))
      (wickIsolatedCopies (uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i))) W))
    (i : Fin c) (hi : centered i=true) :
    ∃ a : FourierSlotOccurrence τ,
      (a.1.1=finProdFinEquiv (i,orientedPairPosition (flip i) 0) ∨
        a.1.1=finProdFinEquiv (i,orientedPairPosition (flip i) 1)) ∧
      (W.mate a).1.1 ≠ finProdFinEquiv (i,orientedPairPosition (flip i) 0) ∧
      (W.mate a).1.1 ≠ finProdFinEquiv (i,orientedPairPosition (flip i) 1) := by
  apply marked_pair_survivor_crosses_pair W
    (uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i)))
    (uniformBlockMarks (fun i => if centered i then {none} else ∅)) hsurvives (i,none)
  · simp only [uniformBlockMarks,Finset.mem_filter,Finset.mem_univ,true_and,hi,ite_true,Finset.mem_singleton]
  · exact oriented_uniform_headPair_fiber flip i

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `supported_word_equiv` -/

section

/-! # The actual copy orientation is a bijection on the full supported word -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.ActualMixedCollision
open Quantitative

/-- Reverse the factors only in copies whose matrices are transposed. -/
def flattenOriented {c B : ℕ} {α : Type*} (flip : Fin c → Bool)
    (word : Fin c → Fin B → α) (a : Fin (c*B)) : α :=
  let z := finProdFinEquiv.symm a
  word z.1 (if flip z.1 then z.2.rev else z.2)

def unflattenOriented {c B : ℕ} {α : Type*} (flip : Fin c → Bool)
    (word : Fin (c*B) → α) (i : Fin c) (j : Fin B) : α :=
  word (finProdFinEquiv (i,if flip i then j.rev else j))

theorem flattenOriented_place {c B : ℕ} {α : Type*} (flip : Fin c → Bool)
    (word : Fin c → Fin B → α) (i : Fin c) (j : Fin B) :
    flattenOriented flip word (finProdFinEquiv (i,j)) =
      word i (if flip i then j.rev else j) := by
  simp only [flattenOriented,finProdFinEquiv.symm_apply_apply]

/-- This bijection retains every supported original word once, even in
an alternating CC* product. -/
def orientedWordEquiv {c B : ℕ} {α : Type*} (flip : Fin c → Bool) :
    (Fin c → Fin B → α) ≃ (Fin (c*B) → α) where
  toFun := flattenOriented flip
  invFun := unflattenOriented flip
  left_inv := by
    intro word
    funext i j
    simp only [unflattenOriented,flattenOriented_place]
    cases hf : flip i <;> simp only [Bool.false_eq_true,ite_false,ite_true,Fin.rev_rev]
  right_inv := by
    intro word
    funext a
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective a
    simp only [flattenOriented_place,unflattenOriented]
    cases hf : flip i <;> simp only [Bool.false_eq_true,ite_false,ite_true,Fin.rev_rev]

/-- The signed coefficient product is unchanged by the actual orientation. -/
theorem prod_flattenOriented {c B : ℕ} {α : Type*} (flip : Fin c → Bool)
    (word : Fin c → Fin B → α) (a : α → ℝ) :
    (∏ i, a (flattenOriented flip word i)) = ∏ i, ∏ j, a (word i j) := by
  calc
    _ = ∏ z : Fin c × Fin B, a (word z.1 (if flip z.1 then z.2.rev else z.2)) := by
      apply Fintype.prod_equiv finProdFinEquiv.symm
      intro i
      rfl
    _ = _ := by
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro i _
      cases hf : flip i
      · simp only [hf,Bool.false_eq_true,ite_false]
      · simp only [hf,ite_true]
        apply Fintype.prod_equiv Fin.revPerm
        intro j
        rfl

/-- Source/tail assembly agrees with the same whole-word bijection. -/
theorem encodedWord_eq_flattenOriented {c n : ℕ}
    (word : Fin c → Fin (n+2) → DerivationTree) (flip : Fin c → Bool) :
    encodedWord (fun i => word i 0) (fun i a => word i a.succ) flip =
      flattenOriented flip word := by
  have hn (i : Fin c) : nativeTrees (fun i => word i 0) (fun i a => word i a.succ) i=word i := by
    funext j
    refine Fin.cases rfl (fun _ => rfl) j
  funext a
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective a
  rw [encodedWord_place,flattenOriented_place,hn]
  cases hf : flip i <;> simp only [Bool.false_eq_true,ite_false,ite_true]

end EllipsoidFitting.Graph.OriginalEstimatesProof.ActualMixedCollision

end
