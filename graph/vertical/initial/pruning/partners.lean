import graph.vertical.initial.root.skeleton_sample

/-!
# Partners

This module collects the following parts, each in its own section:

- `fiber_bound`: Exact finite fibers of successive fixed-pair pruning
- `partners`: Successive partner data without a final remainder
-/

/-! ## `fiber_bound` -/

section

/-! # Exact finite fibers of successive fixed-pair pruning

For a fixed contracted remainder, each removed fixed pair costs one mate
address in the SUCCESSIVELY MODIFIED matching. These addresses are not the
raw original mates at all fixed-pair endpoints simultaneously.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton

universe u

instance finiteIteratedSlots (R : Type u) [Finite R] (n : ℕ) :
    Finite (IteratedSlots R n) := by
  induction n with
  | zero => exact inferInstanceAs (Finite R)
  | succ n ih =>
    let := ih
    change Finite (IteratedSlots R n ⊕ Bool)
    infer_instance

abbrev PruningFiber (R : Type u) (n : ℕ) (Q : PlainMatching R) :=
  {P : PlainMatching (IteratedSlots R n) // prunedRootMatching R n P=Q}

noncomputable def pruningFiberStep (R : Type u) (n : ℕ) (Q : PlainMatching R)
    (P : PruningFiber R (n+1) Q) : IteratedSlots R (n+1) × PruningFiber R n Q :=
  ((contractFinalPair P.val).1,⟨(contractFinalPair P.val).2,P.property⟩)

theorem pruningFiberStep_injective (R : Type u) (n : ℕ) (Q : PlainMatching R) :
    Function.Injective (pruningFiberStep R n Q) := by
  intro P V h
  apply Subtype.ext
  apply contractFinalPair_injective
  apply Prod.ext
  · exact congrArg (fun z : IteratedSlots R (n+1) × PruningFiber R n Q => z.1) h
  · exact congrArg (fun z : IteratedSlots R (n+1) × PruningFiber R n Q => z.2.val) h

theorem prunedRootMatching_fiber_card_le_cap (R : Type u) [Finite R] (n : ℕ)
    (Q : PlainMatching R) (N : ℕ) (hN : Nat.card (IteratedSlots R n)≤ N) :
    Nat.card (PruningFiber R n Q)≤ N^n := by
  induction n with
  | zero =>
    have hs : Subsingleton (PruningFiber R 0 Q) := by
      constructor
      intro P V
      apply Subtype.ext
      exact P.property.trans V.property.symm
    let := Fintype.ofFinite (PruningFiber R 0 Q)
    have hh := Fintype.card_le_one_iff_subsingleton.mpr hs
    simpa only [Nat.card_eq_fintype_card,pow_zero] using hh
  | succ n ih =>
    have hcard : Nat.card (IteratedSlots R (n+1))=Nat.card (IteratedSlots R n)+2 := by
      change Nat.card (IteratedSlots R n ⊕ Bool)=_
      rw [Nat.card_sum]
      have hb : Nat.card Bool=2 := by rw [Nat.card_eq_fintype_card];decide
      rw [hb]
    have hprev : Nat.card (IteratedSlots R n)≤ N := by omega
    have hcount := Nat.card_le_card_of_injective (pruningFiberStep R n Q)
      (pruningFiberStep_injective R n Q)
    rw [Nat.card_prod] at hcount
    calc
      Nat.card (PruningFiber R (n+1) Q)≤
          Nat.card (IteratedSlots R (n+1))*Nat.card (PruningFiber R n Q) := hcount
      _≤ N*N^n := Nat.mul_le_mul hN (ih hprev)
      _=N^(n+1) := (pow_succ' N n).symm

/-- One address per fixed pair suffices in each exact contracted fiber.
The contracted matching need not preserve any old sample-class labeling. -/
theorem prunedRootMatching_fiber_card_le (R : Type u) [Finite R] (n : ℕ)
    (Q : PlainMatching R) :
    Nat.card (PruningFiber R n Q)≤ Nat.card (IteratedSlots R n)^n :=
  prunedRootMatching_fiber_card_le_cap R n Q _ le_rfl

end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton

end

/-! ## `partners` -/

section

/-! # Successive partner data without a final remainder

The partner record is separated from the contracted root matching. Its
alphabet costs one original-pool address per removed pair. The two pieces
jointly recover the matching, but partner data alone do not determine the
contracted remainder or the full original matching.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton
universe u

def PruningPartners (R : Type u) : ℕ → Type u
  | 0 => PUnit
  | n+1 => IteratedSlots R (n+1)×PruningPartners R n

noncomputable def pruningPartners (R : Type u) :
    (n : ℕ) → PlainMatching (IteratedSlots R n) → PruningPartners R n
  | 0,_ => PUnit.unit
  | n+1,P => ((contractFinalPair P).1,pruningPartners R n (contractFinalPair P).2)

instance finitePruningPartners (R : Type u) [Finite R] (n : ℕ) :
    Finite (PruningPartners R n) := by
  induction n with
  | zero => exact inferInstanceAs (Finite PUnit)
  | succ n ih =>
    let := ih
    change Finite (IteratedSlots R (n+1)×PruningPartners R n)
    infer_instance

/-- Unlike a bound on fibers over fixed root matchings, this bounds the
partner alphabet itself, without placing the root matching inside it. -/
theorem pruningPartners_card_le_cap (R : Type u) [Finite R] (n : ℕ)
    (N : ℕ) (hN : Nat.card (IteratedSlots R n)≤ N) :
    Nat.card (PruningPartners R n)≤ N^n := by
  induction n with
  | zero => simp [PruningPartners,Nat.card_eq_fintype_card]
  | succ n ih =>
    have hcard : Nat.card (IteratedSlots R (n+1))=Nat.card (IteratedSlots R n)+2 := by
      change Nat.card (IteratedSlots R n⊕Bool)=_
      rw [Nat.card_sum]
      have hb : Nat.card Bool=2 := by rw [Nat.card_eq_fintype_card];decide
      rw [hb]
    have hprev : Nat.card (IteratedSlots R n)≤ N := by omega
    change Nat.card (IteratedSlots R (n+1)×PruningPartners R n)≤_
    rw [Nat.card_prod]
    calc
      _ ≤ N*N^n := Nat.mul_le_mul hN (ih hprev)
      _ = N^(n+1) := (pow_succ' N n).symm

/-- The exact partner vector and final root matching jointly reconstruct
all original mates. No reconstruction of the root matching is assumed. -/
theorem pruningPartners_and_root_injective (R : Type u) (n : ℕ) :
    Function.Injective (fun P : PlainMatching (IteratedSlots R n) =>
      (pruningPartners R n P,prunedRootMatching R n P)) := by
  induction n with
  | zero =>
    intro P V h
    exact congrArg Prod.snd h
  | succ n ih =>
    intro P V h
    apply contractFinalPair_injective
    apply Prod.ext
    · exact congrArg (fun z => z.1.1) h
    · have hp : pruningPartners R n (contractFinalPair P).2=
          pruningPartners R n (contractFinalPair V).2 :=
        congrArg (fun z : PruningPartners R (n+1)×PlainMatching R => z.1.2) h
      have hq : prunedRootMatching R n (contractFinalPair P).2=
          prunedRootMatching R n (contractFinalPair V).2 :=
        congrArg (fun z : PruningPartners R (n+1)×PlainMatching R => z.2) h
      exact ih (Prod.ext hp hq)

end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton

end
