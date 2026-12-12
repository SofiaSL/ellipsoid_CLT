import graph.finite.collision.untouched_quotient
import graph.stationary.two_walk_clean
import graph.offdiag.schur.two.walk
import Mathlib.Data.Fintype.CardEmbedding
import graph.multi.walk.open.clean

/-!
# Open clean restriction unique

This module collects the following parts, each in its own section:

- `two_walk_clean_coalesced_labels`: Full numerical labels of actual external-collision terminal classes through a clean cell. Fresh classes are split only when their ORIGINAL classes avoid the selected external supports. The retained qu
- `two_walk_clean_coalesced_weight`: Exact arbitrary SIGNED retained-kernel sums on actual untouched external-collision terminal classes. Internal source Gram exclusions are retained in the literal proper-port kernel before this product 
- `open_clean_restriction_unique`: The old original restriction depends only on the genuine upper word and the deleted positions. Different valid endpoint charts give the same restriction, so a reader may recover the true sorted outwar
-/

/-! ## `two_walk_clean_coalesced_labels` -/

section

/-! Full numerical labels of actual external-collision terminal classes
through a clean cell. Fresh classes are split only when their ORIGINAL
classes avoid the selected external supports. The retained quotient is
computed from the SAME terminal classMap, with no lower-code premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
open InitialWrapHermite CompressedLiftGram FiniteCollision
variable {F R C : Type} {n k d m : ℕ}
section Coalesced
variable (r : F→ℕ) (a : F→ R⊕(Fin 2×Fin 2)) (fc : F→ C) (U : Setoid C)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : RawPairing r n k) (hP : CrossMates r e f side P)
  {rowEs : List (PhysicalRow R (n+1) (k+1)×PhysicalRow R (n+1) (k+1))}
  {circleEs : List (PhysicalCircle C (n+1) (k+1)×PhysicalCircle C (n+1) (k+1))}
  (rc : Code (PhysicalRow R (n+1) (k+1))
    (rowSetoid r a (n+1) (k+1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P)) rowEs)
  (cc : Code (PhysicalCircle C (n+1) (k+1))
    (circleSetoid r fc (n+1) (k+1) U
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P)) circleEs)
local notation "p"=>endpointIndex e (side 0)
local notation "q"=>endpointIndex f (side 1)
local notation "Q"=>rawInsert r p q side π P
local notation "ER"=>rowQuotientEquiv r a e f side π P hP
local notation "EC"=>circleQuotientEquiv r fc U p q side π P
local notation "OR"=>Quotient (untouchedRetainedSetoid rc ER)
local notation "OC"=>Quotient (untouchedRetainedSetoid cc EC)
local notation "Upper"=>(Quotient (terminal rc)→ Fin m)×(Quotient (terminal cc)→ Fin d)
local notation "Old"=>(OR→ Fin m)×(OC→ Fin d)

variable (hR : ∀j : Fin 1,(rowQuotientEquiv r a e f side π P hP).symm (.inr j)∉support rc)
  (hC : ∀u : Fin 2,(circleQuotientEquiv r fc U (endpointIndex e (side 0))
    (endpointIndex f (side 1)) side π P).symm (.inr u)∉support cc)
local notation "LR"=>untouchedTerminalLabelsEquiv rc ER hR (Fin m)
local notation "LC"=>untouchedTerminalLabelsEquiv cc EC hC (Fin d)

noncomputable def cleanCoalescedLabelsEquiv : Upper≃Old×(Fin m×(Fin 2→ Fin d)) where
  toFun X:=(((LR X.1).1,(LC X.2).1),((LR X.1).2 0,(LC X.2).2))
  invFun Y:=((LR).symm (Y.1.1,fun _=>Y.2.1),(LC).symm (Y.1.2,Y.2.2))
  left_inv X:=by
    apply Prod.ext
    · change (LR).symm ((LR X.1).1,fun _=>(LR X.1).2 0)=X.1
      apply (LR).injective
      rw [Equiv.apply_symm_apply]
      apply Prod.ext
      · rfl
      · funext j
        have hj : j=0:=Subsingleton.elim _ _
        subst j
        rfl
    · change (LC).symm ((LC X.2).1,(LC X.2).2)=X.2
      exact (LC).symm_apply_apply X.2
  right_inv Y:=by
    apply Prod.ext
    · apply Prod.ext <;> simp only [Equiv.apply_symm_apply]
    · apply Prod.ext
      · simp only [Equiv.apply_symm_apply]
      · simp only [Equiv.apply_symm_apply]

noncomputable def cleanCoalescedOldNumerical (Y : Old) : NumericalLabels r a fc U n k P d m:=
  (fun z=>Y.1 (Quotient.mk _ z),fun z=>Y.2 (Quotient.mk _ z))

noncomputable def cleanCoalescedUpperNumerical (X : Upper) : NumericalLabels r a fc U (n+1) (k+1) Q d m:=
  (X.1∘classMap rc,X.2∘classMap cc)

theorem cleanCoalescedLabels_old (X : Upper) :
    (cleanNumericalLabelsEquiv r a fc U e f side π P hP
      (cleanCoalescedUpperNumerical r a fc U e f side π P rc cc X)).old=
      cleanCoalescedOldNumerical r a fc U e f side π P hP rc cc
        (cleanCoalescedLabelsEquiv r a fc U e f side π P hP rc cc hR hC X).1:=rfl

theorem cleanCoalescedLabels_freshRow (X : Upper) :
    (cleanNumericalLabelsEquiv r a fc U e f side π P hP
      (cleanCoalescedUpperNumerical r a fc U e f side π P rc cc X)).freshRow=
      (cleanCoalescedLabelsEquiv r a fc U e f side π P hP rc cc hR hC X).2.1:=rfl

theorem cleanCoalescedLabels_freshCircle (X : Upper) :
    (cleanNumericalLabelsEquiv r a fc U e f side π P hP
      (cleanCoalescedUpperNumerical r a fc U e f side π P rc cc X)).freshCircle=
      (cleanCoalescedLabelsEquiv r a fc U e f side π P hP rc cc hR hC X).2.2:=rfl

theorem cleanCoalescedLabels_port_iff (pairs : List (C×C)) (X : Upper) :
    CirclePortPairs r fc U (n+1) (k+1) Q pairs (X.2∘classMap cc)↔
      CirclePortPairs r fc U n k P pairs
        (cleanCoalescedOldNumerical r a fc U e f side π P hP rc cc
          (cleanCoalescedLabelsEquiv r a fc U e f side π P hP rc cc hR hC X).1).2∧
      Function.Injective
        (cleanCoalescedLabelsEquiv r a fc U e f side π P hP rc cc hR hC X).2.2:=
  circlePortPairs_clean_iff r fc U p q side π P pairs (X.2∘classMap cc)

end Coalesced
end EllipsoidFitting.Graph.StationaryTwoWalkSource

end

/-! ## `two_walk_clean_coalesced_weight` -/

section

/-! Exact arbitrary SIGNED retained-kernel sums on actual untouched
external-collision terminal classes. Internal source Gram exclusions
are retained in the literal proper-port kernel before this product is
used. No absolute values, original contracted source injections, or
lower collision-code identification are assumed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.StationaryTwoWalkSource
open InitialWrapHermite CompressedLiftGram FiniteCollision
variable {F R C : Type} {n k d m : ℕ}

private theorem injective_pair_constant_sum (d : ℕ) (z : ℝ) :
    (∑f : Fin 2→ Fin d,if Function.Injective f then z else 0)=
      (d.descFactorial 2 : ℝ)*z:=by
  let E : {f : Fin 2→ Fin d //Function.Injective f}≃(Fin 2↪Fin d):={
    toFun:=fun f=>⟨f.val,f.property⟩
    invFun:=fun f=>⟨f,f.injective⟩
    left_inv:=fun f=>by apply Subtype.ext;rfl
    right_inv:=fun f=>by apply Function.Embedding.ext;intro i;rfl }
  calc
    _=∑f : {f : Fin 2→ Fin d //Function.Injective f},z:=by
      rw [←Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter Function.Injective)
        (fun f=>by simp) (fun _=>z)
    _=∑f : Fin 2↪Fin d,z:=E.sum_comp (fun _=>z)
    _=_:=by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        Fintype.card_embedding_eq,Fintype.card_fin]

variable [Finite R] [Finite C]
noncomputable local instance coalescedWeightQuotientFintype {A : Type} [Finite A]
    (s : Setoid A) : Fintype (Quotient s):=Fintype.ofFinite _

section Weight
variable (r : F→ℕ) (a : F→ R⊕(Fin 2×Fin 2)) (fc : F→ C) (U : Setoid C)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : RawPairing r n k) (hP : CrossMates r e f side P)
  {rowEs : List (PhysicalRow R (n+1) (k+1)×PhysicalRow R (n+1) (k+1))}
  {circleEs : List (PhysicalCircle C (n+1) (k+1)×PhysicalCircle C (n+1) (k+1))}
  (rc : Code (PhysicalRow R (n+1) (k+1))
    (rowSetoid r a (n+1) (k+1)
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P)) rowEs)
  (cc : Code (PhysicalCircle C (n+1) (k+1))
    (circleSetoid r fc (n+1) (k+1) U
      (rawInsert r (endpointIndex e (side 0)) (endpointIndex f (side 1)) side π P)) circleEs)
local notation "p"=>endpointIndex e (side 0)
local notation "q"=>endpointIndex f (side 1)
local notation "Q"=>rawInsert r p q side π P
local notation "ER"=>rowQuotientEquiv r a e f side π P hP
local notation "EC"=>circleQuotientEquiv r fc U p q side π P
local notation "OR"=>Quotient (untouchedRetainedSetoid rc ER)
local notation "OC"=>Quotient (untouchedRetainedSetoid cc EC)
local notation "Upper"=>(Quotient (terminal rc)→ Fin m)×(Quotient (terminal cc)→ Fin d)
local notation "Old"=>(OR→ Fin m)×(OC→ Fin d)

variable (hR : ∀j : Fin 1,(rowQuotientEquiv r a e f side π P hP).symm (.inr j)∉support rc)
  (hC : ∀u : Fin 2,(circleQuotientEquiv r fc U (endpointIndex e (side 0))
    (endpointIndex f (side 1)) side π P).symm (.inr u)∉support cc)
local notation "LR"=>untouchedTerminalLabelsEquiv rc ER hR (Fin m)
local notation "LC"=>untouchedTerminalLabelsEquiv cc EC hC (Fin d)

include hR hC


/-- The full terminal label sum factors by the real fresh numerical
fiber, for every signed retained kernel W. The predicate is literal
retained port pairs plus all selected Gram pairs. -/
theorem clean_coalesced_weighted_label_sum (pairs : List (C×C))
    (W : NumericalLabels r a fc U n k P d m→ℝ) :
    (∑X : Upper,
      if CirclePortPairs r fc U (n+1) (k+1) Q pairs (X.2∘classMap cc) then
        W (cleanNumericalLabelsEquiv r a fc U e f side π P hP
          (cleanCoalescedUpperNumerical r a fc U e f side π P rc cc X)).old else 0)=
      ((m : ℝ)*(d.descFactorial 2 : ℝ))*
        ∑Y : Old,
          if CirclePortPairs r fc U n k P pairs
              (cleanCoalescedOldNumerical r a fc U e f side π P hP rc cc Y).2 then
            W (cleanCoalescedOldNumerical r a fc U e f side π P hP rc cc Y) else 0:=by
  let E:=cleanCoalescedLabelsEquiv r a fc U e f side π P hP rc cc hR hC (d:=d) (m:=m)
  let H : Old×(Fin m×(Fin 2→ Fin d))→ℝ:=fun Y=>
    if CirclePortPairs r fc U n k P pairs
        (cleanCoalescedOldNumerical r a fc U e f side π P hP rc cc Y.1).2∧
        Function.Injective Y.2.2 then
      W (cleanCoalescedOldNumerical r a fc U e f side π P hP rc cc Y.1) else 0
  have hpoint (X : Upper) : H (E X)=
      if CirclePortPairs r fc U (n+1) (k+1) Q pairs (X.2∘classMap cc) then
        W (cleanNumericalLabelsEquiv r a fc U e f side π P hP
          (cleanCoalescedUpperNumerical r a fc U e f side π P rc cc X)).old else 0:=by
    dsimp only [H,E]
    have hp:=cleanCoalescedLabels_port_iff r a fc U e f side π P hP rc cc hR hC pairs X
    have hk:=cleanCoalescedLabels_old r a fc U e f side π P hP rc cc hR hC X
    by_cases hu : CirclePortPairs r fc U (n+1) (k+1) Q pairs (X.2∘classMap cc)
    · have hl:=hp.mp hu
      simp only [ite_eq_left hu,ite_eq_left hl]
      exact congrArg W hk.symm
    · have hl:=mt hp.mpr hu
      simp only [ite_eq_right hu,ite_eq_right hl]
  have he:=E.sum_comp H
  simp_rw [hpoint] at he
  rw [he,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Y _
  dsimp only [H]
  by_cases hp : CirclePortPairs r fc U n k P pairs
      (cleanCoalescedOldNumerical r a fc U e f side π P hP rc cc Y).2
  · simp only [hp,true_and,ite_true,Fintype.sum_prod_type]
    simp_rw [injective_pair_constant_sum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  · simp only [hp,false_and,ite_false,Finset.sum_const_zero,mul_zero]

/-- Both external collision signs stay in the complete local label
identity. This is a fixed actual code pair, not a code-family inverse. -/
theorem clean_coalesced_signed_label_sum (pairs : List (C×C))
    (W : NumericalLabels r a fc U n k P d m→ℝ) :
    (-1 : ℝ)^rank rc*(-1 : ℝ)^rank cc*
      (∑X : Upper,
        if CirclePortPairs r fc U (n+1) (k+1) Q pairs (X.2∘classMap cc) then
          W (cleanNumericalLabelsEquiv r a fc U e f side π P hP
            (cleanCoalescedUpperNumerical r a fc U e f side π P rc cc X)).old else 0)=
      ((m : ℝ)*(d.descFactorial 2 : ℝ))*
        ((-1 : ℝ)^rank rc*(-1 : ℝ)^rank cc*
          ∑Y : Old,
            if CirclePortPairs r fc U n k P pairs
                (cleanCoalescedOldNumerical r a fc U e f side π P hP rc cc Y).2 then
              W (cleanCoalescedOldNumerical r a fc U e f side π P hP rc cc Y) else 0):=by
  rw [clean_coalesced_weighted_label_sum r a fc U e f side π P hP rc cc hR hC pairs W]
  ring

end Weight
end EllipsoidFitting.Graph.StationaryTwoWalkSource

end

/-! ## `open_clean_restriction_unique` -/

section

/-! The old original restriction depends only on the genuine upper word
and the deleted positions. Different valid endpoint charts give the same
restriction, so a reader may recover the true sorted outward ends later. -/
open scoped Classical
namespace EllipsoidFitting.Graph
open InitialWrapHermite
namespace StationaryGramSource.OpenClean
variable {F : Type} {n : ℕ}
 theorem rawEraseClean_eq_of_freshMates (r : F→ℕ) (L : FiniteOpenDoubleGap.Layout n)
    (side side' : Fin 2→ Fin 2) (π π' : Equiv.Perm (Fin 2)) (U : RawPairing r (n+2))
    (h : CleanFreshMates r L side π U) (h' : CleanFreshMates r L side' π' U) :
    rawEraseClean r L side π U h=rawEraseClean r L side' π' U h':=by
  apply Wick.Pairing.ext
  intro z
  apply Sum.inl.inj
  apply (cleanSlotEquiv r L).injective
  exact (rawEraseClean_old r L side π U h z).symm.trans
    (rawEraseClean_old r L side' π' U h' z)
end StationaryGramSource.OpenClean
namespace MultiWalkSource.OpenClean
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength)
variable {F I : Type} {n : ℕ}
 theorem rawEraseClean_eq_of_freshMates (r : F→ℕ) (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (side side' : Fin 2→ Fin 2)
    (π π' : Equiv.Perm (Fin 2)) (U : MultiWalkSource.RawPairing r (setLength l b (n+2)))
    (h : StationaryGramSource.OpenClean.CleanFreshMates (retainedDegree r l b) L side π
      ((rawPairingEquiv r l b (n+2)).symm U))
    (h' : StationaryGramSource.OpenClean.CleanFreshMates (retainedDegree r l b) L side' π'
      ((rawPairingEquiv r l b (n+2)).symm U)) :
    rawEraseClean r l b L side π U h=rawEraseClean r l b L side' π' U h':=by
  exact congrArg (rawPairingEquiv r l b n)
    (StationaryGramSource.OpenClean.rawEraseClean_eq_of_freshMates (retainedDegree r l b) L
      side side' π π' ((rawPairingEquiv r l b (n+2)).symm U) h h')
end MultiWalkSource.OpenClean
end EllipsoidFitting.Graph

end
