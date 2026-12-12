import proof.retained.open_unit
import graph.multi.walk.clean.terminal_size_bound
import proof.retained.open_equiv
import proof.retained.distinct_equiv
import graph.multi.walk.clean.full_signed_family
import graph.multi.walk.clean.unit_equiv
import graph.multi.walk.clean.distinct_unit_equiv
import Mathlib.Logic.Equiv.Sum
import graph.finite.strip
import graph.multi.walk.clean.open_writer_boundary

/-!
# Codec

This module collects the following parts, each in its own section:

- `terminal_count`
- `codec`: The two actual intrinsic branches form one complete positive-unit bijection. The branch is computed from the original source/target copies.
-/

/-! ## `terminal_count` -/

section

open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained
open MultiWalkSource InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical
  (gramChronologicalNeighbor gramChronologicalNeighbor_ne)

variable {F R I : Type} [Fintype R] [Fintype I]

theorem rowSupport_card_ge_two_of_unprotected
    (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)
    (hrows : NoSingletonOutsideProtected r α l P) (v : Row R I l)
    (hv : ¬protectedRow l v) :
    2 ≤ (quotientPhysicalSupport (rowSetoid r α l P) (Quotient.mk _ v)).card := by
  obtain ⟨w,hw,hr⟩ := hrows v hv
  have hvm : v ∈ quotientPhysicalSupport (rowSetoid r α l P) (Quotient.mk _ v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hwm : w ∈ quotientPhysicalSupport (rowSetoid r α l P) (Quotient.mk _ v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.sound hr⟩
  exact Finset.one_lt_card.mpr ⟨v,hvm,w,hwm,hw.symm⟩

/-- Every stopped clean-clean adjacency is strictly interior. It therefore
charges a class of at least three physical rows even when protected rows
are allowed to be singleton. -/
noncomputable def forwardStoppedLargeRowEmbedding
    (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)
    (hrows : NoSingletonOutsideProtected r α l P) :
    ForwardStoppedClean r α l P ↪ ↥(QuotientNormalCut.largeRows (rowSetoid r α l P)) where
  toFun a := ⟨endpointRow l a.val.val 1,by
    obtain ⟨b,hn,hs⟩ := a.property
    have hp : ¬protectedRow l (endpointRow l a.val.val (1 : Fin 2) : Row R I l) :=
      shared_endpoint_not_protected l a.val.val b.val 1 (1 : Fin 2).rev
        (chronologicalNeighbor_endpointRow l a.val.val b.val 1 hn)
        (gramChronologicalNeighbor_ne l a.val.val b.val 1 hn).symm
    have htwo := rowSupport_card_ge_two_of_unprotected r α l P hrows _ hp
    have hnot := stopped_clean_adjacency_nonregular_of_protected r α l P hrows a.val b 1 hn hs
    dsimp only [cleanCellEndRow] at hnot
    exact (QuotientNormalCut.mem_largeRows _ _).mpr (by omega)⟩
  inj' := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact endpointRow_one_injective l (congrArg Subtype.val hab)

theorem forwardStoppedClean_card_le_of_protected
    (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)
    (hrows : NoSingletonOutsideProtected r α l P) :
    Nat.card (ForwardStoppedClean r α l P) ≤ 3*quotientContinuationCost (rowSetoid r α l P) := by
  have hc := Nat.card_le_card_of_injective
    (forwardStoppedLargeRowEmbedding r α l P hrows)
    (forwardStoppedLargeRowEmbedding r α l P hrows).injective
  have he : Nat.card ↥(QuotientNormalCut.largeRows (rowSetoid r α l P)) =
      (QuotientNormalCut.largeRows (rowSetoid r α l P)).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact hc.trans (he.trans_le (QuotientNormalCut.largeRows_card_le _))

theorem cleanStrandClass_card_le_dirty_row_charge_of_protected
    (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)
    (hrows : NoSingletonOutsideProtected r α l P) :
    Nat.card (CleanStrandClass r α l P) ≤ Fintype.card I+Nat.card (DirtyEdge r l P)+
      3*quotientContinuationCost (rowSetoid r α l P) := by
  have hb := Nat.card_le_card_of_injective (cleanStrandStartCode r α l P)
    (cleanStrandStartCode_injective r α l P)
  simp only [CleanStrandStartCode,Nat.card_sum] at hb
  have hi : Nat.card I=Fintype.card I := Nat.card_eq_fintype_card
  have hs := forwardStoppedClean_card_le_of_protected r α l P hrows
  omega

theorem two_mul_cleanRunLabels_le_dirty_row_charge_of_protected
    (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)
    (hrows : NoSingletonOutsideProtected r α l P) {N : ℕ} (E : CleanRunLabels r α l P N) :
    2*N ≤ Fintype.card I+Nat.card (DirtyEdge r l P)+
      3*quotientContinuationCost (rowSetoid r α l P) := by
  have h := cleanStrandClass_card_le_dirty_row_charge_of_protected r α l P hrows
  have hc : Nat.card (CleanStrandClass r α l P)=2*N :=
    (Nat.card_congr E.val).trans (by simp only [Nat.card_prod,Nat.card_fin]; omega)
  rw [hc] at h
  exact h

theorem protected_no_units_total_le_dirty_row_charge
    {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
    (X : actualProtectedCleanState r α N) (hz : ∀i,X.units i=0) :
    (∑b,X.length b) ≤ 2*Nat.card (DirtyEdge r X.length X.raw)+Fintype.card I+
      3*quotientContinuationCost (rowSetoid r α X.length X.raw) := by
  have ht := original_total_length_eq_dirty_base_units r α X.length X.raw X.labels
  have hu (i : Fin N) : cleanRunUnits r α X.length X.raw X.labels i=0 := hz i
  simp only [hu,Finset.sum_const_zero,Nat.mul_zero,Nat.add_zero] at ht
  have hn := two_mul_cleanRunLabels_le_dirty_row_charge_of_protected
    r α X.length X.raw X.rows X.labels
  omega


end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained

end

/-! ## `codec` -/

section

/-! The two actual intrinsic branches form one complete positive-unit
bijection. The branch is computed from the original source/target copies. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
local notation "State" => actualProtectedCleanState r α N

private noncomputable def multi_walk_clean_unit_equiv_unitBranchSplit (i : Fin N) :
    State≃({X : State // X.DistinctAt i}⊕{X : State // X.source i=X.target i}) where
  toFun:=fun X=>if h : X.DistinctAt i then .inl ⟨X,h⟩ else .inr ⟨X,not_not.mp h⟩
  invFun:=Sum.elim Subtype.val Subtype.val
  left_inv:=by
    intro X
    dsimp
    split_ifs <;> rfl
  right_inv:=by
    rintro (⟨X,h⟩|⟨X,h⟩)
    · dsimp
      rw [dite_eq_left h]
    · have hn : ¬X.DistinctAt i:=fun h'=>h' h
      dsimp
      rw [dite_eq_right hn]

private noncomputable def multi_walk_clean_unit_equiv_unitPositiveMerge (i : Fin N) :
    ({X : State // X.DistinctAt i ∧0< X.units i}⊕
      {X : State // X.source i=X.target i ∧0< X.units i})≃{X : State // 0< X.units i} where
  toFun:=Sum.elim (fun x=>⟨x.val,x.property.2⟩) (fun x=>⟨x.val,x.property.2⟩)
  invFun:=fun x=>if h : x.val.DistinctAt i then .inl ⟨x.val,h,x.property⟩
    else .inr ⟨x.val,not_not.mp h,x.property⟩
  left_inv:=by
    rintro (⟨X,h,hu⟩|⟨X,h,hu⟩)
    · dsimp
      rw [dite_eq_left h]
    · have hn : ¬X.DistinctAt i:=fun h'=>h' h
      dsimp
      rw [dite_eq_right hn]
  right_inv:=by
    intro x
    apply Subtype.ext
    dsimp
    split_ifs <;> rfl

noncomputable def unitEquiv (i : Fin N) :
    (Equiv.Perm (Fin 2)×State)≃{X : State // 0< X.units i}:=
  ((Equiv.prodCongr (Equiv.refl _) (multi_walk_clean_unit_equiv_unitBranchSplit i)).trans
    (Equiv.prodSumDistrib _ _ _)).trans
      ((Equiv.sumCongr (distinctUnitEquiv i) (openUnitEquiv i)).trans (multi_walk_clean_unit_equiv_unitPositiveMerge i))

theorem unitEquiv_apply_distinct (i : Fin N) (π : Equiv.Perm (Fin 2))
    (X : State) (h : X.DistinctAt i) :
    ((unitEquiv i) (π,X)).val=((distinctUnitEquiv i) (π,⟨X,h⟩)).val:=by
  simp [unitEquiv,multi_walk_clean_unit_equiv_unitBranchSplit,multi_walk_clean_unit_equiv_unitPositiveMerge,h]

theorem unitEquiv_apply_same (i : Fin N) (π : Equiv.Perm (Fin 2))
    (X : State) (h : X.source i=X.target i) :
    ((unitEquiv i) (π,X)).val=((openUnitEquiv i) (π,⟨X,h⟩)).val:=by
  have hn : ¬X.DistinctAt i:=fun h'=>h' h
  simp [unitEquiv,multi_walk_clean_unit_equiv_unitBranchSplit,multi_walk_clean_unit_equiv_unitPositiveMerge,hn]

theorem unitEquiv_units (i : Fin N) (π : Equiv.Perm (Fin 2)) (X : State) (j : Fin N) :
    ((unitEquiv i) (π,X)).val.units j=X.units j+if i=j then 1 else 0:=by
  by_cases h : X.DistinctAt i
  · rw [unitEquiv_apply_distinct i π X h]
    exact distinctUnitEquiv_units i π ⟨X,h⟩ j
  · rw [unitEquiv_apply_same i π X (not_not.mp h)]
    exact openUnitEquiv_units i π ⟨X,not_not.mp h⟩ j

theorem unitEquiv_source (i : Fin N) (π : Equiv.Perm (Fin 2)) (X : State) (j : Fin N) :
    ((unitEquiv i) (π,X)).val.source j=X.source j:=by
  by_cases h : X.DistinctAt i
  · rw [unitEquiv_apply_distinct i π X h]
    exact distinctWrite_source_all X i h π j
  · rw [unitEquiv_apply_same i π X (not_not.mp h)]
    exact writeOpen_source X i (not_not.mp h) π j

theorem unitEquiv_target (i : Fin N) (π : Equiv.Perm (Fin 2)) (X : State) (j : Fin N) :
    ((unitEquiv i) (π,X)).val.target j=X.target j:=by
  by_cases h : X.DistinctAt i
  · rw [unitEquiv_apply_distinct i π X h]
    exact distinctWrite_target_all X i h π j
  · rw [unitEquiv_apply_same i π X (not_not.mp h)]
    exact writeOpen_target X i (not_not.mp h) π j

end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! The actual intrinsic local unit bijections instantiate the complete
finite-stream decoder. No history or commutation law is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

private noncomputable def multi_walk_clean_strip_system_trueStateEquiv :
    {_X : actualProtectedCleanState r α N // True}≃actualProtectedCleanState r α N where
  toFun:=Subtype.val
  invFun:=fun X=>⟨X,trivial⟩
  left_inv:=fun _=>rfl
  right_inv:=fun _=>rfl

noncomputable def cleanStripSystem :
    FiniteStripSystem (actualProtectedCleanState r α N) (Equiv.Perm (Fin 2)) N where
  units:=actualProtectedCleanState.units
  allowed:=fun _ _=>True
  step:=fun i=>(Equiv.prodCongr (Equiv.refl _) multi_walk_clean_strip_system_trueStateEquiv).trans (unitEquiv i)
  units_step:=by
    intro i π X j
    exact unitEquiv_units i π X.val j
  allowed_step:=by
    intro i π X j
    rfl

end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! Actual intrinsic raw states have a canonical complete finite-stream
codec. This is the protected-row domain; original source eligibility
and NoLeading restrictions require separate preservation proofs. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
local notation "State" => actualProtectedCleanState r α N

private noncomputable def multi_walk_clean_stream_equiv_cleanCodeProduct :
    (cleanStripSystem (r:=r) (α:=α) (N:=N)).Code≃
      ({X : State // ∀i,X.units i=0}×(Fin N→ List (Equiv.Perm (Fin 2)))) where
  toFun:=fun c=>(c.1,c.2.val)
  invFun:=fun x=>⟨x.1,x.2,by intro i h;exact False.elim (h trivial)⟩
  left_inv:=fun _=>rfl
  right_inv:=fun _=>rfl

noncomputable def cleanStreamEquiv : State≃
    ({X : State // ∀i,X.units i=0}×(Fin N→ List (Equiv.Perm (Fin 2)))):=
  (cleanStripSystem (r:=r) (α:=α) (N:=N)).encodeEquiv.trans multi_walk_clean_stream_equiv_cleanCodeProduct

theorem cleanStreamEquiv_units (X : State) (i : Fin N) :
    X.units i=((cleanStreamEquiv X).2 i).length:=
  (cleanStripSystem (r:=r) (α:=α) (N:=N)).encodeEquiv_units X i

end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! Every original source/target pair survives the actual whole stream
codec. This also transports any predicate of those original pairs. -/
open scoped Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

theorem cleanStreamEquiv_source (X : actualProtectedCleanState r α N) (j : Fin N) :
    X.source j=(cleanStreamEquiv X).1.val.source j:=
  (cleanStripSystem (r:=r) (α:=α) (N:=N)).encodeEquiv_invariant (fun X=>X.source j)
    (fun i π a=>unitEquiv_source i π a.val j) X

theorem cleanStreamEquiv_target (X : actualProtectedCleanState r α N) (j : Fin N) :
    X.target j=(cleanStreamEquiv X).1.val.target j:=
  (cleanStripSystem (r:=r) (α:=α) (N:=N)).encodeEquiv_invariant (fun X=>X.target j)
    (fun i π a=>unitEquiv_target i π a.val j) X

theorem cleanStreamEquiv_pair_predicate (X : actualProtectedCleanState r α N) (P : I→ I→ Prop) :
    (∀j,P (X.source j) (X.target j))↔
      ∀j,P ((cleanStreamEquiv X).1.val.source j) ((cleanStreamEquiv X).1.val.target j):=by
  apply forall_congr'
  intro j
  rw [cleanStreamEquiv_source X j,cleanStreamEquiv_target X j]

end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! The actual stream codec preserves the full original copy-length
profile. A same-copy unit contributes both incidences to that copy. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

theorem unitEquiv_length (i : Fin N) (π : Equiv.Perm (Fin 2))
    (X : actualProtectedCleanState r α N) (b : I) :
    ((unitEquiv i) (π,X)).val.length b=X.length b+
      (if X.source i=b then 1 else 0)+(if X.target i=b then 1 else 0):=by
  by_cases h : X.DistinctAt i
  · rw [unitEquiv_apply_distinct i π X h]
    change CompressedLiftGram.SchurSourcePhysical.TwoWalk.setLengths X.length
      (distinctSource X i) (distinctTarget X i) (X.length (distinctSource X i)+1)
      (X.length (distinctTarget X i)+1) b=_
    have hs : distinctSource X i=X.source i:=X.last_source i
    have ht : distinctTarget X i=X.target i:=X.mate_target i
    rw [hs,ht]
    by_cases hb : b=X.source i <;> by_cases hc : b=X.target i
    all_goals simp_all [CompressedLiftGram.SchurSourcePhysical.TwoWalk.setLengths,DistinctAt,eq_comm]
  · have hs : X.source i=X.target i:=not_not.mp h
    rw [unitEquiv_apply_same i π X hs]
    change CompressedLiftGram.SchurSourcePhysical.Stationary.setLength X.length
      (openWriterCopy X i) (X.length (openWriterCopy X i)+2) b=_
    rw [openWriterCopy_source,←hs]
    by_cases hb : b=X.source i
    · subst b
      rw [CompressedLiftGram.SchurSourcePhysical.Stationary.setLength_same]
      simp only [ite_true]
    · rw [CompressedLiftGram.SchurSourcePhysical.Stationary.setLength_other _ _ _ _ hb]
      simp only [ite_eq_right (Ne.symm hb),Nat.add_zero]

theorem cleanStreamEquiv_length (X : actualProtectedCleanState r α N) (b : I) :
    X.length b=(cleanStreamEquiv X).1.val.length b+
      ∑j,((if (cleanStreamEquiv X).1.val.source j=b then 1 else 0)+
        (if (cleanStreamEquiv X).1.val.target j=b then 1 else 0))*((cleanStreamEquiv X).2 j).length:=by
  let S:=cleanStripSystem (r:=r) (α:=α) (N:=N)
  apply (S.encodeEquiv_relation X).degree (fun X=>X.length b)
    (fun X j=>(if X.source j=b then 1 else 0)+(if X.target j=b then 1 else 0))
  · intro i π a
    exact (unitEquiv_length i π a.val b).trans (Nat.add_assoc _ _ _)
  · intro i π a j
    have hs : ((S.step i) (π,a)).val.source j=a.val.source j:=unitEquiv_source i π a.val j
    have ht : ((S.step i) (π,a)).val.target j=a.val.target j:=unitEquiv_target i π a.val j
    rw [hs,ht]

end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! Exact joint copy profiles of the actual intrinsic stream codec.
A single stream contributes at both of its original endpoint copies;
all copy-length restrictions are therefore imposed jointly. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

abbrev CleanStreamCode (r : F→ℕ) (α : F→ Attachment R I) (N : ℕ):=
  {X : actualProtectedCleanState r α N // ∀i,X.units i=0}×(Fin N→ List (Equiv.Perm (Fin 2)))

noncomputable def cleanStreamProfile (c : CleanStreamCode r α N) (b : I) : ℕ:=
  c.1.val.length b+∑j,((if c.1.val.source j=b then 1 else 0)+
    (if c.1.val.target j=b then 1 else 0))*(c.2 j).length

theorem cleanStreamEquiv_profile (X : actualProtectedCleanState r α N) :
    cleanStreamProfile (cleanStreamEquiv X)=X.length:=by
  funext b
  exact (cleanStreamEquiv_length X b).symm

theorem cleanStreamProfile_decode (c : CleanStreamCode r α N) :
    (cleanStreamEquiv.symm c).length=cleanStreamProfile c:=by
  have h:=cleanStreamEquiv_profile (cleanStreamEquiv.symm c)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Any restriction on the entire actual copy profile transports through
    the proved codec, retaining the same stream at both endpoint copies. -/
noncomputable def cleanStreamEquiv_jointLengths (Q : (I→ℕ)→ Prop) :
    {X : actualProtectedCleanState r α N // Q X.length}≃
      {c : CleanStreamCode r α N // Q (cleanStreamProfile c)}:=
  cleanStreamEquiv.subtypeEquiv (fun X=>by rw [cleanStreamEquiv_profile])

theorem cleanStreamEquiv_jointLengths_apply (Q : (I→ℕ)→ Prop)
    (X : {X : actualProtectedCleanState r α N // Q X.length}) :
    (cleanStreamEquiv_jointLengths Q X).val=cleanStreamEquiv X.val:=rfl

/-- The original exact length fiber is one joint affine constraint. -/
noncomputable def cleanStreamEquiv_fixedLength (l : I→ℕ) :
    {X : actualProtectedCleanState r α N // X.length=l}≃
      {c : CleanStreamCode r α N // cleanStreamProfile c=l}:=
  cleanStreamEquiv_jointLengths (fun L=>L=l)

theorem cleanStreamEquiv_total_length (X : actualProtectedCleanState r α N) :
    (∑b,X.length b)=(∑b,(cleanStreamEquiv X).1.val.length b)+
      2*∑j,((cleanStreamEquiv X).2 j).length:=by
  simp_rw [cleanStreamEquiv_length X]
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  congr 1
  simp_rw [add_mul,Finset.sum_add_distrib]
  simp [Finset.mul_sum,eq_comm,two_mul,Finset.sum_add_distrib]

end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
open FiniteUniformAverage
variable {F R I : Type} [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

theorem cleanStreamEquiv_terminal_length (X : actualProtectedCleanState r α N) (b : I) :
    (cleanStreamEquiv X).1.val.length b=
      cleanCopyBase r α X.length X.raw X.labels b:=by
  have hb:=original_length_eq_incidentMode r α X.length X.raw X.labels b
  rw [incidentMode_eq_full_sum] at hb
  have hc:=cleanStreamEquiv_length X b
  have hs (j : Fin N) : (cleanStreamEquiv X).1.val.source j=X.source j:=
    (cleanStreamEquiv_source X j).symm
  have ht (j : Fin N) : (cleanStreamEquiv X).1.val.target j=X.target j:=
    (cleanStreamEquiv_target X j).symm
  have hu (j : Fin N) : ((cleanStreamEquiv X).2 j).length=X.units j:=
    (cleanStreamEquiv_units X j).symm
  simp_rw [hs,ht,hu] at hc
  change X.length b=cleanCopyBase r α X.length X.raw X.labels b+
    ∑j,((if X.source j=b then 1 else 0)+(if X.target j=b then 1 else 0))*X.units j at hb
  omega

theorem cleanStreamEquiv_terminal_total (X : actualProtectedCleanState r α N) :
    (∑b,(cleanStreamEquiv X).1.val.length b)=Nat.card (DirtyEdge r X.length X.raw)+2*N:=by
  simp_rw [cleanStreamEquiv_terminal_length]
  exact cleanCopyBase_total r α X.length X.raw X.labels

theorem cleanStreamEquiv_dirty_copy (X : actualProtectedCleanState r α N) (b : I) :
    dirtyCopyLength r (cleanStreamEquiv X).1.val.length (cleanStreamEquiv X).1.val.raw b=
      dirtyCopyLength r X.length X.raw b:=by
  have h:=cleanStreamEquiv_terminal_length X b
  have ht:=original_length_eq_incidentMode r α (cleanStreamEquiv X).1.val.length
    (cleanStreamEquiv X).1.val.raw (cleanStreamEquiv X).1.val.labels b
  have hz (j : Fin N) : (cleanStreamEquiv X).1.val.units j=0:=(cleanStreamEquiv X).1.property j
  change (cleanStreamEquiv X).1.val.length b=
    incidentMode ((cleanStreamEquiv X).1.val.source) ((cleanStreamEquiv X).1.val.target)
      (cleanCopyBase r α (cleanStreamEquiv X).1.val.length (cleanStreamEquiv X).1.val.raw
        (cleanStreamEquiv X).1.val.labels) b (fun e=>(cleanStreamEquiv X).1.val.units e) at ht
  simp only [incidentMode,hz,Nat.mul_zero,Finset.sum_const_zero,Nat.add_zero] at ht
  rw [ht] at h
  unfold cleanCopyBase at h
  have hs : (cleanStreamEquiv X).1.val.source=X.source:=
    funext (fun j=>(cleanStreamEquiv_source X j).symm)
  have hh : (cleanStreamEquiv X).1.val.target=X.target:=
    funext (fun j=>(cleanStreamEquiv_target X j).symm)
  change dirtyCopyLength r (cleanStreamEquiv X).1.val.length (cleanStreamEquiv X).1.val.raw b+
      (∑j,incidentMultiplicity (cleanStreamEquiv X).1.val.source (cleanStreamEquiv X).1.val.target b j)=
    dirtyCopyLength r X.length X.raw b+∑j,incidentMultiplicity X.source X.target b j at h
  rw [hs,hh] at h
  omega

end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

/-! Finite original length fibers and exact arbitrary signed-kernel
reindexing through the actual coupled clean-stream codec. No Gaussian
weight factorization or source eligibility is inferred from this reindex. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}

noncomputable def fixedLengthDataEquiv (l : I→ℕ) :
    {X : actualProtectedCleanState r α N // X.length=l}≃
      (ΣP : RawPairing r l,{_E : CleanRunLabels r α l P N // NoSingletonOutsideProtected r α l P}) where
  toFun:=by
    rintro ⟨⟨k,P,E,hrows⟩,hk⟩
    cases hk
    exact ⟨P,E,hrows⟩
  invFun:=fun ⟨P,E,hrows⟩=>⟨⟨l,P,E,hrows⟩,rfl⟩
  left_inv:=by
    rintro ⟨⟨k,P,E,hrows⟩,hk⟩
    cases hk
    rfl
  right_inv:=by
    rintro ⟨P,E,hrows⟩
    rfl

instance fixedLengthState_finite (l : I→ℕ) :
    Finite {X : actualProtectedCleanState r α N // X.length=l}:=
  Finite.of_injective (fixedLengthDataEquiv l) (fixedLengthDataEquiv l).injective

instance fixedLengthStreamCode_finite (l : I→ℕ) :
    Finite {c : CleanStreamCode r α N // cleanStreamProfile c=l}:=
  Finite.of_injective (cleanStreamEquiv_fixedLength l).symm
    (cleanStreamEquiv_fixedLength l).symm.injective

noncomputable local instance (l : I→ℕ) :
    Fintype {X : actualProtectedCleanState r α N // X.length=l}:=Fintype.ofFinite _
noncomputable local instance (l : I→ℕ) :
    Fintype {c : CleanStreamCode r α N // cleanStreamProfile c=l}:=Fintype.ofFinite _

/-- All signed values are reindexed before taking any absolute value. -/
theorem sum_fixedLength_cleanStreams {A : Type*} [AddCommMonoid A]
    (l : I→ℕ) (f : {X : actualProtectedCleanState r α N // X.length=l}→ A) :
    (∑X,f X)=∑c,f ((cleanStreamEquiv_fixedLength l).symm c):=by
  simpa only [Equiv.symm_apply_apply] using
    (cleanStreamEquiv_fixedLength l).sum_comp (fun c=>f ((cleanStreamEquiv_fixedLength l).symm c))

/-- An arbitrary original raw-domain selector stays inside the same sum. -/
theorem sum_fixedLength_filtered_cleanStreams {A : Type*} [AddCommMonoid A]
    (l : I→ℕ) (P : actualProtectedCleanState r α N→ Prop)
    (f : {X : actualProtectedCleanState r α N // X.length=l}→ A) :
    (∑X,if P X.val then f X else 0)=
      ∑c,if P ((cleanStreamEquiv_fixedLength l).symm c).val
        then f ((cleanStreamEquiv_fixedLength l).symm c) else 0:=
  sum_fixedLength_cleanStreams l (fun X=>if P X.val then f X else 0)

end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

end
