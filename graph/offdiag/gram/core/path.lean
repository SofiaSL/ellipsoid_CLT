import graph.finite.surjection_anchors
import graph.offdiag.gram.fresh.sample
import graph.offdiag.gram.clean.sample_leaf_singleton
import graph.offdiag.gram.dirty.support_core

/-!
# Path

This module collects the following parts, each in its own section:

- `path_raw_insertion`: Actual original colored raw pairing for a clean path unit
- `path_boundary`: The actual two-endpoint boundary of a clean sample incidence
- `path_coordinate_kernel`: Actual generated coordinate kernel of a literal clean path unit
- `path_coordinate_supports`: Literal original edge supports of the inserted coordinate classes
-/

/-! ## `path_raw_insertion` -/

section

/-! # Actual original colored raw pairing for a clean path unit

Two new literal edges are inserted at the supplied sorted gaps. Every old
original slot retains its original mate. New slots have edge, old/fresh
endpoint-state and coordinate-port coordinates. Their mate flips the edge,
fixes endpoint-state, and uses the SAME port permutation at both sample
ends. This file constructs the genuine colored pairing and its exact mate
rules; it supplies no generated sample-kernel or core-stability premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramCorePathNewCoordinates := (Fin 2×Fin 2)×Fin 2

noncomputable def gramCorePathSidePerm (s : Fin 2) : Equiv.Perm (Fin 2) :=
  if s=0 then Equiv.refl _ else Equiv.swap 0 1

@[simp] theorem gramCorePathSidePerm_zero (s : Fin 2) : gramCorePathSidePerm s 0=s := by
  fin_cases s <;> simp [gramCorePathSidePerm]

noncomputable def gramCorePathEndpointEquiv (s : Fin 2→ Fin 2) :
    Fin 2×Fin 2≃GramSampleEndpoint 2 where
  toFun z := (z.1,gramCorePathSidePerm (s z.1) z.2)
  invFun z := (z.1,(gramCorePathSidePerm (s z.1)).symm z.2)
  left_inv z := Prod.ext rfl ((gramCorePathSidePerm (s z.1)).symm_apply_apply z.2)
  right_inv z := Prod.ext rfl ((gramCorePathSidePerm (s z.1)).apply_symm_apply z.2)

noncomputable def gramCorePathNewSlotEquiv (s : Fin 2→ Fin 2) :
    GramCorePathNewCoordinates≃GramWickSlot 2 :=
  (Equiv.prodCongr (gramCorePathEndpointEquiv s) (Equiv.refl _)).trans (gramEndpointSlotEquiv 2)

@[simp] theorem gramCorePathNewSlotEquiv_apply (s : Fin 2→ Fin 2) (j t u : Fin 2) :
    gramCorePathNewSlotEquiv s ((j,t),u)=gramEndpointSlot (j,gramCorePathSidePerm (s j) t) u := rfl

noncomputable def gramCorePathNewMate (π : Equiv.Perm (Fin 2))
    (z : GramCorePathNewCoordinates) : GramCorePathNewCoordinates :=
  if z.1.1=0 then ((1,z.1.2),π z.2) else ((0,z.1.2),π.symm z.2)

theorem gramCorePathNewMate_involutive (π : Equiv.Perm (Fin 2)) :
    Function.Involutive (gramCorePathNewMate π) := by
  rintro ⟨⟨j,t⟩,u⟩
  fin_cases j <;> simp [gramCorePathNewMate]

theorem gramCorePathNewMate_ne (π : Equiv.Perm (Fin 2)) (z : GramCorePathNewCoordinates) :
    gramCorePathNewMate π z≠z := by
  intro h
  have he := congrArg (fun x : GramCorePathNewCoordinates => x.1.1) h
  rcases z with ⟨⟨j,t⟩,u⟩
  fin_cases j <;> norm_num [gramCorePathNewMate] at he

noncomputable def gramCorePathNewPerm (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) :
    Equiv.Perm (GramWickSlot 2) :=
  (gramCorePathNewSlotEquiv s).symm.trans
    (((gramCorePathNewMate_involutive π).toPerm _).trans (gramCorePathNewSlotEquiv s))

@[simp] theorem gramCorePathNewPerm_apply (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (z : GramCorePathNewCoordinates) :
    gramCorePathNewPerm s π (gramCorePathNewSlotEquiv s z)=
      gramCorePathNewSlotEquiv s (gramCorePathNewMate π z) := by
  change gramCorePathNewSlotEquiv s
    (gramCorePathNewMate π ((gramCorePathNewSlotEquiv s).symm (gramCorePathNewSlotEquiv s z)))=_
  rw [Equiv.symm_apply_apply]

/-- The fresh two-edge part is an actual colored fixed-point-free Wick
involution, for either original endpoint orientation. -/
noncomputable def gramCorePathNewRawPairing (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) :
    GramRawPairing 2 := by
  refine ⟨gramCorePathNewPerm s π,?_,?_⟩
  · intro x
    obtain ⟨z,rfl⟩ := (gramCorePathNewSlotEquiv s).surjective x
    rw [gramCorePathNewPerm_apply,gramCorePathNewPerm_apply,gramCorePathNewMate_involutive]
  · intro x h
    have he := (gramFreshFactorSlotEquiv 2).symm.injective h
    obtain ⟨z,rfl⟩ := (gramCorePathNewSlotEquiv s).surjective x
    have hz : gramCorePathNewMate π z=z := (gramCorePathNewSlotEquiv s).injective
      (by simpa only [gramCorePathNewPerm_apply] using he)
    exact gramCorePathNewMate_ne π z hz

@[simp] theorem gramCorePathNewRawPairing_apply (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (z : GramCorePathNewCoordinates) :
    (gramCorePathNewRawPairing s π).val (gramCorePathNewSlotEquiv s z)=
      gramCorePathNewSlotEquiv s (gramCorePathNewMate π z) := gramCorePathNewPerm_apply s π z

noncomputable def gramCorePathBaseFactorEquiv {k : ℕ} (L : FiniteDoubleGap.Layout k) :
    GramTraceFactor k⊕GramTraceFactor 2≃GramTraceFactor (k+2) :=
  (Equiv.sumProdDistrib (Fin k) (Fin 2) (Fin 4)).symm.trans
    (Equiv.prodCongr (FiniteDoubleGap.edgeEquiv L) (Equiv.refl _))

noncomputable def gramCorePathSlotEquiv {k : ℕ} (L : FiniteDoubleGap.Layout k) :
    GramWickSlot k⊕GramWickSlot 2≃GramWickSlot (k+2) :=
  (Equiv.sumCongr (gramFreshFactorSlotEquiv k).symm (gramFreshFactorSlotEquiv 2).symm).trans
    ((gramCorePathBaseFactorEquiv L).trans (gramFreshFactorSlotEquiv (k+2)))

noncomputable def gramCorePathOldSlot {k : ℕ} (L : FiniteDoubleGap.Layout k) :
    GramWickSlot k↪GramWickSlot (k+2) :=
  (Function.Embedding.inl).trans (gramCorePathSlotEquiv L).toEmbedding

noncomputable def gramCorePathNewSlot {k : ℕ} (L : FiniteDoubleGap.Layout k) :
    GramWickSlot 2↪GramWickSlot (k+2) :=
  (Function.Embedding.inr).trans (gramCorePathSlotEquiv L).toEmbedding

noncomputable def gramCorePathNewStateSlot {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) : GramCorePathNewCoordinates↪GramWickSlot (k+2) :=
  (gramCorePathNewSlotEquiv s).toEmbedding.trans (gramCorePathNewSlot L)

@[simp] theorem gramCorePathOldSlot_apply {k : ℕ} (L : FiniteDoubleGap.Layout k) (x : GramWickSlot k) :
    gramCorePathOldSlot L x=gramCorePathSlotEquiv L (.inl x) := rfl
@[simp] theorem gramCorePathNewSlot_apply {k : ℕ} (L : FiniteDoubleGap.Layout k) (x : GramWickSlot 2) :
    gramCorePathNewSlot L x=gramCorePathSlotEquiv L (.inr x) := rfl
@[simp] theorem gramCorePathNewStateSlot_apply {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (z : GramCorePathNewCoordinates) :
    gramCorePathNewStateSlot L s z=gramCorePathNewSlot L (gramCorePathNewSlotEquiv s z) := rfl

@[simp] theorem gramCorePathOldSlot_factor {k : ℕ} (L : FiniteDoubleGap.Layout k) (x : GramWickSlot k) :
    (gramCorePathOldSlot L x).1=(FiniteDoubleGap.old L x.1.1,x.1.2) := rfl
@[simp] theorem gramCorePathNewSlot_factor {k : ℕ} (L : FiniteDoubleGap.Layout k) (x : GramWickSlot 2) :
    (gramCorePathNewSlot L x).1=(FiniteDoubleGap.edgeEquiv L (.inr x.1.1),x.1.2) := rfl

noncomputable def gramCorePathInsertedPerm {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k) :
    Equiv.Perm (GramWickSlot (k+2)) :=
  (gramCorePathSlotEquiv L).symm.trans
    ((Equiv.sumCongr P.val (gramCorePathNewRawPairing s π).val).trans (gramCorePathSlotEquiv L))

@[simp] theorem gramCorePathInsertedPerm_old {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k) (x : GramWickSlot k) :
    gramCorePathInsertedPerm L s π P (gramCorePathOldSlot L x)=gramCorePathOldSlot L (P.val x) := by
  simp only [gramCorePathOldSlot_apply,gramCorePathInsertedPerm,Equiv.trans_apply,
    Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl]

@[simp] theorem gramCorePathInsertedPerm_new {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k) (x : GramWickSlot 2) :
    gramCorePathInsertedPerm L s π P (gramCorePathNewSlot L x)=
      gramCorePathNewSlot L ((gramCorePathNewRawPairing s π).val x) := by
  simp only [gramCorePathNewSlot_apply,gramCorePathInsertedPerm,Equiv.trans_apply,
    Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr]

/-- Genuine full original-color raw insertion. Every old original mate is
retained exactly; all eight new slots are accounted for by the slot sum. -/
noncomputable def gramCorePathInsert {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k) : GramRawPairing (k+2) := by
  refine ⟨gramCorePathInsertedPerm L s π P,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := (gramCorePathSlotEquiv L).surjective x
    cases y with
    | inl y =>
      change gramCorePathInsertedPerm L s π P (gramCorePathInsertedPerm L s π P (gramCorePathOldSlot L y))=_
      rw [gramCorePathInsertedPerm_old,gramCorePathInsertedPerm_old,P.property.1]
      rfl
    | inr y =>
      change gramCorePathInsertedPerm L s π P (gramCorePathInsertedPerm L s π P (gramCorePathNewSlot L y))=_
      rw [gramCorePathInsertedPerm_new,gramCorePathInsertedPerm_new,(gramCorePathNewRawPairing s π).property.1]
      rfl
  · intro x h
    have he : gramCorePathInsertedPerm L s π P x=x := by
      apply (gramFreshFactorSlotEquiv (k+2)).symm.injective
      exact h
    obtain ⟨y,rfl⟩ := (gramCorePathSlotEquiv L).surjective x
    cases y with
    | inl y =>
      change gramCorePathInsertedPerm L s π P (gramCorePathOldSlot L y)=gramCorePathOldSlot L y at he
      rw [gramCorePathInsertedPerm_old] at he
      exact P.property.2 y (congrArg (fun z : GramWickSlot k => z.1) ((gramCorePathOldSlot L).injective he))
    | inr y =>
      change gramCorePathInsertedPerm L s π P (gramCorePathNewSlot L y)=gramCorePathNewSlot L y at he
      rw [gramCorePathInsertedPerm_new] at he
      exact (gramCorePathNewRawPairing s π).property.2 y
        (congrArg (fun z : GramWickSlot 2 => z.1) ((gramCorePathNewSlot L).injective he))

@[simp] theorem gramCorePathInsert_old {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k) (x : GramWickSlot k) :
    (gramCorePathInsert L s π P).val (gramCorePathOldSlot L x)=gramCorePathOldSlot L (P.val x) :=
  gramCorePathInsertedPerm_old L s π P x

@[simp] theorem gramCorePathInsert_new_state {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k) (z : GramCorePathNewCoordinates) :
    (gramCorePathInsert L s π P).val (gramCorePathNewStateSlot L s z)=
      gramCorePathNewStateSlot L s (gramCorePathNewMate π z) := by
  change gramCorePathInsertedPerm L s π P (gramCorePathNewSlot L (gramCorePathNewSlotEquiv s z))=_
  rw [gramCorePathInsertedPerm_new,gramCorePathNewRawPairing_apply]
  rfl

/-- Different port permutations have different actual original mates. -/
theorem gramCorePathInsert_port_injective {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (P : GramRawPairing k) :
    Function.Injective (fun π : Equiv.Perm (Fin 2) => gramCorePathInsert L s π P) := by
  intro π σ h
  apply Equiv.ext
  intro u
  have hh := congrArg (fun R : GramRawPairing (k+2) => R.val (gramCorePathNewStateSlot L s ((0,0),u))) h
  rw [gramCorePathInsert_new_state,gramCorePathInsert_new_state] at hh
  have hc := (gramCorePathNewStateSlot L s).injective hh
  have hp := congrArg Prod.snd hc
  change π u=σ u at hp
  exact hp

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_boundary` -/

section

/-! # The actual two-endpoint boundary of a clean sample incidence

The endpoint fiber has cardinality two by the actual clean degree law.
Its canonical order is chronological sample gap first, incoming before
outgoing within one gap. This derives the real double-gap Layout and side
vector; no endpoint cover, sample kernel or core premise is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance corePathBoundaryQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

def gramCorePathSideCode (s : Fin 2) : ℕ := if s=1 then 0 else 1

theorem gramCorePathSideCode_le_one (s : Fin 2) : gramCorePathSideCode s≤1 := by
  fin_cases s <;> decide

theorem gramCorePathSideCode_injective : Function.Injective gramCorePathSideCode := by
  intro s t h
  fin_cases s <;> fin_cases t <;> simp_all [gramCorePathSideCode]

theorem gramCorePathSideCode_lt_iff (s t : Fin 2) :
    gramCorePathSideCode s< gramCorePathSideCode t ↔ s=1 ∧ t=0 := by
  fin_cases s <;> fin_cases t <;> decide

def gramCorePathEndpointKey {k : ℕ} (a : GramSampleEndpoint k) : ℕ :=
  2*(gramSampleEndpointIndex a).val+gramCorePathSideCode a.2

theorem gramSampleEndpoint_eq_of_index_and_side {k : ℕ} (a b : GramSampleEndpoint k)
    (hi : gramSampleEndpointIndex a=gramSampleEndpointIndex b) (hs : a.2=b.2) : a=b := by
  rcases a with ⟨e,s⟩
  rcases b with ⟨f,t⟩
  change s=t at hs
  subst t
  fin_cases s
  · change e=f at hi
    exact Prod.ext hi rfl
  · change nextIndex e=nextIndex f at hi
    exact Prod.ext (traceNextIndex_injective hi) rfl

theorem gramCorePathEndpointKey_injective {k : ℕ} :
    Function.Injective (gramCorePathEndpointKey : GramSampleEndpoint k→ℕ) := by
  intro a b h
  have ha := gramCorePathSideCode_le_one a.2
  have hb := gramCorePathSideCode_le_one b.2
  unfold gramCorePathEndpointKey at h
  have hi : (gramSampleEndpointIndex a).val=(gramSampleEndpointIndex b).val := by omega
  have hs : gramCorePathSideCode a.2=gramCorePathSideCode b.2 := by omega
  exact gramSampleEndpoint_eq_of_index_and_side a b (Fin.ext hi) (gramCorePathSideCode_injective hs)

noncomputable def gramCorePathBoundaryFiber {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) (S : Quotient p.sample) : Finset (GramSampleEndpoint k) :=
  Finset.univ.filter (fun a => a.1∈gramIntrinsicCleanBlockEdges p B ∧ gramSampleEndpointClass p a=S)

theorem gramCorePathBoundaryFiber_card {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) (S : Quotient p.sample)
    (hS : S∈gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)) :
    (gramCorePathBoundaryFiber p B S).card=2 := by
  rw [gramCorePathBoundaryFiber,gramSampleEndpointFiber_card]
  have hp := (mem_gramActiveSamples p _ _).mp hS
  rcases gramIntrinsicCleanBlockEdges_degree_zero_or_two p B S with hz|ht
  · omega
  · exact ht

structure GramCorePathBoundary {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) (S : Quotient p.sample) where
  endpoint : Fin 2↪GramSampleEndpoint k
  member : ∀j,(endpoint j).1∈gramIntrinsicCleanBlockEdges p B ∧ gramSampleEndpointClass p (endpoint j)=S
  cover : ∀a,a.1∈gramIntrinsicCleanBlockEdges p B → gramSampleEndpointClass p a=S → ∃j,endpoint j=a
  ordered : gramCorePathEndpointKey (endpoint 0)< gramCorePathEndpointKey (endpoint 1)

private def boundaryPairEmbedding {k : ℕ} (a b : GramSampleEndpoint k) (hab : a≠b) :
    Fin 2↪GramSampleEndpoint k where
  toFun j := if j=0 then a else b
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hab h)
    · exact False.elim (hab h.symm)
    · rfl

private noncomputable def boundaryOfOrderedPair {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) (S : Quotient p.sample)
    (a b : GramSampleEndpoint k) (hab : a≠b)
    (hF : gramCorePathBoundaryFiber p B S={a,b})
    (hlt : gramCorePathEndpointKey a< gramCorePathEndpointKey b) : GramCorePathBoundary p B S where
  endpoint := boundaryPairEmbedding a b hab
  member j := by
    have hj : boundaryPairEmbedding a b hab j∈gramCorePathBoundaryFiber p B S := by
      rw [hF]
      fin_cases j
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (Finset.mem_filter.mp hj).2
  cover x hx hs := by
    have hm : x∈gramCorePathBoundaryFiber p B S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,hs⟩
    rw [hF] at hm
    rcases Finset.mem_insert.mp hm with h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,(Finset.mem_singleton.mp h).symm⟩
  ordered := hlt

theorem gramCorePathBoundary_nonempty {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) (S : Quotient p.sample)
    (hS : S∈gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)) :
    Nonempty (GramCorePathBoundary p B S) := by
  obtain ⟨a,b,hab,hF⟩ := Finset.card_eq_two.mp (gramCorePathBoundaryFiber_card p B S hS)
  have hne : gramCorePathEndpointKey a≠gramCorePathEndpointKey b :=
    fun h => hab (gramCorePathEndpointKey_injective h)
  by_cases hlt : gramCorePathEndpointKey a< gramCorePathEndpointKey b
  · exact ⟨boundaryOfOrderedPair p B S a b hab hF hlt⟩
  · have hgt : gramCorePathEndpointKey b< gramCorePathEndpointKey a := by omega
    exact ⟨boundaryOfOrderedPair p B S b a hab.symm (by simpa only [Finset.pair_comm] using hF) hgt⟩

noncomputable def gramCorePathBoundaryOfIncidence {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) (S : Quotient p.sample)
    (hS : S∈gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)) : GramCorePathBoundary p B S :=
  Classical.choice (gramCorePathBoundary_nonempty p B S hS)

namespace GramCorePathBoundary
variable {k : ℕ} {p : GramWickPattern k} {B : GramIntrinsicCleanBlocks p} {S : Quotient p.sample}

theorem key_zero_le (A : GramCorePathBoundary p B S) (a : GramSampleEndpoint k)
    (he : a.1∈gramIntrinsicCleanBlockEdges p B) (hs : gramSampleEndpointClass p a=S) :
    gramCorePathEndpointKey (A.endpoint 0)≤ gramCorePathEndpointKey a := by
  obtain ⟨j,hj⟩ := A.cover a he hs
  fin_cases j
  · rw [←hj]
    exact le_rfl
  · rw [←hj]
    exact A.ordered.le

theorem endpoint_unique (A D : GramCorePathBoundary p B S) : A.endpoint=D.endpoint := by
  have h0 : A.endpoint 0=D.endpoint 0 := gramCorePathEndpointKey_injective (le_antisymm
    (A.key_zero_le _ (D.member 0).1 (D.member 0).2)
    (D.key_zero_le _ (A.member 0).1 (A.member 0).2))
  apply Function.Embedding.ext
  intro j
  fin_cases j
  · exact h0
  · obtain ⟨t,ht⟩ := D.cover (A.endpoint 1) (A.member 1).1 (A.member 1).2
    fin_cases t
    · have hh : (0 : Fin 2)=1 := A.endpoint.injective (h0.trans ht)
      norm_num at hh
    · exact ht.symm

/-- The sorted actual boundary is unique; the choice above is not extra
interface data and cannot change under another proof of the same fiber. -/
theorem unique (A D : GramCorePathBoundary p B S) : A=D := by
  have he := A.endpoint_unique D
  cases A
  cases D
  cases he
  rfl

def layout (A : GramCorePathBoundary p B S) : FiniteDoubleGap.Layout k where
  leftGap := gramSampleEndpointIndex (A.endpoint 0)
  rightGap := gramSampleEndpointIndex (A.endpoint 1)
  ordered := by
    have ho := A.ordered
    have h0 := gramCorePathSideCode_le_one (A.endpoint 0).2
    have h1 := gramCorePathSideCode_le_one (A.endpoint 1).2
    unfold gramCorePathEndpointKey at ho
    change (gramSampleEndpointIndex (A.endpoint 0)).val≤(gramSampleEndpointIndex (A.endpoint 1)).val
    omega

def side (A : GramCorePathBoundary p B S) (j : Fin 2) : Fin 2 := (A.endpoint j).2

theorem equal_gap_sides (A : GramCorePathBoundary p B S)
    (he : A.layout.leftGap=A.layout.rightGap) : A.side 0=1 ∧ A.side 1=0 := by
  have hi : (gramSampleEndpointIndex (A.endpoint 0)).val=(gramSampleEndpointIndex (A.endpoint 1)).val :=
    congrArg (fun j : Fin k => j.val) he
  have ho := A.ordered
  unfold gramCorePathEndpointKey at ho
  have hc : gramCorePathSideCode (A.side 0)< gramCorePathSideCode (A.side 1) := by
    change gramCorePathSideCode (A.endpoint 0).2< gramCorePathSideCode (A.endpoint 1).2
    omega
  exact (gramCorePathSideCode_lt_iff _ _).mp hc

/-- Actual original mates cross the two boundary occurrences. This is
proved from true clean support and sample preservation, not supplied as a
slot-closure or connectivity interface. -/
theorem mate_endpoint (A : GramCorePathBoundary p B S) (W : GramPatternPairing p)
    (j u : Fin 2) :
    gramSlotEndpoint (W.val.val (gramEndpointSlot (A.endpoint j) u))=
      A.endpoint (if j=0 then 1 else 0) := by
  have he := gramIntrinsicCleanBlockEdges_mate_mem p W B (gramEndpointSlot (A.endpoint j) u)
    (by simpa only [gramEndpointSlot_edge] using (A.member j).1)
  have hs : gramSampleEndpointClass p
      (gramSlotEndpoint (W.val.val (gramEndpointSlot (A.endpoint j) u)))=S := by
    rw [gramSlotEndpoint_sample_class]
    have hh := congrArg Prod.fst (W.property (gramEndpointSlot (A.endpoint j) u))
    change Quotient.mk p.sample (gramFactorSample (W.val.val (gramEndpointSlot (A.endpoint j) u)).1)=
      Quotient.mk p.sample (gramFactorSample (gramEndpointSlot (A.endpoint j) u).1) at hh
    rw [gramEndpointSlot_sample_class] at hh
    exact hh.trans (A.member j).2
  obtain ⟨t,ht⟩ := A.cover _ he hs
  fin_cases j <;> fin_cases t
  · exact False.elim (gram_same_endpoint_mate_impossible p W (A.endpoint 0) u ht.symm)
  · exact ht.symm
  · exact ht.symm
  · exact False.elim (gram_same_endpoint_mate_impossible p W (A.endpoint 1) u ht.symm)

end GramCorePathBoundary
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_coordinate_kernel` -/

section

/-! # Actual generated coordinate kernel of a literal clean path unit

All original coordinate relations are transported through the old edge map.
The eight new original slots generate exactly two fresh coordinate classes;
the same two-port permutation at both endpoint states supplies their relation.
This statement is independent of any sample boundary or core hypothesis.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramCorePathCoordinateEquiv {k : ℕ} (L : FiniteDoubleGap.Layout k) :
    GramCoordinateOccurrence k⊕GramCoordinateOccurrence 2≃GramCoordinateOccurrence (k+2) :=
  (Equiv.sumProdDistrib (Fin k) (Fin 2) (Fin 2)).symm.trans
    (Equiv.prodCongr (FiniteDoubleGap.edgeEquiv L) (Equiv.refl _))

def gramCorePathOldCoordinate {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (c : GramCoordinateOccurrence k) : GramCoordinateOccurrence (k+2) :=
  (FiniteDoubleGap.old L c.1,c.2)

noncomputable def gramCorePathNewCoordinate {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (c : GramCoordinateOccurrence 2) : GramCoordinateOccurrence (k+2) :=
  (FiniteDoubleGap.edgeEquiv L (.inr c.1),c.2)

@[simp] theorem gramCorePathCoordinateEquiv_old {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (c : GramCoordinateOccurrence k) :
    gramCorePathCoordinateEquiv L (.inl c)=gramCorePathOldCoordinate L c := rfl
@[simp] theorem gramCorePathCoordinateEquiv_new {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (c : GramCoordinateOccurrence 2) :
    gramCorePathCoordinateEquiv L (.inr c)=gramCorePathNewCoordinate L c := rfl

def gramCorePathNewCoordinateLabel (π : Equiv.Perm (Fin 2)) (c : GramCoordinateOccurrence 2) :
    Fin 2 := if c.1=0 then c.2 else π.symm c.2

noncomputable def gramCorePathCoordinateLabel {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k) (c : GramCoordinateOccurrence (k+2)) :
    Quotient (gramCoordinateSetoid P)⊕Fin 2 :=
  match (gramCorePathCoordinateEquiv L).symm c with
  | .inl a => .inl (Quotient.mk _ a)
  | .inr a => .inr (gramCorePathNewCoordinateLabel π a)

@[simp] theorem gramCorePathCoordinateLabel_old {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k) (c : GramCoordinateOccurrence k) :
    gramCorePathCoordinateLabel L π P (gramCorePathOldCoordinate L c)=.inl (Quotient.mk _ c) := by
  change (match (gramCorePathCoordinateEquiv L).symm
    (gramCorePathCoordinateEquiv L (.inl c)) with
    | .inl a => Sum.inl (Quotient.mk (gramCoordinateSetoid P) a)
    | .inr a => Sum.inr (gramCorePathNewCoordinateLabel π a))=_
  rw [Equiv.symm_apply_apply]

@[simp] theorem gramCorePathCoordinateLabel_new {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k) (c : GramCoordinateOccurrence 2) :
    gramCorePathCoordinateLabel L π P (gramCorePathNewCoordinate L c)=
      .inr (gramCorePathNewCoordinateLabel π c) := by
  change (match (gramCorePathCoordinateEquiv L).symm
    (gramCorePathCoordinateEquiv L (.inr c)) with
    | .inl a => Sum.inl (Quotient.mk (gramCoordinateSetoid P) a)
    | .inr a => Sum.inr (gramCorePathNewCoordinateLabel π a))=_
  rw [Equiv.symm_apply_apply]

@[simp] theorem gramCorePathOldSlot_coordinate {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (x : GramWickSlot k) :
    gramFactorCoordinate (gramCorePathOldSlot L x).1=
      gramCorePathOldCoordinate L (gramFactorCoordinate x.1) := by
  rw [gramCorePathOldSlot_factor]
  rfl

@[simp] theorem gramCorePathNewSlot_coordinate {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (x : GramWickSlot 2) :
    gramFactorCoordinate (gramCorePathNewSlot L x).1=
      gramCorePathNewCoordinate L (gramFactorCoordinate x.1) := by
  rw [gramCorePathNewSlot_factor]
  rfl

@[simp] theorem gramCorePathNewStateSlot_coordinate {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (z : GramCorePathNewCoordinates) :
    gramFactorCoordinate (gramCorePathNewStateSlot L s z).1=
      gramCorePathNewCoordinate L (z.1.1,z.2) := by
  rcases z with ⟨⟨j,t⟩,u⟩
  simp only [gramCorePathNewStateSlot_apply,gramCorePathNewSlot_coordinate,
    gramCorePathNewSlotEquiv_apply,gramEndpointSlot_coordinate]

private theorem corePath_new_coordinateLabel_mate (π : Equiv.Perm (Fin 2))
    (z : GramCorePathNewCoordinates) :
    gramCorePathNewCoordinateLabel π ((gramCorePathNewMate π z).1.1,(gramCorePathNewMate π z).2)=
      gramCorePathNewCoordinateLabel π (z.1.1,z.2) := by
  rcases z with ⟨⟨j,t⟩,u⟩
  fin_cases j <;> simp [gramCorePathNewCoordinateLabel,gramCorePathNewMate]

theorem gramCorePathCoordinateSetoid_le_label_kernel {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k) :
    gramCoordinateSetoid (gramCorePathInsert L s π P)≤ Setoid.ker (gramCorePathCoordinateLabel L π P) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x =>
    obtain ⟨y,rfl⟩ := (gramCorePathSlotEquiv L).surjective x
    cases y with
    | inl y =>
      change gramCorePathCoordinateLabel L π P
        (gramFactorCoordinate ((gramCorePathInsert L s π P).val (gramCorePathOldSlot L y)).1)=
        gramCorePathCoordinateLabel L π P (gramFactorCoordinate (gramCorePathOldSlot L y).1)
      rw [gramCorePathInsert_old,gramCorePathOldSlot_coordinate,gramCorePathOldSlot_coordinate,
        gramCorePathCoordinateLabel_old,gramCorePathCoordinateLabel_old]
      exact congrArg Sum.inl (Quotient.sound (Relation.EqvGen.rel _ _ (GramCoordinateStep.mate y)))
    | inr y =>
      obtain ⟨z,rfl⟩ := (gramCorePathNewSlotEquiv s).surjective y
      change gramCorePathCoordinateLabel L π P
        (gramFactorCoordinate ((gramCorePathInsert L s π P).val (gramCorePathNewStateSlot L s z)).1)=
        gramCorePathCoordinateLabel L π P (gramFactorCoordinate (gramCorePathNewStateSlot L s z).1)
      rw [gramCorePathInsert_new_state,gramCorePathNewStateSlot_coordinate,
        gramCorePathNewStateSlot_coordinate,gramCorePathCoordinateLabel_new,gramCorePathCoordinateLabel_new]
      exact congrArg Sum.inr (corePath_new_coordinateLabel_mate π z)

theorem gramCorePathCoordinateSetoid_old_lift {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k) :
    gramCoordinateSetoid P≤ Setoid.comap (gramCorePathOldCoordinate L)
      (gramCoordinateSetoid (gramCorePathInsert L s π P)) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x =>
    have hg := Relation.EqvGen.rel _ _ (GramCoordinateStep.mate
      (P := gramCorePathInsert L s π P) (gramCorePathOldSlot L x))
    change (gramCoordinateSetoid (gramCorePathInsert L s π P)).r
      (gramFactorCoordinate ((gramCorePathInsert L s π P).val (gramCorePathOldSlot L x)).1)
      (gramFactorCoordinate (gramCorePathOldSlot L x).1) at hg
    rw [gramCorePathInsert_old,gramCorePathOldSlot_coordinate,gramCorePathOldSlot_coordinate] at hg
    exact hg

theorem gramCorePathCoordinateSetoid_new_pair {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k) (u : Fin 2) :
    (gramCoordinateSetoid (gramCorePathInsert L s π P)).r
      (gramCorePathNewCoordinate L (1,π u)) (gramCorePathNewCoordinate L (0,u)) := by
  have hg := Relation.EqvGen.rel _ _ (GramCoordinateStep.mate
    (P := gramCorePathInsert L s π P) (gramCorePathNewStateSlot L s ((0,0),u)))
  change (gramCoordinateSetoid (gramCorePathInsert L s π P)).r
    (gramFactorCoordinate ((gramCorePathInsert L s π P).val
      (gramCorePathNewStateSlot L s ((0,0),u))).1)
    (gramFactorCoordinate (gramCorePathNewStateSlot L s ((0,0),u)).1) at hg
  rw [gramCorePathInsert_new_state,gramCorePathNewStateSlot_coordinate,
    gramCorePathNewStateSlot_coordinate] at hg
  simpa only [gramCorePathNewMate,ite_true] using hg

theorem gramCorePathCoordinateSetoid_new_normalize {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k)
    (c : GramCoordinateOccurrence 2) :
    (gramCoordinateSetoid (gramCorePathInsert L s π P)).r (gramCorePathNewCoordinate L c)
      (gramCorePathNewCoordinate L (0,gramCorePathNewCoordinateLabel π c)) := by
  rcases c with ⟨j,u⟩
  fin_cases j
  · exact (gramCoordinateSetoid _).refl _
  · change (gramCoordinateSetoid (gramCorePathInsert L s π P)).r
      (gramCorePathNewCoordinate L (1,u)) (gramCorePathNewCoordinate L (0,π.symm u))
    simpa only [Equiv.apply_symm_apply] using gramCorePathCoordinateSetoid_new_pair L s π P (π.symm u)

noncomputable def gramCorePathCoordinateQuotientMap {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k) :
    Quotient (gramCoordinateSetoid (gramCorePathInsert L s π P))→ Quotient (gramCoordinateSetoid P)⊕Fin 2 :=
  Quotient.lift (gramCorePathCoordinateLabel L π P)
    (fun _ _ h => gramCorePathCoordinateSetoid_le_label_kernel L s π P h)

noncomputable def gramCorePathCoordinateOldClassMap {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k) :
    Quotient (gramCoordinateSetoid P)→ Quotient (gramCoordinateSetoid (gramCorePathInsert L s π P)) :=
  Quotient.lift (fun c => Quotient.mk _ (gramCorePathOldCoordinate L c))
    (fun _ _ h => Quotient.sound (gramCorePathCoordinateSetoid_old_lift L s π P h))

noncomputable def gramCorePathCoordinateQuotientInverse {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k) :
    Quotient (gramCoordinateSetoid P)⊕Fin 2→ Quotient (gramCoordinateSetoid (gramCorePathInsert L s π P)) :=
  Sum.elim (gramCorePathCoordinateOldClassMap L s π P)
    (fun u => Quotient.mk _ (gramCorePathNewCoordinate L (0,u)))

noncomputable def gramCorePathCoordinateQuotientEquiv {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k) :
    Quotient (gramCoordinateSetoid (gramCorePathInsert L s π P))≃Quotient (gramCoordinateSetoid P)⊕Fin 2 where
  toFun := gramCorePathCoordinateQuotientMap L s π P
  invFun := gramCorePathCoordinateQuotientInverse L s π P
  left_inv C := by
    induction C using Quotient.inductionOn with
    | h c =>
      obtain ⟨c,rfl⟩ := (gramCorePathCoordinateEquiv L).surjective c
      cases c with
      | inl c =>
        change gramCorePathCoordinateQuotientInverse L s π P
          (gramCorePathCoordinateLabel L π P (gramCorePathOldCoordinate L c))=_
        rw [gramCorePathCoordinateLabel_old]
        rfl
      | inr c =>
        change gramCorePathCoordinateQuotientInverse L s π P
          (gramCorePathCoordinateLabel L π P (gramCorePathNewCoordinate L c))=_
        rw [gramCorePathCoordinateLabel_new]
        exact Quotient.sound (gramCorePathCoordinateSetoid_new_normalize L s π P c).symm
  right_inv C := by
    cases C with
    | inl C =>
      induction C using Quotient.inductionOn with
      | h c => exact gramCorePathCoordinateLabel_old L π P c
    | inr u =>
      change gramCorePathCoordinateLabel L π P (gramCorePathNewCoordinate L (0,u))=.inr u
      rw [gramCorePathCoordinateLabel_new]
      rfl

@[simp] theorem gramCorePathCoordinateQuotientEquiv_mk {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k)
    (c : GramCoordinateOccurrence (k+2)) :
    gramCorePathCoordinateQuotientEquiv L s π P (Quotient.mk _ c)=gramCorePathCoordinateLabel L π P c := rfl

@[simp] theorem gramCorePathCoordinateQuotientEquiv_old {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k)
    (c : GramCoordinateOccurrence k) :
    gramCorePathCoordinateQuotientEquiv L s π P (Quotient.mk _ (gramCorePathOldCoordinate L c))=
      .inl (Quotient.mk _ c) := gramCorePathCoordinateLabel_old L π P c

@[simp] theorem gramCorePathCoordinateQuotientEquiv_new {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k)
    (c : GramCoordinateOccurrence 2) :
    gramCorePathCoordinateQuotientEquiv L s π P (Quotient.mk _ (gramCorePathNewCoordinate L c))=
      .inr (gramCorePathNewCoordinateLabel π c) := gramCorePathCoordinateLabel_new L π P c

theorem gramCorePathCoordinateClasses_card {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k) :
    Nat.card (Quotient (gramCoordinateSetoid (gramCorePathInsert L s π P)))=
      Nat.card (Quotient (gramCoordinateSetoid P))+2 := by
  rw [Nat.card_congr (gramCorePathCoordinateQuotientEquiv L s π P),Nat.card_sum,Nat.card_fin]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `path_coordinate_supports` -/

section

/-! # Literal original edge supports of the inserted coordinate classes

These predicates use the generated quotient directly, so no generated
sample pattern or supplied intrinsic block is an input. They can be applied
to the actual minimum by unfolding its coordinate field.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem gramCorePathCoordinate_old_class_occurs_iff {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k)
    (C : Quotient (gramCoordinateSetoid P)) (e : Fin (k+2)) :
    (∃ u : Fin 2,Quotient.mk (gramCoordinateSetoid (gramCorePathInsert L s π P)) (e,u)=
      (gramCorePathCoordinateQuotientEquiv L s π P).symm (.inl C)) ↔
    ∃ a : Fin k,FiniteDoubleGap.old L a=e ∧
      ∃ u : Fin 2,Quotient.mk (gramCoordinateSetoid P) (a,u)=C := by
  let E := gramCorePathCoordinateQuotientEquiv L s π P
  constructor
  · rintro ⟨u,hu⟩
    have hh := congrArg E hu
    rw [E.apply_symm_apply] at hh
    obtain ⟨a,rfl⟩ := (FiniteDoubleGap.edgeEquiv L).surjective e
    cases a with
    | inl a =>
      change E (Quotient.mk _ (gramCorePathOldCoordinate L (a,u)))=.inl C at hh
      rw [gramCorePathCoordinateQuotientEquiv_old] at hh
      exact ⟨a,rfl,u,Sum.inl.inj hh⟩
    | inr j =>
      change E (Quotient.mk _ (gramCorePathNewCoordinate L (j,u)))=.inl C at hh
      rw [gramCorePathCoordinateQuotientEquiv_new] at hh
      cases hh
  · rintro ⟨a,ha,u,hu⟩
    subst e
    refine ⟨u,E.injective ?_⟩
    change E (Quotient.mk _ (gramCorePathOldCoordinate L (a,u)))=E (E.symm (.inl C))
    rw [E.apply_symm_apply,gramCorePathCoordinateQuotientEquiv_old,hu]

theorem gramCorePathCoordinate_new_class_occurs_iff {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k)
    (u : Fin 2) (e : Fin (k+2)) :
    (∃ v : Fin 2,Quotient.mk (gramCoordinateSetoid (gramCorePathInsert L s π P)) (e,v)=
      (gramCorePathCoordinateQuotientEquiv L s π P).symm (.inr u)) ↔
      e=FiniteDoubleGap.left L ∨e=FiniteDoubleGap.right L := by
  let E := gramCorePathCoordinateQuotientEquiv L s π P
  constructor
  · rintro ⟨v,hv⟩
    have hh := congrArg E hv
    rw [E.apply_symm_apply] at hh
    obtain ⟨a,rfl⟩ := (FiniteDoubleGap.edgeEquiv L).surjective e
    cases a with
    | inl a =>
      change E (Quotient.mk _ (gramCorePathOldCoordinate L (a,v)))=.inr u at hh
      rw [gramCorePathCoordinateQuotientEquiv_old] at hh
      cases hh
    | inr j =>
      fin_cases j
      · exact Or.inl (FiniteDoubleGap.edgeEquiv_left L)
      · exact Or.inr (FiniteDoubleGap.edgeEquiv_right L)
  · rintro (he|he)
    · subst e
      refine ⟨u,E.injective ?_⟩
      change E (Quotient.mk _ (gramCorePathNewCoordinate L (0,u)))=E (E.symm (.inr u))
      rw [E.apply_symm_apply,gramCorePathCoordinateQuotientEquiv_new]
      rfl
    · subst e
      refine ⟨π u,E.injective ?_⟩
      change E (Quotient.mk _ (gramCorePathNewCoordinate L (1,π u)))=E (E.symm (.inr u))
      rw [E.apply_symm_apply,gramCorePathCoordinateQuotientEquiv_new]
      simp only [gramCorePathNewCoordinateLabel,show (1 : Fin 2)≠0 from by decide,
        ite_false,Equiv.symm_apply_apply]

theorem gramCorePathCoordinate_old_support {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k)
    (C : Quotient (gramCoordinateSetoid P)) :
    (Finset.univ.filter (fun e : Fin (k+2) => ∃ u : Fin 2,
      Quotient.mk (gramCoordinateSetoid (gramCorePathInsert L s π P)) (e,u)=
        (gramCorePathCoordinateQuotientEquiv L s π P).symm (.inl C)))=
    (Finset.univ.filter (fun e : Fin k => ∃ u : Fin 2,
      Quotient.mk (gramCoordinateSetoid P) (e,u)=C)).image (FiniteDoubleGap.old L) := by
  classical
  ext e
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,
    gramCorePathCoordinate_old_class_occurs_iff,Finset.mem_image]
  constructor
  · rintro ⟨a,ha,hu⟩
    exact ⟨a,hu,ha⟩
  · rintro ⟨a,hu,ha⟩
    exact ⟨a,ha,hu⟩

theorem gramCorePathCoordinate_new_support {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k) (u : Fin 2) :
    (Finset.univ.filter (fun e : Fin (k+2) => ∃ v : Fin 2,
      Quotient.mk (gramCoordinateSetoid (gramCorePathInsert L s π P)) (e,v)=
        (gramCorePathCoordinateQuotientEquiv L s π P).symm (.inr u)))=
      {FiniteDoubleGap.left L,FiniteDoubleGap.right L} := by
  classical
  ext e
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,
    gramCorePathCoordinate_new_class_occurs_iff,Finset.mem_insert,Finset.mem_singleton]

end EllipsoidFitting.Graph.CompressedLiftGram

end
