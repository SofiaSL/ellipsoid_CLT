import graph.offdiag.gram.canonical.clean_port_insert
import graph.offdiag.gram.core.path_tagged_ports
import graph.offdiag.gram.physical_boundary_mates

/-!
# Root counterpart

This module collects the following parts, each in its own section:

- `boundary_selected_root`: Recovering the selected clean boundary from a genuine root port
- `root_counterpart`: The actual retained edge selected by a clean root tag
-/

/-! ## `boundary_selected_root` -/

section

/-! # Recovering the selected clean boundary from a genuine root port

A sample attachment moves onto the new unit, whereas a block attachment
keeps a retained endpoint in the actual fresh sample class. Either literal
test forces membership in the computed old boundary. Both selected old
ports give the same canonical raw insertion; no extra boundary address is
introduced. These are local recovery statements, not a global strip codec.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance selectedRootQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _

/-- The new-edge branch of the attachment-dependent port map can only
come from one of the two real selected old endpoints. -/
theorem gramCorePathPortImage_selected_of_new_edge {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
    (S : Quotient (gramMinimalPattern W).sample)
    (A : GramCorePathBoundary (gramMinimalPattern W) B S)
    (π : Equiv.Perm (Fin 2))
    (u : GramIntrinsicDamagedVertex (gramMinimalPattern W)) (a : GramSampleEndpoint k)
    (ha : (gramCorePathPortImage p W B S A π u a).1 ∈
      ({FiniteDoubleGap.left A.layout,FiniteDoubleGap.right A.layout} : Finset _)) :
    A.Selected a := by
  by_contra hs
  have hn : ¬(u = .inl S ∧ A.Selected a) := fun h => hs h.2
  rw [gramCorePathPortImage_unselected p W B S A π u a hn] at ha
  change FiniteDoubleGap.old A.layout a.1 ∈
    ({FiniteDoubleGap.left A.layout,FiniteDoubleGap.right A.layout} : Finset _) at ha
  rcases Finset.mem_insert.mp ha with h|h
  · exact FiniteDoubleGap.old_ne_left A.layout a.1 h
  · exact FiniteDoubleGap.old_ne_right A.layout a.1 (Finset.mem_singleton.mp h)

namespace GramSafeUnitErasure
variable {k : ℕ} (L : FiniteDoubleGap.Layout k) (p : GramWickPattern (k+2))
  (W : GramPatternPairing p) (hmin : gramMinimalPattern W = p)
  (B N : GramIntrinsicCleanBlocks p) (hne : B ≠ N) (X : Quotient p.sample)
  (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X) =
    {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
  (hN : gramIntrinsicCleanBlockEdges p N = {FiniteDoubleGap.left L,FiniteDoubleGap.right L})
  (A : GramCorePathBoundary p N X)
  (hroot : retainedSample L p W hmin B N hne X hneighbors hN A ∉
    gramActiveSamples p (gramIntrinsicCleanBlockEdges p B))

local notation "D" => oldBoundary L p W hmin B N hne X hneighbors hN A hroot
local notation "Q" => gramCorePathRestrictedOldEnvelope L p
local notation "V" => gramCorePathRestrictedOldEnvelopePairing L p W N hN
local notation "OB" => oldBlock L p W hmin B N hne X hneighbors hN A hroot
local notation "OS" => GramMateEndpointPair.sampleClass
  (retainedPair L p W hmin B N hne X hneighbors hN A)

/-- Freshness of a retained original endpoint is equivalent to actual
membership in the computed selected old boundary. -/
theorem oldBoundary_selected_iff_old_endpoint_fresh (a : GramSampleEndpoint k) :
    (D).Selected a ↔ gramSampleEndpointClass p (gramCorePathOldEndpoint L a) = X := by
  have hsel : (D).Selected a ↔
      (retainedPair L p W hmin B N hne X hneighbors hN A).Selected a := Iff.rfl
  rw [hsel]
  constructor
  · intro ha
    have he := old_endpoint_sample L p W hmin B N hne X hneighbors hN A a
    rw [ite_eq_left ha,freshSample_eq] at he
    exact he
  · intro hx
    by_contra hn
    let E := sampleEquiv L p W hmin B N hne X hneighbors hN A
    have hE : E X = Sum.inr () :=
      (congrArg E (freshSample_eq L p W hmin B N hne X hneighbors hN A)).symm.trans
        (E.apply_symm_apply _)
    have he := sampleEquiv_old_endpoint L p W hmin B N hne X hneighbors hN A a
    rw [ite_eq_right hn] at he
    have hh := he.symm.trans ((congrArg E hx).trans hE)
    cases hh

/-- The root sample's new-unit port forces selection before any core
or attachment equivalence is used. -/
theorem oldBoundary_selected_of_image_unit
    (u : GramIntrinsicDamagedVertex (gramMinimalPattern V)) (a : GramSampleEndpoint k)
    (ha : (gramCorePathPortImage Q V OB OS D
      (gramCorePathFreshPermutation L p W N hN X A) u a).1 ∈ gramIntrinsicCleanBlockEdges p N) :
    (D).Selected a := by
  apply gramCorePathPortImage_selected_of_new_edge Q V OB OS D
    (gramCorePathFreshPermutation L p W N hN X A) u a
  have hD : @GramCorePathBoundary.layout k (gramMinimalPattern V) OB OS D = L :=
    oldBoundary_layout L p W hmin B N hne X hneighbors hN A hroot
  have hset : ({FiniteDoubleGap.left (D).layout,FiniteDoubleGap.right (D).layout} : Finset _) =
      {FiniteDoubleGap.left L,FiniteDoubleGap.right L} :=
    congrArg (fun K : FiniteDoubleGap.Layout k =>
      ({FiniteDoubleGap.left K,FiniteDoubleGap.right K} : Finset _)) hD
  exact hset.symm ▸ (hN ▸ ha)

/-- The block-root branch keeps its old endpoint, which lies in the
erased fresh sample exactly for a selected endpoint. -/
theorem oldBoundary_selected_of_image_fresh
    (u : GramIntrinsicDamagedVertex (gramMinimalPattern V)) (a : GramSampleEndpoint k)
    (ha : gramSampleEndpointClass p (gramCorePathPortImage Q V OB OS D
      (gramCorePathFreshPermutation L p W N hN X A) u a) = X) :
    (D).Selected a := by
  by_contra hs
  have hn : ¬(u = .inl OS ∧ (D).Selected a) := fun h => hs h.2
  rw [gramCorePathPortImage_unselected Q V OB OS D
    (gramCorePathFreshPermutation L p W N hN X A) u a hn] at ha
  have hD : @GramCorePathBoundary.layout k (gramMinimalPattern V) OB OS D = L :=
    oldBoundary_layout L p W hmin B N hne X hneighbors hN A hroot
  have he := congrArg (fun K : FiniteDoubleGap.Layout k => gramCorePathOldEndpoint K a) hD
  have hf : gramSampleEndpointClass p (gramCorePathOldEndpoint L a) = X :=
    (congrArg (gramSampleEndpointClass p) he).symm.trans ha
  exact hs ((oldBoundary_selected_iff_old_endpoint_fresh
    L p W hmin B N hne X hneighbors hN A hroot a).mpr hf)

/-- An actual selected endpoint supplies its retained clean incidence;
it is not a separately selected global or local address. -/
noncomputable def selectedPort (a : GramSampleEndpoint k) (ha : (D).Selected a) :
    GramCleanIncidencePort (gramMinimalPattern V) :=
  ⟨a,by
    obtain ⟨j,hj⟩ := ha
    exact Finset.mem_biUnion.mpr ⟨OB,Finset.mem_univ _,hj ▸ ((D).member j).1⟩⟩

include L p W hmin B N hne X hneighbors hN A hroot in
/-- Both actual boundary ports compute the same independent primitive
and reconstruct the original raw word with its true Fin2 orientation. -/
theorem raw_forward_selected (a : GramSampleEndpoint k) (ha : (D).Selected a) :
    W.val = gramCanonicalCleanPortInsert Q V
      (selectedPort L p W hmin B N hne X hneighbors hN A hroot a ha)
      (gramCorePathFreshPermutation L p W N hN X A) := by
  obtain ⟨j,hj⟩ := ha
  have he : a.1 ∈ gramIntrinsicCleanBlockEdges (gramMinimalPattern V) OB :=
    hj ▸ ((D).member j).1
  have hs : gramSampleEndpointClass (gramMinimalPattern V) a = OS :=
    hj ▸ ((D).member j).2
  have h := gramCanonicalCleanPortInsert_eq_boundary Q V
    (selectedPort L p W hmin B N hne X hneighbors hN A hroot a ⟨j,hj⟩)
    OB OS D he hs (gramCorePathFreshPermutation L p W N hN X A)
  exact (raw_forward L p W hmin B N hne X hneighbors hN A hroot).trans h.symm

end GramSafeUnitErasure
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `root_counterpart` -/

section

/-! # The actual retained edge selected by a clean root tag

The sample-root tag on the new unit determines an old endpoint by taking
the other end of its literal edge and then the chronological opposite.
The block-root tag retains its own endpoint. These formulas fix the
cyclic chart's retained edge without an independent address.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- The other sample endpoint of the SAME original Gram edge. This is
different from the chronological opposite endpoint at one sample. -/
noncomputable def gramCleanRootOtherEnd {k : ℕ} (a : GramSampleEndpoint k) :
    GramSampleEndpoint k := (a.1,gramCorePathSidePerm a.2 1)

/-- The other literal edge end commutes with every edge reindexing. -/
theorem gramCleanRootOtherEnd_cyclic {k : ℕ} (e : Equiv.Perm (Fin k))
    (a : GramSampleEndpoint k) :
    gramSampleEndpointCyclicEquiv e (gramCleanRootOtherEnd a) =
      gramCleanRootOtherEnd (gramSampleEndpointCyclicEquiv e a) := rfl

/-- The chronological opposite endpoint commutes with genuine cyclic
reindexing, including incoming and outgoing tags. -/
theorem gramCleanRootOpposite_cyclic {k : ℕ} (e : Equiv.Perm (Fin k))
    (he : ∀j,e (nextIndex j) = nextIndex (e j)) (a : GramSampleEndpoint k) :
    gramSampleEndpointCyclicEquiv e (gramOppositeEndpoint a) =
      gramOppositeEndpoint (gramSampleEndpointCyclicEquiv e a) := by
  rcases a with ⟨i,t⟩
  fin_cases t
  · change (e (gramPrevIndex i),(1 : Fin 2)) = (gramPrevIndex (e i),1)
    apply Prod.ext
    · apply traceNextIndex_injective
      rw [←he,gram_next_prev,gram_next_prev]
    · rfl
  · change (e (nextIndex i),(0 : Fin 2)) = (nextIndex (e i),0)
    exact Prod.ext (he i) rfl

theorem gramCleanRootCounterpart_cyclic {k : ℕ} (e : Equiv.Perm (Fin k))
    (he : ∀j,e (nextIndex j) = nextIndex (e j)) (a : GramSampleEndpoint k) :
    gramSampleEndpointCyclicEquiv e (gramOppositeEndpoint (gramCleanRootOtherEnd a)) =
      gramOppositeEndpoint (gramCleanRootOtherEnd (gramSampleEndpointCyclicEquiv e a)) := by
  rw [gramCleanRootOpposite_cyclic e he,gramCleanRootOtherEnd_cyclic]

/-- The old selected boundary endpoint is computed from the unit's
sample-tag image, including equal chronological gaps. -/
theorem gramCorePathSelectedEndpoint_counterpart {k : ℕ} {p : GramWickPattern k}
    {B : GramIntrinsicCleanBlocks p} {S : Quotient p.sample}
    (A : GramCorePathBoundary p B S) (j : Fin 2) :
    gramCorePathOldEndpoint A.layout (A.endpoint j) =
      gramOppositeEndpoint (gramCleanRootOtherEnd (gramCorePathNewEndpoint A 0 j)) := by
  have he : gramCorePathChartEndpoint A.layout A.side j = A.endpoint j := by
    apply gramSampleEndpoint_eq_of_index_and_side
    · rw [gramCorePathChartEndpoint_index]
      fin_cases j <;> rfl
    · exact gramCorePathChartEndpoint_side A.layout A.side j
  calc
    gramCorePathOldEndpoint A.layout (A.endpoint j) =
        gramCorePathOldEndpoint A.layout (gramCorePathChartEndpoint A.layout A.side j) :=
      congrArg (gramCorePathOldEndpoint A.layout) he.symm
    _ = gramOppositeEndpoint (FiniteDoubleGap.edgeEquiv A.layout (.inr j),
        gramCorePathSidePerm (A.side j) 1) :=
      gramCorePathChartEndpoint_image A.layout A.side A.equal_gap_sides j
    _ = _ := by
      change gramOppositeEndpoint (FiniteDoubleGap.edgeEquiv A.layout (.inr j),
          gramCorePathSidePerm (A.side j) 1) =
        gramOppositeEndpoint (FiniteDoubleGap.edgeEquiv A.layout (.inr j),
          gramCorePathSidePerm (gramCorePathSidePerm (A.side j) 0) 1)
      rw [gramCorePathSidePerm_zero]

/-- A selected sample tag's retained counterpart is therefore computed
from its literal target endpoint alone. -/
theorem gramCorePathPortImage_sample_counterpart {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
    (S : Quotient (gramMinimalPattern W).sample)
    (A : GramCorePathBoundary (gramMinimalPattern W) B S)
    (π : Equiv.Perm (Fin 2)) (a : GramSampleEndpoint k) (ha : A.Selected a) :
    gramCorePathOldEndpoint A.layout a =
      gramOppositeEndpoint (gramCleanRootOtherEnd
        (gramCorePathPortImage p W B S A π (.inl S) a)) := by
  obtain ⟨j,rfl⟩ := ha
  rw [gramCorePathPortImage_sample_selected p W B S A π _ rfl]
  exact gramCorePathSelectedEndpoint_counterpart A j

/-- The actual unit-edge test also identifies the sample-tag branch;
the target branch is not supplied by an alignment assumption. -/
theorem gramCorePathPortImage_sample_of_new_edge {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
    (S : Quotient (gramMinimalPattern W).sample)
    (A : GramCorePathBoundary (gramMinimalPattern W) B S)
    (π : Equiv.Perm (Fin 2))
    (u : GramIntrinsicDamagedVertex (gramMinimalPattern W)) (a : GramSampleEndpoint k)
    (ha : (gramCorePathPortImage p W B S A π u a).1 ∈
      ({FiniteDoubleGap.left A.layout,FiniteDoubleGap.right A.layout} : Finset _)) :
    u = .inl S ∧ A.Selected a := by
  have hs := gramCorePathPortImage_selected_of_new_edge p W B S A π u a ha
  refine ⟨?_,hs⟩
  by_contra hu
  have hn : ¬(u = .inl S ∧ A.Selected a) := fun h => hu h.1
  rw [gramCorePathPortImage_unselected p W B S A π u a hn] at ha
  change FiniteDoubleGap.old A.layout a.1 ∈
    ({FiniteDoubleGap.left A.layout,FiniteDoubleGap.right A.layout} : Finset _) at ha
  rcases Finset.mem_insert.mp ha with h|h
  · exact FiniteDoubleGap.old_ne_left A.layout a.1 h
  · exact FiniteDoubleGap.old_ne_right A.layout a.1 (Finset.mem_singleton.mp h)

/-- The retained original endpoint of a unit-edge target is a literal
function of that target, independent of the chosen erased chart. -/
theorem gramCorePathPortImage_counterpart_of_new_edge {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
    (S : Quotient (gramMinimalPattern W).sample)
    (A : GramCorePathBoundary (gramMinimalPattern W) B S)
    (π : Equiv.Perm (Fin 2))
    (u : GramIntrinsicDamagedVertex (gramMinimalPattern W)) (a : GramSampleEndpoint k)
    (ha : (gramCorePathPortImage p W B S A π u a).1 ∈
      ({FiniteDoubleGap.left A.layout,FiniteDoubleGap.right A.layout} : Finset _)) :
    gramCorePathOldEndpoint A.layout a =
      gramOppositeEndpoint (gramCleanRootOtherEnd (gramCorePathPortImage p W B S A π u a)) := by
  obtain ⟨hu,hs⟩ := gramCorePathPortImage_sample_of_new_edge p W B S A π u a ha
  rw [hu]
  exact gramCorePathPortImage_sample_counterpart p W B S A π a hs

/-- A target outside the two unit edges necessarily comes from the
literal retained old endpoint branch. -/
theorem gramCorePathPortImage_old_of_not_new_edge {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
    (S : Quotient (gramMinimalPattern W).sample)
    (A : GramCorePathBoundary (gramMinimalPattern W) B S)
    (π : Equiv.Perm (Fin 2))
    (u : GramIntrinsicDamagedVertex (gramMinimalPattern W)) (a : GramSampleEndpoint k)
    (ha : (gramCorePathPortImage p W B S A π u a).1 ∉
      ({FiniteDoubleGap.left A.layout,FiniteDoubleGap.right A.layout} : Finset _)) :
    gramCorePathPortImage p W B S A π u a = gramCorePathOldEndpoint A.layout a := by
  unfold gramCorePathPortImage at ha ⊢
  split_ifs with h
  · rw [dite_eq_left h] at ha
    exfalso
    apply ha
    have hmem (j : Fin 2) : FiniteDoubleGap.edgeEquiv A.layout (.inr j) ∈
        ({FiniteDoubleGap.left A.layout,FiniteDoubleGap.right A.layout} : Finset _) := by
      fin_cases j
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact hmem (Classical.choose h.2)
  · rfl

/-- Every double-gap old embedding keeps the literal old last edge as
the literal new last edge. -/
theorem gramDoubleGap_old_last {n : ℕ} (L : FiniteDoubleGap.Layout (n+1)) :
    FiniteDoubleGap.old L (Fin.last n) = Fin.last (n+2) := by
  apply Fin.ext
  change FiniteDoubleGap.oldValue L n = n+2
  have hleft := L.leftGap.isLt
  have hright := L.rightGap.isLt
  unfold FiniteDoubleGap.oldValue
  split_ifs <;> omega

/-- Choosing the cyclic chart's retained edge to be this actual
counterpart makes the true pulled-back old root literally last. -/
theorem gramCleanRoot_old_last_of_retained {n : ℕ}
    (L : FiniteDoubleGap.Layout (n+1)) (r : Fin (n+3)) (a : GramSampleEndpoint (n+1))
    (ha : gramSingletonRotation r (FiniteDoubleGap.old L a.1) = r) :
    a.1 = Fin.last n := by
  apply (FiniteDoubleGap.old_strictMono L).injective
  have hr := gramSingletonRotation_last r
  have he : FiniteDoubleGap.old L a.1 = Fin.last (n+2) :=
    (gramSingletonRotation r).injective (ha.trans hr.symm)
  exact he.trans (gramDoubleGap_old_last L).symm

end EllipsoidFitting.Graph.CompressedLiftGram

end
