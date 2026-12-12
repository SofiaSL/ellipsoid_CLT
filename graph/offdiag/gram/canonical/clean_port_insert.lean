import graph.offdiag.gram.all.core_short_terminal

/-! # Canonical clean insertion at an actual retained incidence port

One retained literal endpoint determines its intrinsic clean block and
sample. Their sorted real endpoint fiber uniquely computes layout and
side; these are not separately supplied insertion positions. Fixed-output
chart recovery below recovers both the old raw word and Fin2 orientation.
No global raw-only injection across different selected charts is claimed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance canonicalCleanPortQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _

/-- All old original mates are recoverable at a fixed observable chart. -/
theorem gramCorePathInsert_injective {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) :
    Function.Injective (gramCorePathInsert L s π) := by
  intro P Q h
  apply Wick.Pairing.ext
  intro x
  apply (gramCorePathOldSlot L).injective
  exact (gramCorePathInsert_old L s π P x).symm.trans
    ((congrArg (fun R : GramRawPairing (k+2) => R.val (gramCorePathOldSlot L x)) h).trans
      (gramCorePathInsert_old L s π Q x))

/-- The new original factors read the actual port permutation even when
the retained old word varies. This is a true joint recovery statement. -/
theorem gramCorePathInsert_joint_injective {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) :
    Function.Injective (fun data : Equiv.Perm (Fin 2)×GramRawPairing k =>
      gramCorePathInsert L s data.1 data.2) := by
  intro a b h
  have hπ : a.1=b.1 := by
    apply Equiv.ext
    intro u
    have hh := congrArg (fun R : GramRawPairing (k+2) =>
      R.val (gramCorePathNewStateSlot L s ((0,0),u))) h
    rw [gramCorePathInsert_new_state,gramCorePathInsert_new_state] at hh
    have hc := congrArg Prod.snd ((gramCorePathNewStateSlot L s).injective hh)
    change a.1 u=b.1 u at hc
    exact hc
  apply Prod.ext hπ
  apply gramCorePathInsert_injective L s a.1
  simpa only [hπ] using h

abbrev GramCleanIncidencePort {k : ℕ} (p : GramWickPattern k) :=
  {a : GramSampleEndpoint k // a.1∈gramIntrinsicCoveredEdges p}

noncomputable def gramCleanIncidencePortBlock {k : ℕ} (p : GramWickPattern k)
    (a : GramCleanIncidencePort p) : GramIntrinsicCleanBlocks p :=
  Classical.choose (Finset.mem_biUnion.mp a.property)

theorem gramCleanIncidencePortBlock_mem {k : ℕ} (p : GramWickPattern k)
    (a : GramCleanIncidencePort p) :
    a.val.1∈gramIntrinsicCleanBlockEdges p (gramCleanIncidencePortBlock p a) :=
  (Classical.choose_spec (Finset.mem_biUnion.mp a.property)).2

noncomputable def gramCleanIncidencePortBoundary {k : ℕ} (p : GramWickPattern k)
    (a : GramCleanIncidencePort p) : GramCorePathBoundary p
      (gramCleanIncidencePortBlock p a) (gramSampleEndpointClass p a.val) :=
  gramCorePathBoundaryOfIncidence p (gramCleanIncidencePortBlock p a)
    (gramSampleEndpointClass p a.val)
    (gramSampleEndpointClass_mem_active p _ a.val (gramCleanIncidencePortBlock_mem p a))

/-- The decoder computes both chronological gaps and both endpoint sides
from the actual retained clean incidence. -/
noncomputable def gramCanonicalCleanPortInsert {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (a : GramCleanIncidencePort (gramMinimalPattern W))
    (π : Equiv.Perm (Fin 2)) : GramRawPairing (k+2) :=
  gramCorePathInsert (gramCleanIncidencePortBoundary (gramMinimalPattern W) a).layout
    (gramCleanIncidencePortBoundary (gramMinimalPattern W) a).side π W.val

/-- Any genuine boundary containing the retained port is the same sorted
boundary; thus no independent layout or side alignment is an input. -/
theorem gramCanonicalCleanPortInsert_eq_boundary {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (a : GramCleanIncidencePort (gramMinimalPattern W))
    (B : GramIntrinsicCleanBlocks (gramMinimalPattern W)) (S : Quotient (gramMinimalPattern W).sample)
    (A : GramCorePathBoundary (gramMinimalPattern W) B S)
    (ha : a.val.1∈gramIntrinsicCleanBlockEdges (gramMinimalPattern W) B)
    (hs : gramSampleEndpointClass (gramMinimalPattern W) a.val=S)
    (π : Equiv.Perm (Fin 2)) :
    gramCanonicalCleanPortInsert p W a π=gramCorePathInsert A.layout A.side π W.val := by
  have hb : gramCleanIncidencePortBlock (gramMinimalPattern W) a=B := by
    by_contra hn
    exact (Finset.disjoint_left.mp (gramIntrinsicCleanBlockEdges_disjoint (gramMinimalPattern W)
      (gramCleanIncidencePortBlock (gramMinimalPattern W) a) B hn))
      (gramCleanIncidencePortBlock_mem _ a) ha
  subst B
  subst S
  have hA := (gramCleanIncidencePortBoundary (gramMinimalPattern W) a).unique A
  unfold gramCanonicalCleanPortInsert
  rw [hA]

/-- Joint recovery is conditional on the SAME observable output chart.
It does not identify insertions into unrelated selected unit supports. -/
theorem gramCanonicalCleanPortInsert_joint_recovery {k : ℕ}
    (p q : GramWickPattern k) (W : GramPatternPairing p) (V : GramPatternPairing q)
    (a : GramCleanIncidencePort (gramMinimalPattern W))
    (b : GramCleanIncidencePort (gramMinimalPattern V)) (π σ : Equiv.Perm (Fin 2))
    (hL : (gramCleanIncidencePortBoundary (gramMinimalPattern W) a).layout=
      (gramCleanIncidencePortBoundary (gramMinimalPattern V) b).layout)
    (hs : (gramCleanIncidencePortBoundary (gramMinimalPattern W) a).side=
      (gramCleanIncidencePortBoundary (gramMinimalPattern V) b).side)
    (h : gramCanonicalCleanPortInsert p W a π=gramCanonicalCleanPortInsert q V b σ) :
    π=σ ∧ W.val=V.val := by
  unfold gramCanonicalCleanPortInsert at h
  rw [hL,hs] at h
  have hh : (π,W.val)=(σ,V.val) := @gramCorePathInsert_joint_injective k
    (gramCleanIncidencePortBoundary (gramMinimalPattern V) b).layout
    (gramCleanIncidencePortBoundary (gramMinimalPattern V) b).side (π,W.val) (σ,V.val) h
  exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩

namespace GramSafeUnitErasure
variable {k : ℕ} (L : FiniteDoubleGap.Layout k) (p : GramWickPattern (k+2))
  (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
  (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
  (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
    {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
  (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
  (A : GramCorePathBoundary p N X)
  (hroot : retainedSample L p W hmin B N hne X hneighbors hN A∉
    gramActiveSamples p (gramIntrinsicCleanBlockEdges p B))

local notation "D" => oldBoundary L p W hmin B N hne X hneighbors hN A hroot
local notation "Q" => gramCorePathRestrictedOldEnvelope L p
local notation "V" => gramCorePathRestrictedOldEnvelopePairing L p W N hN

/-- An actual retained old boundary port, not a newly selected address. -/
noncomputable def canonicalPort : GramCleanIncidencePort (gramMinimalPattern V) :=
  ⟨(D).endpoint 0,Finset.mem_biUnion.mpr
    ⟨oldBlock L p W hmin B N hne X hneighbors hN A hroot,Finset.mem_univ _,((D).member 0).1⟩⟩

include L p W hmin B N hne X hneighbors hN A hroot in
/-- Exact actual raw reconstruction by the independent canonical
retained-port primitive. The source chart's original rotation is external
and remains explicit in its checked cyclic wrapper. -/
theorem raw_forward_canonical : W.val=gramCanonicalCleanPortInsert Q V
    (canonicalPort L p W hmin B N hne X hneighbors hN A hroot)
    (gramCorePathFreshPermutation L p W N hN X A) := by
  have h := gramCanonicalCleanPortInsert_eq_boundary Q V
    (canonicalPort L p W hmin B N hne X hneighbors hN A hroot)
    (oldBlock L p W hmin B N hne X hneighbors hN A hroot)
    (GramMateEndpointPair.sampleClass (retainedPair L p W hmin B N hne X hneighbors hN A)) D
    ((D).member 0).1 ((D).member 0).2 (gramCorePathFreshPermutation L p W N hN X A)
  exact (raw_forward L p W hmin B N hne X hneighbors hN A hroot).trans h.symm

end GramSafeUnitErasure
end EllipsoidFitting.Graph.CompressedLiftGram
