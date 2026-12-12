import graph.offdiag.gram.zero.deficit
import graph.offdiag.gram.zero.deficit_minimal

/-! # The actual zero-deficit sample/block incidence network

Non-tree edges index the disjoint twin supports. Each original cyclic edge
passes through its unique support block. The resulting sample/block network
is connected by the actual nextIndex chronology. Actual degree two gives
exactly k incidences and k+1 vertices, without a noncrossing premise.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance blockSampleQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

abbrev GramBlockIndex {k : ℕ} (p : GramWickPattern k) :=
  {e : Fin k // e∉gramDiscoveryTreeEdges p}

noncomputable def gramBlockEdges {k : ℕ} (p : GramWickPattern k) (b : GramBlockIndex p) :
    Finset (Fin k) := coordinateEdgeSupport p (Quotient.mk p.coordinate (b.val,0))

noncomputable def gramBlockSamples {k : ℕ} (p : GramWickPattern k) (b : GramBlockIndex p) :
    Finset (Quotient p.sample) := gramActiveSamples p (gramBlockEdges p b)

abbrev GramBlockVertex {k : ℕ} (p : GramWickPattern k) :=
  Quotient p.sample ⊕ GramBlockIndex p

abbrev GramBlockIncidence {k : ℕ} (p : GramWickPattern k) :=
  Σ b : GramBlockIndex p,gramBlockSamples p b

noncomputable def gramZeroBlockOfEdge {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (hz : gramDimensionDeficit p=0) (e : Fin k) :
    GramBlockIndex p :=
  ⟨Classical.choose (coordinateEdgeSupport_nonTree_unique_of_zero_deficit p W hk hz e),
    (Classical.choose_spec (coordinateEdgeSupport_nonTree_unique_of_zero_deficit p W hk hz e)).1.1⟩

theorem gramZeroBlockOfEdge_mem {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (hz : gramDimensionDeficit p=0) (e : Fin k) :
    e∈gramBlockEdges p (gramZeroBlockOfEdge p W hk hz e) :=
  (Classical.choose_spec (coordinateEdgeSupport_nonTree_unique_of_zero_deficit p W hk hz e)).1.2

theorem gramZeroBlockOfEdge_eq {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (hz : gramDimensionDeficit p=0)
    (b : GramBlockIndex p) (e : Fin k) (he : e∈gramBlockEdges p b) :
    gramZeroBlockOfEdge p W hk hz e=b := by
  apply Subtype.ext
  exact ((Classical.choose_spec
    (coordinateEdgeSupport_nonTree_unique_of_zero_deficit p W hk hz e)).2 b.val ⟨b.property,he⟩).symm

/-- This literal edge partition remembers its actual block index. -/
noncomputable def gramBlockEdgeEquiv {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (hz : gramDimensionDeficit p=0) :
    (Σ b : GramBlockIndex p,gramBlockEdges p b)≃Fin k where
  toFun x := x.2.val
  invFun e := ⟨gramZeroBlockOfEdge p W hk hz e,⟨e,gramZeroBlockOfEdge_mem p W hk hz e⟩⟩
  left_inv x := by
    rcases x with ⟨b,⟨e,he⟩⟩
    have hb := gramZeroBlockOfEdge_eq p W hk hz b e he
    cases hb
    rfl
  right_inv _ := rfl

theorem gramBlockEdges_card_sum {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (hz : gramDimensionDeficit p=0) :
    (∑ b : GramBlockIndex p,(gramBlockEdges p b).card)=k := by
  have h := Fintype.card_congr (gramBlockEdgeEquiv p W hk hz)
  simpa only [Fintype.card_sigma,Fintype.card_coe,Fintype.card_fin] using h

inductive GramBlockIncidenceStep {k : ℕ} (p : GramWickPattern k) :
    GramBlockVertex p → GramBlockVertex p → Prop
  | incident (S : Quotient p.sample) (b : GramBlockIndex p)
      (h : S∈gramBlockSamples p b) : GramBlockIncidenceStep p (.inl S) (.inr b)

def gramBlockSetoid {k : ℕ} (p : GramWickPattern k) : Setoid (GramBlockVertex p) :=
  Relation.EqvGen.setoid (GramBlockIncidenceStep p)

theorem gramBlock_incident_related {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.sample) (b : GramBlockIndex p) (h : S∈gramBlockSamples p b) :
    (gramBlockSetoid p).r (.inl S) (.inr b) :=
  Relation.EqvGen.rel _ _ (GramBlockIncidenceStep.incident S b h)

/-- Every original cyclic edge connects its two actual sample classes
through the unique block that contains that literal edge. -/
theorem gramBlock_edge_samples_related {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (hz : gramDimensionDeficit p=0) (e : Fin k) :
    (gramBlockSetoid p).r (.inl (Quotient.mk p.sample e))
      (.inl (Quotient.mk p.sample (nextIndex e))) := by
  let b := gramZeroBlockOfEdge p W hk hz e
  have he : e∈gramBlockEdges p b := gramZeroBlockOfEdge_mem p W hk hz e
  have hs : Quotient.mk p.sample e∈gramBlockSamples p b :=
    (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p _ e he)
  have ht : Quotient.mk p.sample (nextIndex e)∈gramBlockSamples p b :=
    (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_target_pos p _ e he)
  exact (gramBlockSetoid p).trans (gramBlock_incident_related p _ b hs)
    ((gramBlockSetoid p).symm (gramBlock_incident_related p _ b ht))

private theorem gramBlock_root_to_sample {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (hz : gramDimensionDeficit p=0)
    (S : Quotient p.sample) :
    (gramBlockSetoid p).r (.inl (gramRootSampleClass p hk)) (.inl S) := by
  have hprefix : ∀ (n : ℕ) (hn : n< k),(gramBlockSetoid p).r
      (.inl (gramRootSampleClass p hk)) (.inl (Quotient.mk p.sample ⟨n,hn⟩)) := by
    intro n
    induction n with
    | zero =>
      intro hn
      exact (gramBlockSetoid p).refl _
    | succ n ih =>
      intro hn
      have hn0 : n< k := by omega
      have hnext : nextIndex (⟨n,hn0⟩ : Fin k)=⟨n+1,hn⟩ := by
        apply Fin.ext
        change (n+1)%k=n+1
        exact Nat.mod_eq_of_lt hn
      have hstep := gramBlock_edge_samples_related p W hk hz (⟨n,hn0⟩ : Fin k)
      rw [hnext] at hstep
      exact (gramBlockSetoid p).trans (ih hn0) hstep
  induction S using Quotient.inductionOn with
  | h i => exact hprefix i.val i.isLt

/-- Actual cyclic chronology connects all sample and block vertices. No
connectedness, spanning-tree or cycle-cover premise is supplied. -/
theorem gramBlock_connected {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (hz : gramDimensionDeficit p=0)
    (u v : GramBlockVertex p) : (gramBlockSetoid p).r u v := by
  have hroot (x : GramBlockVertex p) :
      (gramBlockSetoid p).r (.inl (gramRootSampleClass p hk)) x := by
    cases x with
    | inl S => exact gramBlock_root_to_sample p W hk hz S
    | inr b =>
      have he : b.val∈gramBlockEdges p b :=
        (mem_coordinateEdgeSupport_iff_exists p _ b.val).mpr ⟨0,rfl⟩
      have hs : Quotient.mk p.sample b.val∈gramBlockSamples p b :=
        (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_source_pos p _ b.val he)
      exact (gramBlockSetoid p).trans (gramBlock_root_to_sample p W hk hz _)
        (gramBlock_incident_related p _ b hs)
  exact (gramBlockSetoid p).trans ((gramBlockSetoid p).symm (hroot u)) (hroot v)

/-- Actual zero-deficit degree two identifies each block's number of active
sample classes with its number of original physical edges. -/
theorem gramBlockSamples_card_eq_edges {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (hz : gramDimensionDeficit p=0)
    (b : GramBlockIndex p) : (gramBlockSamples p b).card=(gramBlockEdges p b).card := by
  let C := Quotient.mk p.coordinate (b.val,0)
  have hb := gramCoordinate_branching_add_active p W C
  have hzero : (∑ S : Quotient p.sample,
      (gramSampleDegree p (coordinateEdgeSupport p C) S/2-1))=0 := by
    apply Finset.sum_eq_zero
    intro S _
    rcases gramSampleDegree_eq_zero_or_two_of_zero_deficit p W hk hz S C with h|h <;> omega
  rw [hzero,zero_add] at hb
  exact hb

theorem gramBlockSamples_card_sum {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (hz : gramDimensionDeficit p=0) :
    (∑ b : GramBlockIndex p,(gramBlockSamples p b).card)=k := by
  calc
    _=∑ b : GramBlockIndex p,(gramBlockEdges p b).card :=
      Finset.sum_congr rfl (fun b _ => gramBlockSamples_card_eq_edges p W hk hz b)
    _=k := gramBlockEdges_card_sum p W hk hz

theorem gramBlockIncidence_card {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (hz : gramDimensionDeficit p=0) :
    Nat.card (GramBlockIncidence p)=k := by
  simpa only [GramBlockIncidence,Nat.card_eq_fintype_card,Fintype.card_sigma,Fintype.card_coe] using
    gramBlockSamples_card_sum p W hk hz

theorem gramBlockIndex_card {k : ℕ} (p : GramWickPattern k) :
    Nat.card (GramBlockIndex p)=k-(gramDiscoveryTreeEdges p).card := by
  simp only [GramBlockIndex,Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun e : Fin k => e∈gramDiscoveryTreeEdges p),
    Fintype.card_fin,Fintype.card_coe]

/-- The sample/block network has the genuine finite tree Euler count. This
numerical identity and connectedness do not assume a noncrossing encoding. -/
theorem gramBlockVertex_card {k : ℕ} (p : GramWickPattern k) (hk : 0< k) :
    Nat.card (GramBlockVertex p)=k+1 := by
  have ht := gramDiscoveryTree_card p hk
  have hle : (gramDiscoveryTreeEdges p).card≤ k := by
    simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_le_univ (gramDiscoveryTreeEdges p)
  rw [Nat.card_sum,gramBlockIndex_card]
  omega

theorem gramBlock_euler {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0< k) (hz : gramDimensionDeficit p=0) :
    Nat.card (GramBlockIncidence p)+1=Nat.card (GramBlockVertex p) := by
  rw [gramBlockIncidence_card p W hk hz,gramBlockVertex_card p hk]

end EllipsoidFitting.Graph.CompressedLiftGram
