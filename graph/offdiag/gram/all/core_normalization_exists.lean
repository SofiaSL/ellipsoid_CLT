import graph.offdiag.gram.core.source_root_slices
import graph.offdiag.gram.normalization_mark_maps
import graph.offdiag.gram.whole.unit_normalization_transport
import graph.offdiag.gram.sample.attachment_normalization_step
import graph.offdiag.gram.general

/-!
# Core normalization exists

This module collects the following parts, each in its own section:

- `core_normalization_code`: Faithful finite histories with an actual all-core terminal word
- `core_mark_steps`: Exact enriched-mark maps for the actual normalization steps
- `core_marked_normalization`: A terminating actual normalization retaining every enriched mark
- `core_normalization_exists`: Every positive-deficit generated word has an actual all-core terminal
-/

/-! ## `core_normalization_code` -/

section

/-! # Faithful finite histories with an actual all-core terminal word

The terminal is a genuine generated minimum, retaining its original raw
mate and all of its enriched structure. The two reconstruction operations
record the real original interval and singleton charts. This history has
no sharp counting or independent-family assertion.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

inductive GramAllCoreNormalizationCode : ℕ → Type
  | terminal {k : ℕ} (C : GramMinimalConfiguration k) (positive : 0< k)
      (allCore : ∀v : GramIntrinsicDamagedVertex C.1,GramIntrinsicBridgeCore C.1 v) :
      GramAllCoreNormalizationCode k
  | leading {k n : ℕ} (hk : 0< k) (start : Fin k) (bound : n≤ k)
      (positive : 0< n) (remainder : 0< k-n) (localWord : GramRawPairing n)
      (child : GramAllCoreNormalizationCode (k-n)) : GramAllCoreNormalizationCode k
  | unit {k n : ℕ} (hk : 0< k) (start : Fin k) (bound : n≤ k)
      (exteriorLength : 2≤ k-n) (localWord : GramRawPairing n) (position : Fin (k-n))
      (π : Equiv.Perm (Fin 2)) (child : GramAllCoreNormalizationCode (k-n-1)) :
      GramAllCoreNormalizationCode k

noncomputable def GramAllCoreNormalizationCode.decodeRaw :
    {k : ℕ} → GramAllCoreNormalizationCode k → GramRawPairing k
  | _,.terminal C _ _ => C.2.val.val
  | _,.leading hk a hn _ _ P child => gramClosedIntervalGlue hk a hn P child.decodeRaw
  | _,.unit hk a hn hq P i π child => gramClosedIntervalGlue hk a hn P
      (gramOriginalSingletonReinsert hq i π child.decodeRaw)

def GramAllCoreNormalizationCode.terminalLength :
    {k : ℕ} → GramAllCoreNormalizationCode k → ℕ
  | k,.terminal _ _ _ => k
  | _,.leading _ _ _ _ _ _ child => child.terminalLength
  | _,.unit _ _ _ _ _ _ _ child => child.terminalLength

noncomputable def GramAllCoreNormalizationCode.terminalConfiguration :
    {k : ℕ} → (R : GramAllCoreNormalizationCode k) → GramMinimalConfiguration R.terminalLength
  | _,.terminal C _ _ => C
  | _,.leading _ _ _ _ _ _ child => child.terminalConfiguration
  | _,.unit _ _ _ _ _ _ _ child => child.terminalConfiguration

 theorem GramAllCoreNormalizationCode.terminalLength_pos {k : ℕ}
    (R : GramAllCoreNormalizationCode k) : 0< R.terminalLength := by
  induction R with
  | terminal C hk hfull => exact hk
  | leading hk a hn hn0 hq P child ih => exact ih
  | unit hk a hn hq P i π child ih => exact ih

 theorem GramAllCoreNormalizationCode.terminal_all_core {k : ℕ}
    (R : GramAllCoreNormalizationCode k) :
    ∀v : GramIntrinsicDamagedVertex R.terminalConfiguration.1,
      GramIntrinsicBridgeCore R.terminalConfiguration.1 v := by
  induction R with
  | terminal C hk hfull => exact hfull
  | leading hk a hn hn0 hq P child ih => exact ih
  | unit hk a hn hq P i π child ih => exact ih

 def GramAllCoreNormalizationCode.steps : {k : ℕ} → GramAllCoreNormalizationCode k → ℕ
  | _,.terminal _ _ _ => 0
  | _,.leading _ _ _ _ _ _ child => child.steps+1
  | _,.unit _ _ _ _ _ _ _ child => child.steps+1

 theorem GramAllCoreNormalizationCode.steps_lt_length {k : ℕ}
    (R : GramAllCoreNormalizationCode k) : R.steps< k := by
  induction R with
  | terminal C hk hfull => exact hk
  | leading hk a hn hn0 hq P child ih =>
    simp only [GramAllCoreNormalizationCode.steps]
    omega
  | unit hk a hn hq P i π child ih =>
    simp only [GramAllCoreNormalizationCode.steps]
    omega

 def GramAllCoreNormalizationCode.terminalSourceEmbedding :
    {k : ℕ} → (R : GramAllCoreNormalizationCode k) → Fin R.terminalLength ↪ Fin k
  | _,.terminal _ _ _ => Function.Embedding.refl _
  | _,@GramAllCoreNormalizationCode.leading k n hk a _ _ _ _ child =>
      child.terminalSourceEmbedding.trans
        (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n))
  | _,@GramAllCoreNormalizationCode.unit k n hk a _ hq _ i _ child =>
      (child.terminalSourceEmbedding.trans (gramOriginalSingletonRetainedEdge hq i)).trans
        (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n))

 theorem GramAllCoreNormalizationCode.terminalSourceEmbedding_cyclic_order {k : ℕ}
    (R : GramAllCoreNormalizationCode k) :
    GramCyclicOrderPreserving R.terminalSourceEmbedding := by
  induction R with
  | terminal C hk hfull =>
    exact gramCyclicOrderPreserving_of_strictMono _ (fun _ _ h => h)
  | @leading k n hk a hn hn0 hq P child ih =>
    exact gramCyclicOrderPreserving_comp child.terminalSourceEmbedding
      (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)) ih
      (gramLocalCyclicEdge_preserves_cyclic_order hk _ _)
  | @unit k n hk a hn hq P i π child ih =>
    have h := gramCyclicOrderPreserving_comp child.terminalSourceEmbedding
      (gramOriginalSingletonRetainedEdge hq i) ih
      (gramOriginalSingletonRetainedEdge_preserves_cyclic_order hq i)
    exact gramCyclicOrderPreserving_comp
      (child.terminalSourceEmbedding.trans (gramOriginalSingletonRetainedEdge hq i))
      (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)) h
      (gramLocalCyclicEdge_preserves_cyclic_order hk _ _)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_mark_steps` -/

section

/-! # Exact enriched-mark maps for the actual normalization steps

The M0 whole-unit case is a genuine full cyclic exterior, not a positive
local word. Both cases preserve all actual core and attachment tags with
the literal original endpoint embedding. The terminal endpoint embedding
is computed from these same charts and retains both original sides.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramEmptyExteriorCoreMarkTransport {k n : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (hk : 0< k) (a : Fin k) (hn : n≤ k) (hq : 0< k-n)
    (hclose : p.sample.r (gramChronologicalEdgeAt hk a n) a)
    (hclosed : GramLocalIntervalMateClosed hk a hn W.val) (hzero : n=0) :
    GramCoreMarkTransport (gramMinimalPattern (gramLocalExteriorPairing p W hk a hn hclose hclosed)) p
      (gramLocalCyclicEndpoint hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)) := by
  subst n
  let V := gramLocalExteriorPairing p W hk a hn hclose hclosed
  have hP : gramMinimalPattern V=p.cyclicReindex (finCycle a) := by
    calc
      gramMinimalPattern V=gramLocalClosedPattern p hk
          (gramChronologicalEdgeAt hk a 0) (Nat.sub_le k 0) :=
        gramLocalExteriorPairing_minimal_all p W hmin hk a hn hq hclose hclosed
      _=p.cyclicReindex (finCycle a) := by
        rw [gramChronologicalEdgeAt_zero]
        exact gramLocalClosedPattern_full_reindex p hk a
  let T := (gramCyclicCoreMarkTransport p W (finCycle a) (finCycle_nextIndex a)).congrSource hP.symm
  have hf : (gramSampleEndpointCyclicEquiv (finCycle a)).toEmbedding=
      gramLocalCyclicEndpoint hk (gramChronologicalEdgeAt hk a 0) (Nat.sub_le k 0) := by
    apply Function.Embedding.ext
    intro x
    apply Prod.ext
    · change finCycle a x.1=gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a 0) (Nat.sub_le k 0) x.1
      rw [gramChronologicalEdgeAt_zero]
      exact (gramLocalCyclicEdge_full hk a x.1).symm
    · rfl
  exact (congrArg (fun f => GramCoreMarkTransport (gramMinimalPattern V) p f) hf).mp T

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hmin : gramMinimalPattern W=p) (hk : 0< k) (a : Fin k)
variable (y : GramIntrinsicDamagedVertex p)
variable (hxy : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) y)
variable (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
variable (hy : ¬GramIntrinsicBridgeCore p y)
variable (I : GramIntrinsicSampleAttachmentClosedInterval p hk a y)

noncomputable def GramIntrinsicSampleAttachmentClosedInterval.coreMarkTransport :
    GramCoreMarkTransport (gramMinimalPattern (I.exteriorPairing p W hk a y hxy hx hy)) p
      (gramLocalCyclicEndpoint hk (gramChronologicalEdgeAt hk I.start I.length) (Nat.sub_le k I.length)) := by
  have hq : 0< k-I.length := by have hh := I.length_lt p W hmin hk a y hxy hx hy;omega
  have hδ := gramIntrinsicSampleAttachmentClosedInterval_zero_deficit p W hk a y hxy hx hy I
  exact (gramLeadingCoreMarkTransport hk I.start I.bound I.positive hq
    (gramLocalClosedPattern p hk I.start I.bound)
    (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length) (Nat.sub_le k I.length))
    (I.pairing p W hk a y hxy hx hy) (I.exteriorPairing p W hk a y hxy hx hy) hδ).congrTarget
      (I.rebuild_pattern p W hmin hk a y hxy hx hy)

end

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hmin : gramMinimalPattern W=p) (hk : 0< k) (a : Fin k)
variable (B : GramIntrinsicCleanBlocks p)
variable (hBS : (gramIntrinsicDamagedGraph p).Adj (.inr (.inl B)) (.inl (Quotient.mk p.sample a)))
variable (hB : GramIntrinsicBridgeCore p (.inr (.inl B)))
variable (hS : ¬GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
variable (I : GramWholeOffcoreSampleInterval p hk a (.inl B))
local notation "V" => I.exteriorPairing p W hk a (Sum.inl B) hBS hB hS
local notation "Q" => gramMinimalPattern V
local notation "qW" => gramMinimalPairing V
local notation "hqlen" => I.exterior_length_two_le p W hk a B hBS hB hS hmin
local notation "qroot" => (Fin.mk 0 (Nat.sub_pos_of_lt I.length_lt) : Fin (k-I.length))
local notation "hqsingle" => I.exterior_root_singleton p W hk a B hBS hB hS
local notation "hqcovered" => I.exterior_root_covered p W hmin hk a B hBS hB hS
local notation "ι" => gramLocalCyclicEndpoint hk (gramChronologicalEdgeAt hk I.start I.length) (Nat.sub_le k I.length)

noncomputable def GramWholeOffcoreSampleInterval.exteriorCoreMarkTransport_all :
    GramCoreMarkTransport Q p ι := by
  by_cases hn0 : 0< I.length
  · have hδ := I.zero_deficit p W hk a (.inl B) hBS hB hS hn0
    have hq : 0< k-I.length := Nat.sub_pos_of_lt I.length_lt
    exact (gramLeadingCoreMarkTransport hk I.start (Nat.le_of_lt I.length_lt) hn0 hq
      (gramLocalClosedPattern p hk I.start (Nat.le_of_lt I.length_lt))
      (gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk I.start I.length) (Nat.sub_le k I.length))
      (I.pairing p W hk a (.inl B) hBS hB hS) V hδ).congrTarget
        (I.rebuild_pattern p W hmin hk a (.inl B) hBS hB hS)
  · exact gramEmptyExteriorCoreMarkTransport p W hmin hk I.start
      (Nat.le_of_lt I.length_lt) (Nat.sub_pos_of_lt I.length_lt) I.closes
      (I.mate_closed p W hk a (.inl B) hBS hB hS) (by omega)

noncomputable def GramWholeOffcoreSampleInterval.unitCoreMarkTransport :
    GramCoreMarkTransport (I.unitErasedPattern p W hmin hk a B hBS hB hS) p
      ((gramOriginalSingletonRetainedEndpoint hqlen qroot).trans ι) :=
  (gramSingletonCoreMarkTransport Q qW hqlen qroot hqsingle hqcovered).trans
    (I.exteriorCoreMarkTransport_all p W hmin hk a B hBS hB hS)

end

 def GramAllCoreNormalizationCode.terminalEndpointEmbedding :
    {k : ℕ} → (R : GramAllCoreNormalizationCode k) →
      GramSampleEndpoint R.terminalLength ↪ GramSampleEndpoint k
  | _,.terminal _ _ _ => Function.Embedding.refl _
  | _,@GramAllCoreNormalizationCode.leading k n hk a _ _ _ _ child =>
      child.terminalEndpointEmbedding.trans
        (gramLocalCyclicEndpoint hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n))
  | _,@GramAllCoreNormalizationCode.unit k n hk a _ hq _ i _ child =>
      (child.terminalEndpointEmbedding.trans (gramOriginalSingletonRetainedEndpoint hq i)).trans
        (gramLocalCyclicEndpoint hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n))

 theorem GramAllCoreNormalizationCode.terminalEndpointEmbedding_source {k : ℕ}
    (R : GramAllCoreNormalizationCode k) (j : Fin R.terminalLength) :
    R.terminalEndpointEmbedding (j,0)=(R.terminalSourceEmbedding j,0) := by
  induction R with
  | terminal C hk hfull => rfl
  | @leading k n hk a hn hn0 hq P child ih =>
    change Fin child.terminalLength at j
    change gramLocalCyclicEndpoint hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)
      (child.terminalEndpointEmbedding (j,0))=
        (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)
          (child.terminalSourceEmbedding j),0)
    rw [ih j]
    rfl
  | @unit k n hk a hn hq P i π child ih =>
    change Fin child.terminalLength at j
    change gramLocalCyclicEndpoint hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)
      (gramOriginalSingletonRetainedEndpoint hq i (child.terminalEndpointEmbedding (j,0)))=
        (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)
          (gramOriginalSingletonRetainedEdge hq i (child.terminalSourceEmbedding j)),0)
    rw [ih j,gramOriginalSingletonRetainedEndpoint_source]
    rfl

abbrev GramAllCoreNormalizationMarkTransport {k : ℕ} (R : GramAllCoreNormalizationCode k)
    (p : GramWickPattern k) :=
  GramCoreMarkTransport R.terminalConfiguration.1 p R.terminalEndpointEmbedding

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_marked_normalization` -/

section

/-! # A terminating actual normalization retaining every enriched mark

The stronger induction composes the genuine local graph, attachment and
tagged-port maps. It does not infer stability from raw equality. The
terminal remains a nonempty actual generated minimum with the same deficit,
true cyclic source image and every original tagged endpoint retained.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance allCoreResultQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance allCoreResultVertexFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

structure GramAllCoreMarkedNormalizationResult {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) where
  code : GramAllCoreNormalizationCode k
  raw : code.decodeRaw=W.val
  source : gramIntrinsicCoreSourcePorts p=Finset.univ.image code.terminalSourceEmbedding
  deficit : gramDimensionDeficit p=gramDimensionDeficit code.terminalConfiguration.1
  transport : GramAllCoreNormalizationMarkTransport code p

 theorem exists_gramAllCoreMarkedNormalization (k : ℕ) :
    ∀ (p : GramWickPattern k) (W : GramPatternPairing p),
      gramMinimalPattern W=p → 0< k → 0< gramDimensionDeficit p →
      Nonempty (GramAllCoreMarkedNormalizationResult p W) := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p W hmin hk hδ
    have hcoord : gramCoordinateSetoid W.val=p.coordinate :=
      congrArg GramWickPattern.coordinate hmin
    by_cases hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v
    · let R : GramAllCoreNormalizationCode k := .terminal ⟨p,W,hmin⟩ hk hfull
      refine ⟨⟨R,rfl,?_,rfl,?_⟩⟩
      · rw [gramIntrinsicCoreSourcePorts_eq_univ p hfull]
        change (Finset.univ : Finset (Fin k))=Finset.univ.image id
        exact Finset.image_id.symm
      · exact GramCoreMarkTransport.refl p
    · obtain ⟨v0⟩ := gramIntrinsicCore_nonempty_of_positive_deficit_general p W hcoord hk hδ
      rcases gramIntrinsicCore_erasure_boundary_cases p hk v0 hfull with hsample|hblock
      · obtain ⟨a,b,hab,ha,hb⟩ := hsample
        let I := gramIntrinsicSampleAttachmentClosedInterval p W hk a (.inr b) hab ha hb
        let V := I.exteriorPairing p W hk a (.inr b) hab ha hb
        have hlt : I.length< k := I.length_lt p W hmin hk a (.inr b) hab ha hb
        have hsmall : k-I.length< k := by have hp := I.positive;omega
        have hpos : 0< k-I.length := by omega
        have hδchild : 0< gramDimensionDeficit (gramMinimalPattern V) := by
          rw [←I.deficit_eq_exterior p W hmin hk a (.inr b) hab ha hb]
          exact hδ
        obtain ⟨child⟩ := ih (k-I.length) hsmall (gramMinimalPattern V)
          (gramMinimalPairing V) rfl hpos hδchild
        let R : GramAllCoreNormalizationCode k :=
          .leading hk I.start I.bound I.positive hpos
            (I.pairing p W hk a (.inr b) hab ha hb).val child.code
        refine ⟨⟨R,?_,?_,?_,?_⟩⟩
        · change gramClosedIntervalGlue hk I.start I.bound
            (I.pairing p W hk a (.inr b) hab ha hb).val child.code.decodeRaw=W.val
          rw [child.raw]
          exact I.rebuild_raw p W hk a (.inr b) hab ha hb
        · rw [I.coreSourcePorts_eq_image p W hmin hk a (.inr b) hab ha hb,child.source,
            Finset.image_image]
          rfl
        · exact (I.deficit_eq_exterior p W hmin hk a (.inr b) hab ha hb).trans child.deficit
        · exact child.transport.trans (I.coreMarkTransport p W hmin hk a (.inr b) hab ha hb)
      · obtain ⟨b,a,hba,hb,ha⟩ := hblock
        obtain ⟨B,hB⟩ := gramIntrinsicCore_block_offsample_is_clean p W hcoord hk b
          (Quotient.mk p.sample a) hba ha
        subst b
        have hbridge : (gramIntrinsicDamagedGraph p).IsBridge
            s(Sum.inl (Quotient.mk p.sample a),Sum.inr (Sum.inl B)) := by
          simpa only [Sym2.eq_swap] using gramIntrinsicCore_boundary_isBridge p _ _ hba ha
        let I := gramWholeOffcoreSampleInterval p W hk a (.inl B) hba.symm hbridge
        let V := I.unitErasedPairing p W hmin hk a B hba hb ha
        have hqlen := I.exterior_length_two_le p W hk a B hba hb ha hmin
        have hsmall : k-I.length-1< k := by have hp := I.length_lt;omega
        have hpos : 0< k-I.length-1 := by omega
        have hδchild : 0< gramDimensionDeficit (I.unitErasedPattern p W hmin hk a B hba hb ha) := by
          rw [←I.unit_deficit_eq_all p W hmin hk a B hba hb ha]
          exact hδ
        obtain ⟨child⟩ := ih (k-I.length-1) hsmall
          (I.unitErasedPattern p W hmin hk a B hba hb ha) V
          (I.unitErasedPairing_minimal p W hmin hk a B hba hb ha) hpos hδchild
        have hraw' : child.code.decodeRaw=I.unitErasedRaw p W hmin hk a B hba hb ha :=
          child.raw.trans (I.unitErasedPairing_raw p W hmin hk a B hba hb ha)
        let qroot : Fin (k-I.length) := ⟨0,Nat.sub_pos_of_lt I.length_lt⟩
        let R : GramAllCoreNormalizationCode k :=
          .unit hk I.start (Nat.le_of_lt I.length_lt) hqlen
            (I.pairing p W hk a (.inl B) hba hb ha).val qroot
            (I.unitOrientation p W hmin hk a B hba hb ha) child.code
        refine ⟨⟨R,?_,?_,?_,?_⟩⟩
        · change gramClosedIntervalGlue hk I.start (Nat.le_of_lt I.length_lt)
            (I.pairing p W hk a (.inl B) hba hb ha).val
            (gramOriginalSingletonReinsert hqlen qroot
              (I.unitOrientation p W hmin hk a B hba hb ha) child.code.decodeRaw)=W.val
          rw [hraw']
          exact I.unit_rebuild_raw p W hmin hk a B hba hb ha
        · rw [I.unit_coreSourcePorts_eq_image p W hmin hk a B hba hb ha,child.source,
            Finset.image_image]
          rfl
        · exact (I.unit_deficit_eq_all p W hmin hk a B hba hb ha).trans child.deficit
        · exact child.transport.trans (I.unitCoreMarkTransport p W hmin hk a B hba hb ha)

noncomputable def gramActualAllCoreMarkedNormalization {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (hk : 0< k) (hδ : 0< gramDimensionDeficit p) : GramAllCoreMarkedNormalizationResult p W :=
  Classical.choice (exists_gramAllCoreMarkedNormalization k p W hmin hk hδ)

/-- At the actual all-core terminal, an unmarked vertex has degree two in
its FULL original incidence graph. No core-degree shortcut is taken. -/
theorem GramAllCoreNormalizationCode.terminal_unmarked_full_degree {k : ℕ}
    (R : GramAllCoreNormalizationCode k)
    (v : GramIntrinsicCoreVertex R.terminalConfiguration.1)
    (hv : v∉gramIntrinsicCoreAttachments R.terminalConfiguration.1) :
    (gramIntrinsicDamagedGraph R.terminalConfiguration.1).degree v.val=2 := by
  have he := (gramBareCoreGraphIso R.terminalConfiguration.1 R.terminal_all_core).degree_eq v
  exact he.trans (gramIntrinsicCore_degree_two_of_not_attachment R.terminalConfiguration.1 v hv)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_normalization_exists` -/

section

/-! # Every positive-deficit generated word has an actual all-core terminal

Strong induction uses the genuine two bipartite erasure boundaries. Dirty
block endpoints are protected, so the whole-unit case is genuinely clean.
The history reconstructs every original colored mate and retains the exact
cyclic source image and dimension deficit. The terminal need not be bare
and its enriched attachments need not be empty. Enriched mark transport is
not inferred from raw equality in this module.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem exists_gramAllCoreNormalizationCode (k : ℕ) :
    ∀ (p : GramWickPattern k) (W : GramPatternPairing p),
      gramMinimalPattern W=p → 0< k → 0< gramDimensionDeficit p →
      ∃ R : GramAllCoreNormalizationCode k,
        R.decodeRaw=W.val ∧
        gramIntrinsicCoreSourcePorts p=Finset.univ.image R.terminalSourceEmbedding ∧
        gramDimensionDeficit p=gramDimensionDeficit R.terminalConfiguration.1 := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p W hmin hk hδ
    have hcoord : gramCoordinateSetoid W.val=p.coordinate :=
      congrArg GramWickPattern.coordinate hmin
    by_cases hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v
    · let R : GramAllCoreNormalizationCode k := .terminal ⟨p,W,hmin⟩ hk hfull
      refine ⟨R,rfl,?_,rfl⟩
      rw [gramIntrinsicCoreSourcePorts_eq_univ p hfull]
      change (Finset.univ : Finset (Fin k))=Finset.univ.image id
      exact Finset.image_id.symm
    · obtain ⟨v0⟩ := gramIntrinsicCore_nonempty_of_positive_deficit_general p W hcoord hk hδ
      rcases gramIntrinsicCore_erasure_boundary_cases p hk v0 hfull with hsample|hblock
      · obtain ⟨a,b,hab,ha,hb⟩ := hsample
        let I := gramIntrinsicSampleAttachmentClosedInterval p W hk a (.inr b) hab ha hb
        let V := I.exteriorPairing p W hk a (.inr b) hab ha hb
        have hlt : I.length< k := I.length_lt p W hmin hk a (.inr b) hab ha hb
        have hsmall : k-I.length< k := by have hp := I.positive;omega
        have hpos : 0< k-I.length := by omega
        have hδchild : 0< gramDimensionDeficit (gramMinimalPattern V) := by
          rw [←I.deficit_eq_exterior p W hmin hk a (.inr b) hab ha hb]
          exact hδ
        obtain ⟨child,hraw,hports,hδterm⟩ := ih (k-I.length) hsmall (gramMinimalPattern V)
          (gramMinimalPairing V) rfl hpos hδchild
        let R : GramAllCoreNormalizationCode k :=
          .leading hk I.start I.bound I.positive hpos
            (I.pairing p W hk a (.inr b) hab ha hb).val child
        refine ⟨R,?_,?_,?_⟩
        · change gramClosedIntervalGlue hk I.start I.bound
            (I.pairing p W hk a (.inr b) hab ha hb).val child.decodeRaw=W.val
          rw [hraw]
          exact I.rebuild_raw p W hk a (.inr b) hab ha hb
        · rw [I.coreSourcePorts_eq_image p W hmin hk a (.inr b) hab ha hb,hports,
            Finset.image_image]
          rfl
        · exact (I.deficit_eq_exterior p W hmin hk a (.inr b) hab ha hb).trans hδterm
      · obtain ⟨b,a,hba,hb,ha⟩ := hblock
        obtain ⟨B,hB⟩ := gramIntrinsicCore_block_offsample_is_clean p W hcoord hk b
          (Quotient.mk p.sample a) hba ha
        subst b
        have hbridge : (gramIntrinsicDamagedGraph p).IsBridge
            s(Sum.inl (Quotient.mk p.sample a),Sum.inr (Sum.inl B)) := by
          simpa only [Sym2.eq_swap] using gramIntrinsicCore_boundary_isBridge p _ _ hba ha
        let I := gramWholeOffcoreSampleInterval p W hk a (.inl B) hba.symm hbridge
        let V := I.unitErasedPairing p W hmin hk a B hba hb ha
        have hqlen := I.exterior_length_two_le p W hk a B hba hb ha hmin
        have hsmall : k-I.length-1< k := by have hp := I.length_lt;omega
        have hpos : 0< k-I.length-1 := by omega
        have hδchild : 0< gramDimensionDeficit (I.unitErasedPattern p W hmin hk a B hba hb ha) := by
          rw [←I.unit_deficit_eq_all p W hmin hk a B hba hb ha]
          exact hδ
        obtain ⟨child,hraw,hports,hδterm⟩ := ih (k-I.length-1) hsmall
          (I.unitErasedPattern p W hmin hk a B hba hb ha) V
          (I.unitErasedPairing_minimal p W hmin hk a B hba hb ha) hpos hδchild
        have hraw' : child.decodeRaw=I.unitErasedRaw p W hmin hk a B hba hb ha :=
          hraw.trans (I.unitErasedPairing_raw p W hmin hk a B hba hb ha)
        let qroot : Fin (k-I.length) := ⟨0,Nat.sub_pos_of_lt I.length_lt⟩
        let R : GramAllCoreNormalizationCode k :=
          .unit hk I.start (Nat.le_of_lt I.length_lt) hqlen
            (I.pairing p W hk a (.inl B) hba hb ha).val qroot
            (I.unitOrientation p W hmin hk a B hba hb ha) child
        refine ⟨R,?_,?_,?_⟩
        · change gramClosedIntervalGlue hk I.start (Nat.le_of_lt I.length_lt)
            (I.pairing p W hk a (.inl B) hba hb ha).val
            (gramOriginalSingletonReinsert hqlen qroot
              (I.unitOrientation p W hmin hk a B hba hb ha) child.decodeRaw)=W.val
          rw [hraw']
          exact I.unit_rebuild_raw p W hmin hk a B hba hb ha
        · rw [I.unit_coreSourcePorts_eq_image p W hmin hk a B hba hb ha,hports,
            Finset.image_image]
          rfl
        · exact (I.unit_deficit_eq_all p W hmin hk a B hba hb ha).trans hδterm

end EllipsoidFitting.Graph.CompressedLiftGram

end
