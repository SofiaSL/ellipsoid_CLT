import graph.offdiag.gram.intrinsic.segment_pivot_geometry
import graph.offdiag.gram.bare.cycle_family_weight
import graph.offdiag.gram.original.singleton_erasure
import graph.offdiag.gram.closed.interval
import graph.offdiag.gram.pure.core

/-!
# Source

This module collects the following parts, each in its own section:

- `source_boundary_choice`: Actual erasure eligibility from the connected original network
- `source_normalization_code`: Literal rooted reconstruction records for core normalization
- `source_terminal_embedding`: Original terminal-source embeddings of reconstruction histories
- `source_unrooted_boundary`: A positive actual deficit supplies a genuine erasure boundary
-/

/-! ## `source_boundary_choice` -/

section

/-! # Actual erasure eligibility from the connected original network

A retained core source port supplies a genuine core vertex. If the whole
network is not yet its core, an original path crosses from core to offcore.
Bipartiteness gives exactly the two sample/block erasure geometries.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

private theorem walk_crosses_predicate {V : Type*} {G : SimpleGraph V} (F : V → Prop)
    {u v : V} (w : G.Walk u v) (hu : F u) (hv : ¬F v) :
    ∃ x y,F x ∧ ¬F y ∧ G.Adj x y := by
  revert hu hv
  induction w with
  | nil => intro hu hv;exact False.elim (hv hu)
  | @cons x y z hxy w ih =>
    intro hu hv
    by_cases hy : F y
    · exact ih hy hv
    · exact ⟨x,y,hu,hy,hxy⟩

theorem gramCoreSourcePort_boundary_exists {k : ℕ} (p : GramWickPattern k)
    (i : Fin k) (hi : i∈gramIntrinsicCoreSourcePorts p)
    (hfull : ¬∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v) :
    ∃ u v : GramIntrinsicDamagedVertex p,
      GramIntrinsicBridgeCore p u ∧ ¬GramIntrinsicBridgeCore p v ∧
        (gramIntrinsicDamagedGraph p).Adj u v := by
  classical
  have hk : 0< k := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  obtain ⟨v,hv⟩ := not_forall.mp hfull
  let u : GramIntrinsicDamagedVertex p := .inl (Quotient.mk p.sample i)
  have hu : GramIntrinsicBridgeCore p u := (mem_gramIntrinsicCoreSourcePorts p i).mp hi |>.1
  obtain ⟨w,_⟩ := (gramIntrinsicDamagedGraph_connected p hk).exists_isPath u v
  exact walk_crosses_predicate (GramIntrinsicBridgeCore p) w hu hv

/-- These are the actual two boundary geometries. The first admits a
positive leading-interval erasure, including a single clean loop branch.
The second admits whole-offcore-sample unit erasure, including M0. -/
theorem gramCoreSourcePort_erasure_boundary_cases {k : ℕ} (p : GramWickPattern k)
    (i : Fin k) (hi : i∈gramIntrinsicCoreSourcePorts p)
    (hfull : ¬∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v) :
    (∃ (a : Fin k) (b : GramIntrinsicDamagedBlock p),
      (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) (.inr b) ∧
        GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)) ∧
          ¬GramIntrinsicBridgeCore p (.inr b)) ∨
    (∃ (b : GramIntrinsicDamagedBlock p) (a : Fin k),
      (gramIntrinsicDamagedGraph p).Adj (.inr b) (.inl (Quotient.mk p.sample a)) ∧
        GramIntrinsicBridgeCore p (.inr b) ∧
          ¬GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a))) := by
  obtain ⟨u,v,hu,hv,huv⟩ := gramCoreSourcePort_boundary_exists p i hi hfull
  cases u with
  | inl S =>
    cases v with
    | inl T => contradiction
    | inr b =>
      obtain ⟨a,rfl⟩ := Quotient.exists_rep S
      exact Or.inl ⟨a,b,huv,hu,hv⟩
  | inr b =>
    cases v with
    | inl S =>
      obtain ⟨a,rfl⟩ := Quotient.exists_rep S
      exact Or.inr ⟨b,a,huv,hu,hv⟩
    | inr c => contradiction

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `source_normalization_code` -/

section

/-! # Literal rooted reconstruction records for core normalization

A leaf is an actual bare-cycle orientation array. An internal record
stores a removed original interval word, or a genuine singleton chart
and its port permutation. The parent matching is never stored. Each
constructor has a strictly shorter child, so these are terminating
histories, not arbitrary cyclic rewrite sequences. No independent-family
or sharp-cardinality claim is made for the history space.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

abbrev GramCoreSourceRootedConfiguration (k : ℕ) :=
  Σ C : GramMinimalConfiguration k,{i : Fin k // i∈gramIntrinsicCoreSourcePorts C.1}

def gramCoreSourceRootedRaw {k : ℕ} (C : GramCoreSourceRootedConfiguration k) :
    GramRawPairing k × Fin k := (gramMinimalConfigurationRaw C.1,C.2.val)

theorem gramCoreSourceRootedRaw_injective {k : ℕ} :
    Function.Injective (gramCoreSourceRootedRaw (k := k)) := by
  rintro ⟨C,i⟩ ⟨D,j⟩ h
  have hC : C=D := gramMinimalConfigurationRaw_injective (congrArg Prod.fst h)
  subst D
  have hi : i=j := Subtype.ext (congrArg Prod.snd h)
  subst j
  rfl

/-- Literal original source-edge retention after an arbitrary cyclic
singleton erasure. Its endpoint side remains outgoing. -/
def gramOriginalSingletonRetainedEdge {k : ℕ} (hk : 2≤ k) (i : Fin k) : Fin (k-1) ↪ Fin k := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n =>
      exact ⟨fun j => gramSingletonRotation i j.castSucc,
        fun a b h => Fin.castSucc_injective (n+1) ((gramSingletonRotation i).injective h)⟩

inductive GramCoreSourceNormalizationCode : ℕ → Type
  | bare (ell : ℕ) (hell : 2≤ ell) (π : Fin ell → Equiv.Perm (Fin 2))
      (root : Fin (ell+ell)) : GramCoreSourceNormalizationCode (ell+ell)
  | leading {k n : ℕ} (hk : 0< k) (start : Fin k) (bound : n≤ k)
      (positive : 0< n) (remainder : 0< k-n) (localWord : GramRawPairing n)
      (child : GramCoreSourceNormalizationCode (k-n)) : GramCoreSourceNormalizationCode k
  | unit {k n : ℕ} (hk : 0< k) (start : Fin k) (bound : n≤ k)
      (exteriorLength : 2≤ k-n) (localWord : GramRawPairing n) (position : Fin (k-n))
      (π : Equiv.Perm (Fin 2)) (child : GramCoreSourceNormalizationCode (k-n-1)) :
      GramCoreSourceNormalizationCode k
  | singleton {k : ℕ} (hk : 2≤ k) (position : Fin k) (π : Equiv.Perm (Fin 2))
      (child : GramCoreSourceNormalizationCode (k-1)) : GramCoreSourceNormalizationCode k

noncomputable def GramCoreSourceNormalizationCode.decodeRaw :
    {k : ℕ} → GramCoreSourceNormalizationCode k → GramRawPairing k
  | _,.bare ell _ π _ => gramBareCycleRawPairing ell π
  | _,.leading hk a hn _ _ P child => gramClosedIntervalGlue hk a hn P child.decodeRaw
  | _,.unit hk a hn hq P i π child => gramClosedIntervalGlue hk a hn P
      (gramOriginalSingletonReinsert hq i π child.decodeRaw)
  | _,.singleton hk i π child => gramOriginalSingletonReinsert hk i π child.decodeRaw

def GramCoreSourceNormalizationCode.decodeRoot :
    {k : ℕ} → GramCoreSourceNormalizationCode k → Fin k
  | _,.bare _ _ _ i => i
  | _,@GramCoreSourceNormalizationCode.leading k n hk a _ _ _ _ child =>
      gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) child.decodeRoot
  | _,@GramCoreSourceNormalizationCode.unit k n hk a _ hq _ i _ child =>
      gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)
        (gramOriginalSingletonRetainedEdge hq i child.decodeRoot)
  | _,.singleton hk i _ child => gramOriginalSingletonRetainedEdge hk i child.decodeRoot

noncomputable def GramCoreSourceNormalizationCode.decode {k : ℕ}
    (R : GramCoreSourceNormalizationCode k) : GramRawPairing k × Fin k :=
  (R.decodeRaw,R.decodeRoot)

def GramCoreSourceNormalizationCode.steps : {k : ℕ} → GramCoreSourceNormalizationCode k → ℕ
  | _,.bare _ _ _ _ => 0
  | _,.leading _ _ _ _ _ _ child => child.steps+1
  | _,.unit _ _ _ _ _ _ _ child => child.steps+1
  | _,.singleton _ _ _ child => child.steps+1

/-- All histories terminate by the literal original trace length. There
is no same-length rotation constructor that could hide an infinite loop. -/
theorem GramCoreSourceNormalizationCode.steps_lt_length {k : ℕ}
    (R : GramCoreSourceNormalizationCode k) : R.steps< k := by
  induction R with
  | bare ell hell π i => simp only [GramCoreSourceNormalizationCode.steps];omega
  | leading hk a hn hn0 hq P child ih =>
    simp only [GramCoreSourceNormalizationCode.steps]
    omega
  | unit hk a hn hq P i π child ih =>
    simp only [GramCoreSourceNormalizationCode.steps]
    omega
  | singleton hk i π child ih =>
    simp only [GramCoreSourceNormalizationCode.steps]
    omega

noncomputable def gramBareCoreSourceNormalizationCode (ell : ℕ) (hell : 2≤ ell)
    (C : GramBareCycleConfiguration ell) (i : Fin (ell+ell)) :
    GramCoreSourceNormalizationCode (ell+ell) :=
  .bare ell hell (gramBareCycleOrientationCode ell hell C) i

/-- The actual bare family supplies the terminal roundtrip, including
its original colored mate and chosen outgoing root index. -/
theorem gramBareCoreSourceNormalizationCode_decode (ell : ℕ) (hell : 2≤ ell)
    (C : GramBareCycleConfiguration ell) (i : Fin (ell+ell)) :
    (gramBareCoreSourceNormalizationCode ell hell C i).decode=
      (gramMinimalConfigurationRaw C.val,i) := by
  apply Prod.ext
  · have h := congrArg (fun D : GramBareCycleConfiguration ell => gramMinimalConfigurationRaw D.val)
      (gramBareCycleConfiguration_reconstruct ell hell C)
    exact h
  · rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `source_terminal_embedding` -/

section

/-! # Original terminal-source embeddings of reconstruction histories

The composed embedding uses only the actual outgoing retained-edge maps
of the recorded operations. Changing the terminal root does not alter any
raw mate. This is independent of a global normalization algorithm or a
claim that arbitrary histories give independent sharp fibers.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

def GramCoreSourceNormalizationCode.baseEll : {k : ℕ} → GramCoreSourceNormalizationCode k → ℕ
  | _,.bare ell _ _ _ => ell
  | _,.leading _ _ _ _ _ _ child => child.baseEll
  | _,.unit _ _ _ _ _ _ _ child => child.baseEll
  | _,.singleton _ _ _ child => child.baseEll

 theorem GramCoreSourceNormalizationCode.baseEll_ge_two {k : ℕ}
    (R : GramCoreSourceNormalizationCode k) : 2≤ R.baseEll := by
  induction R <;> simp_all only [GramCoreSourceNormalizationCode.baseEll]

def GramCoreSourceNormalizationCode.terminalSourceEmbedding :
    {k : ℕ} → (R : GramCoreSourceNormalizationCode k) → Fin (R.baseEll+R.baseEll) ↪ Fin k
  | _,.bare _ _ _ _ => Function.Embedding.refl _
  | _,@GramCoreSourceNormalizationCode.leading k n hk a _ _ _ _ child =>
      child.terminalSourceEmbedding.trans
        (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n))
  | _,@GramCoreSourceNormalizationCode.unit k n hk a _ hq _ i _ child =>
      (child.terminalSourceEmbedding.trans (gramOriginalSingletonRetainedEdge hq i)).trans
        (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n))
  | _,.singleton hk i _ child =>
      child.terminalSourceEmbedding.trans (gramOriginalSingletonRetainedEdge hk i)

def GramCoreSourceNormalizationCode.withTerminalRoot :
    {k : ℕ} → (R : GramCoreSourceNormalizationCode k) → Fin (R.baseEll+R.baseEll) →
      GramCoreSourceNormalizationCode k
  | _,.bare ell hell π _,j => .bare ell hell π j
  | _,.leading hk a hn hn0 hq P child,j =>
      .leading hk a hn hn0 hq P (child.withTerminalRoot j)
  | _,.unit hk a hn hq P i π child,j =>
      .unit hk a hn hq P i π (child.withTerminalRoot j)
  | _,.singleton hk i π child,j => .singleton hk i π (child.withTerminalRoot j)

 theorem GramCoreSourceNormalizationCode.withTerminalRoot_decodeRaw {k : ℕ}
    (R : GramCoreSourceNormalizationCode k) (j : Fin (R.baseEll+R.baseEll)) :
    (R.withTerminalRoot j).decodeRaw=R.decodeRaw := by
  induction R with
  | bare ell hell π i => rfl
  | leading hk a hn hn0 hq P child ih =>
    exact congrArg (fun Q => gramClosedIntervalGlue hk a hn P Q) (ih j)
  | unit hk a hn hq P i π child ih =>
    exact congrArg (fun Q => gramClosedIntervalGlue hk a hn P
      (gramOriginalSingletonReinsert hq i π Q)) (ih j)
  | singleton hk i π child ih =>
    exact congrArg (gramOriginalSingletonReinsert hk i π) (ih j)

 theorem GramCoreSourceNormalizationCode.withTerminalRoot_decodeRoot {k : ℕ}
    (R : GramCoreSourceNormalizationCode k) (j : Fin (R.baseEll+R.baseEll)) :
    (R.withTerminalRoot j).decodeRoot=R.terminalSourceEmbedding j := by
  induction R with
  | bare ell hell π i => rfl
  | @leading k n hk a hn hn0 hq P child ih =>
    exact congrArg (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n)
      (Nat.sub_le k n)) (ih j)
  | @unit k n hk a hn hq P i π child ih =>
    exact congrArg (fun r => gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n)
      (Nat.sub_le k n) (gramOriginalSingletonRetainedEdge hq i r)) (ih j)
  | singleton hk i π child ih =>
    exact congrArg (gramOriginalSingletonRetainedEdge hk i) (ih j)

 theorem GramCoreSourceNormalizationCode.withTerminalRoot_decode {k : ℕ}
    (R : GramCoreSourceNormalizationCode k) (j : Fin (R.baseEll+R.baseEll)) :
    (R.withTerminalRoot j).decode=(R.decodeRaw,R.terminalSourceEmbedding j) := by
  exact Prod.ext (R.withTerminalRoot_decodeRaw j) (R.withTerminalRoot_decodeRoot j)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `source_unrooted_boundary` -/

section

/-! # A positive actual deficit supplies a genuine erasure boundary

The initial invariant needs no preselected outgoing source port. For a
positive original length, attachment-free positive deficit forces a core
vertex by the exact incidence ledger. A path in the original connected
network then gives one of the two actual bipartite erasure boundaries.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance unrootedBoundaryQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable local instance unrootedBoundaryEdgeFintype
    {A : Type*} [Finite A] (G : SimpleGraph A) : Fintype G.edgeSet := Fintype.ofFinite _

 theorem gramIntrinsicCore_nonempty_of_positive_deficit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (hcoord : gramCoordinateSetoid W.val=p.coordinate) (hk : 0< k)
    (hA : gramIntrinsicCoreAttachments p=∅) (hδ : 0< gramDimensionDeficit p) :
    Nonempty (GramIntrinsicCoreVertex p) := by
  classical
  by_contra hn
  have hnone (v : GramIntrinsicDamagedVertex p) : ¬GramIntrinsicBridgeCore p v :=
    fun hv => hn ⟨⟨v,hv⟩⟩
  have hacyc : (gramIntrinsicDamagedGraph p).IsAcyclic := by
    apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
    intro u v huv
    by_contra hbr
    exact hnone u (gramIntrinsic_nonbridge_end_mem_core p u v huv hbr)
  have ht : (gramIntrinsicDamagedGraph p).IsTree :=
    ⟨gramIntrinsicDamagedGraph_connected p hk,hacyc⟩
  have hcard : (gramIntrinsicDamagedGraph p).edgeFinset.card+1=
      Nat.card (GramIntrinsicDamagedVertex p) := by
    simpa only [←Nat.card_eq_fintype_card] using ht.card_edgeFinset
  have hedge : (gramIntrinsicDamagedGraph p).edgeFinset.card=
      Nat.card (GramIntrinsicDamagedIncidence p) := by
    rw [SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card]
    exact (Nat.card_congr (gramIntrinsicDamagedIncidenceEdgeEquiv p)).symm
  have hdirty := gramPureCore_dirty_original_edges_eq_empty p W hcoord hk hA
  have hloops : gramIntrinsicDirtyLoopEdges p=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e _
    have hz : (gramIntrinsicDirtyOriginalEdges p).card=0 := by
      simpa only [Finset.card_empty] using congrArg Finset.card hdirty
    have hp : 0<(gramIntrinsicDirtyOriginalEdges p).card :=
      Finset.card_pos.mpr ⟨e.val,e.property⟩
    omega
  have hcoords := gramPureCore_dirty_coordinate_classes_eq_empty p W hcoord hk hA
  have hledger := gramIntrinsicDamaged_loop_ledger p W
  rw [hloops,hcoords] at hledger
  simp only [Finset.card_empty] at hledger
  rw [hedge] at hcard
  omega

private theorem unrooted_walk_crosses_predicate {V : Type*} {G : SimpleGraph V}
    (F : V→ Prop) {u v : V} (w : G.Walk u v) (hu : F u) (hv : ¬F v) :
    ∃ x y,F x ∧ ¬F y ∧ G.Adj x y := by
  revert hu hv
  induction w with
  | nil => intro hu hv;exact False.elim (hv hu)
  | @cons x y z hxy w ih =>
    intro hu hv
    by_cases hy : F y
    · exact ih hy hv
    · exact ⟨x,y,hu,hy,hxy⟩

 theorem gramIntrinsicCore_erasure_boundary_cases {k : ℕ}
    (p : GramWickPattern k) (hk : 0< k) (v0 : GramIntrinsicCoreVertex p)
    (hfull : ¬∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v) :
    (∃ (a : Fin k) (b : GramIntrinsicDamagedBlock p),
      (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a)) (.inr b) ∧
        GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)) ∧
          ¬GramIntrinsicBridgeCore p (.inr b)) ∨
    (∃ (b : GramIntrinsicDamagedBlock p) (a : Fin k),
      (gramIntrinsicDamagedGraph p).Adj (.inr b) (.inl (Quotient.mk p.sample a)) ∧
        GramIntrinsicBridgeCore p (.inr b) ∧
          ¬GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a))) := by
  classical
  obtain ⟨v,hv⟩ := not_forall.mp hfull
  obtain ⟨w,_⟩ := (gramIntrinsicDamagedGraph_connected p hk).exists_isPath v0.val v
  obtain ⟨u,v,hu,hv,huv⟩ :=
    unrooted_walk_crosses_predicate (GramIntrinsicBridgeCore p) w v0.property hv
  cases u with
  | inl S =>
    cases v with
    | inl T => contradiction
    | inr b =>
      obtain ⟨a,rfl⟩ := Quotient.exists_rep S
      exact Or.inl ⟨a,b,huv,hu,hv⟩
  | inr b =>
    cases v with
    | inl S =>
      obtain ⟨a,rfl⟩ := Quotient.exists_rep S
      exact Or.inr ⟨b,a,huv,hu,hv⟩
    | inr c => contradiction

end EllipsoidFitting.Graph.CompressedLiftGram

end
