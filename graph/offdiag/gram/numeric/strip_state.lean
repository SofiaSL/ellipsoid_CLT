import graph.offdiag.gram.numeric.clean_at_label_equiv
import graph.offdiag.gram.clean.last_writer_tags
import graph.offdiag.gram.numeric.labeled
import graph.offdiag.gram.short.core

/-!
# Strip state

This module collects the following parts, each in its own section:

- `last_state_label_equiv`: Exact actual-state presentation of fixed numeric labels
- `reconstructed_tag_inverse`: Fixed-label cancellation for a genuinely reconstructed actual state
- `clean_strip_writer`: A genuine clean writer retaining the fixed external label carrier
- `strip_frontier`: The actual least positive strip unit or a genuine short terminal
- `strip_state`: Actual all-core numeric states through a variable original length
-/

/-! ## `last_state_label_equiv` -/

section

/-! # Exact actual-state presentation of fixed numeric labels

An actual numeric-last configuration is exactly its genuine last-tagged
minimum together with ALL external Fin N labels fixing the active label.
This explicit equivalence introduces no selector, label entropy or graph
reconstruction assumption.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramActualLastStateNumericLabels (n N : ℕ) (i : Fin N) :=
  ΣY : GramActualTaggedLastRootConfiguration n,
    {e : Fin N ≃ GramIntrinsicTaggedCorePort Y.1.1 // e i=Y.2.val}

/-- A genuine numeric configuration and its actual active-state view
carry exactly the same data. -/
noncomputable def gramNumericLastStateLabelsEquiv {n N : ℕ} (i : Fin N) :
    GramNumericLabeledLastRootConfiguration n N i ≃ GramActualLastStateNumericLabels n N i where
  toFun X:=⟨gramNumericActiveLastState i X,⟨X.val.2,rfl⟩⟩
  invFun Y:=gramNumericLastStateWithLabels i Y.1 Y.2.val Y.2.property
  left_inv X:=gramNumericLastStateWithLabels_active i X
  right_inv Y:=by
    rcases Y with ⟨⟨A,⟨z,hz⟩⟩,⟨e,he⟩⟩
    change Fin N ≃ GramIntrinsicTaggedCorePort A.1 at e
    change e i=z at he
    subst z
    rfl

@[simp] theorem gramNumericLastStateLabelsEquiv_state {n N : ℕ} (i : Fin N)
    (X : GramNumericLabeledLastRootConfiguration n N i) :
    (gramNumericLastStateLabelsEquiv i X).1=gramNumericActiveLastState i X := rfl

@[simp] theorem gramNumericLastStateLabelsEquiv_labels {n N : ℕ} (i : Fin N)
    (X : GramNumericLabeledLastRootConfiguration n N i) :
    (gramNumericLastStateLabelsEquiv i X).2.val=X.val.2 := rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `reconstructed_tag_inverse` -/

section

/-! # Fixed-label cancellation for a genuinely reconstructed actual state

An actual primitive supplies its real all-tag equivalence and exact
readback equality. Pulling numeric labels back by their composition and
then reading them forward recovers every original label. This is pure
finite-tag transport; it supplies no graph decoder or strip-cover premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramActualLastStateTagsOfEq {n : ℕ}
    (X Y : GramActualTaggedLastRootConfiguration n) (h : X=Y) :
    GramIntrinsicTaggedCorePort X.1.1 ≃ GramIntrinsicTaggedCorePort Y.1.1 :=
  GramSafePatternEq.taggedPortEquiv
    (congrArg (fun T : GramActualTaggedLastRootConfiguration n=>T.1.1) h)

@[simp] theorem gramActualLastStateTagsOfEq_root {n : ℕ}
    (X Y : GramActualTaggedLastRootConfiguration n) (h : X=Y) :
    gramActualLastStateTagsOfEq X Y h X.2.val=Y.2.val := by
  subst Y
  rfl

@[simp] theorem gramActualLastStateTagsOfEq_original {n : ℕ}
    (X Y : GramActualTaggedLastRootConfiguration n) (h : X=Y)
    (z : GramIntrinsicTaggedCorePort X.1.1) :
    gramIntrinsicTaggedCorePort_original (gramActualLastStateTagsOfEq X Y h z)=
      gramIntrinsicTaggedCorePort_original z :=
  GramSafePatternEq.taggedPortEquiv_original _ z

@[simp] theorem gramActualLastStateTagsOfEq_kind {n : ℕ}
    (X Y : GramActualTaggedLastRootConfiguration n) (h : X=Y)
    (z : GramIntrinsicTaggedCorePort X.1.1) :
    gramIntrinsicTaggedCorePortKind (gramActualLastStateTagsOfEq X Y h z)=
      gramIntrinsicTaggedCorePortKind z :=
  gramSafePatternEq_taggedPort_kind _ z

section
variable {n m N : ℕ} (i : Fin N)
  (X : GramNumericLabeledLastRootConfiguration m N i)
  (Y : GramActualTaggedLastRootConfiguration n)
  (R : GramActualTaggedLastRootConfiguration m)
  (E : GramIntrinsicTaggedCorePort Y.1.1 ≃ GramIntrinsicTaggedCorePort R.1.1)
  (hread : R=gramNumericActiveLastState i X)
local notation "C" => gramActualLastStateTagsOfEq R (gramNumericActiveLastState i X) hread
local notation "F" => E.trans C

/-- Every external label is pulled back through the actual reader and
its proved output-state equality. -/
noncomputable def gramNumericReconstructedLowerLabels :
    Fin N ≃ GramIntrinsicTaggedCorePort Y.1.1 :=
  X.val.2.trans (F).symm

variable (hroot : E Y.2.val=R.2.val)
include hroot

/-- The pulled-back active label is the genuine lower root. -/
theorem gramNumericReconstructedLowerLabels_root :
    gramNumericReconstructedLowerLabels i X Y R E hread i=Y.2.val := by
  have hf : F Y.2.val=X.val.2 i :=
    (congrArg C hroot).trans (gramActualLastStateTagsOfEq_root R (gramNumericActiveLastState i X) hread)
  apply (F).injective
  exact ((F).apply_symm_apply (X.val.2 i)).trans hf.symm

/-- Read the constructed lower labels forward with the same actual map. -/
noncomputable def gramNumericReconstructedReadback :
    GramNumericLabeledLastRootConfiguration m N i :=
  gramNumericLastStateWithLabels i R
    ((gramNumericReconstructedLowerLabels i X Y R E hread).trans E)
    ((congrArg E (gramNumericReconstructedLowerLabels_root i X Y R E hread hroot)).trans hroot)

/-- Every numeric label, including coincident sample/block copies, is
recovered. No independent selector or label permutation is introduced. -/
theorem gramNumericReconstructedReadback_eq :
    gramNumericReconstructedReadback i X Y R E hread hroot=X := by
  apply gramNumericLabeledLastRootConfiguration_ext i
  · exact congrArg (fun T : GramActualTaggedLastRootConfiguration m=>T.1.2.val.val) hread
  · intro j
    let a := E (gramNumericReconstructedLowerLabels i X Y R E hread j)
    have he : C a=X.val.2 j := (F).apply_symm_apply (X.val.2 j)
    exact (gramActualLastStateTagsOfEq_original R (gramNumericActiveLastState i X) hread a).symm.trans
      (congrArg gramIntrinsicTaggedCorePort_original he)
  · intro j
    let a := E (gramNumericReconstructedLowerLabels i X Y R E hread j)
    have he : C a=X.val.2 j := (F).apply_symm_apply (X.val.2 j)
    exact (gramActualLastStateTagsOfEq_kind R (gramNumericActiveLastState i X) hread a).symm.trans
      (congrArg gramIntrinsicTaggedCorePortKind he)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `clean_strip_writer` -/

section

/-! # A genuine clean writer retaining the fixed external label carrier

Actual restriction computes the lower state and orientation. Every
numeric label is pulled back through the canonical reconstructed reader,
so reading this record returns the entire original numeric configuration.
No cyclic address, label permutation or original raw oracle is stored.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance numericCleanWriterQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance numericCleanWriterCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {n N : ℕ} (i : Fin N)
  (X : GramNumericLabeledLastRootConfiguration (n+2) N i)
  (hfull : ∀v : GramIntrinsicDamagedVertex X.val.1.1,GramIntrinsicBridgeCore X.val.1.1 v)
  (hc : (gramIntrinsicTaggedCorePort_original (X.val.2 i)).1∈gramIntrinsicCoveredEdges X.val.1.1)
  (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge X.val.1.1
    (gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 i))))
local notation "S" => gramNumericActiveLastState i X
local notation "code" => gramCanonicalCleanLastWriter S hfull hc hlong
local notation "Y" => Prod.snd code
local notation "hfY" => gramCanonicalCleanLastWriter_lower_all_core S hfull hc hlong
local notation "hcY" => gramCanonicalCleanLastWriter_lower_clean S hfull hc hlong
local notation "R" => gramCleanLastStateReader Y hfY hcY (Prod.fst code)
local notation "E" => gramCleanLastStateReaderTaggedPortEquiv Y hfY hcY (Prod.fst code)
local notation "hread" => gramCanonicalCleanLastWriter_reader S hfull hc hlong
local notation "hroot" => gramCleanLastStateReaderTaggedPortEquiv_root Y hfY hcY (Prod.fst code)
local notation "eLower" => gramNumericReconstructedLowerLabels i X Y R E hread
local notation "hiLower" => gramNumericReconstructedLowerLabels_root i X Y R E hread hroot

/-- The actual independent record has one orientation and a proper lower
numeric state. The carrier Fin N is literally unchanged. -/
noncomputable def gramNumericCleanLastWriter :
    Equiv.Perm (Fin 2) × GramNumericLabeledLastRootConfiguration n N i :=
  (Prod.fst code,gramNumericLastStateWithLabels i Y eLower hiLower)

local notation "Z" => Prod.snd (gramNumericCleanLastWriter i X hfull hc hlong)

@[simp] theorem gramNumericCleanLastWriter_orientation :
    (gramNumericCleanLastWriter i X hfull hc hlong).1=Prod.fst code := rfl

@[simp] theorem gramNumericCleanLastWriter_active :
    gramNumericActiveLastState i Z=Y :=
  gramNumericActiveLastState_withLabels i Y eLower hiLower

/-- The computed lower state is genuinely all-core in the canonical
presentation used by the actual numeric reader. -/
theorem gramNumericCleanLastWriter_lower_all_core :
    ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern (gramNumericActiveLastState i Z).1.2.val),
      GramIntrinsicBridgeCore (gramMinimalPattern (gramNumericActiveLastState i Z).1.2.val) v :=
  Eq.mp (congrArg (fun T : GramActualTaggedLastRootConfiguration n=>
    ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern T.1.2.val),
      GramIntrinsicBridgeCore (gramMinimalPattern T.1.2.val) v)
      (gramNumericCleanLastWriter_active i X hfull hc hlong)).symm hfY

/-- Actual lower coverage is derived from the real writer root. -/
theorem gramNumericCleanLastWriter_lower_clean :
    (gramIntrinsicTaggedCorePort_original (gramCleanLastStateCanonicalRoot
      (gramNumericActiveLastState i Z))).1∈
      gramIntrinsicCoveredEdges (gramMinimalPattern (gramNumericActiveLastState i Z).1.2.val) :=
  Eq.mp (congrArg (fun T : GramActualTaggedLastRootConfiguration n=>
    (gramIntrinsicTaggedCorePort_original (gramCleanLastStateCanonicalRoot T)).1∈
      gramIntrinsicCoveredEdges (gramMinimalPattern T.1.2.val))
      (gramNumericCleanLastWriter_active i X hfull hc hlong)).symm hcY

local notation "hfZ" => gramNumericCleanLastWriter_lower_all_core i X hfull hc hlong
local notation "hcZ" => gramNumericCleanLastWriter_lower_clean i X hfull hc hlong

/-- Reading the computed independent record recovers every original raw
mate AND every numeric tag label, including duplicate attachment copies. -/
theorem gramNumericCleanLastWriter_reader :
    gramNumericCleanLastReader i Z hfZ hcZ
      (gramNumericCleanLastWriter i X hfull hc hlong).1=X := by
  have h:=gramNumericCleanLastReader_withLabels i Y eLower hiLower hfY hcY hfZ hcZ (Prod.fst code)
  exact h.trans (gramNumericReconstructedReadback_eq i X Y R E hread hroot)

@[simp] theorem gramNumericCleanLastWriter_deficit :
    gramDimensionDeficit X.val.1.1=gramDimensionDeficit (Z).val.1.1 :=
  gramCanonicalCleanLastWriter_deficit S hfull hc hlong

@[simp] theorem gramNumericCleanLastWriter_weight (d m : ℕ) :
    gramGeneratedColorWeight X.val.1.2.val.val d m=
      ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
        gramGeneratedColorWeight (Z).val.1.2.val.val d m :=
  gramCanonicalCleanLastWriter_weight S hfull hc hlong d m

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `strip_frontier` -/

section

/-! # The actual least positive strip unit or a genuine short terminal

The frontier is computed from the unchanged numeric labels. A positive
unit occurs only at the actual least label of a genuine long physical
segment. Vanishing total units is equivalent to all actual segments
being short whenever an actual tag is present.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance stripFrontierQuotientFintype
    {T : Type*} [Finite T] (s : Setoid T) : Fintype (Quotient s) := Fintype.ofFinite _
noncomputable local instance stripFrontierCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

theorem gramNumericLabeledRepresentative_segment {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i : Fin N) :
    gramIntrinsicTaggedCorePortSegment X.1.1 (X.2 (gramNumericLabeledRepresentative X i)) =
      gramIntrinsicTaggedCorePortSegment X.1.1 (X.2 i) := by
  unfold gramNumericLabeledRepresentative
  exact finiteLabelSegmentRepresentative_segment _ _ _ _

theorem gramNumericLabeledRepresentative_idempotent {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i : Fin N) :
    gramNumericLabeledRepresentative X (gramNumericLabeledRepresentative X i) =
      gramNumericLabeledRepresentative X i := by
  unfold gramNumericLabeledRepresentative
  exact finiteLabelSegmentRepresentative_idempotent _ _ _ i

noncomputable def gramNumericStripActiveLabels {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) : Finset (Fin N) :=
  Finset.univ.filter (fun i => 0 < gramNumericLabeledStripUnits X i)

theorem gramNumericStripActiveLabels_nonempty {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N)
    (h : 0 < gramNumericLabeledTotalStripUnits X) :
    (gramNumericStripActiveLabels X).Nonempty := by
  by_contra hn
  have hz : ∀ i, gramNumericLabeledStripUnits X i = 0 := by
    intro i
    by_contra hi
    apply hn
    exact ⟨i, by simpa only [gramNumericStripActiveLabels, Finset.mem_filter,
      Finset.mem_univ, true_and] using Nat.pos_of_ne_zero hi⟩
  have ht : gramNumericLabeledTotalStripUnits X = 0 := by
    simp only [gramNumericLabeledTotalStripUnits, hz, Finset.sum_const_zero]
  omega

noncomputable def gramNumericStripFirstActive {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N)
    (h : 0 < gramNumericLabeledTotalStripUnits X) : Fin N :=
  (gramNumericStripActiveLabels X).min' (gramNumericStripActiveLabels_nonempty X h)

theorem gramNumericStripFirstActive_pos {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N)
    (h : 0 < gramNumericLabeledTotalStripUnits X) :
    0 < gramNumericLabeledStripUnits X (gramNumericStripFirstActive X h) := by
  have hm := Finset.min'_mem _ (gramNumericStripActiveLabels_nonempty X h)
  exact (Finset.mem_filter.mp hm).2

theorem gramNumericStripFirstActive_spec {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N)
    (h : 0 < gramNumericLabeledTotalStripUnits X) :
    gramNumericLabeledRepresentative X (gramNumericStripFirstActive X h) =
        gramNumericStripFirstActive X h ∧
      4 < Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1
        (gramIntrinsicTaggedCorePortSegment X.1.1 (X.2 (gramNumericStripFirstActive X h)))) :=
  (gramNumericLabeledStripUnits_pos_iff X _).mp (gramNumericStripFirstActive_pos X h)

theorem gramNumericStripFirstActive_le {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N)
    (h : 0 < gramNumericLabeledTotalStripUnits X) (i : Fin N)
    (hi : 0 < gramNumericLabeledStripUnits X i) :
    gramNumericStripFirstActive X h ≤ i := by
  apply Finset.min'_le
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩

theorem gramNumericLabeledTotalStripUnits_eq_zero_iff_labels {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) :
    gramNumericLabeledTotalStripUnits X = 0 ↔
      ∀ i : Fin N, Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1
        (gramIntrinsicTaggedCorePortSegment X.1.1 (X.2 i))) ≤ 4 := by
  constructor
  · intro ht i
    by_contra hi
    let j := gramNumericLabeledRepresentative X i
    have hj : gramNumericLabeledRepresentative X j = j :=
      gramNumericLabeledRepresentative_idempotent X i
    have hs := gramNumericLabeledRepresentative_segment X i
    have hp : 0 < gramNumericLabeledStripUnits X j := by
      apply (gramNumericLabeledStripUnits_pos_iff X j).mpr
      refine ⟨hj, ?_⟩
      change 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1
        (gramIntrinsicTaggedCorePortSegment X.1.1 (X.2 (gramNumericLabeledRepresentative X i))))
      rw [hs]
      omega
    have hb : gramNumericLabeledStripUnits X j ≤ gramNumericLabeledTotalStripUnits X :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  · intro hs
    unfold gramNumericLabeledTotalStripUnits
    apply Finset.sum_eq_zero
    intro i _
    have hn : ¬ 0 < gramNumericLabeledStripUnits X i := by
      intro hp
      have hlong := ((gramNumericLabeledStripUnits_pos_iff X i).mp hp).2
      have hshort := hs i
      omega
    omega

theorem gramNumericLabeledTotalStripUnits_eq_zero_iff_segments {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (r : Fin N) :
    gramNumericLabeledTotalStripUnits X = 0 ↔
      ∀ C : GramIntrinsicCoreSegmentClass X.1.1,
        Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1 C) ≤ 4 := by
  rw [gramNumericLabeledTotalStripUnits_eq_zero_iff_labels]
  constructor
  · intro hs C
    obtain ⟨z, hz⟩ := gramIntrinsicTaggedCorePortSegment_surjective X.1.1 X.1.2.val
      (by omega) ⟨(X.2 r).1.val, (X.2 r).1.property⟩ C
    have hi := hs (X.2.symm z)
    simpa only [Equiv.apply_symm_apply, hz] using hi
  · intro hs i
    exact hs _

/-- The zero-measure branch produces a genuine bounded original minimum.
No raw reconstruction or whole-family equivalence is asserted here. -/
noncomputable def gramNumericStripTerminalScheme {n N : ℕ} (δ : ℕ)
    (X : GramNumericLabeledConfiguration n N) (r : Fin N)
    (hf : ∀ v : GramIntrinsicDamagedVertex X.1.1, GramIntrinsicBridgeCore X.1.1 v)
    (hd : (gramDimensionDeficit X.1.1).toNat = δ)
    (ht : gramNumericLabeledTotalStripUnits X = 0) : GramActualShortCoreScheme δ :=
  gramActualShortCoreSchemeOf δ X.1 ⟨by omega, hf,
    ⟨(X.2 r).1.val, (X.2 r).1.property⟩, hd,
    (gramNumericLabeledTotalStripUnits_eq_zero_iff_segments X r).mp ht⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `strip_state` -/

section

/-! # Actual all-core numeric states through a variable original length

A state is a genuine proper original minimum with all original numeric
attachment tags and a surviving last-root convention. Its measure reads
only computed true segment units. Terminal states are genuine short
original minima. No raw word is stored in an independent code here.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

structure GramNumericStripState (N : ℕ) (r : Fin N) where
  data : Σ n : ℕ, GramNumericLabeledLastRootConfiguration n N r
  all_core : ∀ v : GramIntrinsicDamagedVertex data.2.val.1.1,
    GramIntrinsicBridgeCore data.2.val.1.1 v

namespace GramNumericStripState
variable {N : ℕ} {r : Fin N}
abbrev index (X : GramNumericStripState N r) : ℕ := X.data.1
abbrev word (X : GramNumericStripState N r) :
    GramNumericLabeledLastRootConfiguration X.index N r := X.data.2
abbrev pattern (X : GramNumericStripState N r) := X.word.val.1.1
abbrev pairing (X : GramNumericStripState N r) := X.word.val.1.2.val
noncomputable def units (X : GramNumericStripState N r) : ℕ :=
  gramNumericLabeledTotalStripUnits X.word.val
noncomputable def deficit (X : GramNumericStripState N r) : ℤ :=
  gramDimensionDeficit X.pattern

@[ext] theorem ext (X Y : GramNumericStripState N r) (h : X.data = Y.data) : X = Y := by
  cases X
  cases Y
  cases h
  rfl

noncomputable def reroot (X : GramNumericStripState N r) (i : Fin N) :
    GramNumericStripState N i :=
  ⟨⟨X.index, gramNumericLabeledNormalize X.word.val i⟩,
    gramNumericLabeledNormalize_all_core X.word.val i X.all_core⟩

theorem reroot_units (X : GramNumericStripState N r) (i : Fin N) :
    (X.reroot i).units = X.units :=
  gramNumericLabeledNormalize_totalStripUnits X.word.val i

theorem reroot_deficit (X : GramNumericStripState N r) (i : Fin N) :
    (X.reroot i).deficit = X.deficit :=
  gramNumericLabeledNormalize_deficit X.word.val i

noncomputable def terminalScheme (X : GramNumericStripState N r) (ht : X.units = 0) :
    GramActualShortCoreScheme X.deficit.toNat :=
  gramNumericStripTerminalScheme X.deficit.toNat X.word.val r X.all_core rfl ht

end GramNumericStripState
end EllipsoidFitting.Graph.CompressedLiftGram

end
