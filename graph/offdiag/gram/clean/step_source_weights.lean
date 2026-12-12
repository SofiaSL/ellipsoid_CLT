import graph.offdiag.gram.actual.strip_source_counts
import graph.offdiag.gram.numeric.clean_at_label_equiv
import graph.offdiag.gram.dirty.source_state_segments
import graph.offdiag.gram.rooted.local_word_family
import graph.offdiag.gram.numeric.dirty_at_label_equiv

/-!
# Step source weights

This module collects the following parts, each in its own section:

- `last_reader_source_counts`: Actual original source counts through the complete clean reader
- `at_label_source_weights`: Actual source counts and numerical weight at an arbitrary clean label
- `step_source_weights`: Literal source and finite-weight laws of the actual dynamic clean step
-/

/-! ## `last_reader_source_counts` -/

section

/-! # Actual original source counts through the complete clean reader

The true insertion adds two covered original edges and retains every
dirty edge. Computed normalization and canonical minimum casts preserve
both counts, including all actual labels in the numeric reader.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section Canonical
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
  (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern W),
    GramIntrinsicBridgeCore (gramMinimalPattern W) v)
  (hc : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCoveredEdges (gramMinimalPattern W))
  (π : Equiv.Perm (Fin 2))
local notation "a" => (Subtype.mk (gramIntrinsicTaggedCorePort_original z) hc :
  GramCleanIncidencePort (gramMinimalPattern W))
local notation "B" => gramCleanIncidencePortBlock (gramMinimalPattern W) a
local notation "S" => gramSampleEndpointClass (gramMinimalPattern W) (Subtype.val a)
local notation "A" => gramCleanIncidencePortBoundary (gramMinimalPattern W) a
local notation "Q" => gramCorePathInsertedPattern p W B S A π
local notation "U" => gramCorePathInsertedPairing p W B S A π
local notation "T" => gramCorePathTaggedPortEquiv p W B S A π
  (hfull (Sum.inr (Sum.inl B))) (hfull (Sum.inl S))
local notation "i" => Prod.fst (gramIntrinsicTaggedCorePort_original (T z))
local notation "r" => gramSingletonRotation i

 theorem gramCanonicalCleanLastReader_covered_card :
    (gramIntrinsicCoveredEdges (gramCanonicalCleanLastReader p W z hfull hc π).1.1).card=
      (gramIntrinsicCoveredEdges (gramMinimalPattern W)).card+2:=by
  change (gramIntrinsicCoveredEdges ((Q).cyclicReindex r)).card=_
  rw [gramIntrinsicCoveredEdges_card_cyclic Q r (gramSingletonRotation_next i),gramCorePathCoveredEdges_card]

 theorem gramCanonicalCleanLastReader_dirty_card :
    (gramIntrinsicDirtyOriginalEdges (gramCanonicalCleanLastReader p W z hfull hc π).1.1).card=
      (gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W)).card:=by
  change (gramIntrinsicDirtyOriginalEdges ((Q).cyclicReindex r)).card=_
  rw [gramIntrinsicDirtyOriginalEdges_card_cyclic Q r (gramSingletonRotation_next i),gramCorePathDirtyOriginalEdges_card]
end Canonical

section Actual
variable {n : ℕ} (X : GramActualTaggedLastRootConfiguration n)
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern X.1.2.val),
    GramIntrinsicBridgeCore (gramMinimalPattern X.1.2.val) v)
  (hc : (gramIntrinsicTaggedCorePort_original (gramCleanLastStateCanonicalRoot X)).1∈
    gramIntrinsicCoveredEdges (gramMinimalPattern X.1.2.val))
  (π : Equiv.Perm (Fin 2))

 theorem gramCleanLastStateReader_covered_card :
    (gramIntrinsicCoveredEdges (gramCleanLastStateReader X hfull hc π).1.1).card=
      (gramIntrinsicCoveredEdges X.1.1).card+2:=
  (gramCanonicalCleanLastReader_covered_card X.1.1 X.1.2.val
    (gramCleanLastStateCanonicalRoot X) hfull hc π).trans
      (congrArg (fun p : GramWickPattern (n+1)=>(gramIntrinsicCoveredEdges p).card+2) X.1.2.property)

 theorem gramCleanLastStateReader_dirty_card :
    (gramIntrinsicDirtyOriginalEdges (gramCleanLastStateReader X hfull hc π).1.1).card=
      (gramIntrinsicDirtyOriginalEdges X.1.1).card:=
  (gramCanonicalCleanLastReader_dirty_card X.1.1 X.1.2.val
    (gramCleanLastStateCanonicalRoot X) hfull hc π).trans
      (congrArg (fun p : GramWickPattern (n+1)=>(gramIntrinsicDirtyOriginalEdges p).card) X.1.2.property)
end Actual

section Numeric
variable {n N : ℕ} (i : Fin N)
  (X : GramNumericLabeledLastRootConfiguration n N i)
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern (gramNumericActiveLastState i X).1.2.val),
    GramIntrinsicBridgeCore (gramMinimalPattern (gramNumericActiveLastState i X).1.2.val) v)
  (hc : (gramIntrinsicTaggedCorePort_original
      (gramCleanLastStateCanonicalRoot (gramNumericActiveLastState i X))).1∈
    gramIntrinsicCoveredEdges (gramMinimalPattern (gramNumericActiveLastState i X).1.2.val))
  (π : Equiv.Perm (Fin 2))

 theorem gramNumericCleanLastReader_covered_card :
    (gramIntrinsicCoveredEdges (gramNumericCleanLastReader i X hfull hc π).val.1.1).card=
      (gramIntrinsicCoveredEdges X.val.1.1).card+2:=
  gramCleanLastStateReader_covered_card (gramNumericActiveLastState i X) hfull hc π

 theorem gramNumericCleanLastReader_dirty_card :
    (gramIntrinsicDirtyOriginalEdges (gramNumericCleanLastReader i X hfull hc π).val.1.1).card=
      (gramIntrinsicDirtyOriginalEdges X.val.1.1).card:=
  gramCleanLastStateReader_dirty_card (gramNumericActiveLastState i X) hfull hc π
end Numeric

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `at_label_source_weights` -/

section

/-! # Actual source counts and numerical weight at an arbitrary clean label

The proved normalize/read/restore equality transfers both literal original
source counts and the genuine finite-color weight. Normalization changes
no count or weight; the real clean insertion adds precisely two covered
originals and costs its exact orientation-specific finite factor.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramNumericCleanAtLabelEquiv_covered_card (n : ℕ) {N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × GramNumericCleanEnabledAt n N r i) :
    (gramIntrinsicCoveredEdges (gramNumericCleanAtLabelEquiv n r i u).val.val.1.1).card=
      (gramIntrinsicCoveredEdges u.2.val.val.1.1).card+2:=by
  have hread:=gramNumericCleanLastReader_covered_card i
    (gramNumericLabeledNormalize u.2.val.val i) u.2.property.1 u.2.property.2.1 u.1
  have hnorm:=gramNumericLabeledNormalize_covered_card
    (gramNumericCleanLastReader i (gramNumericLabeledNormalize u.2.val.val i)
      u.2.property.1 u.2.property.2.1 u.1).val r
  have hstart:=gramNumericLabeledNormalize_covered_card u.2.val.val i
  exact (congrArg (fun Y : GramNumericLabeledLastRootConfiguration (n+2) N r=>
    (gramIntrinsicCoveredEdges Y.val.1.1).card) (gramNumericCleanAtLabelEquiv_apply n r i u)).trans
      (hnorm.trans (hread.trans (congrArg (fun a : ℕ=>a+2) hstart)))

 theorem gramNumericCleanAtLabelEquiv_dirty_card (n : ℕ) {N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × GramNumericCleanEnabledAt n N r i) :
    (gramIntrinsicDirtyOriginalEdges (gramNumericCleanAtLabelEquiv n r i u).val.val.1.1).card=
      (gramIntrinsicDirtyOriginalEdges u.2.val.val.1.1).card:=by
  have h:=gramNumericCleanAtLabelEquiv_covered_card n r i u
  have hn:=gramIntrinsicDirtyOriginalEdges_card_add_covered (gramNumericCleanAtLabelEquiv n r i u).val.val.1.1
  have ho:=gramIntrinsicDirtyOriginalEdges_card_add_covered u.2.val.val.1.1
  omega

 theorem gramNumericCleanAtLabelEquiv_generatedWeight (n : ℕ) {N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × GramNumericCleanEnabledAt n N r i) (d m : ℕ) :
    gramGeneratedColorWeight (gramNumericCleanAtLabelEquiv n r i u).val.val.1.2.val.val d m=
      ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
        gramGeneratedColorWeight u.2.val.val.1.2.val.val d m:=by
  have hread:=gramNumericCleanLastReader_weight i
    (gramNumericLabeledNormalize u.2.val.val i) u.2.property.1 u.2.property.2.1 u.1 d m
  have hnorm:=gramNumericLabeledNormalize_weight
    (gramNumericCleanLastReader i (gramNumericLabeledNormalize u.2.val.val i)
      u.2.property.1 u.2.property.2.1 u.1).val r d m
  have hstart:=gramNumericLabeledNormalize_weight u.2.val.val i d m
  exact (congrArg (fun Y : GramNumericLabeledLastRootConfiguration (n+2) N r=>
    gramGeneratedColorWeight Y.val.1.2.val.val d m) (gramNumericCleanAtLabelEquiv_apply n r i u)).trans
      (hnorm.trans (hread.trans (congrArg
        (fun a : ℝ=>((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*a) hstart)))

 theorem gramNumericCleanAtLabelEquiv_weight (n : ℕ) {N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × GramNumericCleanEnabledAt n N r i) (d m : ℕ) :
    gramMinimalColorWeight (gramNumericCleanAtLabelEquiv n r i u).val.val.1 d m=
      ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
        gramMinimalColorWeight u.2.val.val.1 d m:=by
  simpa only [gramMinimalColorWeight_eq_generated,gramMinimalConfigurationRaw] using
    gramNumericCleanAtLabelEquiv_generatedWeight n r i u d m

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `step_source_weights` -/

section

/-! # Literal source and finite-weight laws of the actual dynamic clean step

The public exact actual data equality transports the proved fixed-index
reader laws to variable-length actual states. These are the local
coefficient metadata consumed by the already proved global codec.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramNumericCleanStripStepRead_covered_card {N : ℕ} (r i : Fin N)
    (u : GramNumericCleanStepInput r i) :
    (gramIntrinsicCoveredEdges (gramNumericCleanStripStepRead r i u).val.pattern).card=
      (gramIntrinsicCoveredEdges u.2.val.pattern).card+2:=by
  have hd:=congrArg (fun D : Σn : ℕ,GramNumericLabeledLastRootConfiguration n N r=>
    (gramIntrinsicCoveredEdges D.2.val.1.1).card) (gramNumericCleanStripStepRead_data r i u)
  exact hd.trans (gramNumericCleanAtLabelEquiv_covered_card
    (gramNumericCleanStripStepPayload r i u).1 r i (gramNumericCleanStripStepPayload r i u).2)

 theorem gramNumericCleanStripStepRead_dirty_card {N : ℕ} (r i : Fin N)
    (u : GramNumericCleanStepInput r i) :
    (gramIntrinsicDirtyOriginalEdges (gramNumericCleanStripStepRead r i u).val.pattern).card=
      (gramIntrinsicDirtyOriginalEdges u.2.val.pattern).card:=by
  have hd:=congrArg (fun D : Σn : ℕ,GramNumericLabeledLastRootConfiguration n N r=>
    (gramIntrinsicDirtyOriginalEdges D.2.val.1.1).card) (gramNumericCleanStripStepRead_data r i u)
  exact hd.trans (gramNumericCleanAtLabelEquiv_dirty_card
    (gramNumericCleanStripStepPayload r i u).1 r i (gramNumericCleanStripStepPayload r i u).2)

 theorem gramNumericCleanStripStepRead_weight {N : ℕ} (r i : Fin N)
    (u : GramNumericCleanStepInput r i) (d m : ℕ) :
    gramMinimalColorWeight (gramNumericCleanStripStepRead r i u).val.word.val.1 d m=
      ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
        gramMinimalColorWeight u.2.val.word.val.1 d m:=by
  have hd:=congrArg (fun D : Σn : ℕ,GramNumericLabeledLastRootConfiguration n N r=>
    gramMinimalColorWeight D.2.val.1 d m) (gramNumericCleanStripStepRead_data r i u)
  exact hd.trans (gramNumericCleanAtLabelEquiv_weight
    (gramNumericCleanStripStepPayload r i u).1 r i (gramNumericCleanStripStepPayload r i u).2 d m)

 theorem gramNumericCleanStripStepEquiv_covered_card {N : ℕ} (r i : Fin N)
    (u : GramNumericCleanStepInput r i) :
    (gramIntrinsicCoveredEdges (gramNumericCleanStripStepEquiv r i u).val.pattern).card=
      (gramIntrinsicCoveredEdges u.2.val.pattern).card+2:=
  gramNumericCleanStripStepRead_covered_card r i u

 theorem gramNumericCleanStripStepEquiv_weight {N : ℕ} (r i : Fin N)
    (u : GramNumericCleanStepInput r i) (d m : ℕ) :
    gramMinimalColorWeight (gramNumericCleanStripStepEquiv r i u).val.word.val.1 d m=
      ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
        gramMinimalColorWeight u.2.val.word.val.1 d m:=
  gramNumericCleanStripStepRead_weight r i u d m

end EllipsoidFitting.Graph.CompressedLiftGram

end
