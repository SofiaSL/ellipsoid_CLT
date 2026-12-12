import graph.offdiag.gram.numeric.dirty_at_label_equiv
import graph.offdiag.gram.dirty.source_state_segments
import graph.offdiag.gram.rooted.local_word_family
import graph.offdiag.gram.numeric.native_degree_fibers

/-!
# Step source weights

This module collects the following parts, each in its own section:

- `at_label_source_weights`: Literal source counts and finite weight at an arbitrary dirty label
- `step_source_weights`: Literal source and finite-weight laws of the actual dynamic dirty step
-/

/-! ## `at_label_source_weights` -/

section

/-! # Literal source counts and finite weight at an arbitrary dirty label

The genuine source/target dirty primitive is already a full equivalence.
Its normalize/read/restore value preserves covered originals, adds one
dirty original and costs exactly m/d² per actual orientation.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramNumericLabeledNormalize_minimalWeight {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i : Fin N) (d m : ℕ) :
    gramMinimalColorWeight (gramNumericLabeledNormalize X i).val.1 d m=
      gramMinimalColorWeight X.1 d m:=by
  simpa only [gramMinimalColorWeight_eq_generated,gramMinimalConfigurationRaw] using
    gramNumericLabeledNormalize_weight X i d m

 theorem gramNumericDirtyAtLabelEquiv_covered_card (n : ℕ) {N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × GramNumericDirtyEnabledAt n N r i) :
    (gramIntrinsicCoveredEdges (gramNumericDirtyAtLabelEquiv n r i u).val.val.1.1).card=
      (gramIntrinsicCoveredEdges u.2.val.val.1.1).card:=by
  have hread:=gramNumericDirtyLastReader_covered_card i
    (gramNumericLabeledNormalize u.2.val.val i) u.2.property.1 u.2.property.2.1
      u.2.property.2.2 u.1
  have hnorm:=gramNumericLabeledNormalize_covered_card
    (gramNumericDirtyLastReader i (gramNumericLabeledNormalize u.2.val.val i)
      u.2.property.1 u.2.property.2.1 u.2.property.2.2 u.1).val r
  have hstart:=gramNumericLabeledNormalize_covered_card u.2.val.val i
  exact (congrArg (fun Y : GramNumericLabeledLastRootConfiguration (n+1) N r=>
    (gramIntrinsicCoveredEdges Y.val.1.1).card) (gramNumericDirtyAtLabelEquiv_apply n r i u)).trans
      (hnorm.trans (hread.trans hstart))

 theorem gramNumericDirtyAtLabelEquiv_dirty_card (n : ℕ) {N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × GramNumericDirtyEnabledAt n N r i) :
    (gramIntrinsicDirtyOriginalEdges (gramNumericDirtyAtLabelEquiv n r i u).val.val.1.1).card=
      (gramIntrinsicDirtyOriginalEdges u.2.val.val.1.1).card+1:=by
  have h:=gramNumericDirtyAtLabelEquiv_covered_card n r i u
  have hn:=gramIntrinsicDirtyOriginalEdges_card_add_covered (gramNumericDirtyAtLabelEquiv n r i u).val.val.1.1
  have ho:=gramIntrinsicDirtyOriginalEdges_card_add_covered u.2.val.val.1.1
  omega

 theorem gramNumericDirtyAtLabelEquiv_weight (n : ℕ) {N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × GramNumericDirtyEnabledAt n N r i) (d m : ℕ) :
    gramMinimalColorWeight (gramNumericDirtyAtLabelEquiv n r i u).val.val.1 d m=
      ((m : ℝ)*(d : ℝ)⁻¹^2)*gramMinimalColorWeight u.2.val.val.1 d m:=by
  have hread:=gramNumericDirtyLastReader_weight i
    (gramNumericLabeledNormalize u.2.val.val i) u.2.property.1 u.2.property.2.1
      u.2.property.2.2 u.1 d m
  have hnorm:=gramNumericLabeledNormalize_minimalWeight
    (gramNumericDirtyLastReader i (gramNumericLabeledNormalize u.2.val.val i)
      u.2.property.1 u.2.property.2.1 u.2.property.2.2 u.1).val r d m
  have hstart:=gramNumericLabeledNormalize_minimalWeight u.2.val.val i d m
  exact (congrArg (fun Y : GramNumericLabeledLastRootConfiguration (n+1) N r=>
    gramMinimalColorWeight Y.val.1 d m) (gramNumericDirtyAtLabelEquiv_apply n r i u)).trans
      (hnorm.trans (hread.trans (congrArg (fun a : ℝ=>((m : ℝ)*(d : ℝ)⁻¹^2)*a) hstart)))

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `step_source_weights` -/

section

/-! # Literal source and finite-weight laws of the actual dynamic dirty step

The public exact actual data equality transports the proved fixed-index
reader laws to variable-length actual states. These are the local
coefficient metadata consumed by the already proved global codec.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramNumericDirtyStripStepRead_covered_card {N : ℕ} (r i : Fin N)
    (u : GramNumericDirtyStepInput r i) :
    (gramIntrinsicCoveredEdges (gramNumericDirtyStripStepRead r i u).val.pattern).card=
      (gramIntrinsicCoveredEdges u.2.val.pattern).card:=by
  have hd:=congrArg (fun D : Σn : ℕ,GramNumericLabeledLastRootConfiguration n N r=>
    (gramIntrinsicCoveredEdges D.2.val.1.1).card) (gramNumericDirtyStripStepRead_data r i u)
  exact hd.trans (gramNumericDirtyAtLabelEquiv_covered_card
    (gramNumericDirtyStripStepPayload r i u).1 r i (gramNumericDirtyStripStepPayload r i u).2)

 theorem gramNumericDirtyStripStepRead_dirty_card {N : ℕ} (r i : Fin N)
    (u : GramNumericDirtyStepInput r i) :
    (gramIntrinsicDirtyOriginalEdges (gramNumericDirtyStripStepRead r i u).val.pattern).card=
      (gramIntrinsicDirtyOriginalEdges u.2.val.pattern).card+1:=by
  have hd:=congrArg (fun D : Σn : ℕ,GramNumericLabeledLastRootConfiguration n N r=>
    (gramIntrinsicDirtyOriginalEdges D.2.val.1.1).card) (gramNumericDirtyStripStepRead_data r i u)
  exact hd.trans (gramNumericDirtyAtLabelEquiv_dirty_card
    (gramNumericDirtyStripStepPayload r i u).1 r i (gramNumericDirtyStripStepPayload r i u).2)

 theorem gramNumericDirtyStripStepRead_weight {N : ℕ} (r i : Fin N)
    (u : GramNumericDirtyStepInput r i) (d m : ℕ) :
    gramMinimalColorWeight (gramNumericDirtyStripStepRead r i u).val.word.val.1 d m=
      ((m : ℝ)*(d : ℝ)⁻¹^2)*
        gramMinimalColorWeight u.2.val.word.val.1 d m:=by
  have hd:=congrArg (fun D : Σn : ℕ,GramNumericLabeledLastRootConfiguration n N r=>
    gramMinimalColorWeight D.2.val.1 d m) (gramNumericDirtyStripStepRead_data r i u)
  exact hd.trans (gramNumericDirtyAtLabelEquiv_weight
    (gramNumericDirtyStripStepPayload r i u).1 r i (gramNumericDirtyStripStepPayload r i u).2 d m)

 theorem gramNumericDirtyStripStepEquiv_covered_card {N : ℕ} (r i : Fin N)
    (u : GramNumericDirtyStepInput r i) :
    (gramIntrinsicCoveredEdges (gramNumericDirtyStripStepEquiv r i u).val.pattern).card=
      (gramIntrinsicCoveredEdges u.2.val.pattern).card:=
  gramNumericDirtyStripStepRead_covered_card r i u

 theorem gramNumericDirtyStripStepEquiv_weight {N : ℕ} (r i : Fin N)
    (u : GramNumericDirtyStepInput r i) (d m : ℕ) :
    gramMinimalColorWeight (gramNumericDirtyStripStepEquiv r i u).val.word.val.1 d m=
      ((m : ℝ)*(d : ℝ)⁻¹^2)*
        gramMinimalColorWeight u.2.val.word.val.1 d m:=
  gramNumericDirtyStripStepRead_weight r i u d m

end EllipsoidFitting.Graph.CompressedLiftGram

end
