import graph.offdiag.gram.numeric.labeled
import graph.offdiag.gram.clean.last_writer_tags
import graph.numeric
import graph.offdiag.gram.clean.last_state

/-!
# Clean at label equiv

This module collects the following parts, each in its own section:

- `active_last_state`: Actual active last states with a fixed numeric label carrier
- `clean_strip_reader`: Actual clean reader retaining every fixed numeric tag label
- `clean_primitive_equiv`: A genuine independent clean primitive at any fixed numeric label
- `clean_reader_coherence`: Literal coherence when all labels are restored around an actual state
- `clean_strip_units`: A clean numeric primitive adds exactly one actual scheduled unit
- `clean_at_label_equiv`: A genuine clean primitive at any active label, restoring the root
-/

/-! ## `active_last_state` -/

section

/-! # Actual active last states with a fixed numeric label carrier

Passing to the selected genuine last tag forgets no numeric labels: the
label equivalence remains separately available and reconstructs the whole
numeric configuration. These are literal state conversions, not an
assumed graph decoder or a strip-family equivalence.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- The actual last-rooted state at the fixed active numeric label. -/
noncomputable def gramNumericActiveLastState {n N : ℕ} (i : Fin N)
    (X : GramNumericLabeledLastRootConfiguration n N i) :
    GramActualTaggedLastRootConfiguration n :=
  ⟨X.val.1,⟨X.val.2 i,X.property⟩⟩

/-- Restore all fixed numeric labels around a genuine actual last state. -/
noncomputable def gramNumericLastStateWithLabels {n N : ℕ} (i : Fin N)
    (Y : GramActualTaggedLastRootConfiguration n)
    (e : Fin N ≃ GramIntrinsicTaggedCorePort Y.1.1) (hi : e i=Y.2.val) :
    GramNumericLabeledLastRootConfiguration n N i :=
  ⟨⟨Y.1,e⟩,(congrArg (fun z=> (gramIntrinsicTaggedCorePort_original z).1) hi).trans Y.2.property⟩

@[simp] theorem gramNumericActiveLastState_root {n N : ℕ} (i : Fin N)
    (X : GramNumericLabeledLastRootConfiguration n N i) :
    (gramNumericActiveLastState i X).2.val=X.val.2 i := rfl

@[simp] theorem gramNumericLastStateWithLabels_labels {n N : ℕ} (i : Fin N)
    (Y : GramActualTaggedLastRootConfiguration n)
    (e : Fin N ≃ GramIntrinsicTaggedCorePort Y.1.1) (hi : e i=Y.2.val) :
    (gramNumericLastStateWithLabels i Y e hi).val.2=e := rfl

@[simp] theorem gramNumericActiveLastState_withLabels {n N : ℕ} (i : Fin N)
    (Y : GramActualTaggedLastRootConfiguration n)
    (e : Fin N ≃ GramIntrinsicTaggedCorePort Y.1.1) (hi : e i=Y.2.val) :
    gramNumericActiveLastState i (gramNumericLastStateWithLabels i Y e hi)=Y := by
  apply gramActualTaggedLastRootConfiguration_ext
  · rfl
  · exact congrArg (fun z=>(gramIntrinsicTaggedCorePort_original z).2) hi
  · exact congrArg gramIntrinsicTaggedCorePortKind hi

@[simp] theorem gramNumericLastStateWithLabels_active {n N : ℕ} (i : Fin N)
    (X : GramNumericLabeledLastRootConfiguration n N i) :
    gramNumericLastStateWithLabels i (gramNumericActiveLastState i X) X.val.2 rfl=X := rfl

/-- Literal raw mates and all original tagged endpoints/kinds determine
an actual numeric-last state; no independent endpoint labels are supplied. -/
theorem gramNumericLabeledLastRootConfiguration_ext {n N : ℕ} (i : Fin N)
    (X Y : GramNumericLabeledLastRootConfiguration n N i)
    (hraw : X.val.1.2.val.val=Y.val.1.2.val.val)
    (hport : ∀j,gramIntrinsicTaggedCorePort_original (X.val.2 j)=
      gramIntrinsicTaggedCorePort_original (Y.val.2 j))
    (hkind : ∀j,gramIntrinsicTaggedCorePortKind (X.val.2 j)=
      gramIntrinsicTaggedCorePortKind (Y.val.2 j)) : X=Y :=
  Subtype.ext (gramNumericLabeledConfiguration_ext X.val Y.val hraw hport hkind)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `clean_strip_reader` -/

section

/-! # Actual clean reader retaining every fixed numeric tag label

The active last state supplies the actual independent primitive. All
external Fin N labels are composed with its proved all-tag equivalence;
no label permutation, chart selector or cyclic address is stored.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance numericCleanReaderQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance numericCleanReaderCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {n N : ℕ} (i : Fin N)
  (X : GramNumericLabeledLastRootConfiguration n N i)
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern (gramNumericActiveLastState i X).1.2.val),
    GramIntrinsicBridgeCore (gramMinimalPattern (gramNumericActiveLastState i X).1.2.val) v)
  (hc : (gramIntrinsicTaggedCorePort_original
      (gramCleanLastStateCanonicalRoot (gramNumericActiveLastState i X))).1∈
    gramIntrinsicCoveredEdges (gramMinimalPattern (gramNumericActiveLastState i X).1.2.val))
  (π : Equiv.Perm (Fin 2))
local notation "S" => gramNumericActiveLastState i X
local notation "Y" => gramCleanLastStateReader S hfull hc π
local notation "E" => gramCleanLastStateReaderTaggedPortEquiv S hfull hc π

/-- A genuine fixed-carrier clean primitive, at its actual active label. -/
noncomputable def gramNumericCleanLastReader :
    GramNumericLabeledLastRootConfiguration (n+2) N i :=
  gramNumericLastStateWithLabels i Y (X.val.2.trans E)
    (gramCleanLastStateReaderTaggedPortEquiv_root S hfull hc π)

@[simp] theorem gramNumericCleanLastReader_minimum :
    (gramNumericCleanLastReader i X hfull hc π).val.1=(Y).1 := rfl

@[simp] theorem gramNumericCleanLastReader_label (j : Fin N) :
    (gramNumericCleanLastReader i X hfull hc π).val.2 j=E (X.val.2 j) := rfl

@[simp] theorem gramNumericCleanLastReader_active :
    gramNumericActiveLastState i (gramNumericCleanLastReader i X hfull hc π)=Y :=
  gramNumericActiveLastState_withLabels i Y (X.val.2.trans E)
    (gramCleanLastStateReaderTaggedPortEquiv_root S hfull hc π)

theorem gramNumericCleanLastReader_all_core :
    ∀v : GramIntrinsicDamagedVertex (gramNumericCleanLastReader i X hfull hc π).val.1.1,
      GramIntrinsicBridgeCore (gramNumericCleanLastReader i X hfull hc π).val.1.1 v :=
  gramCleanLastStateReader_all_core S hfull hc π

@[simp] theorem gramNumericCleanLastReader_deficit :
    gramDimensionDeficit (gramNumericCleanLastReader i X hfull hc π).val.1.1=
      gramDimensionDeficit X.val.1.1 :=
  gramCleanLastStateReader_deficit S hfull hc π

@[simp] theorem gramNumericCleanLastReader_weight (d m : ℕ) :
    gramGeneratedColorWeight (gramNumericCleanLastReader i X hfull hc π).val.1.2.val.val d m=
      ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
        gramGeneratedColorWeight X.val.1.2.val.val d m :=
  gramCleanLastStateReader_weight S hfull hc π d m

@[simp] theorem gramNumericCleanLastReader_label_side (j : Fin N) :
    (gramIntrinsicTaggedCorePort_original ((gramNumericCleanLastReader i X hfull hc π).val.2 j)).2=
      (gramIntrinsicTaggedCorePort_original (X.val.2 j)).2 :=
  gramCleanLastStateReaderTaggedPortEquiv_side S hfull hc π (X.val.2 j)

@[simp] theorem gramNumericCleanLastReader_label_kind (j : Fin N) :
    gramIntrinsicTaggedCorePortKind ((gramNumericCleanLastReader i X hfull hc π).val.2 j)=
      gramIntrinsicTaggedCorePortKind (X.val.2 j) :=
  gramCleanLastStateReaderTaggedPortEquiv_kind S hfull hc π (X.val.2 j)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `clean_primitive_equiv` -/

section

/-! # A genuine independent clean primitive at any fixed numeric label

The proved scalar primitive is lifted through its constructed all-tag
map. Exact actual-state/label presentation equivalences identify the
result with fixed Fin N numeric configurations. Thus both inverse laws
retain every real label, with no permutation symbol or decoder premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance numericCleanEquivQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance numericCleanEquivCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

abbrev GramNumericCleanEnabledState (n N : ℕ) (i : Fin N) :=
  {X : GramNumericLabeledLastRootConfiguration n N i //
    GramCleanStateEnabled (gramNumericActiveLastState i X)}

abbrev GramNumericCleanLongState (n N : ℕ) (i : Fin N) :=
  {X : GramNumericLabeledLastRootConfiguration (n+2) N i //
    GramCleanStateLong (gramNumericActiveLastState i X)}

abbrev GramCleanLabeledEnabledRecord (n N : ℕ) (i : Fin N) :=
  Σu : Equiv.Perm (Fin 2) × GramCleanEnabledLastState n,
    NumericRootedLabels (GramIntrinsicTaggedCorePort u.2.val.1.1) i u.2.val.2.val

abbrev GramCleanLabeledLongState (n N : ℕ) (i : Fin N) :=
  ΣX : GramCleanLongLastState n,
    NumericRootedLabels (GramIntrinsicTaggedCorePort X.val.1.1) i X.val.2.val

/-- The concrete scalar family and its concrete all-tag map, lifted by
proved finite-label algebra. No graph-level equivalence is assumed. -/
noncomputable def gramCleanLabeledPrimitiveEquiv (n : ℕ) {N : ℕ} (i : Fin N) :
    GramCleanLabeledEnabledRecord n N i ≃ GramCleanLabeledLongState n N i :=
  numericRootedLabelSigmaEquiv i (gramCleanLastPrimitiveEquiv n)
    (fun u=>GramIntrinsicTaggedCorePort u.2.val.1.1)
    (fun X=>GramIntrinsicTaggedCorePort X.val.1.1)
    (fun u=>u.2.val.2.val) (fun X=>X.val.2.val)
    (fun u=>gramCleanLastStateReaderTaggedPortEquiv u.2.val u.2.property.1 u.2.property.2.1 u.1)
    (fun u=>gramCleanLastStateReaderTaggedPortEquiv_root u.2.val u.2.property.1 u.2.property.2.1 u.1)

/-- Literal source presentation: the orientation is the sole new symbol. -/
noncomputable def gramNumericCleanEnabledLabelsEquiv (n : ℕ) {N : ℕ} (i : Fin N) :
    (Equiv.Perm (Fin 2) × GramNumericCleanEnabledState n N i) ≃
      GramCleanLabeledEnabledRecord n N i where
  toFun u:=⟨(u.1,⟨gramNumericActiveLastState i u.2.val,u.2.property⟩),⟨u.2.val.val.2,rfl⟩⟩
  invFun u:=
    ⟨u.1.1,⟨gramNumericLastStateWithLabels i u.1.2.val u.2.val u.2.property,
      Eq.mp (congrArg (fun T : GramActualTaggedLastRootConfiguration n=>GramCleanStateEnabled T)
        (gramNumericActiveLastState_withLabels i u.1.2.val u.2.val u.2.property)).symm
          u.1.2.property⟩⟩
  left_inv u:=by
    rcases u with ⟨π,⟨X,hX⟩⟩
    rfl
  right_inv u:=by
    rcases u with ⟨⟨π,⟨⟨A,⟨z,hz⟩⟩,hY⟩⟩,⟨e,he⟩⟩
    change Fin N ≃ GramIntrinsicTaggedCorePort A.1 at e
    change e i=z at he
    subst z
    rfl

/-- Literal target presentation retains every actual numeric label. -/
noncomputable def gramNumericCleanLongLabelsEquiv (n : ℕ) {N : ℕ} (i : Fin N) :
    GramNumericCleanLongState n N i ≃ GramCleanLabeledLongState n N i where
  toFun X:=⟨⟨gramNumericActiveLastState i X.val,X.property⟩,⟨X.val.val.2,rfl⟩⟩
  invFun X:=⟨gramNumericLastStateWithLabels i X.1.val X.2.val X.2.property,
    Eq.mp (congrArg (fun T : GramActualTaggedLastRootConfiguration (n+2)=>GramCleanStateLong T)
      (gramNumericActiveLastState_withLabels i X.1.val X.2.val X.2.property)).symm
        X.1.property⟩
  left_inv X:=by
    rcases X with ⟨X,hX⟩
    rfl
  right_inv X:=by
    rcases X with ⟨⟨⟨A,⟨z,hz⟩⟩,hY⟩,⟨e,he⟩⟩
    change Fin N ≃ GramIntrinsicTaggedCorePort A.1 at e
    change e i=z at he
    subst z
    rfl

/-- Both inverse laws are consequences of actual mate restriction and
literal all-tag transport. The external carrier Fin N is fixed. -/
noncomputable def gramNumericCleanPrimitiveEquiv (n : ℕ) {N : ℕ} (i : Fin N) :
    (Equiv.Perm (Fin 2) × GramNumericCleanEnabledState n N i) ≃
      GramNumericCleanLongState n N i :=
  ((gramNumericCleanEnabledLabelsEquiv n i).trans (gramCleanLabeledPrimitiveEquiv n i)).trans
    (gramNumericCleanLongLabelsEquiv n i).symm

/-- The forward map is the genuine independent numeric clean reader. -/
theorem gramNumericCleanPrimitiveEquiv_apply (n : ℕ) {N : ℕ} (i : Fin N)
    (u : Equiv.Perm (Fin 2) × GramNumericCleanEnabledState n N i) :
    (gramNumericCleanPrimitiveEquiv n i u).val=
      gramNumericCleanLastReader i u.2.val u.2.property.1 u.2.property.2.1 u.1 := rfl

/-- The inverse's orientation is read from the actual canonical boundary
writer, not independently chosen at the numeric level. -/
theorem gramNumericCleanPrimitiveEquiv_symm_orientation (n : ℕ) {N : ℕ} (i : Fin N)
    (X : GramNumericCleanLongState n N i) :
    ((gramNumericCleanPrimitiveEquiv n i).symm X).1=
      (gramCanonicalCleanLastWriter (gramNumericActiveLastState i X.val)
        X.property.1 X.property.2.1 X.property.2.2).1 := rfl

/-- The inverse's lower word is the actual restricted proper minimum. -/
theorem gramNumericCleanPrimitiveEquiv_symm_raw (n : ℕ) {N : ℕ} (i : Fin N)
    (X : GramNumericCleanLongState n N i) :
    ((gramNumericCleanPrimitiveEquiv n i).symm X).2.val.val.1.2.val.val=
      (gramCanonicalCleanLastWriter (gramNumericActiveLastState i X.val)
        X.property.1 X.property.2.1 X.property.2.2).2.1.2.val.val := rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `clean_reader_coherence` -/

section

/-! # Literal coherence when all labels are restored around an actual state

The active numeric tag is the given actual root by a proved equality.
Destructing that equality identifies the two presentations definitionally;
no generated-kernel, chart or output-equivalence premise is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance numericCleanCoherenceQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance numericCleanCoherenceCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {n N : ℕ} (i : Fin N) (Y : GramActualTaggedLastRootConfiguration n)
  (e : Fin N ≃ GramIntrinsicTaggedCorePort Y.1.1) (hi : e i=Y.2.val)
  (hfY : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern Y.1.2.val),
    GramIntrinsicBridgeCore (gramMinimalPattern Y.1.2.val) v)
  (hcY : (gramIntrinsicTaggedCorePort_original (gramCleanLastStateCanonicalRoot Y)).1∈
    gramIntrinsicCoveredEdges (gramMinimalPattern Y.1.2.val))
  (hfW : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern
      (gramNumericActiveLastState i (gramNumericLastStateWithLabels i Y e hi)).1.2.val),
    GramIntrinsicBridgeCore (gramMinimalPattern
      (gramNumericActiveLastState i (gramNumericLastStateWithLabels i Y e hi)).1.2.val) v)
  (hcW : (gramIntrinsicTaggedCorePort_original (gramCleanLastStateCanonicalRoot
      (gramNumericActiveLastState i (gramNumericLastStateWithLabels i Y e hi)))).1∈
    gramIntrinsicCoveredEdges (gramMinimalPattern
      (gramNumericActiveLastState i (gramNumericLastStateWithLabels i Y e hi)).1.2.val))
  (π : Equiv.Perm (Fin 2))

/-- Restoring labels then reading is the literal original actual reader
with the same labels carried forward through its genuine all-tag map. -/
theorem gramNumericCleanLastReader_withLabels :
    gramNumericCleanLastReader i (gramNumericLastStateWithLabels i Y e hi) hfW hcW π=
      gramNumericLastStateWithLabels i (gramCleanLastStateReader Y hfY hcY π)
        (e.trans (gramCleanLastStateReaderTaggedPortEquiv Y hfY hcY π))
        ((congrArg (gramCleanLastStateReaderTaggedPortEquiv Y hfY hcY π) hi).trans
          (gramCleanLastStateReaderTaggedPortEquiv_root Y hfY hcY π)) := by
  rcases Y with ⟨A,⟨z,hz⟩⟩
  change Fin N ≃ GramIntrinsicTaggedCorePort A.1 at e
  change e i=z at hi
  subst z
  rfl

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `clean_strip_units` -/

section

/-! # A clean numeric primitive adds exactly one actual scheduled unit

All original labels retain their computed representative. The selected
true physical component gains one unit; after gating by its least label,
only the active representative's unit-array entry changes. The total
therefore increases by exactly one, giving a genuine recursive measure.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {n N : ℕ} (i : Fin N)
  (X : GramNumericLabeledLastRootConfiguration n N i)
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern (gramNumericActiveLastState i X).1.2.val),
    GramIntrinsicBridgeCore (gramMinimalPattern (gramNumericActiveLastState i X).1.2.val) v)
  (hc : (gramIntrinsicTaggedCorePort_original
      (gramCleanLastStateCanonicalRoot (gramNumericActiveLastState i X))).1∈
    gramIntrinsicCoveredEdges (gramMinimalPattern (gramNumericActiveLastState i X).1.2.val))
  (π : Equiv.Perm (Fin 2))
local notation "S" => gramNumericActiveLastState i X
local notation "Y" => gramNumericCleanLastReader i X hfull hc π
local notation "E" => gramCleanLastStateReaderTaggedPortEquiv S hfull hc π
local notation "C" => gramCleanLastStateReaderSegmentEquiv S hfull hc π

 theorem gramNumericCleanLastReader_representative (j : Fin N) :
    gramNumericLabeledRepresentative (Y).val j=gramNumericLabeledRepresentative X.val j:=by
  unfold gramNumericLabeledRepresentative
  exact finiteLabelSegmentRepresentative_transport X.val.2 E C
    (gramIntrinsicTaggedCorePortSegment X.val.1.1)
    (gramIntrinsicTaggedCorePortSegment (Y).val.1.1)
    (gramIntrinsicTaggedCorePortSegment_surjective X.val.1.1 X.val.1.2.val (by omega)
      ⟨(X.val.2 j).1.val,(X.val.2 j).1.property⟩)
    (gramCleanLastStateReaderTaggedPort_segment S hfull hc π) j

 theorem gramNumericCleanLastReader_label_dirty_iff (j : Fin N) :
    (gramIntrinsicTaggedCorePort_original ((Y).val.2 j)).1∈gramIntrinsicDirtyOriginalEdges (Y).val.1.1 ↔
      (gramIntrinsicTaggedCorePort_original (X.val.2 j)).1∈gramIntrinsicDirtyOriginalEdges X.val.1.1:=
  gramCleanLastStateReaderTaggedPort_dirty_iff S hfull hc π (X.val.2 j)

 theorem gramNumericCleanLastReader_label_clean_iff (j : Fin N) :
    (gramIntrinsicTaggedCorePort_original ((Y).val.2 j)).1∈gramIntrinsicCoveredEdges (Y).val.1.1 ↔
      (gramIntrinsicTaggedCorePort_original (X.val.2 j)).1∈gramIntrinsicCoveredEdges X.val.1.1:=
  gramCleanLastStateReaderTaggedPort_clean_iff S hfull hc π (X.val.2 j)

 theorem gramNumericCleanLastReader_segment_dirty_iff (j : Fin N) :
    gramIntrinsicSegmentIsDirty (Y).val.1.1 (Y).val.1.2.val
      (gramIntrinsicTaggedCorePortSegment (Y).val.1.1 ((Y).val.2 j)) ↔
      gramIntrinsicSegmentIsDirty X.val.1.1 X.val.1.2.val
        (gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 j)):=by
  have hn:=gramCleanLastStateReaderTaggedPort_segment S hfull hc π (X.val.2 j)
  have hk:=gramCleanLastStateReaderSegment_dirty_iff S hfull hc π
    (gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 j))
  exact (Iff.of_eq (congrArg (fun c=>gramIntrinsicSegmentIsDirty (Y).val.1.1 (Y).val.1.2.val c) hn)).trans hk

 theorem gramNumericCleanLastReader_stripLength_other (j : Fin N)
    (hne : gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 i)≠
      gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 j)) :
    gramNumericLabeledStripLength (Y).val j=gramNumericLabeledStripLength X.val j:=
  gramCleanLastStateReaderTaggedPort_normalForm_other S hfull hc π (X.val.2 j) hne

 theorem gramNumericCleanLastReader_stripLength_selected (j : Fin N)
    (hC : gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 i)=
      gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 j))
    (hl : 2 < Nat.card (GramIntrinsicSegmentPhysicalEdge X.val.1.1
      (gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 i)))) :
    (gramNumericLabeledStripLength (Y).val j).base=(gramNumericLabeledStripLength X.val j).base ∧
      (gramNumericLabeledStripLength (Y).val j).units=(gramNumericLabeledStripLength X.val j).units+1:=by
  apply gramCleanLastStateReaderTaggedPort_normalForm_selected S hfull hc π (X.val.2 j) hC
  change 2 < Nat.card (GramIntrinsicSegmentPhysicalEdge X.val.1.1
    (gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 j)))
  rw [←hC]
  exact hl

 theorem gramNumericCleanLastReader_stripBase (j : Fin N)
    (hl : 2 < Nat.card (GramIntrinsicSegmentPhysicalEdge X.val.1.1
      (gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 i)))) :
    (gramNumericLabeledStripLength (Y).val j).base=(gramNumericLabeledStripLength X.val j).base:=by
  by_cases hC:gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 i)=
      gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 j)
  · exact (gramNumericCleanLastReader_stripLength_selected i X hfull hc π j hC hl).1
  · exact congrArg GramCanonicalStripLength.base
      (gramNumericCleanLastReader_stripLength_other i X hfull hc π j hC)

 theorem gramNumericCleanLastReader_stripUnits (j : Fin N)
    (hri : gramNumericLabeledRepresentative X.val i=i)
    (hl : 2 < Nat.card (GramIntrinsicSegmentPhysicalEdge X.val.1.1
      (gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 i)))) :
    gramNumericLabeledStripUnits (Y).val j=
      gramNumericLabeledStripUnits X.val j+if i=j then 1 else 0:=by
  unfold gramNumericLabeledStripUnits
  simp only [gramNumericCleanLastReader_representative]
  by_cases hj:gramNumericLabeledRepresentative X.val j=j
  · rw [ite_eq_left hj,ite_eq_left hj]
    by_cases hij:i=j
    · subst j
      rw [(gramNumericCleanLastReader_stripLength_selected i X hfull hc π i rfl hl).2,ite_eq_left rfl]
    · have hne : gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 i)≠
          gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 j):=by
        intro hC
        have hr:gramNumericLabeledRepresentative X.val i=gramNumericLabeledRepresentative X.val j:=
          (gramNumericLabeledRepresentative_eq_iff_segment_eq X.val i j).mpr hC
        rw [hri,hj] at hr
        exact hij hr
      have hunit:=congrArg GramCanonicalStripLength.units
        (gramNumericCleanLastReader_stripLength_other i X hfull hc π j hne)
      simpa only [ite_eq_right hij,Nat.add_zero] using hunit
  · rw [ite_eq_right hj,ite_eq_right hj]
    have hij:i≠j:=by intro h;subst j;exact hj hri
    rw [ite_eq_right hij]

 theorem gramNumericCleanLastReader_totalStripUnits
    (hri : gramNumericLabeledRepresentative X.val i=i)
    (hl : 2 < Nat.card (GramIntrinsicSegmentPhysicalEdge X.val.1.1
      (gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 i)))) :
    gramNumericLabeledTotalStripUnits (Y).val=gramNumericLabeledTotalStripUnits X.val+1:=by
  unfold gramNumericLabeledTotalStripUnits
  simp_rw [gramNumericCleanLastReader_stripUnits i X hfull hc π _ hri hl]
  rw [Finset.sum_add_distrib]
  simp

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `clean_at_label_equiv` -/

section

/-! # A genuine clean primitive at any active label, restoring the root

The active tag is temporarily normalized to the last edge. The proved
independent clean primitive transports every label, and the actual
surviving root is restored by the computed inverse cyclic chart. No
rotation address or chart is stored. Both inverse laws hold on actual
complete numeric configurations.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- Restrict the actual rerooting equivalence to any actual-state property.
This is only predicate transport through the proved cyclic inverse. -/
noncomputable def gramNumericActivePredicateRerootEquiv {n N : ℕ} (r i : Fin N)
    (P : GramActualTaggedLastRootConfiguration n → Prop) :
    {X : GramNumericLabeledLastRootConfiguration n N r //
      P (gramNumericActiveLastState i (gramNumericLabeledRerootEquiv r i X))} ≃
    {Y : GramNumericLabeledLastRootConfiguration n N i // P (gramNumericActiveLastState i Y)} :=
  Equiv.subtypeEquiv (gramNumericLabeledRerootEquiv r i) (fun _ => Iff.rfl)

abbrev GramNumericCleanEnabledAt (n N : ℕ) (r i : Fin N) :=
  {X : GramNumericLabeledLastRootConfiguration n N r //
    GramCleanStateEnabled
      (gramNumericActiveLastState i (gramNumericLabeledRerootEquiv r i X))}

abbrev GramNumericCleanLongAt (n N : ℕ) (r i : Fin N) :=
  {X : GramNumericLabeledLastRootConfiguration (n+2) N r //
    GramCleanStateLong
      (gramNumericActiveLastState i (gramNumericLabeledRerootEquiv r i X))}

noncomputable def gramNumericCleanAtLabelEquiv (n : ℕ) {N : ℕ} (r i : Fin N) :
    (Equiv.Perm (Fin 2) × GramNumericCleanEnabledAt n N r i) ≃
      GramNumericCleanLongAt n N r i :=
  ((Equiv.prodCongr (Equiv.refl (Equiv.Perm (Fin 2)))
      (gramNumericActivePredicateRerootEquiv r i GramCleanStateEnabled)).trans
    (gramNumericCleanPrimitiveEquiv n i)).trans
      (gramNumericActivePredicateRerootEquiv r i GramCleanStateLong).symm

/-- The resulting word is obtained by actual normalize/read/restore. -/
theorem gramNumericCleanAtLabelEquiv_apply (n : ℕ) {N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × GramNumericCleanEnabledAt n N r i) :
    (gramNumericCleanAtLabelEquiv n r i u).val =
      gramNumericLabeledNormalize
        (gramNumericCleanLastReader i (gramNumericLabeledNormalize u.2.val.val i)
          u.2.property.1 u.2.property.2.1 u.1).val r := by
  exact congrArg
    (fun Y : GramNumericLabeledLastRootConfiguration (n+2) N i =>
      gramNumericLabeledNormalize Y.val r)
    (gramNumericCleanPrimitiveEquiv_apply n i
      (u.1, ⟨gramNumericLabeledRerootEquiv r i u.2.val, u.2.property⟩))

noncomputable def GramCleanStateActualEnabled {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n) : Prop :=
  (∀ v : GramIntrinsicDamagedVertex X.1.1, GramIntrinsicBridgeCore X.1.1 v) ∧
    (gramIntrinsicTaggedCorePort_original X.2.val).1 ∈ gramIntrinsicCoveredEdges X.1.1 ∧
      2 < gramCleanPrimitiveRootLength X

/-- Canonical generated presentation is the same proper actual state;
enabledness therefore gives the real lower physical length bound. -/
theorem gramCleanStateEnabled_actual {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n) (h : GramCleanStateEnabled X) :
    GramCleanStateActualEnabled X := by
  have he := gramCleanReaderCanonicalOldLastState_eq X
  change GramCleanStateActualEnabled
    (gramCleanReaderOldLastState X.1.1 X.1.2.val (gramCleanLastStateCanonicalRoot X)
      (gramCleanLastStateCanonicalRoot_last X)) at h
  exact Eq.mp (congrArg GramCleanStateActualEnabled he) h

theorem gramNumericCleanAtLabelEquiv_all_core (n : ℕ) {N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × GramNumericCleanEnabledAt n N r i) :
    ∀ v : GramIntrinsicDamagedVertex (gramNumericCleanAtLabelEquiv n r i u).val.val.1.1,
      GramIntrinsicBridgeCore (gramNumericCleanAtLabelEquiv n r i u).val.val.1.1 v :=
  gramNumericLabeledNormalize_all_core _ r (gramNumericCleanLastReader_all_core i
    (gramNumericLabeledNormalize u.2.val.val i) u.2.property.1 u.2.property.2.1 u.1)

theorem gramNumericCleanAtLabelEquiv_deficit (n : ℕ) {N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × GramNumericCleanEnabledAt n N r i) :
    gramDimensionDeficit (gramNumericCleanAtLabelEquiv n r i u).val.val.1.1 =
      gramDimensionDeficit u.2.val.val.1.1 := by
  have hread := gramNumericCleanLastReader_deficit i
    (gramNumericLabeledNormalize u.2.val.val i) u.2.property.1 u.2.property.2.1 u.1
  have hnorm := gramNumericLabeledNormalize_deficit
    (gramNumericCleanLastReader i (gramNumericLabeledNormalize u.2.val.val i)
      u.2.property.1 u.2.property.2.1 u.1).val r
  have hstart := gramNumericLabeledNormalize_deficit u.2.val.val i
  exact (congrArg (fun Y : GramNumericLabeledLastRootConfiguration (n+2) N r =>
    gramDimensionDeficit Y.val.1.1) (gramNumericCleanAtLabelEquiv_apply n r i u)).trans
      (hnorm.trans (hread.trans hstart))

theorem gramNumericCleanAtLabelEquiv_totalStripUnits (n : ℕ) {N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × GramNumericCleanEnabledAt n N r i)
    (hri : gramNumericLabeledRepresentative u.2.val.val i = i) :
    gramNumericLabeledTotalStripUnits (gramNumericCleanAtLabelEquiv n r i u).val.val =
      gramNumericLabeledTotalStripUnits u.2.val.val + 1 := by
  have hr : gramNumericLabeledRepresentative (gramNumericLabeledNormalize u.2.val.val i).val i = i := by
    rw [gramNumericLabeledNormalize_representative]
    exact hri
  have hl := (gramCleanStateEnabled_actual _ u.2.property).2.2
  have ht := gramNumericCleanLastReader_totalStripUnits i
    (gramNumericLabeledNormalize u.2.val.val i) u.2.property.1 u.2.property.2.1 u.1 hr hl
  have hn := gramNumericLabeledNormalize_totalStripUnits
    (gramNumericCleanLastReader i (gramNumericLabeledNormalize u.2.val.val i)
      u.2.property.1 u.2.property.2.1 u.1).val r
  have hs := gramNumericLabeledNormalize_totalStripUnits u.2.val.val i
  exact (congrArg (fun Y : GramNumericLabeledLastRootConfiguration (n+2) N r =>
    gramNumericLabeledTotalStripUnits Y.val) (gramNumericCleanAtLabelEquiv_apply n r i u)).trans
      (hn.trans (ht.trans (congrArg (fun a : ℕ => a+1) hs)))

/-- The converse uses the same proved equality of proper presentations. -/
theorem gramCleanStateActualEnabled_enabled {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n) (h : GramCleanStateActualEnabled X) :
    GramCleanStateEnabled X := by
  have he := gramCleanReaderCanonicalOldLastState_eq X
  have hc := Eq.mp (congrArg GramCleanStateActualEnabled he.symm) h
  exact hc

theorem gramNumericCleanEnabledAt_all_core {n N : ℕ} (r i : Fin N)
    (X : GramNumericCleanEnabledAt n N r i) :
    ∀ v : GramIntrinsicDamagedVertex X.val.val.1.1,
      GramIntrinsicBridgeCore X.val.val.1.1 v := by
  have hf := (gramCleanStateEnabled_actual _ X.property).1
  have hb := gramNumericLabeledNormalize_all_core
    (gramNumericLabeledRerootEquiv r i X.val).val r hf
  have he := (gramNumericLabeledRerootEquiv r i).symm_apply_apply X.val
  change (∀ v : GramIntrinsicDamagedVertex
      ((gramNumericLabeledRerootEquiv r i).symm
        (gramNumericLabeledRerootEquiv r i X.val)).val.1.1,
    GramIntrinsicBridgeCore
      ((gramNumericLabeledRerootEquiv r i).symm
        (gramNumericLabeledRerootEquiv r i X.val)).val.1.1 v) at hb
  exact Eq.mp (congrArg (fun Y : GramNumericLabeledLastRootConfiguration n N r =>
    ∀ v : GramIntrinsicDamagedVertex Y.val.1.1, GramIntrinsicBridgeCore Y.val.1.1 v) he) hb

end EllipsoidFitting.Graph.CompressedLiftGram

end
