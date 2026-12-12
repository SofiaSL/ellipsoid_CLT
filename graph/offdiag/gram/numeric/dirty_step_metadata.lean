import graph.offdiag.gram.numeric.dirty_at_label_equiv
import graph.offdiag.gram.numeric.native_degree_fibers

/-!
# Dirty step metadata

This module collects the following parts, each in its own section:

- `strip_domains`: Computed local domains of the actual independent strip family
- `allowed_native_streams`: The exact enabled-label mask of the native independent family
- `clean_step_metadata`: Actual clean steps preserve every other permitted strip domain
- `dirty_strip_domains`: Literal dirty domains of the computed strip system
- `dirty_step_metadata`: Actual clean steps preserve every other permitted strip domain
-/

/-! ## `strip_domains` -/

section

/-! # Computed local domains of the actual independent strip family

A permitted label is the true minimum representative of a physical strip
whose base is three or four. The latter condition is preserved by strip
extension. The clean primitive domains are equivalent to literal old-edge
cleanliness and the actual lower/upper physical length inequalities.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem GramCanonicalStripLength.two_lt_decode_iff (L : GramCanonicalStripLength) :
    2 < L.decode ↔ 2 ≤ L.base.val := by
  constructor
  · intro hl
    by_contra hb
    have hu := L.frozen (by omega)
    unfold GramCanonicalStripLength.decode at hl
    omega
  · intro hb
    unfold GramCanonicalStripLength.decode
    omega

namespace GramNumericStripState
variable {N : ℕ} {r : Fin N}
noncomputable def unit (X : GramNumericStripState N r) (i : Fin N) : ℕ :=
  gramNumericLabeledStripUnits X.word.val i
noncomputable def representative (X : GramNumericStripState N r) (i : Fin N) : Fin N :=
  gramNumericLabeledRepresentative X.word.val i
noncomputable def physicalLength (X : GramNumericStripState N r) (i : Fin N) : ℕ :=
  Nat.card (GramIntrinsicSegmentPhysicalEdge X.pattern
    (gramIntrinsicTaggedCorePortSegment X.pattern (X.word.val.2 i)))
noncomputable def allowed (X : GramNumericStripState N r) (i : Fin N) : Prop :=
  X.representative i = i ∧ 2 < X.physicalLength i
noncomputable def clean (X : GramNumericStripState N r) (i : Fin N) : Prop :=
  (gramIntrinsicTaggedCorePort_original (X.word.val.2 i)).1 ∈ gramIntrinsicCoveredEdges X.pattern

 theorem unit_pos_iff (X : GramNumericStripState N r) (i : Fin N) :
    0 < X.unit i ↔ X.representative i = i ∧ 4 < X.physicalLength i :=
  gramNumericLabeledStripUnits_pos_iff X.word.val i

 theorem allowed_iff_base (X : GramNumericStripState N r) (i : Fin N) :
    X.allowed i ↔ X.representative i = i ∧
      2 ≤ (gramNumericLabeledStripLength X.word.val i).base.val := by
  unfold allowed physicalLength
  rw [← gramNumericLabeledStripLength_decode, GramCanonicalStripLength.two_lt_decode_iff]

 theorem cleanStepEnabled_iff (X : GramNumericStripState N r) (i : Fin N) :
    GramNumericCleanStepEnabled i X ↔ X.clean i ∧ 2 < X.physicalLength i := by
  let Y := gramNumericLabeledRerootEquiv r i X.word
  have hlen : gramCleanPrimitiveRootLength (gramNumericActiveLastState i Y) = X.physicalLength i :=
    gramNumericLabeledNormalize_length X.word.val i i
  constructor
  · intro he
    have ha := gramCleanStateEnabled_actual (gramNumericActiveLastState i Y) he
    exact ⟨(gramNumericLabeledNormalize_clean_iff X.word.val i i).mp ha.2.1,
      Eq.mp (congrArg (fun l : ℕ => 2 < l) hlen) ha.2.2⟩
  · rintro ⟨hc, hl⟩
    apply gramCleanStateActualEnabled_enabled (gramNumericActiveLastState i Y)
    exact ⟨gramNumericLabeledNormalize_all_core X.word.val i X.all_core,
      (gramNumericLabeledNormalize_clean_iff X.word.val i i).mpr hc,
      Eq.mp (congrArg (fun l : ℕ => 2 < l) hlen.symm) hl⟩

 theorem cleanStepLong_iff (X : GramNumericStripState N r) (i : Fin N) :
    GramNumericCleanStepLong i X ↔ X.clean i ∧ 4 < X.physicalLength i := by
  let Y := gramNumericLabeledRerootEquiv r i X.word
  have hlen : gramCleanPrimitiveRootLength (gramNumericActiveLastState i Y) = X.physicalLength i :=
    gramNumericLabeledNormalize_length X.word.val i i
  constructor
  · intro he
    exact ⟨(gramNumericLabeledNormalize_clean_iff X.word.val i i).mp he.2.1,
      Eq.mp (congrArg (fun l : ℕ => 4 < l) hlen) he.2.2⟩
  · rintro ⟨hc, hl⟩
    exact ⟨gramNumericLabeledNormalize_all_core X.word.val i X.all_core,
      (gramNumericLabeledNormalize_clean_iff X.word.val i i).mpr hc,
      Eq.mp (congrArg (fun l : ℕ => 4 < l) hlen.symm) hl⟩

end GramNumericStripState
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `allowed_native_streams` -/

section

/-! # The exact enabled-label mask of the native independent family

The generic codec permits a stream exactly when its actual terminal label
is a true representative and its physical base exceeds two. Its one
negated-enabled mask is equivalent to the native two empty conditions.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem GramNumericStripState.units_eq_zero_iff {N : ℕ} {r : Fin N}
    (X : GramNumericStripState N r) : X.units=0 ↔ ∀i,X.unit i=0:=by
  change (∑i,X.unit i)=0 ↔ ∀i,X.unit i=0
  simp only [Finset.sum_eq_zero_iff,Finset.mem_univ,true_implies]

abbrev GramNumericShortTerminalAllowedStreams {δ : ℕ} (X : GramNumericAllShortTerminal δ):=
  {L : Fin (X.1+1) → List (Equiv.Perm (Fin 2)) // ∀i,¬X.2.val.allowed i  →  L i=[]}

noncomputable def gramNumericShortTerminalAllowedStreamsEquiv {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) :
    GramNumericShortTerminalAllowedStreams X ≃ GramNumericShortTerminalStreams X where
  toFun u:=
    {orientations:=u.val
     nonrepresentative_empty:=by
       intro i hn
       apply u.property i
       intro hi
       exact hn hi.1
     frozen_empty:=by
       intro i hf
       apply u.property i
       intro hi
       have hp:2 < X.2.val.physicalLength i:=hi.2
       change X.2.val.physicalLength i ≤ 2 at hf
       omega}
  invFun u:=⟨u.orientations,by
    intro i hn
    by_cases hr:gramNumericLabeledRepresentative X.2.val.word.val i=i
    · apply u.frozen_empty i
      change X.2.val.physicalLength i ≤ 2
      by_contra hf
      apply hn
      exact ⟨hr,by omega⟩
    · exact u.nonrepresentative_empty i hr⟩
  left_inv _:=rfl
  right_inv u:=by
    apply GramNumericShortTerminalStreams.ext
    intro i
    rfl

abbrev GramNumericAllShortAllowedStripFamily (δ : ℕ):=
  ΣX : GramNumericAllShortTerminal δ,GramNumericShortTerminalAllowedStreams X

noncomputable def gramNumericAllowedNativeStripFamilyEquiv (δ : ℕ) :
    GramNumericAllShortAllowedStripFamily δ ≃ GramActualLabeledStripFamily δ:=
  (Equiv.sigmaCongrRight gramNumericShortTerminalAllowedStreamsEquiv).trans
    (gramNumericNativeStripFamilyEquiv δ)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `clean_step_metadata` -/

section

/-! # Actual clean steps preserve every other permitted strip domain

The complete unit array changes at the active representative only. Every
numeric representative and canonical base survives the actual cyclic
normalization, original clean splice and surviving-root restoration.
Thus the independent list mask is genuinely stable at every label.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section Indexed
variable {n N : ℕ} (r i : Fin N)
  (u : Equiv.Perm (Fin 2) × GramNumericCleanEnabledAt n N r i)

 theorem gramNumericCleanAtLabelEquiv_representative (j : Fin N) :
    gramNumericLabeledRepresentative (gramNumericCleanAtLabelEquiv n r i u).val.val j =
      gramNumericLabeledRepresentative u.2.val.val j := by
  have hs := congrArg (fun Z : GramNumericLabeledLastRootConfiguration (n+2) N r =>
    gramNumericLabeledRepresentative Z.val j) (gramNumericCleanAtLabelEquiv_apply n r i u)
  exact hs.trans ((gramNumericLabeledNormalize_representative
    (gramNumericCleanLastReader i (gramNumericLabeledNormalize u.2.val.val i)
      u.2.property.1 u.2.property.2.1 u.1).val r j).trans
        ((gramNumericCleanLastReader_representative i (gramNumericLabeledNormalize u.2.val.val i)
          u.2.property.1 u.2.property.2.1 u.1 j).trans
            (gramNumericLabeledNormalize_representative u.2.val.val i j)))

 theorem gramNumericCleanAtLabelEquiv_stripBase (j : Fin N) :
    (gramNumericLabeledStripLength (gramNumericCleanAtLabelEquiv n r i u).val.val j).base =
      (gramNumericLabeledStripLength u.2.val.val j).base := by
  have hs := congrArg (fun Z : GramNumericLabeledLastRootConfiguration (n+2) N r =>
    (gramNumericLabeledStripLength Z.val j).base) (gramNumericCleanAtLabelEquiv_apply n r i u)
  have hn := congrArg GramCanonicalStripLength.base (gramNumericLabeledNormalize_stripLength
    (gramNumericCleanLastReader i (gramNumericLabeledNormalize u.2.val.val i)
      u.2.property.1 u.2.property.2.1 u.1).val r j)
  have hl := (gramCleanStateEnabled_actual _ u.2.property).2.2
  have hr := gramNumericCleanLastReader_stripBase i (gramNumericLabeledNormalize u.2.val.val i)
    u.2.property.1 u.2.property.2.1 u.1 j hl
  have he := congrArg GramCanonicalStripLength.base
    (gramNumericLabeledNormalize_stripLength u.2.val.val i j)
  exact hs.trans (hn.trans (hr.trans he))

 theorem gramNumericCleanAtLabelEquiv_stripUnits (j : Fin N)
    (hri : gramNumericLabeledRepresentative u.2.val.val i = i) :
    gramNumericLabeledStripUnits (gramNumericCleanAtLabelEquiv n r i u).val.val j =
      gramNumericLabeledStripUnits u.2.val.val j + if i=j then 1 else 0 := by
  have hs := congrArg (fun Z : GramNumericLabeledLastRootConfiguration (n+2) N r =>
    gramNumericLabeledStripUnits Z.val j) (gramNumericCleanAtLabelEquiv_apply n r i u)
  have hn := gramNumericLabeledNormalize_stripUnits
    (gramNumericCleanLastReader i (gramNumericLabeledNormalize u.2.val.val i)
      u.2.property.1 u.2.property.2.1 u.1).val r j
  have hi : gramNumericLabeledRepresentative (gramNumericLabeledNormalize u.2.val.val i).val i = i :=
    (gramNumericLabeledNormalize_representative u.2.val.val i i).trans hri
  have hl := (gramCleanStateEnabled_actual _ u.2.property).2.2
  have hr := gramNumericCleanLastReader_stripUnits i (gramNumericLabeledNormalize u.2.val.val i)
    u.2.property.1 u.2.property.2.1 u.1 j hi hl
  have he := congrArg (fun l : ℕ => l + if i=j then 1 else 0)
    (gramNumericLabeledNormalize_stripUnits u.2.val.val i j)
  exact hs.trans (hn.trans (hr.trans he))

 theorem gramNumericCleanAtLabelEquiv_clean_iff (j : Fin N) :
    (gramIntrinsicTaggedCorePort_original ((gramNumericCleanAtLabelEquiv n r i u).val.val.2 j)).1 ∈
      gramIntrinsicCoveredEdges (gramNumericCleanAtLabelEquiv n r i u).val.val.1.1 ↔
    (gramIntrinsicTaggedCorePort_original (u.2.val.val.2 j)).1 ∈
      gramIntrinsicCoveredEdges u.2.val.val.1.1 := by
  have hs := Iff.of_eq (congrArg (fun Z : GramNumericLabeledLastRootConfiguration (n+2) N r =>
    (gramIntrinsicTaggedCorePort_original (Z.val.2 j)).1 ∈ gramIntrinsicCoveredEdges Z.val.1.1)
      (gramNumericCleanAtLabelEquiv_apply n r i u))
  exact hs.trans ((gramNumericLabeledNormalize_clean_iff
    (gramNumericCleanLastReader i (gramNumericLabeledNormalize u.2.val.val i)
      u.2.property.1 u.2.property.2.1 u.1).val r j).trans
        ((gramNumericCleanLastReader_label_clean_iff i (gramNumericLabeledNormalize u.2.val.val i)
          u.2.property.1 u.2.property.2.1 u.1 j).trans
            (gramNumericLabeledNormalize_clean_iff u.2.val.val i j)))
end Indexed

 theorem gramNumericCleanStripStepRead_representative {N : ℕ} (r i : Fin N)
    (u : GramNumericCleanStepInput r i) (j : Fin N) :
    (gramNumericCleanStripStepRead r i u).val.representative j = u.2.val.representative j := by
  have hd := congrArg (fun D : Σ n : ℕ, GramNumericLabeledLastRootConfiguration n N r =>
    gramNumericLabeledRepresentative D.2.val j) (gramNumericCleanStripStepRead_data r i u)
  exact hd.trans (gramNumericCleanAtLabelEquiv_representative r i
    (gramNumericCleanStripStepPayload r i u).2 j)

 theorem gramNumericCleanStripStepRead_unit {N : ℕ} (r i : Fin N)
    (u : GramNumericCleanStepInput r i) (j : Fin N)
    (hri : u.2.val.representative i = i) :
    (gramNumericCleanStripStepRead r i u).val.unit j =
      u.2.val.unit j + if i=j then 1 else 0 := by
  have hd := congrArg (fun D : Σ n : ℕ, GramNumericLabeledLastRootConfiguration n N r =>
    gramNumericLabeledStripUnits D.2.val j) (gramNumericCleanStripStepRead_data r i u)
  exact hd.trans (gramNumericCleanAtLabelEquiv_stripUnits r i
    (gramNumericCleanStripStepPayload r i u).2 j hri)

 theorem gramNumericCleanStripStepRead_allowed_iff {N : ℕ} (r i : Fin N)
    (u : GramNumericCleanStepInput r i) (j : Fin N) :
    (gramNumericCleanStripStepRead r i u).val.allowed j ↔ u.2.val.allowed j := by
  rw [GramNumericStripState.allowed_iff_base, GramNumericStripState.allowed_iff_base]
  have hr := gramNumericCleanStripStepRead_representative r i u j
  have hd := congrArg (fun D : Σ n : ℕ, GramNumericLabeledLastRootConfiguration n N r =>
    (gramNumericLabeledStripLength D.2.val j).base) (gramNumericCleanStripStepRead_data r i u)
  have hb := hd.trans (gramNumericCleanAtLabelEquiv_stripBase r i
    (gramNumericCleanStripStepPayload r i u).2 j)
  exact and_congr (Iff.of_eq (congrArg (fun l : Fin N => l=j) hr))
    (Iff.of_eq (congrArg (fun b : Fin 4 => 2 ≤ b.val) hb))

 theorem gramNumericCleanStripStepRead_clean_iff {N : ℕ} (r i : Fin N)
    (u : GramNumericCleanStepInput r i) (j : Fin N) :
    (gramNumericCleanStripStepRead r i u).val.clean j ↔ u.2.val.clean j := by
  have hd := Iff.of_eq (congrArg
    (fun D : Σ n : ℕ, GramNumericLabeledLastRootConfiguration n N r =>
      (gramIntrinsicTaggedCorePort_original (D.2.val.2 j)).1 ∈ gramIntrinsicCoveredEdges D.2.val.1.1)
        (gramNumericCleanStripStepRead_data r i u))
  exact hd.trans (gramNumericCleanAtLabelEquiv_clean_iff r i
    (gramNumericCleanStripStepPayload r i u).2 j)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_strip_domains` -/

section

/-! # Literal dirty domains of the computed strip system

The active original edge is dirty exactly when it is not covered by an
intrinsic clean block. The lower and upper domains retain their genuine
physical length bounds; all-core comes from the actual state.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
namespace GramNumericStripState
variable {N : ℕ} {r : Fin N}

private theorem activeLast_dirty_iff (X : GramNumericStripState N r) (i : Fin N) :
    Fin.last X.index ∈ gramIntrinsicDirtyOriginalEdges
      (gramNumericLabeledRerootEquiv r i X.word).val.1.1 ↔ ¬ X.clean i := by
  let Y := gramNumericLabeledRerootEquiv r i X.word
  have h := gramNumericLabeledNormalize_dirty_iff X.word.val i i
  change (gramIntrinsicTaggedCorePort_original (Y.val.2 i)).1 ∈
    gramIntrinsicDirtyOriginalEdges Y.val.1.1 ↔
      (gramIntrinsicTaggedCorePort_original (X.word.val.2 i)).1 ∈
        gramIntrinsicDirtyOriginalEdges X.pattern at h
  rw [Y.property] at h
  simpa only [clean, gramIntrinsicDirtyOriginalEdges, Finset.mem_sdiff,
    Finset.mem_univ, true_and] using h

 theorem dirtyStepEnabled_iff (X : GramNumericStripState N r) (i : Fin N) :
    GramNumericDirtyStepEnabled i X ↔ ¬ X.clean i ∧ 2 < X.physicalLength i := by
  let Y := gramNumericLabeledRerootEquiv r i X.word
  have hlen : gramIntrinsicTaggedCorePortPhysicalLength
      (gramNumericActiveLastState i Y).1.1 (gramNumericActiveLastState i Y).2.val =
        X.physicalLength i := gramNumericLabeledNormalize_length X.word.val i i
  constructor
  · intro he
    exact ⟨(activeLast_dirty_iff X i).mp he.2.1,
      Eq.mp (congrArg (fun l : ℕ => 2 < l) hlen) he.2.2⟩
  · rintro ⟨hc, hl⟩
    exact ⟨gramNumericLabeledNormalize_all_core X.word.val i X.all_core,
      (activeLast_dirty_iff X i).mpr hc,
      Eq.mp (congrArg (fun l : ℕ => 2 < l) hlen.symm) hl⟩

 theorem dirtyStepLong_iff (X : GramNumericStripState N r) (i : Fin N) :
    GramNumericDirtyStepLong i X ↔ ¬ X.clean i ∧ 4 < X.physicalLength i := by
  let Y := gramNumericLabeledRerootEquiv r i X.word
  have hlen : gramIntrinsicTaggedCorePortPhysicalLength
      (gramNumericActiveLastState i Y).1.1 (gramNumericActiveLastState i Y).2.val =
        X.physicalLength i := gramNumericLabeledNormalize_length X.word.val i i
  constructor
  · intro he
    exact ⟨(activeLast_dirty_iff X i).mp he.2.1,
      Eq.mp (congrArg (fun l : ℕ => 4 < l) hlen) he.2.2⟩
  · rintro ⟨hc, hl⟩
    exact ⟨gramNumericLabeledNormalize_all_core X.word.val i X.all_core,
      (activeLast_dirty_iff X i).mpr hc,
      Eq.mp (congrArg (fun l : ℕ => 4 < l) hlen.symm) hl⟩

end GramNumericStripState
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_step_metadata` -/

section

/-! # Actual clean steps preserve every other permitted strip domain

The complete unit array changes at the active representative only. Every
numeric representative and canonical base survives the actual cyclic
normalization, original dirty splice and surviving-root restoration.
Thus the independent list mask is genuinely stable at every label.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section Indexed
variable {n N : ℕ} (r i : Fin N)
  (u : Equiv.Perm (Fin 2) × GramNumericDirtyEnabledAt n N r i)

 theorem gramNumericDirtyAtLabelEquiv_representative (j : Fin N) :
    gramNumericLabeledRepresentative (gramNumericDirtyAtLabelEquiv n r i u).val.val j =
      gramNumericLabeledRepresentative u.2.val.val j := by
  have hs := congrArg (fun Z : GramNumericLabeledLastRootConfiguration (n+1) N r =>
    gramNumericLabeledRepresentative Z.val j) (gramNumericDirtyAtLabelEquiv_apply n r i u)
  exact hs.trans ((gramNumericLabeledNormalize_representative
    (gramNumericDirtyLastReader i (gramNumericLabeledNormalize u.2.val.val i)
      u.2.property.1 u.2.property.2.1 u.2.property.2.2 u.1).val r j).trans
        ((gramNumericDirtyLastReader_representative i (gramNumericLabeledNormalize u.2.val.val i)
          u.2.property.1 u.2.property.2.1 u.2.property.2.2 u.1 j).trans
            (gramNumericLabeledNormalize_representative u.2.val.val i j)))

 theorem gramNumericDirtyAtLabelEquiv_stripBase (j : Fin N) :
    (gramNumericLabeledStripLength (gramNumericDirtyAtLabelEquiv n r i u).val.val j).base =
      (gramNumericLabeledStripLength u.2.val.val j).base := by
  have hs := congrArg (fun Z : GramNumericLabeledLastRootConfiguration (n+1) N r =>
    (gramNumericLabeledStripLength Z.val j).base) (gramNumericDirtyAtLabelEquiv_apply n r i u)
  have hn := congrArg GramCanonicalStripLength.base (gramNumericLabeledNormalize_stripLength
    (gramNumericDirtyLastReader i (gramNumericLabeledNormalize u.2.val.val i)
      u.2.property.1 u.2.property.2.1 u.2.property.2.2 u.1).val r j)
  have hr := gramNumericDirtyLastReader_stripBase i (gramNumericLabeledNormalize u.2.val.val i)
    u.2.property.1 u.2.property.2.1 u.2.property.2.2 u.1 j
  have he := congrArg GramCanonicalStripLength.base
    (gramNumericLabeledNormalize_stripLength u.2.val.val i j)
  exact hs.trans (hn.trans (hr.trans he))

 theorem gramNumericDirtyAtLabelEquiv_stripUnits (j : Fin N)
    (hri : gramNumericLabeledRepresentative u.2.val.val i = i) :
    gramNumericLabeledStripUnits (gramNumericDirtyAtLabelEquiv n r i u).val.val j =
      gramNumericLabeledStripUnits u.2.val.val j + if i=j then 1 else 0 := by
  have hs := congrArg (fun Z : GramNumericLabeledLastRootConfiguration (n+1) N r =>
    gramNumericLabeledStripUnits Z.val j) (gramNumericDirtyAtLabelEquiv_apply n r i u)
  have hn := gramNumericLabeledNormalize_stripUnits
    (gramNumericDirtyLastReader i (gramNumericLabeledNormalize u.2.val.val i)
      u.2.property.1 u.2.property.2.1 u.2.property.2.2 u.1).val r j
  have hi : gramNumericLabeledRepresentative (gramNumericLabeledNormalize u.2.val.val i).val i = i :=
    (gramNumericLabeledNormalize_representative u.2.val.val i i).trans hri
  have hr := gramNumericDirtyLastReader_stripUnits i (gramNumericLabeledNormalize u.2.val.val i)
    u.2.property.1 u.2.property.2.1 u.2.property.2.2 u.1 j hi
  have he := congrArg (fun l : ℕ => l + if i=j then 1 else 0)
    (gramNumericLabeledNormalize_stripUnits u.2.val.val i j)
  exact hs.trans (hn.trans (hr.trans he))

 theorem gramNumericDirtyAtLabelEquiv_clean_iff (j : Fin N) :
    (gramIntrinsicTaggedCorePort_original ((gramNumericDirtyAtLabelEquiv n r i u).val.val.2 j)).1 ∈
      gramIntrinsicCoveredEdges (gramNumericDirtyAtLabelEquiv n r i u).val.val.1.1 ↔
    (gramIntrinsicTaggedCorePort_original (u.2.val.val.2 j)).1 ∈
      gramIntrinsicCoveredEdges u.2.val.val.1.1 := by
  have hs := Iff.of_eq (congrArg (fun Z : GramNumericLabeledLastRootConfiguration (n+1) N r =>
    (gramIntrinsicTaggedCorePort_original (Z.val.2 j)).1 ∈ gramIntrinsicCoveredEdges Z.val.1.1)
      (gramNumericDirtyAtLabelEquiv_apply n r i u))
  exact hs.trans ((gramNumericLabeledNormalize_clean_iff
    (gramNumericDirtyLastReader i (gramNumericLabeledNormalize u.2.val.val i)
      u.2.property.1 u.2.property.2.1 u.2.property.2.2 u.1).val r j).trans
        ((gramNumericDirtyLastReader_label_clean_iff i (gramNumericLabeledNormalize u.2.val.val i)
          u.2.property.1 u.2.property.2.1 u.2.property.2.2 u.1 j).trans
            (gramNumericLabeledNormalize_clean_iff u.2.val.val i j)))
end Indexed

 theorem gramNumericDirtyStripStepRead_representative {N : ℕ} (r i : Fin N)
    (u : GramNumericDirtyStepInput r i) (j : Fin N) :
    (gramNumericDirtyStripStepRead r i u).val.representative j = u.2.val.representative j := by
  have hd := congrArg (fun D : Σ n : ℕ, GramNumericLabeledLastRootConfiguration n N r =>
    gramNumericLabeledRepresentative D.2.val j) (gramNumericDirtyStripStepRead_data r i u)
  exact hd.trans (gramNumericDirtyAtLabelEquiv_representative r i
    (gramNumericDirtyStripStepPayload r i u).2 j)

 theorem gramNumericDirtyStripStepRead_unit {N : ℕ} (r i : Fin N)
    (u : GramNumericDirtyStepInput r i) (j : Fin N)
    (hri : u.2.val.representative i = i) :
    (gramNumericDirtyStripStepRead r i u).val.unit j =
      u.2.val.unit j + if i=j then 1 else 0 := by
  have hd := congrArg (fun D : Σ n : ℕ, GramNumericLabeledLastRootConfiguration n N r =>
    gramNumericLabeledStripUnits D.2.val j) (gramNumericDirtyStripStepRead_data r i u)
  exact hd.trans (gramNumericDirtyAtLabelEquiv_stripUnits r i
    (gramNumericDirtyStripStepPayload r i u).2 j hri)

 theorem gramNumericDirtyStripStepRead_allowed_iff {N : ℕ} (r i : Fin N)
    (u : GramNumericDirtyStepInput r i) (j : Fin N) :
    (gramNumericDirtyStripStepRead r i u).val.allowed j ↔ u.2.val.allowed j := by
  rw [GramNumericStripState.allowed_iff_base, GramNumericStripState.allowed_iff_base]
  have hr := gramNumericDirtyStripStepRead_representative r i u j
  have hd := congrArg (fun D : Σ n : ℕ, GramNumericLabeledLastRootConfiguration n N r =>
    (gramNumericLabeledStripLength D.2.val j).base) (gramNumericDirtyStripStepRead_data r i u)
  have hb := hd.trans (gramNumericDirtyAtLabelEquiv_stripBase r i
    (gramNumericDirtyStripStepPayload r i u).2 j)
  exact and_congr (Iff.of_eq (congrArg (fun l : Fin N => l=j) hr))
    (Iff.of_eq (congrArg (fun b : Fin 4 => 2 ≤ b.val) hb))

 theorem gramNumericDirtyStripStepRead_clean_iff {N : ℕ} (r i : Fin N)
    (u : GramNumericDirtyStepInput r i) (j : Fin N) :
    (gramNumericDirtyStripStepRead r i u).val.clean j ↔ u.2.val.clean j := by
  have hd := Iff.of_eq (congrArg
    (fun D : Σ n : ℕ, GramNumericLabeledLastRootConfiguration n N r =>
      (gramIntrinsicTaggedCorePort_original (D.2.val.2 j)).1 ∈ gramIntrinsicCoveredEdges D.2.val.1.1)
        (gramNumericDirtyStripStepRead_data r i u))
  exact hd.trans (gramNumericDirtyAtLabelEquiv_clean_iff r i
    (gramNumericDirtyStripStepPayload r i u).2 j)

end EllipsoidFitting.Graph.CompressedLiftGram

end
