import graph.offdiag.gram.fresh.sample_restriction
import graph.offdiag.gram.glued.support_degrees
import graph.offdiag.gram.fresh.clean_attachments
import graph.offdiag.gram.fresh.intrinsic_incidence
import graph.offdiag.gram.minimal
import graph.offdiag.gram.fresh.clean
import graph.offdiag.gram.intrinsic.segment_pivot_geometry
import graph.offdiag.gram.glued.core_source_ports

/-!
# Core source ports

This module collects the following parts, each in its own section:

- `sample_weight`: Exact finite colors and normalization at an inserted fresh sample
- `singleton_erasure`: A genuine generated Gram word after erasing an actual singleton sample
- `singleton_core_erasure`: Canonical core and enriched marks after erasing a genuine clean singleton
- `singleton_family`: The actual singleton-sample configuration family is a genuine product
- `singleton_defect_family`: Exact singleton family weights retain the original minimum deficit
- `singleton_tagged_erasure`: Every original attachment tag survives actual clean singleton erasure
- `core_source_ports`: Literal outgoing core ports under a clean fresh-sample insertion
-/

/-! ## `sample_weight` -/

section

/-! # Exact finite colors and normalization at an inserted fresh sample

The new generated sample class has an arbitrary numerical sample label,
including labels already used by old classes. Proper coordinate colors are
unchanged. Each fixed port orientation therefore contributes exactly m/d².
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

private theorem freshCoordinateQuotient_inverse_section (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) (c : GramCoordinateOccurrence (n+1)) :
    (gramFreshCoordinateQuotientEquiv n π P).symm (Quotient.mk _ c)=
      Quotient.mk _ (gramFreshCoordinateSection n c) := by
  apply (gramFreshCoordinateQuotientEquiv n π P).injective
  rw [Equiv.apply_symm_apply,gramFreshCoordinateQuotientEquiv_section]

private theorem freshProperPort_injective {n d : ℕ} (P : GramRawPairing (n+1))
    (L : GramGeneratedCoordinateClassLabels P d) (e : Fin (n+1)) :
    Function.Injective (fun u : Fin 2 => L.val (Quotient.mk _ (e,u))) := by
  intro u v h
  fin_cases u <;> fin_cases v
  · rfl
  · exact False.elim (L.property e h)
  · exact False.elim (L.property e h.symm)
  · rfl

noncomputable def gramFreshCoordinateColorsEquiv (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) (d : ℕ) :
    GramGeneratedCoordinateClassLabels (gramFreshInsert n π P) d ≃
      GramGeneratedCoordinateClassLabels P d where
  toFun L := ⟨fun C => L.val ((gramFreshCoordinateQuotientEquiv n π P).symm C),by
    intro e h
    change L.val ((gramFreshCoordinateQuotientEquiv n π P).symm (Quotient.mk _ (e,0)))=
      L.val ((gramFreshCoordinateQuotientEquiv n π P).symm (Quotient.mk _ (e,1))) at h
    rw [freshCoordinateQuotient_inverse_section,freshCoordinateQuotient_inverse_section] at h
    exact L.property e.castSucc h⟩
  invFun L := ⟨fun C => L.val (gramFreshCoordinateQuotientEquiv n π P C),by
    intro e h
    change L.val (gramFreshCoordinateQuotientEquiv n π P (Quotient.mk _ (e,0)))=
      L.val (gramFreshCoordinateQuotientEquiv n π P (Quotient.mk _ (e,1))) at h
    rw [gramFreshCoordinateQuotientEquiv_mk,gramFreshCoordinateQuotientEquiv_mk] at h
    induction e using Fin.lastCases with
    | last =>
      rw [gramFreshCoordinateCollapse_last,gramFreshCoordinateCollapse_last] at h
      have hu := freshProperPort_injective P L (Fin.last n) h
      have hv : (0 : Fin 2)=1 := π.symm.injective hu
      norm_num at hv
    | cast e =>
      simp only [gramFreshCoordinateCollapse,Fin.lastCases_castSucc] at h
      exact L.property e h⟩
  left_inv L := by
    apply Subtype.ext
    funext C
    exact congrArg L.val ((gramFreshCoordinateQuotientEquiv n π P).symm_apply_apply C)
  right_inv L := by
    apply Subtype.ext
    funext C
    exact congrArg L.val ((gramFreshCoordinateQuotientEquiv n π P).apply_symm_apply C)

theorem gramFreshCoordinateColors_card (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) (d : ℕ) :
    Nat.card (GramGeneratedCoordinateClassLabels (gramFreshInsert n π P) d)=
      Nat.card (GramGeneratedCoordinateClassLabels P d) :=
  Nat.card_congr (gramFreshCoordinateColorsEquiv n π P d)

/-- Fresh numerical sample labels may coincide with every old class label. -/
theorem gramFreshGeneratedClassLabels_card (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) (d m : ℕ) :
    Nat.card (GramGeneratedClassLabels (gramFreshInsert n π P) d m)=
      m*Nat.card (GramGeneratedClassLabels P d m) := by
  rw [gramGeneratedClassLabels_card,gramGeneratedClassLabels_card,
    gramFreshSampleClasses_card,gramFreshCoordinateColors_card,pow_succ]
  ring

/-- The exact literal normalized weight, including d=0 or m=0. -/
theorem gramFreshGeneratedColorWeight (n : ℕ) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) (d m : ℕ) :
    gramGeneratedColorWeight (gramFreshInsert n π P) d m=
      ((m : ℝ)*(d : ℝ)⁻¹^2)*gramGeneratedColorWeight P d m := by
  unfold gramGeneratedColorWeight
  rw [gramFreshGeneratedClassLabels_card,Nat.cast_mul]
  have he : 2*(n+2)=2+2*(n+1) := by omega
  rw [he,pow_add]
  ring

/-- Summing the two actual Fin2 orientations introduces precisely gamma. -/
theorem gramFreshGeneratedColorWeight_sum_orientations (n : ℕ)
    (P : GramRawPairing (n+1)) (d m : ℕ) :
    (∑π : Equiv.Perm (Fin 2),gramGeneratedColorWeight (gramFreshInsert n π P) d m)=
      ((2 : ℝ)*(m : ℝ)*(d : ℝ)⁻¹^2)*gramGeneratedColorWeight P d m := by
  simp only [gramFreshGeneratedColorWeight,Finset.sum_const,Finset.card_univ,
    Fintype.card_perm,Fintype.card_fin,show Nat.factorial 2=2 from rfl,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `singleton_erasure` -/

section

/-! # A genuine generated Gram word after erasing an actual singleton sample

The restricted original colored mate has proper coordinate classes, hence
a genuine generated pattern. Reinsertion recovers the original generated
pattern, its precise dimension deficit and its exact numerical weight.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {n : ℕ} (p : GramWickPattern (n+2)) (W : GramPatternPairing p)
variable (hsingle : ∀j,p.sample.r (Fin.last (n+1)) j → j=Fin.last (n+1))

noncomputable def gramFreshSingletonErasedRaw : GramRawPairing (n+1) :=
  gramFreshRestrict n (gramFreshRestrictionOrientation p W hsingle) W.val
    (gramFreshOriginalSingleton_closed p W hsingle)

 theorem gramFreshSingletonErasedRaw_reinsert :
    gramFreshInsert n (gramFreshRestrictionOrientation p W hsingle)
      (gramFreshSingletonErasedRaw p W hsingle)=W.val :=
  gramFreshOriginalSingleton_reinsert p W hsingle

 theorem gramFreshSingletonErased_coordinate_distinct (e : Fin (n+1)) :
    ¬(gramCoordinateSetoid (gramFreshSingletonErasedRaw p W hsingle)).r (e,0) (e,1) := by
  intro he
  have hh := gramFreshCoordinateSetoid_old_lift n
    (gramFreshRestrictionOrientation p W hsingle) (gramFreshSingletonErasedRaw p W hsingle) he
  change (gramCoordinateSetoid (gramFreshInsert n (gramFreshRestrictionOrientation p W hsingle)
    (gramFreshSingletonErasedRaw p W hsingle))).r (e.castSucc,0) (e.castSucc,1) at hh
  rw [gramFreshSingletonErasedRaw_reinsert p W hsingle] at hh
  exact p.coordinate_distinct e.castSucc (gramCoordinateSetoid_le W hh)

noncomputable def gramFreshSingletonErasedPattern : GramWickPattern (n+1) where
  sample := gramSampleSetoid (gramFreshSingletonErasedRaw p W hsingle)
  coordinate := gramCoordinateSetoid (gramFreshSingletonErasedRaw p W hsingle)
  coordinate_distinct := gramFreshSingletonErased_coordinate_distinct p W hsingle

noncomputable def gramFreshSingletonErasedPairing :
    GramPatternPairing (gramFreshSingletonErasedPattern p W hsingle) := by
  refine ⟨gramFreshSingletonErasedRaw p W hsingle,?_⟩
  intro x
  apply Prod.ext
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (GramSampleStep.mate x))
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (GramCoordinateStep.mate x))

@[simp] theorem gramFreshSingletonErasedPattern_minimal :
    gramMinimalPattern (gramFreshSingletonErasedPairing p W hsingle)=
      gramFreshSingletonErasedPattern p W hsingle := rfl

 theorem gramFreshSingletonErasedPattern_reinsert :
    gramFreshInsertedPattern (gramFreshSingletonErasedPattern p W hsingle)
      (gramFreshSingletonErasedPairing p W hsingle) (gramFreshRestrictionOrientation p W hsingle)=
        gramMinimalPattern W := by
  apply GramWickPattern.ext
  · change gramSampleSetoid (gramFreshInsert n (gramFreshRestrictionOrientation p W hsingle)
      (gramFreshSingletonErasedRaw p W hsingle))=gramSampleSetoid W.val
    rw [gramFreshSingletonErasedRaw_reinsert p W hsingle]
  · change gramCoordinateSetoid (gramFreshInsert n (gramFreshRestrictionOrientation p W hsingle)
      (gramFreshSingletonErasedRaw p W hsingle))=gramCoordinateSetoid W.val
    rw [gramFreshSingletonErasedRaw_reinsert p W hsingle]

 theorem gramFreshSingletonErasedPattern_deficit :
    gramDimensionDeficit (gramMinimalPattern W)=
      gramDimensionDeficit (gramFreshSingletonErasedPattern p W hsingle) := by
  have h := gramFreshInsert_deficit (gramFreshSingletonErasedPattern p W hsingle)
    (gramFreshSingletonErasedPairing p W hsingle) (gramFreshRestrictionOrientation p W hsingle)
  rw [gramFreshSingletonErasedPattern_reinsert p W hsingle,
    gramFreshSingletonErasedPattern_minimal p W hsingle] at h
  exact h

 theorem gramFreshSingletonErased_weight (d m : ℕ) :
    gramGeneratedColorWeight W.val d m=
      ((m : ℝ)*(d : ℝ)⁻¹^2)*
        gramGeneratedColorWeight (gramFreshSingletonErasedRaw p W hsingle) d m := by
  rw [←gramFreshSingletonErasedRaw_reinsert p W hsingle]
  exact gramFreshGeneratedColorWeight n (gramFreshRestrictionOrientation p W hsingle)
    (gramFreshSingletonErasedRaw p W hsingle) d m

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `singleton_core_erasure` -/

section

/-! # Canonical core and enriched marks after erasing a genuine clean singleton

The clean block in the erased word is derived from the actual original
covered last edge. Core stability and attachment transport follow from
the literal inverse insertion, with no supplied stability premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance freshSingletonErasureQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance freshSingletonErasureCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {n : ℕ} (p : GramWickPattern (n+2)) (W : GramPatternPairing p)
variable (hsingle : ∀j,p.sample.r (Fin.last (n+1)) j → j=Fin.last (n+1))
variable (hcovered : Fin.last (n+1)∈gramIntrinsicCoveredEdges (gramMinimalPattern W))
include hcovered

 theorem gramFreshSingletonErased_last_covered :
    Fin.last n∈gramIntrinsicCoveredEdges (gramFreshSingletonErasedPattern p W hsingle) := by
  have hnew : Fin.last (n+1)∈gramIntrinsicCoveredEdges
      (gramFreshInsertedPattern (gramFreshSingletonErasedPattern p W hsingle)
        (gramFreshSingletonErasedPairing p W hsingle) (gramFreshRestrictionOrientation p W hsingle)) := by
    rw [gramFreshSingletonErasedPattern_reinsert p W hsingle]
    exact hcovered
  exact (gramFreshCoveredEdge_new_iff (gramFreshSingletonErasedPattern p W hsingle)
    (gramFreshSingletonErasedPairing p W hsingle) (gramFreshRestrictionOrientation p W hsingle)).mp hnew

 theorem gramFreshSingletonErased_cleanBlock_exists :
    ∃ B : GramIntrinsicCleanBlocks (gramFreshSingletonErasedPattern p W hsingle),
      Fin.last n∈gramIntrinsicCleanBlockEdges (gramFreshSingletonErasedPattern p W hsingle) B := by
  obtain ⟨B,_,hB⟩ := Finset.mem_biUnion.mp (gramFreshSingletonErased_last_covered p W hsingle hcovered)
  exact ⟨B,hB⟩

noncomputable def gramFreshSingletonErasedCleanBlock :
    GramIntrinsicCleanBlocks (gramFreshSingletonErasedPattern p W hsingle) :=
  Classical.choose (gramFreshSingletonErased_cleanBlock_exists p W hsingle hcovered)

 theorem gramFreshSingletonErasedCleanBlock_mem :
    Fin.last n∈gramIntrinsicCleanBlockEdges (gramFreshSingletonErasedPattern p W hsingle)
      (gramFreshSingletonErasedCleanBlock p W hsingle hcovered) :=
  Classical.choose_spec (gramFreshSingletonErased_cleanBlock_exists p W hsingle hcovered)

noncomputable def gramFreshSingletonErasedCoreGraphIso :
    gramIntrinsicCoreGraph (gramFreshSingletonErasedPattern p W hsingle) ≃g
      gramIntrinsicCoreGraph (gramMinimalPattern W) := by
  let e := gramFreshCleanCoreGraphIso (gramFreshSingletonErasedPattern p W hsingle)
    (gramFreshSingletonErasedPairing p W hsingle) (gramFreshRestrictionOrientation p W hsingle)
    (gramFreshSingletonErasedCleanBlock p W hsingle hcovered)
    (gramFreshSingletonErasedCleanBlock_mem p W hsingle hcovered)
  exact (congrArg (fun r : GramWickPattern (n+2) =>
    gramIntrinsicCoreGraph (gramFreshSingletonErasedPattern p W hsingle) ≃g gramIntrinsicCoreGraph r)
      (gramFreshSingletonErasedPattern_reinsert p W hsingle)).mp e

noncomputable def gramFreshSingletonErasedAttachmentEquiv :
    gramIntrinsicCoreAttachments (gramFreshSingletonErasedPattern p W hsingle) ≃
      gramIntrinsicCoreAttachments (gramMinimalPattern W) := by
  let e := gramFreshCleanCoreAttachmentEquiv (gramFreshSingletonErasedPattern p W hsingle)
    (gramFreshSingletonErasedPairing p W hsingle) (gramFreshRestrictionOrientation p W hsingle)
    (gramFreshSingletonErasedCleanBlock p W hsingle hcovered)
    (gramFreshSingletonErasedCleanBlock_mem p W hsingle hcovered)
  exact (congrArg (fun r : GramWickPattern (n+2) =>
    gramIntrinsicCoreAttachments (gramFreshSingletonErasedPattern p W hsingle) ≃ gramIntrinsicCoreAttachments r)
      (gramFreshSingletonErasedPattern_reinsert p W hsingle)).mp e

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `singleton_family` -/

section

/-! # The actual singleton-sample configuration family is a genuine product

The original colored pairing determines both its erased generated word and
its retained Fin2 orientation. This is an exact finite family equivalence;
the resulting numerical weight sum is an equality, retaining signs in any
later polynomial coefficient sum.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramLastSingletonConfigurations (n : ℕ) :=
  {A : GramMinimalConfiguration (n+2) //
    ∀j,A.1.sample.r (Fin.last (n+1)) j → j=Fin.last (n+1)}

noncomputable instance gramLastSingletonConfigurationsFintype (n : ℕ) :
    Fintype (GramLastSingletonConfigurations n) := Fintype.ofFinite _

 theorem gramFreshInsertedPattern_last_singleton {n : ℕ}
    (p : GramWickPattern (n+1)) (W : GramPatternPairing p) (π : Equiv.Perm (Fin 2)) :
    ∀j,(gramFreshInsertedPattern p W π).sample.r (Fin.last (n+1)) j → j=Fin.last (n+1) := by
  intro j hj
  induction j using Fin.lastCases with
  | last => rfl
  | cast j =>
    have he : Quotient.mk (gramFreshInsertedPattern p W π).sample (Fin.last (n+1))=
        Quotient.mk (gramFreshInsertedPattern p W π).sample j.castSucc := Quotient.sound hj
    rw [gramFreshNewSampleClass_mk,gramFreshSampleClass_mk] at he
    exact False.elim (gramFreshNewSampleClass_ne_old p W π _ he)

noncomputable def gramFreshSingletonConfiguration (n : ℕ)
    (X : Equiv.Perm (Fin 2) × GramMinimalConfiguration (n+1)) : GramLastSingletonConfigurations n :=
  ⟨⟨gramFreshInsertedPattern X.2.1 X.2.2.val X.1,
      gramFreshInsertedPairing X.2.1 X.2.2.val X.1,rfl⟩,
    gramFreshInsertedPattern_last_singleton X.2.1 X.2.2.val X.1⟩

@[simp] theorem gramFreshSingletonConfiguration_raw (n : ℕ)
    (X : Equiv.Perm (Fin 2) × GramMinimalConfiguration (n+1)) :
    gramMinimalConfigurationRaw (gramFreshSingletonConfiguration n X).val=
      gramFreshInsert n X.1 (gramMinimalConfigurationRaw X.2) := rfl

 theorem gramFreshSingletonConfiguration_injective (n : ℕ) :
    Function.Injective (gramFreshSingletonConfiguration n) := by
  intro X Y h
  have hr := congrArg (fun Z : GramLastSingletonConfigurations n => gramMinimalConfigurationRaw Z.val) h
  change gramFreshInsert n X.1 (gramMinimalConfigurationRaw X.2)=
    gramFreshInsert n Y.1 (gramMinimalConfigurationRaw Y.2) at hr
  have he : (X.1,gramMinimalConfigurationRaw X.2)=(Y.1,gramMinimalConfigurationRaw Y.2) :=
    @gramFreshInsert_joint_injective n (X.1,gramMinimalConfigurationRaw X.2)
      (Y.1,gramMinimalConfigurationRaw Y.2) hr
  apply Prod.ext
  · exact congrArg (fun Z : Equiv.Perm (Fin 2) × GramRawPairing (n+1) => Z.1) he
  · apply gramMinimalConfigurationRaw_injective
    exact congrArg (fun Z : Equiv.Perm (Fin 2) × GramRawPairing (n+1) => Z.2) he

 theorem gramFreshSingletonConfiguration_surjective (n : ℕ) :
    Function.Surjective (gramFreshSingletonConfiguration n) := by
  intro Z
  let p := Z.val.1
  let W := Z.val.2.val
  let hs : ∀j,p.sample.r (Fin.last (n+1)) j → j=Fin.last (n+1) := Z.property
  let q := gramFreshSingletonErasedPattern p W hs
  let V := gramFreshSingletonErasedPairing p W hs
  let A : GramMinimalConfiguration (n+1) :=
    ⟨q,V,gramFreshSingletonErasedPattern_minimal p W hs⟩
  refine ⟨(gramFreshRestrictionOrientation p W hs,A),?_⟩
  apply Subtype.ext
  apply gramMinimalConfigurationRaw_injective
  exact gramFreshSingletonErasedRaw_reinsert p W hs

noncomputable def gramFreshSingletonFamilyEquiv (n : ℕ) :
    Equiv.Perm (Fin 2) × GramMinimalConfiguration (n+1) ≃ GramLastSingletonConfigurations n :=
  Equiv.ofBijective (gramFreshSingletonConfiguration n)
    ⟨gramFreshSingletonConfiguration_injective n,gramFreshSingletonConfiguration_surjective n⟩

 theorem gramFreshSingletonFamily_weight_sum (n d m : ℕ) :
    (∑ Z : GramLastSingletonConfigurations n,gramGeneratedColorWeight (gramMinimalConfigurationRaw Z.val) d m)=
      ((2 : ℝ)*(m : ℝ)*(d : ℝ)⁻¹^2)*
        ∑ A : GramMinimalConfiguration (n+1),gramGeneratedColorWeight (gramMinimalConfigurationRaw A) d m := by
  calc
    _=∑ X : Equiv.Perm (Fin 2) × GramMinimalConfiguration (n+1),
        gramGeneratedColorWeight (gramMinimalConfigurationRaw (gramFreshSingletonConfiguration n X).val) d m :=
      ((gramFreshSingletonFamilyEquiv n).sum_comp
        (fun Z => gramGeneratedColorWeight (gramMinimalConfigurationRaw Z.val) d m)).symm
    _=∑ X : Equiv.Perm (Fin 2) × GramMinimalConfiguration (n+1),
        ((m : ℝ)*(d : ℝ)⁻¹^2)*gramGeneratedColorWeight (gramMinimalConfigurationRaw X.2) d m := by
      apply Finset.sum_congr rfl
      intro X _
      rw [gramFreshSingletonConfiguration_raw,gramFreshGeneratedColorWeight]
    _=_ := by
      rw [Fintype.sum_prod_type]
      simp only [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
        Fintype.card_perm,Fintype.card_fin,show Nat.factorial 2=2 from rfl,
        nsmul_eq_mul,Nat.cast_ofNat]
      ring

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `singleton_defect_family` -/

section

/-! # Exact singleton family weights retain the original minimum deficit

An arbitrary real function of the deficit is retained inside the actual
configuration sum. No positivity or unsigned replacement is used.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramFreshSingletonConfiguration_deficit (n : ℕ)
    (X : Equiv.Perm (Fin 2) × GramMinimalConfiguration (n+1)) :
    gramDimensionDeficit (gramFreshSingletonConfiguration n X).val.1=
      gramDimensionDeficit X.2.1 := by
  change gramDimensionDeficit (gramFreshInsertedPattern X.2.1 X.2.2.val X.1)=_
  rw [gramFreshInsert_deficit,X.2.2.property]

noncomputable def gramFreshSingletonDefectFamilyEquiv (n : ℕ) (δ : ℤ) :
    {X : Equiv.Perm (Fin 2) × GramMinimalConfiguration (n+1) // gramDimensionDeficit X.2.1=δ} ≃
      {Z : GramLastSingletonConfigurations n // gramDimensionDeficit Z.val.1=δ} :=
  (gramFreshSingletonFamilyEquiv n).subtypeEquiv
    (fun X => by rw [show gramDimensionDeficit ((gramFreshSingletonFamilyEquiv n) X).val.1=
      gramDimensionDeficit X.2.1 from gramFreshSingletonConfiguration_deficit n X])

 theorem gramFreshSingletonFamily_defect_weight_sum (n d m : ℕ) (f : ℤ → ℝ) :
    (∑ Z : GramLastSingletonConfigurations n,
      f (gramDimensionDeficit Z.val.1)*gramGeneratedColorWeight (gramMinimalConfigurationRaw Z.val) d m)=
      ((2 : ℝ)*(m : ℝ)*(d : ℝ)⁻¹^2)*
        ∑ A : GramMinimalConfiguration (n+1),
          f (gramDimensionDeficit A.1)*gramGeneratedColorWeight (gramMinimalConfigurationRaw A) d m := by
  calc
    _=∑ X : Equiv.Perm (Fin 2) × GramMinimalConfiguration (n+1),
        f (gramDimensionDeficit (gramFreshSingletonConfiguration n X).val.1)*
          gramGeneratedColorWeight (gramMinimalConfigurationRaw (gramFreshSingletonConfiguration n X).val) d m :=
      ((gramFreshSingletonFamilyEquiv n).sum_comp
        (fun Z => f (gramDimensionDeficit Z.val.1)*
          gramGeneratedColorWeight (gramMinimalConfigurationRaw Z.val) d m)).symm
    _=∑ X : Equiv.Perm (Fin 2) × GramMinimalConfiguration (n+1),
        ((m : ℝ)*(d : ℝ)⁻¹^2)*
          (f (gramDimensionDeficit X.2.1)*gramGeneratedColorWeight (gramMinimalConfigurationRaw X.2) d m) := by
      apply Finset.sum_congr rfl
      intro X _
      rw [gramFreshSingletonConfiguration_deficit,gramFreshSingletonConfiguration_raw,gramFreshGeneratedColorWeight]
      ring
    _=_ := by
      rw [Fintype.sum_prod_type]
      simp only [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
        Fintype.card_perm,Fintype.card_fin,show Nat.factorial 2=2 from rfl,
        nsmul_eq_mul,Nat.cast_ofNat]
      ring

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `singleton_tagged_erasure` -/

section

/-! # Every original attachment tag survives actual clean singleton erasure -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance freshSingletonTaggedQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance freshSingletonTaggedCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

theorem original_port_cast_equiv {k : ℕ} {A : Type*} {p q : GramWickPattern k}
    (h : p=q) (e : A≃GramIntrinsicTaggedCorePort p) (z : A) :
    gramIntrinsicTaggedCorePort_original
      ((congrArg (fun r => A≃GramIntrinsicTaggedCorePort r) h).mp e z)=
        gramIntrinsicTaggedCorePort_original (e z) := by
  subst q
  rfl

section
variable {n : ℕ} (p : GramWickPattern (n+2)) (W : GramPatternPairing p)
variable (hsingle : ∀j,p.sample.r (Fin.last (n+1)) j → j=Fin.last (n+1))
variable (hcovered : Fin.last (n+1)∈gramIntrinsicCoveredEdges (gramMinimalPattern W))

noncomputable def gramFreshSingletonErasedTaggedPortEquiv :
    GramIntrinsicTaggedCorePort (gramFreshSingletonErasedPattern p W hsingle) ≃
      GramIntrinsicTaggedCorePort (gramMinimalPattern W) := by
  let e := gramFreshCleanTaggedCorePortEquiv (gramFreshSingletonErasedPattern p W hsingle)
    (gramFreshSingletonErasedPairing p W hsingle) (gramFreshRestrictionOrientation p W hsingle)
    (gramFreshSingletonErasedCleanBlock p W hsingle hcovered)
    (gramFreshSingletonErasedCleanBlock_mem p W hsingle hcovered)
  exact (congrArg (fun r : GramWickPattern (n+2) =>
    GramIntrinsicTaggedCorePort (gramFreshSingletonErasedPattern p W hsingle) ≃ GramIntrinsicTaggedCorePort r)
      (gramFreshSingletonErasedPattern_reinsert p W hsingle)).mp e

@[simp] theorem gramFreshSingletonErasedTaggedPortEquiv_original
    (z : GramIntrinsicTaggedCorePort (gramFreshSingletonErasedPattern p W hsingle)) :
    gramIntrinsicTaggedCorePort_original (gramFreshSingletonErasedTaggedPortEquiv p W hsingle hcovered z)=
      gramFreshOldEndpoint n (gramIntrinsicTaggedCorePort_original z) := by
  let e : GramIntrinsicTaggedCorePort (gramFreshSingletonErasedPattern p W hsingle) ≃
      GramIntrinsicTaggedCorePort
        (gramFreshInsertedPattern (gramFreshSingletonErasedPattern p W hsingle)
          (gramFreshSingletonErasedPairing p W hsingle) (gramFreshRestrictionOrientation p W hsingle)) :=
    gramFreshCleanTaggedCorePortEquiv (gramFreshSingletonErasedPattern p W hsingle)
      (gramFreshSingletonErasedPairing p W hsingle) (gramFreshRestrictionOrientation p W hsingle)
      (gramFreshSingletonErasedCleanBlock p W hsingle hcovered)
      (gramFreshSingletonErasedCleanBlock_mem p W hsingle hcovered)
  exact (original_port_cast_equiv (gramFreshSingletonErasedPattern_reinsert p W hsingle) e z).trans
    (gramFreshCleanTaggedCorePortEquiv_original (gramFreshSingletonErasedPattern p W hsingle)
      (gramFreshSingletonErasedPairing p W hsingle) (gramFreshRestrictionOrientation p W hsingle)
      (gramFreshSingletonErasedCleanBlock p W hsingle hcovered)
      (gramFreshSingletonErasedCleanBlock_mem p W hsingle hcovered) z)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_source_ports` -/

section

/-! # Literal outgoing core ports under a clean fresh-sample insertion

Every old source port remains on its old edge castSucc. The fresh source
sample lies outside the core. In particular an incoming endpoint is never
used as a substitute for the retained outgoing original port.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
variable (π : Equiv.Perm (Fin 2)) (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
variable (hB : Fin.last n∈gramIntrinsicCleanBlockEdges (gramMinimalPattern W) B)
include B hB

local notation "G" => gramFreshInsertedPattern p W π
local notation "H" => gramMinimalPattern W
local notation "E" => gramFreshCleanGraphRootWedge p W π B hB
local notation "C" => gramFreshCleanCoreVertexEquiv p W π B hB

theorem gramFreshCleanCoreSourcePort_mem_iff (i : Fin (n+1)) :
    i.castSucc∈gramIntrinsicCoreSourcePorts G ↔ i∈gramIntrinsicCoreSourcePorts H := by
  rw [mem_gramIntrinsicCoreSourcePorts_iff_endpoint,
    mem_gramIntrinsicCoreSourcePorts_iff_endpoint]
  have ht : gramIntrinsicEndpointEdge G (i.castSucc,0)=
      Sym2.map (E).right (gramIntrinsicEndpointEdge H (i,0)) := by
    have hbase : gramIntrinsicEndpointEdge G (gramFreshOldEndpoint n (i,0))=
        Sym2.map (E).right (gramIntrinsicEndpointEdge H (i,0)) :=
      gramFreshOldEndpointEdge p W π B hB (i,0)
    simpa only [gramFreshOldEndpoint_source] using hbase
  constructor
  · rintro ⟨u,v,he⟩
    obtain ⟨u,rfl⟩ := (C).surjective u
    obtain ⟨v,rfl⟩ := (C).surjective v
    refine ⟨u,v,?_⟩
    apply Sym2.map.injective (E).right.injective
    rw [←ht,he,Sym2.map_mk,
      gramFreshCleanCoreVertexEquiv_val p W π B hB u,
      gramFreshCleanCoreVertexEquiv_val p W π B hB v]
  · rintro ⟨u,v,he⟩
    refine ⟨C u,C v,?_⟩
    rw [ht,he,Sym2.map_mk,
      gramFreshCleanCoreVertexEquiv_val p W π B hB u,
      gramFreshCleanCoreVertexEquiv_val p W π B hB v]

theorem gramFreshCleanCoreSourcePort_new_not_mem :
    Fin.last (n+1)∉gramIntrinsicCoreSourcePorts G := by
  intro hi
  have hS := (mem_gramIntrinsicCoreSourcePorts G _).mp hi |>.1
  rw [gramFreshNewSampleClass_mk] at hS
  exact gramFreshCleanNewSample_not_core p W π B hB hS

theorem gramFreshCleanCoreSourcePorts_eq_image :
    gramIntrinsicCoreSourcePorts G=(gramIntrinsicCoreSourcePorts H).image Fin.castSucc := by
  ext i
  constructor
  · intro hi
    induction i using Fin.lastCases with
    | last => exact False.elim (gramFreshCleanCoreSourcePort_new_not_mem p W π B hB hi)
    | cast i =>
      exact Finset.mem_image.mpr ⟨i,
        (gramFreshCleanCoreSourcePort_mem_iff p W π B hB i).mp hi,rfl⟩
  · intro hi
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hi
    rw [←he]
    exact (gramFreshCleanCoreSourcePort_mem_iff p W π B hB j).mpr hj

end

section
variable {n : ℕ} (p : GramWickPattern (n+2)) (W : GramPatternPairing p)
variable (hsingle : ∀j,p.sample.r (Fin.last (n+1)) j → j=Fin.last (n+1))
variable (hcovered : Fin.last (n+1)∈gramIntrinsicCoveredEdges (gramMinimalPattern W))
include hcovered

/-- Erasing a genuine covered singleton preserves the original source
ports by the literal retained-edge map. No core-stability premise occurs. -/
theorem gramFreshSingletonErasedCoreSourcePorts_eq_image :
    gramIntrinsicCoreSourcePorts (gramMinimalPattern W)=
      (gramIntrinsicCoreSourcePorts (gramFreshSingletonErasedPattern p W hsingle)).image
        Fin.castSucc := by
  have h := gramFreshCleanCoreSourcePorts_eq_image
    (gramFreshSingletonErasedPattern p W hsingle) (gramFreshSingletonErasedPairing p W hsingle)
    (gramFreshRestrictionOrientation p W hsingle)
    (gramFreshSingletonErasedCleanBlock p W hsingle hcovered)
    (gramFreshSingletonErasedCleanBlock_mem p W hsingle hcovered)
  rw [gramFreshSingletonErasedPattern_reinsert p W hsingle,
    gramFreshSingletonErasedPattern_minimal p W hsingle] at h
  exact h

theorem gramFreshSingletonErasedCoreSourcePorts_card :
    (gramIntrinsicCoreSourcePorts (gramFreshSingletonErasedPattern p W hsingle)).card=
      (gramIntrinsicCoreSourcePorts (gramMinimalPattern W)).card := by
  rw [gramFreshSingletonErasedCoreSourcePorts_eq_image p W hsingle hcovered]
  symm
  exact Finset.card_image_of_injective _ (Fin.castSucc_injective (n+1))

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
