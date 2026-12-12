import graph.offdiag.gram.offcore.clean_edges
import graph.finite.uniform_coordinate_restriction
import graph.offdiag.gram.finite.leading

/-!
# Exact finite trace split

This module collects the following parts, each in its own section:

- `enriched_attachment_paths`: Actual enriched-core path decomposition interfaces
- `exact_finite_trace_split`: Exact finite-label leading and positive-defect trace split
-/

/-! ## `enriched_attachment_paths` -/

section

/-! # Actual enriched-core path decomposition interfaces

There are O(delta) literal attachments, all other core vertices retain
actual degree two, and every actual core edge belongs to a genuine simple
attachment path. The endpoint encoding below counts paths in this FIXED
actual tree; it is not a global varying-pattern scheme encoder.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
noncomputable local instance enrichedPathQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance enrichedPathCoreFintype {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k) : Fintype (GramBoundaryCoreVertex p hk (gramEnrichedBoundaryClasses p hk)) :=
  Fintype.ofFinite _

theorem gramEnrichedBoundaryClasses_nonempty {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    (gramEnrichedBoundaryClasses p hk).Nonempty := by
  obtain ⟨S,hS⟩ := gramPieceBoundaryClasses_nonempty p hk
  exact ⟨S,Finset.mem_union_left _ (Finset.mem_union_left _ hS)⟩

theorem gramEnrichedBoundaryCore_branch_card_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramBoundaryCoreBranches p hk (gramEnrichedBoundaryClasses p hk)).card≤
      32*(gramDimensionDeficit p).toNat+2 := by
  have h := gramBoundaryCoreGraph_branch_card_le p hk (gramEnrichedBoundaryClasses p hk)
    (gramEnrichedBoundaryClasses_nonempty p hk)
  have hb := gramEnrichedBoundaryClasses_card_le p W hk
  change (gramBoundaryCoreBranches p hk (gramEnrichedBoundaryClasses p hk)).card+2≤_ at h
  omega

theorem gramEnrichedBoundaryCore_attachment_card_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramBoundaryCoreAttachments p hk (gramEnrichedBoundaryClasses p hk)).card≤
      48*(gramDimensionDeficit p).toNat+4 := by
  have h := gramBoundaryCoreAttachments_card_le p hk (gramEnrichedBoundaryClasses p hk)
  have hb := gramEnrichedBoundaryClasses_card_le p W hk
  have hj := gramEnrichedBoundaryCore_branch_card_le p W hk
  omega

/-- Every actual core edge belongs to an unchanged simple path whose ends
are literal attachments and whose interior has no attachment. -/
theorem exists_gramEnrichedAttachmentPath_through_edge {k : ℕ} (p : GramWickPattern k)
    (hk : 0 < k)
    (x y : GramBoundaryCoreVertex p hk (gramEnrichedBoundaryClasses p hk))
    (hxy : (gramBoundaryCoreGraph p hk (gramEnrichedBoundaryClasses p hk)).Adj x y) :
    ∃ (u v : GramBoundaryCoreVertex p hk (gramEnrichedBoundaryClasses p hk))
      (w : (gramBoundaryCoreGraph p hk (gramEnrichedBoundaryClasses p hk)).Walk u v),
      u∈gramBoundaryCoreAttachments p hk (gramEnrichedBoundaryClasses p hk) ∧
      v∈gramBoundaryCoreAttachments p hk (gramEnrichedBoundaryClasses p hk) ∧ u≠v ∧
      w.IsPath ∧ s(x,y)∈w.edges ∧
      TreeAttachments.InteriorAvoids _
        (gramBoundaryCoreAttachments p hk (gramEnrichedBoundaryClasses p hk)) w := by
  apply TreeAttachments.exists_attachment_path_through_edge _
    (gramBoundaryCoreGraph_isTree p hk _ (gramEnrichedBoundaryClasses_nonempty p hk))
    _ _ x y hxy
  exact fun u hu => gramBoundaryCore_degree_two_of_not_attachment p hk _
    (gramEnrichedBoundaryClasses_nonempty p hk) u hu

noncomputable abbrev GramEnrichedAttachmentPaths {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :=
  Σ u : gramBoundaryCoreAttachments p hk (gramEnrichedBoundaryClasses p hk),
  Σ v : gramBoundaryCoreAttachments p hk (gramEnrichedBoundaryClasses p hk),
  {w : (gramBoundaryCoreGraph p hk (gramEnrichedBoundaryClasses p hk)).Path u.val v.val //
    TreeAttachments.InteriorAvoids _
      (gramBoundaryCoreAttachments p hk (gramEnrichedBoundaryClasses p hk)) w.val ∧ u≠v}

/-- In the fixed actual tree a segment is determined by its actual pair
of attachments. No independent internal class labels are introduced. -/
theorem gramEnrichedAttachmentPaths_card_le {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    Nat.card (GramEnrichedAttachmentPaths p hk)≤
      (gramBoundaryCoreAttachments p hk (gramEnrichedBoundaryClasses p hk)).card^2 := by
  classical
  let f : GramEnrichedAttachmentPaths p hk →
      (gramBoundaryCoreAttachments p hk (gramEnrichedBoundaryClasses p hk))×
      (gramBoundaryCoreAttachments p hk (gramEnrichedBoundaryClasses p hk)) := fun q => (q.1,q.2.1)
  have hi : Function.Injective f := by
    rintro ⟨u,v,⟨w,hw⟩⟩ ⟨u',v',⟨w',hw'⟩⟩ h
    have hu : u=u' := congrArg Prod.fst h
    subst u'
    have hv : v=v' := congrArg Prod.snd h
    subst v'
    have hp : w=w' :=
      ((gramBoundaryCoreGraph_isTree p hk _ (gramEnrichedBoundaryClasses_nonempty p hk)).isAcyclic.subsingleton_path u.val v.val).elim _ _
    subst w'
    rfl
  calc
    _≤ Nat.card ((gramBoundaryCoreAttachments p hk (gramEnrichedBoundaryClasses p hk))×
      (gramBoundaryCoreAttachments p hk (gramEnrichedBoundaryClasses p hk))) :=
      Nat.card_le_card_of_injective f hi
    _=_ := by simp only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_coe,pow_two]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `exact_finite_trace_split` -/

section

/-! # Exact finite-label leading and positive-defect trace split

Every term is an actual generated minimum with its same original matching
and all compatible numerical labels. The identity preserves the signs of
arbitrary polynomial coefficients; it imposes no remainder estimate.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramMinimalColorWeight {k : ℕ}
    (C : GramMinimalConfiguration k) (d m : ℕ) : ℝ :=
  (m : ℝ)^Nat.card (Quotient C.1.sample)*
    (Nat.card (GramCoordinateClassLabels C.1 d) : ℝ)*(d : ℝ)⁻¹^(2*k)

theorem offdiagGramTraceWickMoment_eq_minimal_color_sum {k d m : ℕ} (hk : 0 < k) :
    offdiagGramTraceWickMoment k d m=
      ∑ C : GramMinimalConfiguration k,gramMinimalColorWeight C d m := by
  rw [offdiagGramTraceWickMoment,ite_eq_right hk.ne',
    offdiagGramTraceWickConfiguration_card_eq_minimal_class_labels,
    Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro C _
  rw [Nat.cast_mul,Nat.cast_pow]
  rfl

theorem gramFiniteLeadingTraceMoment_eq_minimal_color_zero {k d m : ℕ} (hk : 0 < k) :
    gramFiniteLeadingTraceMoment k d m=
      ∑ C : GramMinimalConfiguration k,
        if gramDimensionDeficit C.1=0 then gramMinimalColorWeight C d m else 0 := by
  classical
  have hslice : gramFiniteLeadingTraceMoment k d m=
      ∑ A : GramZeroDefectSlice k,gramMinimalColorWeight A.val d m := by
    rw [gramFiniteLeadingTraceMoment,ite_eq_right hk.ne',Nat.card_sigma,
      Nat.cast_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro A _
    rw [gramMinimalClassLabels_card,Nat.cast_mul,Nat.cast_pow]
    rfl
  rw [hslice]
  symm
  rw [←Finset.sum_filter]
  exact Finset.sum_subtype _
    (p := fun C : GramMinimalConfiguration k => gramDimensionDeficit C.1=0)
    (F := inferInstance) (by simp) _

noncomputable def gramFinitePositiveDefectTraceMoment (k d m : ℕ) : ℝ :=
  if k=0 then 0 else ∑ C : GramMinimalConfiguration k,
    if gramDimensionDeficit C.1=0 then 0 else gramMinimalColorWeight C d m

/-- The constant trace is entirely leading. All positive powers are split
exactly by their actual generated signed deficit. -/
theorem offdiagGramTraceWickMoment_eq_finite_leading_add_defect (k d m : ℕ) :
    offdiagGramTraceWickMoment k d m=gramFiniteLeadingTraceMoment k d m+
      gramFinitePositiveDefectTraceMoment k d m := by
  classical
  by_cases hk : k=0
  · subst k
    simp only [offdiagGramTraceWickMoment,gramFiniteLeadingTraceMoment,
      gramFinitePositiveDefectTraceMoment,ite_true,add_zero]
  · rw [offdiagGramTraceWickMoment_eq_minimal_color_sum (Nat.pos_of_ne_zero hk),
      gramFiniteLeadingTraceMoment_eq_minimal_color_zero (Nat.pos_of_ne_zero hk),
      gramFinitePositiveDefectTraceMoment,ite_eq_right hk,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C _
    split_ifs <;> simp only [add_zero,zero_add]

noncomputable def gramFinitePositiveDefectPolynomialMoment (d m : ℕ) (p : ℝ[X]) : ℝ :=
  ∑ j∈Finset.range (p.natDegree+1),p.coeff j*gramFinitePositiveDefectTraceMoment j d m

/-- All coefficient signs are retained in the exact finite-label defect
remainder. This identity does not postulate or bound that remainder. -/
theorem offdiagGramPolynomialWickMoment_eq_finite_leading_add_defect
    (d m : ℕ) (p : ℝ[X]) :
    (∑ j∈Finset.range (p.natDegree+1),p.coeff j*offdiagGramTraceWickMoment j d m)=
      gramFiniteLeadingPolynomialMoment d m p+gramFinitePositiveDefectPolynomialMoment d m p := by
  simp_rw [offdiagGramTraceWickMoment_eq_finite_leading_add_defect,mul_add]
  rw [Finset.sum_add_distrib]
  rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end
