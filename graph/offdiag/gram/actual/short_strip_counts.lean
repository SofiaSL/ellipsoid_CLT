import graph.offdiag.gram.numeric.labeled
import graph.offdiag.gram.intrinsic.zero_deficit_tree
import graph.offdiag.gram.short.core_strip_detector
import graph.offdiag.gram.intrinsic.segment

/-!
# Short strip counts

This module collects the following parts, each in its own section:

- `physical_length_domain`: Genuine physical length forces the original raw index domain
- `short_strip_counts`: The concrete terminal source counts and extension mask
-/

/-! ## `physical_length_domain` -/

section

/-! # Genuine physical length forces the original raw index domain

Every actual physical core edge has an original endpoint incidence.
Choosing one such original incidence is injective on physical edges.
Thus every true component has at most 2k physical edges in a k-letter
word, with no degree or freely supplied size premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
include W

theorem gramIntrinsicCorePhysicalEdge_original_exists (e : GramIntrinsicCorePhysicalEdge p) :
    ∃a : GramSampleEndpoint k,gramIntrinsicEndpointEdge p a=Sym2.map Subtype.val e.val:=by
  obtain ⟨⟨u,v⟩,huv⟩:=Sym2.mk_surjective e.val
  change s(u,v)=e.val at huv
  have ha : (gramIntrinsicCoreGraph p).Adj u v:=by
    change s(u,v)∈(gramIntrinsicCoreGraph p).edgeSet
    rw [huv]
    exact e.property
  obtain ⟨a,ha⟩:=gramIntrinsicCorePortFiber_nonempty p W u v ha
  refine ⟨a,?_⟩
  rw [←huv]
  exact (Finset.mem_filter.mp ha).2

noncomputable def gramIntrinsicCorePhysicalEdgeOriginal (e : GramIntrinsicCorePhysicalEdge p) :
    GramSampleEndpoint k:=Classical.choose (gramIntrinsicCorePhysicalEdge_original_exists p W e)

theorem gramIntrinsicCorePhysicalEdgeOriginal_injective :
    Function.Injective (gramIntrinsicCorePhysicalEdgeOriginal p W):=by
  intro e f hef
  have he:=Classical.choose_spec (gramIntrinsicCorePhysicalEdge_original_exists p W e)
  have hf:=Classical.choose_spec (gramIntrinsicCorePhysicalEdge_original_exists p W f)
  have hh : Sym2.map Subtype.val e.val=Sym2.map Subtype.val f.val:=
    he.symm.trans ((congrArg (gramIntrinsicEndpointEdge p) hef).trans hf)
  exact Subtype.ext (Sym2.map.injective Subtype.val_injective hh)

theorem gramIntrinsicCorePhysicalEdge_card_le_two_trace_length :
    Nat.card (GramIntrinsicCorePhysicalEdge p) ≤ 2*k:=by
  have h:=Nat.card_le_card_of_injective (gramIntrinsicCorePhysicalEdgeOriginal p W)
    (gramIntrinsicCorePhysicalEdgeOriginal_injective p W)
  simpa only [Nat.card_prod,Nat.card_fin,Nat.mul_comm] using h

theorem gramIntrinsicSegmentPhysicalEdge_card_le_two_trace_length
    (C : GramIntrinsicCoreSegmentClass p) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge p C) ≤ 2*k:=
  (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
    (gramIntrinsicCorePhysicalEdge_card_le_two_trace_length p W)

theorem gramIntrinsicSegmentPhysicalEdge_long_raw_index
    (C : GramIntrinsicCoreSegmentClass p)
    (hl : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p C)) : 3 ≤ k:=by
  have h:=gramIntrinsicSegmentPhysicalEdge_card_le_two_trace_length p W C
  omega

theorem gramIntrinsicSegmentPhysicalEdge_enabled_raw_index
    (C : GramIntrinsicCoreSegmentClass p)
    (hl : 2 < Nat.card (GramIntrinsicSegmentPhysicalEdge p C)) : 2 ≤ k:=by
  have h:=gramIntrinsicSegmentPhysicalEdge_card_le_two_trace_length p W C
  omega

end

theorem gramNumericLabeledLong_raw_index {n N : ℕ}
    (X : GramNumericLabeledConfiguration n N) (i : Fin N)
    (hl : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1
      (gramIntrinsicTaggedCorePortSegment X.1.1 (X.2 i)))) : 2 ≤ n:=by
  have h:=gramIntrinsicSegmentPhysicalEdge_long_raw_index X.1.1 X.1.2.val
    (gramIntrinsicTaggedCorePortSegment X.1.1 (X.2 i)) hl
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `short_strip_counts` -/

section

/-! # The concrete terminal source counts and extension mask

Both source counts and enabled clean/dirty segment counts are computed
from the genuine short core. The scalar detector envelope consequently
needs no supplied count array or independent complexity bound.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

noncomputable local instance actualStripCountQuotientFintype
    {T : Type*} [Finite T] (r : Setoid T) : Fintype (Quotient r):=Fintype.ofFinite _

namespace GramActualShortCoreScheme
variable {δ : ℕ} (S : GramActualShortCoreScheme δ)

noncomputable def cleanSources : ℕ:=(gramIntrinsicCoveredEdges S.2.val.1).card
noncomputable def dirtySources : ℕ:=S.1.val-S.cleanSources

noncomputable def enabledSegments : Finset (GramIntrinsicCoreSegmentClass S.2.val.1):=
  Finset.univ.filter (fun C=>2 < Nat.card (GramIntrinsicSegmentPhysicalEdge S.2.val.1 C))

noncomputable def cleanExtensions : ℕ:=
  (S.enabledSegments.filter (fun C=>¬gramIntrinsicSegmentIsDirty S.2.val.1 S.2.val.2.val C)).card

noncomputable def dirtyExtensions : ℕ:=
  (S.enabledSegments.filter (fun C=>gramIntrinsicSegmentIsDirty S.2.val.1 S.2.val.2.val C)).card

theorem source_counts : S.cleanSources+S.dirtySources=S.1.val := by
  have h:=(Finset.card_le_card (Finset.subset_univ (gramIntrinsicCoveredEdges S.2.val.1)))
  simp only [Finset.card_univ,Fintype.card_fin] at h
  exact Nat.add_sub_of_le h

theorem extension_counts : S.cleanExtensions+S.dirtyExtensions=S.enabledSegments.card := by
  unfold cleanExtensions dirtyExtensions
  simpa only [not_not] using Finset.card_filter_add_card_filter_not (s:=S.enabledSegments)
    (fun C=>¬gramIntrinsicSegmentIsDirty S.2.val.1 S.2.val.2.val C)

theorem extension_counts_le : S.cleanExtensions+S.dirtyExtensions ≤ 14*δ := by
  rw [S.extension_counts]
  have hb:=gramIntrinsicCoreSegmentClasses_card_le_fourteen_deficit S.2.val.1 S.2.val.2.val
    (congrArg GramWickPattern.coordinate S.2.val.2.property)
    S.2.property.1 S.2.property.2.2.1
  rw [S.2.property.2.2.2.1] at hb
  apply le_trans _ hb
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
    (by rw [Finset.card_univ,←Nat.card_eq_fintype_card])

end GramActualShortCoreScheme

/-- The actual scalar terminal detector, with no count/mask parameters. -/
noncomputable def gramActualShortStripDetector (n δ d m : ℕ) (γ : ℝ) : ℝ:=
  gramTaggedShortCoreStripDetector n δ d m γ
    (fun S=>S.1.cleanSources) (fun S=>S.1.dirtySources)
    (fun S=>S.1.cleanExtensions) (fun S=>S.1.dirtyExtensions)

theorem gramActualShortStripDetector_abs_le (n δ d m : ℕ)
    (hd : 2000 ≤ d) (hm : 0 < m) (hδ : 1 ≤ δ) (hδn : δ ≤ 4*n+4)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) :
    |gramActualShortStripDetector n δ d m γ| ≤
      2048*((n+1 : ℕ) : ℝ)^5*(gramFiniteFeatureScale d*γ)^(n+1)*
        ((d : ℝ)^(2-(δ : ℤ))*(2048*((n+1 : ℕ) : ℝ))^(184*δ)) := by
  exact gramTaggedShortCoreStripDetector_abs_le_of_base_counts n δ d m hd hm hδ hδn
    hcal hγ0 hγ1 _ _ _ _ (fun S=>S.1.source_counts) (fun S=>S.1.extension_counts_le)

end EllipsoidFitting.Graph.CompressedLiftGram

end
