import graph.offdiag.gram.numeric.strip_local_equiv
import graph.finite.strip
import graph.offdiag.gram.numeric.dirty_step_metadata
import graph.offdiag.gram.clean.step_source_weights
import graph.offdiag.gram.dirty.step_source_weights
import graph.offdiag.gram.actual.strip_source_counts
import graph.offdiag.gram.tagged.short_core_mass
import graph.offdiag.gram.marked.source_card_kernel
import graph.offdiag.gram.actual.local_strip_detector

/-!
# Numeric core functional

This module collects the following parts, each in its own section:

- `numeric_strip_codec`: The actual original-word strip codec
- `strip_native_equiv`: Actual graph inputs and the full independent native strip family
- `numeric_core_series`: The genuine finite weighted core series is multiplicative under strips
- `numeric_codec_series`: The whole actual original-word core series through its proved codec
- `numeric_core_functional`: The literal marked source kernel is the actual weighted core series
-/

/-! ## `numeric_strip_codec` -/

section

/-! # The actual original-word strip codec

The local system is instantiated by the genuine clean/dirty original
slot primitives. The terminal and orientation lists reconstruct a unique
actual original minimum, and every actual input has a unique such code.
All list masks and unit arrays are computed from literal physical strips.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramNumericActualStripSystem (N : ℕ) (r : Fin N) :
    FiniteStripSystem (GramNumericStripState N r) (Equiv.Perm (Fin 2)) N where
  units X i := X.unit i
  allowed X i := X.allowed i
  step i := gramNumericActualStripStepEquiv r i
  units_step i b a j := gramNumericActualStripStepEquiv_unit r i (b,a) j
  allowed_step i b a j := gramNumericActualStripStepEquiv_allowed_iff r i (b,a) j

abbrev GramNumericActualStripCode (N : ℕ) (r : Fin N) :=
  (gramNumericActualStripSystem N r).Code

noncomputable def gramNumericActualStripCodeEquiv (N : ℕ) (r : Fin N) :
    GramNumericActualStripCode N r ≃ GramNumericStripState N r :=
  (gramNumericActualStripSystem N r).codeEquiv

 theorem gramNumericActualStripCodeEquiv_relation {N : ℕ} (r : Fin N)
    (c : GramNumericActualStripCode N r) :
    (gramNumericActualStripSystem N r).Relation c.1.val c.2.val
      (gramNumericActualStripCodeEquiv N r c) :=
  (gramNumericActualStripSystem N r).codeEquiv_relation c

 theorem gramNumericActualStripCodeEquiv_roundtrip {N : ℕ} (r : Fin N)
    (X : GramNumericStripState N r) :
    gramNumericActualStripCodeEquiv N r
      ((gramNumericActualStripCodeEquiv N r).symm X) = X :=
  (gramNumericActualStripCodeEquiv N r).apply_symm_apply X

 theorem gramNumericActualStripCodeEquiv_units {N : ℕ} (r : Fin N)
    (c : GramNumericActualStripCode N r) (i : Fin N) :
    (gramNumericActualStripCodeEquiv N r c).unit i = (c.2.val i).length :=
  (gramNumericActualStripCodeEquiv_relation r c).units i

 theorem gramNumericActualStripCodeEquiv_allowed {N : ℕ} (r : Fin N)
    (c : GramNumericActualStripCode N r) (i : Fin N) :
    (gramNumericActualStripCodeEquiv N r c).allowed i ↔ c.1.val.allowed i :=
  (gramNumericActualStripCodeEquiv_relation r c).allowed i

 theorem gramNumericActualStripCodeEquiv_deficit {N : ℕ} (r : Fin N)
    (c : GramNumericActualStripCode N r) :
    (gramNumericActualStripCodeEquiv N r c).deficit = c.1.val.deficit :=
  (gramNumericActualStripCodeEquiv_relation r c).invariant
    (fun X => X.deficit) (fun i b a => gramNumericActualStripStepEquiv_deficit r i (b,a))

 theorem gramNumericActualStripCodeEquiv_clean {N : ℕ} (r : Fin N)
    (c : GramNumericActualStripCode N r) (j : Fin N) :
    (gramNumericActualStripCodeEquiv N r c).clean j ↔ c.1.val.clean j := by
  have h := (gramNumericActualStripCodeEquiv_relation r c).invariant
    (fun X => X.clean j)
    (fun i b a => propext (gramNumericActualStripStepEquiv_clean_iff r i (b,a) j))
  exact Iff.of_eq h

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `strip_native_equiv` -/

section

/-! # Actual graph inputs and the full independent native strip family

The graph codec is restricted to the exact true deficit, then its genuine
terminal/list fields are regrouped through the checked native bridge.
The actual raw word is reconstructed by local original-slot inverses;
the independent record contains a bounded terminal and orientation lists.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramNumericActualStripDefectState (δ : ℕ) :=
  Σ L : ℕ, {X : GramNumericStripState (L+1) (0 : Fin (L+1)) // X.deficit.toNat=δ}

abbrev GramNumericActualStripDefectCode (δ : ℕ) :=
  Σ L : ℕ, {c : GramNumericActualStripCode (L+1) (0 : Fin (L+1)) //
    c.1.val.deficit.toNat=δ}

noncomputable def gramNumericActualStripDefectCodeEquiv (δ : ℕ) :
    GramNumericActualStripDefectCode δ ≃ GramNumericActualStripDefectState δ :=
  Equiv.sigmaCongrRight (fun L =>
    Equiv.subtypeEquiv (gramNumericActualStripCodeEquiv (L+1) (0 : Fin (L+1)))
      (fun c => (Iff.of_eq (congrArg (fun d : ℤ => d.toNat=δ)
        (gramNumericActualStripCodeEquiv_deficit (0 : Fin (L+1)) c))).symm))

noncomputable def gramNumericActualStripCodeTerminalEquiv (δ : ℕ) :
    GramNumericActualStripDefectCode δ ≃ GramNumericAllShortAllowedStripFamily δ where
  toFun x :=
    ⟨⟨x.1,⟨x.2.val.1.val,
      (x.2.val.1.val.units_eq_zero_iff).mpr x.2.val.1.property,x.2.property⟩⟩,
      ⟨x.2.val.2.val,x.2.val.2.property⟩⟩
  invFun x :=
    ⟨x.1.1,⟨⟨⟨x.1.2.val,(x.1.2.val.units_eq_zero_iff).mp x.1.2.property.1⟩,
      ⟨x.2.val,x.2.property⟩⟩,x.1.2.property.2⟩⟩
  left_inv x := by
    rcases x with ⟨L,⟨⟨⟨t,ht⟩,⟨ls,hls⟩⟩,hd⟩⟩
    rfl
  right_inv x := by
    rcases x with ⟨⟨L,⟨t,hz,hd⟩⟩,⟨ls,hls⟩⟩
    rfl

noncomputable def gramNumericActualStripNativeEquiv (δ : ℕ) :
    GramNumericActualStripDefectState δ ≃ GramActualLabeledStripFamily δ :=
  (gramNumericActualStripDefectCodeEquiv δ).symm.trans
    ((gramNumericActualStripCodeTerminalEquiv δ).trans
      (gramNumericAllowedNativeStripFamilyEquiv δ))

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `numeric_core_series` -/

section

/-! # The genuine finite weighted core series is multiplicative under strips

The weight is the actual finite-color weight times its actual original
length and covered/dirty gap series. All local exponents and factors below
are derived from the real clean/dirty readers, rather than supplied as
kernel assumptions. This is the CommMonoid weight for the proved codec.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramStripCoreSeriesCounts (d m q c b : ℕ) (W : ℝ) : PowerSeries ℝ:=
  PowerSeries.C W*PowerSeries.X^q*(gramIndependentGapWeightSeries d m)^c*
    (gramLocalTreeWeightSeries d m)^b

noncomputable def gramNumericStateCoreSeries {N : ℕ} {r : Fin N}
    (X : GramNumericStripState N r) (d m : ℕ) : PowerSeries ℝ:=
  gramStripCoreSeriesCounts d m (X.index+1) (gramIntrinsicCoveredEdges X.pattern).card
    (gramIntrinsicDirtyOriginalEdges X.pattern).card (gramMinimalColorWeight X.word.val.1 d m)

noncomputable def gramNumericCleanCoreSeriesFactor (d m : ℕ) : PowerSeries ℝ:=
  PowerSeries.C ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*PowerSeries.X^2*
    (gramIndependentGapWeightSeries d m)^2

noncomputable def gramNumericDirtyCoreSeriesFactor (d m : ℕ) : PowerSeries ℝ:=
  PowerSeries.C ((m : ℝ)*(d : ℝ)⁻¹^2)*PowerSeries.X*gramLocalTreeWeightSeries d m

 theorem gramStripCoreSeriesCounts_clean (d m q c b : ℕ) (W a : ℝ) :
    gramStripCoreSeriesCounts d m (q+2) (c+2) b (a*W)=
      gramStripCoreSeriesCounts d m q c b W*
        (PowerSeries.C a*PowerSeries.X^2*(gramIndependentGapWeightSeries d m)^2):=by
  unfold gramStripCoreSeriesCounts
  simp only [map_mul,pow_add]
  ring

 theorem gramStripCoreSeriesCounts_dirty (d m q c b : ℕ) (W a : ℝ) :
    gramStripCoreSeriesCounts d m (q+1) c (b+1) (a*W)=
      gramStripCoreSeriesCounts d m q c b W*
        (PowerSeries.C a*PowerSeries.X*gramLocalTreeWeightSeries d m):=by
  unfold gramStripCoreSeriesCounts
  simp only [map_mul,pow_add,pow_one]
  ring

 theorem gramNumericCleanStripStepRead_coreSeries {N : ℕ} (r i : Fin N)
    (u : GramNumericCleanStepInput r i) (d m : ℕ) :
    gramNumericStateCoreSeries (gramNumericCleanStripStepRead r i u).val d m=
      gramNumericStateCoreSeries u.2.val d m*gramNumericCleanCoreSeriesFactor d m:=by
  let Y:=(gramNumericCleanStripStepRead r i u).val
  have hq:Y.index+1=(u.2.val.index+1)+2:=by
    change (gramNumericCleanStripStepRead r i u).val.index+1=_
    rw [gramNumericCleanStripStepRead_index]
  have ht:(Y.index+1,(gramIntrinsicCoveredEdges Y.pattern).card,
      (gramIntrinsicDirtyOriginalEdges Y.pattern).card,gramMinimalColorWeight Y.word.val.1 d m)=
    ((u.2.val.index+1)+2,(gramIntrinsicCoveredEdges u.2.val.pattern).card+2,
      (gramIntrinsicDirtyOriginalEdges u.2.val.pattern).card,
        ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*gramMinimalColorWeight u.2.val.word.val.1 d m):=
    Prod.ext hq (Prod.ext (gramNumericCleanStripStepRead_covered_card r i u)
      (Prod.ext (gramNumericCleanStripStepRead_dirty_card r i u)
        (gramNumericCleanStripStepRead_weight r i u d m)))
  have he:=congrArg (fun t : ℕ×ℕ×ℕ×ℝ=>
    gramStripCoreSeriesCounts d m t.1 t.2.1 t.2.2.1 t.2.2.2) ht
  exact he.trans (gramStripCoreSeriesCounts_clean d m _ _ _ _ _)

 theorem gramNumericDirtyStripStepRead_coreSeries {N : ℕ} (r i : Fin N)
    (u : GramNumericDirtyStepInput r i) (d m : ℕ) :
    gramNumericStateCoreSeries (gramNumericDirtyStripStepRead r i u).val d m=
      gramNumericStateCoreSeries u.2.val d m*gramNumericDirtyCoreSeriesFactor d m:=by
  let Y:=(gramNumericDirtyStripStepRead r i u).val
  have hq:Y.index+1=(u.2.val.index+1)+1:=by
    change (gramNumericDirtyStripStepRead r i u).val.index+1=_
    rw [gramNumericDirtyStripStepRead_index]
  have ht:(Y.index+1,(gramIntrinsicCoveredEdges Y.pattern).card,
      (gramIntrinsicDirtyOriginalEdges Y.pattern).card,gramMinimalColorWeight Y.word.val.1 d m)=
    ((u.2.val.index+1)+1,(gramIntrinsicCoveredEdges u.2.val.pattern).card,
      (gramIntrinsicDirtyOriginalEdges u.2.val.pattern).card+1,
        ((m : ℝ)*(d : ℝ)⁻¹^2)*gramMinimalColorWeight u.2.val.word.val.1 d m):=
    Prod.ext hq (Prod.ext (gramNumericDirtyStripStepRead_covered_card r i u)
      (Prod.ext (gramNumericDirtyStripStepRead_dirty_card r i u)
        (gramNumericDirtyStripStepRead_weight r i u d m)))
  have he:=congrArg (fun t : ℕ×ℕ×ℕ×ℝ=>
    gramStripCoreSeriesCounts d m t.1 t.2.1 t.2.2.1 t.2.2.2) ht
  exact he.trans (gramStripCoreSeriesCounts_dirty d m _ _ _ _ _)

 theorem gramNumericCleanCoreSeriesFactor_calibrated {d m : ℕ} (hd:1 < d) {γ : ℝ}
    (hcal:2*((m : ℝ)/(d : ℝ)^2)=γ) :
    gramNumericCleanCoreSeriesFactor d m=
      PowerSeries.C (gramFiniteFeatureScale d*γ/2)*PowerSeries.X^2*
        (gramIndependentGapWeightSeries d m)^2:=by
  unfold gramNumericCleanCoreSeriesFactor
  rw [gramActualCleanStripUnitWeight hd hcal]

 theorem gramNumericDirtyCoreSeriesFactor_calibrated {d m : ℕ} (hd:0 < d) {γ : ℝ}
    (hcal:2*((m : ℝ)/(d : ℝ)^2)=γ) :
    gramNumericDirtyCoreSeriesFactor d m=
      PowerSeries.C (γ/2)*PowerSeries.X*gramLocalTreeWeightSeries d m:=by
  unfold gramNumericDirtyCoreSeriesFactor
  rw [gramActualDirtyStripUnitWeight hd hcal]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `numeric_codec_series` -/

section

/-! # The whole actual original-word core series through its proved codec

The canonical relation's multiplicative-weight theorem is applied to
PowerSeries with the actual finite weighted source series. Its local laws
come from real clean/dirty readers. This identifies the whole actual
kernel with a terminal and independent streams, without a raw-kernel
identity or reconstruction theorem supplied as a hypothesis.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramNumericStateCoreSeriesFactor {N : ℕ} {r : Fin N}
    (X : GramNumericStripState N r) (d m : ℕ) (i : Fin N) : PowerSeries ℝ:=
  if X.clean i then gramNumericCleanCoreSeriesFactor d m else gramNumericDirtyCoreSeriesFactor d m

 theorem gramNumericActualStripStepEquiv_coreSeries {N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i}) (d m : ℕ) :
    gramNumericStateCoreSeries (gramNumericActualStripStepEquiv r i u).val d m=
      gramNumericStateCoreSeries u.2.val d m*gramNumericStateCoreSeriesFactor u.2.val d m i:=by
  by_cases hc:u.2.val.clean i
  · have h:=(congrArg (fun X : GramNumericStripState N r=>gramNumericStateCoreSeries X d m)
      (gramNumericActualStripStepEquiv_val_clean r i u hc)).trans
        (gramNumericCleanStripStepRead_coreSeries r i _ d m)
    simpa only [gramNumericStateCoreSeriesFactor,ite_eq_left hc] using h
  · have h:=(congrArg (fun X : GramNumericStripState N r=>gramNumericStateCoreSeries X d m)
      (gramNumericActualStripStepEquiv_val_dirty r i u hc)).trans
        (gramNumericDirtyStripStepRead_coreSeries r i _ d m)
    simpa only [gramNumericStateCoreSeriesFactor,ite_eq_right hc] using h

 theorem gramNumericActualStripStepEquiv_coreSeriesFactor {N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i})
    (d m : ℕ) (j : Fin N) :
    gramNumericStateCoreSeriesFactor (gramNumericActualStripStepEquiv r i u).val d m j=
      gramNumericStateCoreSeriesFactor u.2.val d m j:=by
  have hc:=gramNumericActualStripStepEquiv_clean_iff r i u j
  by_cases h:u.2.val.clean j
  · simp only [gramNumericStateCoreSeriesFactor,ite_eq_left h,ite_eq_left (hc.mpr h)]
  · simp only [gramNumericStateCoreSeriesFactor,ite_eq_right h,ite_eq_right (fun hn=>h (hc.mp hn))]

 theorem gramNumericActualStripCodeEquiv_coreSeries {N : ℕ} (r : Fin N)
    (c : GramNumericActualStripCode N r) (d m : ℕ) :
    gramNumericStateCoreSeries (gramNumericActualStripCodeEquiv N r c) d m=
      gramNumericStateCoreSeries c.1.val d m*
        ∏j,(gramNumericStateCoreSeriesFactor c.1.val d m j)^(c.2.val j).length:=by
  exact (gramNumericActualStripCodeEquiv_relation r c).weight
    (fun X=>gramNumericStateCoreSeries X d m) (fun X j=>gramNumericStateCoreSeriesFactor X d m j)
    (fun i b a=>gramNumericActualStripStepEquiv_coreSeries r i (b,a) d m)
    (fun i b a j=>gramNumericActualStripStepEquiv_coreSeriesFactor r i (b,a) d m j)

 theorem GramNumericStripState.segment_dirty_iff_not_clean {N : ℕ} {r : Fin N}
    (X : GramNumericStripState N r) (i : Fin N) :
    gramIntrinsicSegmentIsDirty X.pattern X.pairing
      (gramIntrinsicTaggedCorePortSegment X.pattern (X.word.val.2 i)) ↔ ¬X.clean i:=by
  rw [gramIntrinsicTaggedCorePort_segment_dirty_iff]
  change (gramIntrinsicTaggedCorePort_original (X.word.val.2 i)).1∈
    gramIntrinsicDirtyOriginalEdges X.pattern ↔ ¬X.clean i
  simp only [gramIntrinsicDirtyOriginalEdges,Finset.mem_sdiff,Finset.mem_univ,true_and]
  rfl

noncomputable def gramNumericStateStripDegreeCost {N : ℕ} {r : Fin N}
    (X : GramNumericStripState N r) (i : Fin N) : ℕ:=if X.clean i then 2 else 1

 theorem gramNumericActualStripStepEquiv_length {N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i}) :
    (gramNumericActualStripStepEquiv r i u).val.index+1=
      (u.2.val.index+1)+gramNumericStateStripDegreeCost u.2.val i:=by
  rw [gramNumericActualStripStepEquiv_index]
  change (u.2.val.index + if u.2.val.clean i then 2 else 1)+1=
    (u.2.val.index+1)+(if u.2.val.clean i then 2 else 1)
  omega

 theorem gramNumericActualStripStepEquiv_degreeCost {N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // X.allowed i}) (j : Fin N) :
    gramNumericStateStripDegreeCost (gramNumericActualStripStepEquiv r i u).val j=
      gramNumericStateStripDegreeCost u.2.val j:=by
  have hc:=gramNumericActualStripStepEquiv_clean_iff r i u j
  by_cases h:u.2.val.clean j
  · simp only [gramNumericStateStripDegreeCost,ite_eq_left h,ite_eq_left (hc.mpr h)]
  · simp only [gramNumericStateStripDegreeCost,ite_eq_right h,ite_eq_right (fun hn=>h (hc.mp hn))]

 theorem gramNumericActualStripCodeEquiv_length {N : ℕ} (r : Fin N)
    (c : GramNumericActualStripCode N r) :
    (gramNumericActualStripCodeEquiv N r c).index+1=c.1.val.index+1+
      ∑j,gramNumericStateStripDegreeCost c.1.val j*(c.2.val j).length:=by
  exact (gramNumericActualStripCodeEquiv_relation r c).degree
    (fun X=>X.index+1) (fun X j=>gramNumericStateStripDegreeCost X j)
    (fun i b a=>gramNumericActualStripStepEquiv_length r i (b,a))
    (fun i b a j=>gramNumericActualStripStepEquiv_degreeCost r i (b,a) j)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `numeric_core_functional` -/

section

/-! # The literal marked source kernel is the actual weighted core series

The real dirty/covered original partition identifies the actual gap
exponents. Applying the original signed polynomial functional then gives
exactly its marked all-core kernel; every original polynomial sign is
retained and no coefficient estimate is imposed.
-/

open Polynomial
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

 theorem gramNumericStateCoreSeries_eq_weighted_base {N : ℕ} {r : Fin N}
    (X : GramNumericStripState N r) (d m : ℕ) :
    gramNumericStateCoreSeries X d m=PowerSeries.C (gramMinimalColorWeight X.word.val.1 d m)*
      (PowerSeries.X^(X.index+1)*gramActualCoreDecorationSeries X.word.val.1 d m):=by
  have hb:(gramIntrinsicDirtyOriginalEdges X.pattern).card=
      X.index+1-(gramIntrinsicCoveredEdges X.pattern).card:=by
    have h:=gramIntrinsicDirtyOriginalEdges_card_add_covered X.pattern
    omega
  unfold gramNumericStateCoreSeries gramStripCoreSeriesCounts gramActualCoreDecorationSeries
  rw [hb]
  ring

 theorem gramNumericStateCoreSeries_rootFunctional {N : ℕ} {r : Fin N}
    (X : GramNumericStripState N r) (d m : ℕ) (p : ℝ[X]) :
    mpSeriesRootFunctional p (gramNumericStateCoreSeries X d m)=
      gramMinimalColorWeight X.word.val.1 d m*gramActualCoreRootKernelFunctional X.word.val.1 d m p:=by
  rw [gramNumericStateCoreSeries_eq_weighted_base,gramSeriesRootFunctional_C_mul]
  rfl

 theorem gramNumericState_markedCoreKernelWeight {N : ℕ} {r : Fin N}
    (X : GramNumericStripState N r) (d m : ℕ) (Φ : ℤ → ℝ) (p : ℝ[X]) :
    gramActualMarkedCoreKernelWeight (X.index+1) d m Φ p X.word.val.1=
      Φ X.deficit*mpSeriesRootFunctional p (gramNumericStateCoreSeries X d m):=by
  have ha:(gramIntrinsicCoreAttachments X.pattern).Nonempty:=
    ⟨(X.word.val.2 r).1.val,(X.word.val.2 r).1.property⟩
  unfold gramActualMarkedCoreKernelWeight
  rw [ite_eq_left ⟨X.all_core,ha⟩,gramNumericStateCoreSeries_rootFunctional]
  change Φ X.deficit*gramMinimalColorWeight X.word.val.1 d m*
    gramActualCoreRootKernelFunctional X.word.val.1 d m p=
    Φ X.deficit*(gramMinimalColorWeight X.word.val.1 d m*gramActualCoreRootKernelFunctional X.word.val.1 d m p)
  ring

end EllipsoidFitting.Graph.CompressedLiftGram

end
