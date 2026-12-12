import graph.offdiag.gram.actual.numeric_core_functional
import graph.offdiag.gram.numeric.native
import graph.offdiag.gram.labeled.strip_resolvent_product
import graph.offdiag.gram.independent.marked_detector_ratio
import graph.offdiag.gram.labeled.segment_stream_equiv
import graph.offdiag.gram.window.marked_signed_reduction

/-!
# Mp window

This module collects the following parts, each in its own section:

- `numeric_terminal_kernel`: The actual reconstructed whole signed kernel of independent streams
- `native_weighted_kernel`: The whole actual marked kernel under the genuine native bijection
- `native_normalized_kernel`: The exact normalized actual kernel and each complete signed stream
- `marked_independent_moment`: The actual marked signed moment equals the independently resummed family
- `mp_window`: The actual off-diagonal Gram MP window
-/

/-! ## `numeric_terminal_kernel` -/

section

/-! # The actual reconstructed whole signed kernel of independent streams

The genuine local codec and finite source weight laws identify the actual
original-word kernel with the independent terminal/list kernel. Calibration
uses the literal clean and dirty strip costs. No raw identity or reconstruction
oracle is assumed, and the full dirty stream remains inside the functional.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

 theorem gramNumericStateCoreSeriesFactor_calibrated {N : ℕ} {r : Fin N}
    (X : GramNumericStripState N r) (i : Fin N) {d m : ℕ} (hd : 1 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    gramNumericStateCoreSeriesFactor X d m i=
      PowerSeries.C ((if gramIntrinsicSegmentIsDirty X.pattern X.pairing
        (gramIntrinsicTaggedCorePortSegment X.pattern (X.word.val.2 i))
        then γ else gramFiniteFeatureScale d*γ)/2)*
      (if gramIntrinsicSegmentIsDirty X.pattern X.pairing
        (gramIntrinsicTaggedCorePortSegment X.pattern (X.word.val.2 i))
        then PowerSeries.X*gramLocalTreeWeightSeries d m else
          PowerSeries.X^2*(gramIndependentGapWeightSeries d m)^2):=by
  have he:=X.segment_dirty_iff_not_clean i
  by_cases hc:X.clean i
  · have hn:¬gramIntrinsicSegmentIsDirty X.pattern X.pairing
        (gramIntrinsicTaggedCorePortSegment X.pattern (X.word.val.2 i)):=
      fun h=>he.mp h hc
    simp only [gramNumericStateCoreSeriesFactor,ite_eq_left hc,ite_eq_right hn]
    simpa only [mul_assoc] using gramNumericCleanCoreSeriesFactor_calibrated hd hcal
  · have hy:=he.mpr hc
    simp only [gramNumericStateCoreSeriesFactor,ite_eq_right hc,ite_eq_left hy]
    simpa only [mul_assoc] using gramNumericDirtyCoreSeriesFactor_calibrated (by omega : 0 < d) hcal

 theorem gramNumericTerminalCoreSeries_product {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) (u : GramNumericShortTerminalStreams X)
    {d m : ℕ} (hd : 1 < d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    gramNumericStateCoreSeries X.2.val d m*
      ∏i,(gramNumericStateCoreSeriesFactor X.2.val d m i)^(u.orientations i).length=
    PowerSeries.C (gramMinimalColorWeight X.2.val.word.val.1 d m)*
      gramNumericIndependentStripKernel X d m γ u:=by
  have hb:=gramNumericStateCoreSeries_eq_weighted_base X.2.val d m
  rw [hb]
  have hp: (∏i,(gramNumericStateCoreSeriesFactor X.2.val d m i)^(u.orientations i).length)=
      ∏i : Fin (X.1+1),
        (PowerSeries.C ((if gramIntrinsicSegmentIsDirty X.2.val.pattern X.2.val.pairing
          (gramIntrinsicTaggedCorePortSegment X.2.val.pattern (X.2.val.word.val.2 i))
          then γ else gramFiniteFeatureScale d*γ)/2)*
        (if gramIntrinsicSegmentIsDirty X.2.val.pattern X.2.val.pairing
          (gramIntrinsicTaggedCorePortSegment X.2.val.pattern (X.2.val.word.val.2 i))
          then PowerSeries.X*gramLocalTreeWeightSeries d m else
            PowerSeries.X^2*(gramIndependentGapWeightSeries d m)^2))^(u.orientations i).length:=by
    apply Finset.prod_congr rfl
    intro i _
    rw [gramNumericStateCoreSeriesFactor_calibrated X.2.val i hd hcal]
  rw [hp]
  unfold gramNumericIndependentStripKernel gramActualCoreDecorationSeries
  ring

 theorem gramNumericActualStripDefectCodeEquiv_coreSeries {δ : ℕ}
    (c : GramNumericActualStripDefectCode δ) {d m : ℕ} (hd : 1 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    gramNumericStateCoreSeries (gramNumericActualStripDefectCodeEquiv δ c).2.val d m=
      let v:=gramNumericActualStripCodeTerminalEquiv δ c
      let u:=gramNumericShortTerminalAllowedStreamsEquiv v.1 v.2
      PowerSeries.C (gramMinimalColorWeight v.1.2.val.word.val.1 d m)*
        gramNumericIndependentStripKernel v.1 d m γ u:=by
  change gramNumericStateCoreSeries (gramNumericActualStripCodeEquiv (c.1+1) 0 c.2.val) d m=_
  rw [gramNumericActualStripCodeEquiv_coreSeries]
  exact gramNumericTerminalCoreSeries_product
    (gramNumericActualStripCodeTerminalEquiv δ c).1
    (gramNumericShortTerminalAllowedStreamsEquiv
      (gramNumericActualStripCodeTerminalEquiv δ c).1
      (gramNumericActualStripCodeTerminalEquiv δ c).2) hd hcal

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `native_weighted_kernel` -/

section

/-! # The whole actual marked kernel under the genuine native bijection

This is the pointwise identity for the actual family, after both inverse
laws of its original-slot codec have been checked. The real label carrier
preserves the exact tag and factorial normalizations.
-/

open Polynomial
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

 theorem GramNumericStripState.tag_card {N : ℕ} {r : Fin N}
    (X : GramNumericStripState N r) : Nat.card (GramIntrinsicTaggedCorePort X.pattern)=N:=by
  exact (Nat.card_congr X.word.val.2).symm.trans (Nat.card_fin N)

 theorem GramNumericStripState.deficit_eq {δ N : ℕ} {r : Fin N}
    (X : GramNumericStripState N r) (hδ : X.deficit.toNat=δ) : X.deficit=(δ : ℤ):=by
  have hn:=gram_dimension_deficit_nonneg X.pattern X.pairing (by omega : 0 < X.index+1)
  change 0≤ X.deficit at hn
  omega

 theorem gramNumericActualStripDefectCodeEquiv_native_coreSeries {δ : ℕ}
    (c : GramNumericActualStripDefectCode δ) {d m : ℕ} (hd : 1 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    gramNumericStateCoreSeries (gramNumericActualStripDefectCodeEquiv δ c).2.val d m=
      let v:=gramNumericAllowedNativeStripFamilyEquiv δ (gramNumericActualStripCodeTerminalEquiv δ c)
      PowerSeries.C (gramMinimalColorWeight v.1.core.2.val d m)*
        gramActualIndependentStripKernel v.1 d m γ v.2:=by
  rw [gramNumericActualStripDefectCodeEquiv_coreSeries c hd hcal]
  let v:=gramNumericActualStripCodeTerminalEquiv δ c
  change PowerSeries.C (gramMinimalColorWeight v.1.2.val.word.val.1 d m)*
      gramNumericIndependentStripKernel v.1 d m γ (gramNumericShortTerminalAllowedStreamsEquiv v.1 v.2)=
    PowerSeries.C (gramMinimalColorWeight (gramNumericAllShortTerminalEquiv δ v.1).core.2.val d m)*
      gramActualIndependentStripKernel (gramNumericAllShortTerminalEquiv δ v.1) d m γ
        (gramNumericShortTerminalStreamsEquiv v.1 (gramNumericShortTerminalAllowedStreamsEquiv v.1 v.2))
  rw [gramNumericAllShortTerminalEquiv_weight,gramNumericShortTerminalStreamsEquiv_kernel]

 theorem gramNumericActualStripNativeEquiv_coreSeries {δ : ℕ}
    (X : GramNumericActualStripDefectState δ) {d m : ℕ} (hd : 1 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    gramNumericStateCoreSeries X.2.val d m=
      let v:=gramNumericActualStripNativeEquiv δ X
      PowerSeries.C (gramMinimalColorWeight v.1.core.2.val d m)*
        gramActualIndependentStripKernel v.1 d m γ v.2:=by
  obtain ⟨c,rfl⟩:=(gramNumericActualStripDefectCodeEquiv δ).surjective X
  simp only [gramNumericActualStripNativeEquiv,Equiv.trans_apply]
  rw [(gramNumericActualStripDefectCodeEquiv δ).symm_apply_apply c]
  exact gramNumericActualStripDefectCodeEquiv_native_coreSeries c hd hcal

 theorem gramNumericActualStripNativeEquiv_tag_card {δ : ℕ}
    (X : GramNumericActualStripDefectState δ) :
    Nat.card (GramIntrinsicTaggedCorePort (gramNumericActualStripNativeEquiv δ X).1.pattern)=
      Nat.card (GramIntrinsicTaggedCorePort X.2.val.pattern):=by
  obtain ⟨c,rfl⟩:=(gramNumericActualStripDefectCodeEquiv δ).surjective X
  simp only [gramNumericActualStripNativeEquiv,Equiv.trans_apply]
  rw [(gramNumericActualStripDefectCodeEquiv δ).symm_apply_apply c]
  let t:=(gramNumericActualStripCodeTerminalEquiv δ c).1
  change Nat.card (GramIntrinsicTaggedCorePort (gramNumericAllShortTerminalEquiv δ t).pattern)=
    Nat.card (GramIntrinsicTaggedCorePort (gramNumericActualStripCodeEquiv (c.1+1) 0 c.2.val).pattern)
  have ht:Nat.card (GramIntrinsicTaggedCorePort (gramNumericAllShortTerminalEquiv δ t).pattern)=c.1+1:=
    t.2.val.tag_card
  rw [ht,GramNumericStripState.tag_card]

 theorem gramNumericActualStripNativeEquiv_markedKernel {δ : ℕ}
    (X : GramNumericActualStripDefectState δ) {d m : ℕ} (hd : 1 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (Φ : ℤ → ℝ) (p : ℝ[X]) :
    gramActualMarkedCoreKernelWeight (X.2.val.index+1) d m Φ p X.2.val.word.val.1=
      let v:=gramNumericActualStripNativeEquiv δ X
      Φ (δ : ℤ)*gramMinimalColorWeight v.1.core.2.val d m*
        mpSeriesRootFunctional p (gramActualIndependentStripKernel v.1 d m γ v.2):=by
  rw [gramNumericState_markedCoreKernelWeight,gramNumericActualStripNativeEquiv_coreSeries X hd hcal,
    gramSeriesRootFunctional_C_mul,X.2.val.deficit_eq X.2.property]
  ring

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `native_normalized_kernel` -/

section

/-! # The exact normalized actual kernel and each complete signed stream

All root tags and all root-fixed labels retain their true multiplicities.
The summability assertion keeps an entire orientation stream inside the
signed polynomial functional before applying any estimate.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

noncomputable def gramActualIndependentStripFamilyTerm {δ : ℕ}
    (v : GramActualLabeledStripFamily δ) (d m : ℕ) (γ : ℝ) (p : ℝ[X]) : ℝ:=
  ((gramMinimalColorWeight v.1.core.2.val d m*
    mpSeriesRootFunctional p (gramActualIndependentStripKernel v.1 d m γ v.2))/
      (Nat.card (GramIntrinsicTaggedCorePort v.1.pattern) : ℝ))/
        ((Nat.card (GramIntrinsicTaggedCorePort v.1.pattern)-1).factorial : ℝ)

 theorem gramNumericActualStripNativeEquiv_normalizedKernel {δ : ℕ}
    (X : GramNumericActualStripDefectState δ) {d m : ℕ} (hd : 1 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (p : ℝ[X]) :
    gramNumericStateRootKernelTerm X.2.val d m p=
      gramActualIndependentStripFamilyTerm (gramNumericActualStripNativeEquiv δ X) d m γ p:=by
  unfold gramNumericStateRootKernelTerm gramActualIndependentStripFamilyTerm
  rw [gramNumericActualStripNativeEquiv_coreSeries X hd hcal,gramSeriesRootFunctional_C_mul,
    gramNumericActualStripNativeEquiv_tag_card]

 theorem gramActualIndependentStripFamilyTerm_fiber_hasSum {δ : ℕ}
    (S : GramActualLabeledShortCoreScheme δ) (d m : ℕ) (γ : ℝ) (p : ℝ[X]) :
    HasSum (fun u : GramActualLabeledStripStreams S=>
      gramActualIndependentStripFamilyTerm ⟨S,u⟩ d m γ p)
      (((gramMinimalColorWeight S.core.2.val d m*
        ∑'u,mpSeriesRootFunctional p (gramActualIndependentStripKernel S d m γ u))/
          (Nat.card (GramIntrinsicTaggedCorePort S.pattern) : ℝ))/
            ((Nat.card (GramIntrinsicTaggedCorePort S.pattern)-1).factorial : ℝ)):=by
  exact (((gramActualIndependentStripDetector_hasSum S d m γ p).summable.hasSum.mul_left
    (gramMinimalColorWeight S.core.2.val d m)).div_const
      (Nat.card (GramIntrinsicTaggedCorePort S.pattern) : ℝ)).div_const
        ((Nat.card (GramIntrinsicTaggedCorePort S.pattern)-1).factorial : ℝ)

 theorem gramActualIndependentStripFamilyTerm_hasSum_unique {δ : ℕ}
    (d m : ℕ) (γ : ℝ) (p : ℝ[X]) {a : ℝ}
    (h : HasSum (fun v : GramActualLabeledStripFamily δ=>
      gramActualIndependentStripFamilyTerm v d m γ p) a) :
    a=gramActualIndependentLabeledStripMoment δ d m γ p:=by
  have hs:=h.sigma (fun S=>gramActualIndependentStripFamilyTerm_fiber_hasSum S d m γ p)
  exact hs.unique (hasSum_fintype _)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `marked_independent_moment` -/

section

/-! # The actual marked signed moment equals the independently resummed family

The genuine original graph codec and its two inverse laws reindex the
actual all-core source words, with every original root tag and all labels.
Finite source-degree support gives HasSum before reindexing; fiberwise
summation then uses the complete signed dirty and clean streams. Thus no
absolute value is taken at a fixed unbounded dirty length.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

noncomputable def gramActualLabeledAllCoreNativeStripEquiv (δ : ℕ) :
    (Σn,GramActualLabeledAllCoreConfiguration δ n) ≃ GramActualLabeledStripFamily δ:=
  (gramActualLabeledAllCoreGlobalNumericEquiv δ).trans (gramNumericActualStripNativeEquiv δ)

 theorem gramActualLabeledAllCoreNativeStripEquiv_kernel {δ : ℕ}
    (X : Σn,GramActualLabeledAllCoreConfiguration δ n) {d m : ℕ}
    (hd : 1 < d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (p : ℝ[X]) :
    gramActualLabeledAllCoreKernelTerm X.2 d m p=
      gramActualIndependentStripFamilyTerm (gramActualLabeledAllCoreNativeStripEquiv δ X) d m γ p:=by
  have hi:=gramNumericActualStripNativeEquiv_normalizedKernel
    (gramActualLabeledAllCoreGlobalNumericEquiv δ X) hd hcal p
  have he:=gramActualLabeledAllCoreNumericEquiv_rootKernelTerm X.2 d m p
  change gramNumericStateRootKernelTerm
      (gramActualLabeledAllCoreNumericEquiv δ X.1 X.2).2.val d m p=
    gramActualIndependentStripFamilyTerm (gramActualLabeledAllCoreNativeStripEquiv δ X) d m γ p at hi
  exact he.symm.trans hi

 theorem gramActualLabeledDefectPolynomialMoment_eq_independent (δ d m : ℕ)
    (hd : 1 < d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (p : ℝ[X]) :
    gramActualLabeledDefectPolynomialMoment δ d m p=
      gramActualIndependentLabeledStripMoment δ d m γ p:=by
  have ha:HasSum (fun X : Σn,GramActualLabeledAllCoreConfiguration δ n=>
      gramActualLabeledAllCoreKernelTerm X.2 d m p)
      (gramActualLabeledDefectPolynomialMoment δ d m p):=by
    simpa only [gramActualLabeledDefectPolynomialMoment,gramActualLabeledDefectCoreMoment,
      gramActualLabeledAllCoreKernelTerm] using gramActualLabeledAllCoreKernelTerm_hasSum δ d m p
  have hn:HasSum (fun v : GramActualLabeledStripFamily δ=>
      gramActualIndependentStripFamilyTerm v d m γ p)
      (gramActualLabeledDefectPolynomialMoment δ d m p):=by
    apply (gramActualLabeledAllCoreNativeStripEquiv δ).hasSum_iff.mp
    exact ha.congr_fun (fun X=>(gramActualLabeledAllCoreNativeStripEquiv_kernel X hd hcal p).symm)
  exact gramActualIndependentStripFamilyTerm_hasSum_unique d m γ p hn

 theorem gramActualMarkedLowPolynomialMoment_eq_independent (D d m : ℕ)
    (hd : 1 < d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (p : ℝ[X]) :
    gramActualMarkedLowPolynomialMoment d m D p=
      gramActualIndependentPositiveStripMoment D d m γ p:=by
  rw [gramActualMarkedLowPolynomialMoment_eq_sum_deficit]
  unfold gramActualIndependentPositiveStripMoment
  apply Finset.sum_congr rfl
  intro δ _
  by_cases hz:δ=0
  · simp [hz]
  · have hp:0 < δ:=by omega
    simp only [ite_eq_left hp,ite_eq_right hz]
    exact gramActualLabeledDefectPolynomialMoment_eq_independent δ d m hd hcal p

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `mp_window` -/

section

/-! # The actual off-diagonal Gram MP window

The exact original marked moment is identified with the independently
resummed strip family before taking absolute values. Its inverse-square
ratio closes the actual random-matrix detector. A computed logarithmic
degree removes the auxiliary polynomial degree from the final event.
-/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse OriginalEstimatesProof

 theorem eventually_offdiagGram_window_failure_le_log_degree (K : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m n : ℕ) (γ : ℝ),
      2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4 ≤ γ → γ ≤ 3/4 → 1 ≤ n →
      5005*Real.log (d : ℝ) ≤ n → (n : ℝ) ≤ K*Real.log (d : ℝ) →
      gaussianSample d m {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))} ≤
          ENNReal.ofReal (1/(4*(d : ℝ)^2)) := by
  filter_upwards [eventually_ge_atTop (2000 : ℕ),
    eventually_offdiagGram_window_failure_le_marked_signed_defect K,
    eventually_gramActualIndependentPositiveStripMoment_ratio_le K]
    with d hd hwindow hratio m n γ hcal hγ0 hγ1 hn hl hu
  have hm : 0 < m := by
    by_contra hh
    have hm0 : m=0 := by omega
    simp only [hm0,Nat.cast_zero,zero_div,mul_zero] at hcal
    linarith
  cases n with
  | zero => omega
  | succ n =>
    have hlarge : 5005*Real.log (d : ℝ) ≤ (n : ℝ)+1 := by
      simpa only [Nat.cast_add,Nat.cast_one] using hl
    have hmarked := hratio (finiteMPHighDefectCutoff K (n+1)) m n γ hm hcal hγ0 hγ1 hlarge hu
    rw [← gramActualMarkedLowPolynomialMoment_eq_independent
      (finiteMPHighDefectCutoff K (n+1)) d m (by omega) hcal
        ((finiteMPOrthogonal (gramFiniteFeatureScale d) γ (n+1))^2)] at hmarked
    have hscale := finite_mp_scale_parameters hd hγ0 hγ1
    have hγ : 0 < γ := by linarith
    have hden : 0 < (gramFiniteFeatureScale d*γ)^(n+1)*(1001/1000 : ℝ)^(2*(n+1)) :=
      mul_pos (pow_pos (mul_pos hscale.1 hγ) _) (by positivity)
    have hterm := (div_le_div_of_nonneg_right (le_abs_self
      (gramActualMarkedLowPolynomialMoment d m (finiteMPHighDefectCutoff K (n+1))
        ((finiteMPOrthogonal (gramFiniteFeatureScale d) γ (n+1))^2))) hden.le).trans hmarked
    apply (hwindow m (n+1) γ hcal hγ0 hγ1 (by omega) hl hu).trans
    apply ENNReal.ofReal_le_ofReal
    have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have he : 3/(16*(d : ℝ)^2)+1/(16*(d : ℝ)^2)=1/(4*(d : ℝ)^2) := by
      field_simp [ne_of_gt hdR]
      <;> ring
    linarith only [hterm,he]

 theorem eventually_offdiagGram_window_failure_le :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))} ≤
          ENNReal.ofReal (1/(4*(d : ℝ)^2)) := by
  have hlog : ∀ᶠ d : ℕ in atTop, (1 : ℝ) ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hlog,eventually_offdiagGram_window_failure_le_log_degree (5006 : ℝ)]
    with d hd hwindow m γ hcal hγ0 hγ1
  let n : ℕ := Nat.ceil (5005*Real.log (d : ℝ))
  have hl : 5005*Real.log (d : ℝ) ≤ n := Nat.le_ceil _
  have hn : 1 ≤ n := by
    have hr : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast hr
  have hu : (n : ℝ) ≤ 5006*Real.log (d : ℝ) := by
    have hc : (n : ℝ) ≤ 5005*Real.log (d : ℝ)+1 :=
      (Nat.ceil_lt_add_one (by linarith : 0 ≤ 5005*Real.log (d : ℝ))).le
    linarith
  exact hwindow m n γ hcal hγ0 hγ1 hn hl hu

end EllipsoidFitting.Graph.CompressedLiftGram

end
