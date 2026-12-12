import graph.offdiag.gram.pattern_eq_segment_metadata
import graph.offdiag.gram.labeled.strip_resolvent_product

/-!
# Independent strip detector bound

This module collects the following parts, each in its own section:

- `strip_stream_product`: Actual independent labeled strip streams have the complete resolvent
- `independent_strip_kernel`: The complete actual independent strip kernel
- `independent_strip_detector`: The complete signed detector of the actual independent strip family
- `independent_strip_detector_bound`: Signed MP decay for every genuine independent short-core family
-/

/-! ## `strip_stream_product` -/

section

/-! # Actual independent labeled strip streams have the complete resolvent

The literal terminal's least-label schedule and length-one/two mask are
used directly. Both original orientation symbols and every independent
local tree gap are summed before taking any absolute value.
-/

open scoped BigOperators Classical PowerSeries.WithPiTopology
namespace EllipsoidFitting.Graph.CompressedLiftGram

namespace GramActualLabeledShortCoreScheme
variable {δ : ℕ} (S : GramActualLabeledShortCoreScheme δ)

noncomputable def streamEnabled (i : S.Label) : Prop:=S.representative i=i ∧ ¬S.frozen i

noncomputable def streamAspect (d : ℕ) (γ : ℝ) (i : S.Label) : ℝ:=
  if S.dirty i then γ else gramFiniteFeatureScale d*γ

noncomputable def streamGaps (d m : ℕ) (i : S.Label) : PowerSeries ℝ:=
  if S.dirty i then PowerSeries.X*gramLocalTreeWeightSeries d m
  else PowerSeries.X^2*(gramIndependentGapWeightSeries d m)^2

@[simp] theorem streamGaps_constantCoeff (d m : ℕ) (i : S.Label) :
    PowerSeries.constantCoeff (S.streamGaps d m i)=0:=by
  unfold streamGaps
  split <;> simp

end GramActualLabeledShortCoreScheme

noncomputable def gramActualStripStreamsMaskedEquiv {δ : ℕ}
    (S : GramActualLabeledShortCoreScheme δ) :
    GramActualLabeledStripStreams S ≃ GramMaskedOrientationStreams S.streamEnabled where
  toFun u:=⟨u.orientations,fun i h=>by
    by_cases hr:S.representative i=i
    · exact u.frozen_empty i (by
        by_contra hf
        exact h ⟨hr,hf⟩)
    · exact u.nonrepresentative_empty i hr⟩
  invFun u:={
    orientations:=u.val
    nonrepresentative_empty:=fun i h=>u.property i (fun he=>h he.1)
    frozen_empty:=fun i h=>u.property i (fun he=>he.2 h)}
  left_inv u:=GramActualLabeledStripStreams.ext (fun _=>rfl)
  right_inv u:=Subtype.ext rfl

theorem gramActualStripStreams_hasSum {δ : ℕ}
    (S : GramActualLabeledShortCoreScheme δ) (d m : ℕ) (γ : ℝ) :
    HasSum (fun u : GramActualLabeledStripStreams S=>
      ∏i : S.Label,(PowerSeries.C (S.streamAspect d γ i/2)*S.streamGaps d m i)^
        (u.orientations i).length)
      (gramActualLabeledStripResolventProduct S
        ((1-PowerSeries.C (gramFiniteFeatureScale d*γ)*PowerSeries.X^2*
          (gramIndependentGapWeightSeries d m)^2)⁻¹)
        ((1-PowerSeries.C γ*PowerSeries.X*gramLocalTreeWeightSeries d m)⁻¹)):=by
  have hs:=gramMaskedOrientationStreams_hasSum S.streamEnabled
    (S.streamAspect d γ) (S.streamGaps d m) (S.streamGaps_constantCoeff d m)
  have ha:= (gramActualStripStreamsMaskedEquiv S).hasSum_iff.mpr hs
  have hp : (∏i : S.Label,if S.streamEnabled i then
        (1-PowerSeries.C (S.streamAspect d γ i)*S.streamGaps d m i)⁻¹ else 1)=
      gramActualLabeledStripResolventProduct S
        ((1-PowerSeries.C (gramFiniteFeatureScale d*γ)*PowerSeries.X^2*
          (gramIndependentGapWeightSeries d m)^2)⁻¹)
        ((1-PowerSeries.C γ*PowerSeries.X*gramLocalTreeWeightSeries d m)⁻¹):=by
    unfold gramActualLabeledStripResolventProduct
    apply Finset.prod_congr rfl
    intro i _
    by_cases hr:S.representative i=i
    · by_cases hf:S.frozen i
      · simp only [GramActualLabeledShortCoreScheme.streamEnabled,hr,hf,not_true_eq_false,
          and_false,ite_false,ite_true]
      · by_cases hd:S.dirty i <;>
          simp only [GramActualLabeledShortCoreScheme.streamEnabled,
            GramActualLabeledShortCoreScheme.streamAspect,GramActualLabeledShortCoreScheme.streamGaps,
            hr,hf,hd,not_false_eq_true,and_self,ite_true,ite_false,mul_assoc]
    · simp only [GramActualLabeledShortCoreScheme.streamEnabled,hr,false_and,ite_false]
  rw [hp] at ha
  exact ha

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `independent_strip_kernel` -/

section

/-! # The complete actual independent strip kernel

The actual terminal supplies its literal source count, true segment
mask and least-label schedule. Every whole orientation stream and all
local gaps are summed with their signs, yielding exactly the finite-scale
scalar kernel. No identification with an original raw-word family is
asserted until that separate bijection is proved.
-/

open scoped BigOperators Classical PowerSeries.WithPiTopology
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramActualIndependentStripKernel {δ : ℕ}
    (S : GramActualLabeledShortCoreScheme δ) (d m : ℕ) (γ : ℝ)
    (u : GramActualLabeledStripStreams S) : PowerSeries ℝ:=
  PowerSeries.X^S.core.1.val*(gramIndependentGapWeightSeries d m)^S.core.cleanSources*
    (gramLocalTreeWeightSeries d m)^S.core.dirtySources*
      ∏i : S.Label,(PowerSeries.C (S.streamAspect d γ i/2)*S.streamGaps d m i)^
        (u.orientations i).length

theorem gramActualIndependentStripKernel_hasSum {δ : ℕ}
    (S : GramActualLabeledShortCoreScheme δ) (d m : ℕ) (γ : ℝ) :
    HasSum (gramActualIndependentStripKernel S d m γ)
      (gramActualLocalStripWeightSeries d m γ S.core.cleanSources S.core.dirtySources
        S.core.cleanExtensions S.core.dirtyExtensions):=by
  have h:=(gramActualStripStreams_hasSum S d m γ).mul_left
    (PowerSeries.X^S.core.1.val*(gramIndependentGapWeightSeries d m)^S.core.cleanSources*
      (gramLocalTreeWeightSeries d m)^S.core.dirtySources)
  rw [gramActualLabeledStripResolvent_kernel] at h
  exact h

theorem gramActualIndependentStripKernel_coeff_hasSum {δ : ℕ}
    (S : GramActualLabeledShortCoreScheme δ) (d m : ℕ) (γ : ℝ) (k : ℕ) :
    HasSum (fun u=>PowerSeries.coeff k (gramActualIndependentStripKernel S d m γ u))
      (PowerSeries.coeff k (gramActualLocalStripWeightSeries d m γ
        S.core.cleanSources S.core.dirtySources S.core.cleanExtensions S.core.dirtyExtensions)):=
  (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℝ).mp
    (gramActualIndependentStripKernel_hasSum S d m γ) k

theorem gramActualIndependentStripWeightedKernel_hasSum {δ : ℕ}
    (S : GramActualLabeledShortCoreScheme δ) (d m : ℕ) (γ : ℝ) :
    HasSum (fun u=>PowerSeries.C (gramMinimalColorWeight S.core.2.val d m)*
      gramActualIndependentStripKernel S d m γ u)
      (PowerSeries.C (gramMinimalColorWeight S.core.2.val d m)*
        gramActualLocalStripWeightSeries d m γ S.core.cleanSources S.core.dirtySources
          S.core.cleanExtensions S.core.dirtyExtensions):=
  (gramActualIndependentStripKernel_hasSum S d m γ).mul_left _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `independent_strip_detector` -/

section

/-! # The complete signed detector of the actual independent strip family

Only the finite polynomial's original signed coefficients are tested.
Coefficientwise summability of every genuine orientation stream permits
this finite detector to be applied to the whole resummed kernel.
-/

open Polynomial
open scoped BigOperators Classical PowerSeries.WithPiTopology
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

theorem gramActualIndependentStripDetector_hasSum {δ : ℕ}
    (S : GramActualLabeledShortCoreScheme δ) (d m : ℕ) (γ : ℝ) (p : ℝ[X]) :
    HasSum (fun u=>mpSeriesRootFunctional p (gramActualIndependentStripKernel S d m γ u))
      (mpSeriesRootFunctional p (gramActualLocalStripWeightSeries d m γ
        S.core.cleanSources S.core.dirtySources S.core.cleanExtensions S.core.dirtyExtensions)):=by
  unfold mpSeriesRootFunctional
  exact hasSum_sum (fun k _=>
    (gramActualIndependentStripKernel_coeff_hasSum S d m γ k).mul_left ((k : ℝ)*p.coeff k))

theorem gramActualIndependentStripDetector_tsum {δ : ℕ}
    (S : GramActualLabeledShortCoreScheme δ) (d m : ℕ) (γ : ℝ) (p : ℝ[X]) :
    (∑'u,mpSeriesRootFunctional p (gramActualIndependentStripKernel S d m γ u))=
      mpSeriesRootFunctional p (gramActualLocalStripWeightSeries d m γ
        S.core.cleanSources S.core.dirtySources S.core.cleanExtensions S.core.dirtyExtensions):=
  (gramActualIndependentStripDetector_hasSum S d m γ p).tsum_eq

theorem gramActualIndependentStripWeightedDetector_hasSum {δ : ℕ}
    (S : GramActualLabeledShortCoreScheme δ) (d m : ℕ) (γ : ℝ) (p : ℝ[X]) :
    HasSum (fun u=>gramMinimalColorWeight S.core.2.val d m*
      mpSeriesRootFunctional p (gramActualIndependentStripKernel S d m γ u))
      (gramMinimalColorWeight S.core.2.val d m*
        mpSeriesRootFunctional p (gramActualLocalStripWeightSeries d m γ
          S.core.cleanSources S.core.dirtySources S.core.cleanExtensions S.core.dirtyExtensions)):=
  (gramActualIndependentStripDetector_hasSum S d m γ p).mul_left _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `independent_strip_detector_bound` -/

section

/-! # Signed MP decay for every genuine independent short-core family

The complete actual orientation lists are resummed first. Their actual
terminal source count and enabled-segment count give a complexity at
most 70δ. Thus no free mask or unbounded dirty-length loss enters the
whole signed detector.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

theorem gramActualIndependentStripDetector_abs_le {δ : ℕ}
    (S : GramActualLabeledShortCoreScheme δ) (n d m : ℕ)
    (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) :
    |∑'u,mpSeriesRootFunctional ((finiteMPOrthogonal (gramFiniteFeatureScale d) γ (n+1))^2)
        (gramActualIndependentStripKernel S d m γ u)| ≤
      (8*((n+1 : ℕ) : ℝ)*((4*n+4 : ℕ) : ℝ)^4*(gramFiniteFeatureScale d*γ)^(n+1))*
        (64*((2*n+3 : ℕ) : ℝ))^(70*δ):=by
  rw [gramActualIndependentStripDetector_tsum]
  have hc : S.core.cleanSources+S.core.dirtySources+S.core.cleanExtensions+
      S.core.dirtyExtensions ≤ 70*δ:=by
    have hq:=S.core.1.isLt
    have hs:=S.core.extension_counts_le
    have hbase:=S.core.source_counts
    omega
  have hB : (1 : ℝ) ≤ 64*((2*n+3 : ℕ) : ℝ):=by
    exact_mod_cast (show 1 ≤ 64*(2*n+3) by omega)
  have ha : 0 < gramFiniteFeatureScale d:=(finite_mp_scale_parameters hd hγ0 hγ1).1
  have hγ : 0 ≤ γ:=by linarith
  exact (gramActualLocalStrip_detector_abs_le hd hm hcal hγ0 hγ1 n
    S.core.cleanSources S.core.dirtySources S.core.cleanExtensions S.core.dirtyExtensions).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hc) (by positivity))

end EllipsoidFitting.Graph.CompressedLiftGram

end
