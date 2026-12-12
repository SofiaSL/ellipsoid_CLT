import graph.offdiag.gram.actual.numeric_core_functional
import graph.offdiag.gram.numeric.native_input
import graph.offdiag.gram.labeled.segment_stream_equiv
import graph.offdiag.gram.actual.short_strip_counts

/-!
# Strip resolvent product

This module collects the following parts, each in its own section:

- `core_kernel_support`: Finite signed support of the true all-core source kernel
- `strip_resolvent_product`: The computed label schedule has exactly the actual strip resolvent
-/

/-! ## `core_kernel_support` -/

section

/-! # Finite signed support of the true all-core source kernel

The polynomial functional sees no actual source word longer than its degree.
Consequently the true variable-length source family has finite detector
support, even before its independent strip-family reindexing.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

 theorem finite_nat_fiber_hasSum {F : ℕ → Type*} [∀n,Fintype (F n)]
    (P : ℕ) (f : (Σn,F n) → ℝ) (hf : ∀n,P≤ n → ∀x : F n,f ⟨n,x⟩=0) :
    HasSum f (∑n∈Finset.range P,∑x : F n,f ⟨n,x⟩):=by
  let s : Finset (Σn,F n):=(Finset.range P).sigma (fun n=>Finset.univ)
  have h:HasSum f (∑x∈s,f x):=hasSum_sum_of_ne_finset_zero (by
    intro x hx
    have hn:P≤ x.1:=by
      by_contra hn
      apply hx
      simp only [s,Finset.mem_sigma,Finset.mem_range,Finset.mem_univ,and_true]
      omega
    exact hf x.1 hn x.2)
  simpa only [s,Finset.sum_sigma] using h

 theorem gramActualCoreRootKernelFunctional_eq_zero_of_lt_length {q : ℕ}
    (B : GramMinimalConfiguration q) (d m : ℕ) (p : ℝ[X]) (hp : p.natDegree < q) :
    gramActualCoreRootKernelFunctional B d m p=0:=by
  unfold gramActualCoreRootKernelFunctional
  apply Finset.sum_eq_zero
  intro k hk
  have hkp:k≤ p.natDegree:=by have h:=Finset.mem_range.mp hk;omega
  rw [PowerSeries.coeff_X_pow_mul',ite_eq_right (by omega),mul_zero]

noncomputable def gramActualLabeledAllCoreKernelTerm {δ n : ℕ}
    (X : GramActualLabeledAllCoreConfiguration δ n) (d m : ℕ) (p : ℝ[X]) : ℝ:=
  ((gramMinimalColorWeight X.val.1.1 d m*gramActualCoreRootKernelFunctional X.val.1.1 d m p)/
    (Nat.card (GramIntrinsicTaggedCorePort X.val.1.1.1) : ℝ))/
      ((Nat.card (GramIntrinsicTaggedCorePort X.val.1.1.1)-1).factorial : ℝ)

 theorem gramActualLabeledAllCoreKernelTerm_eq_zero {δ n : ℕ}
    (X : GramActualLabeledAllCoreConfiguration δ n) (d m : ℕ) (p : ℝ[X]) (hp : p.natDegree≤ n) :
    gramActualLabeledAllCoreKernelTerm X d m p=0:=by
  unfold gramActualLabeledAllCoreKernelTerm
  rw [gramActualCoreRootKernelFunctional_eq_zero_of_lt_length _ d m p (by omega),mul_zero,zero_div,zero_div]

 theorem gramActualLabeledAllCoreKernelTerm_hasSum (δ d m : ℕ) (p : ℝ[X]) :
    HasSum (fun X : Σn,GramActualLabeledAllCoreConfiguration δ n=>
      gramActualLabeledAllCoreKernelTerm X.2 d m p)
      (∑n∈Finset.range p.natDegree,∑X : GramActualLabeledAllCoreConfiguration δ n,
        gramActualLabeledAllCoreKernelTerm X d m p):=
  finite_nat_fiber_hasSum p.natDegree _ (fun _ hn X=>
    gramActualLabeledAllCoreKernelTerm_eq_zero X d m p hn)

noncomputable def gramNumericStateRootKernelTerm {N : ℕ} {r : Fin N}
    (X : GramNumericStripState N r) (d m : ℕ) (p : ℝ[X]) : ℝ:=
  (mpSeriesRootFunctional p (gramNumericStateCoreSeries X d m)/
    (Nat.card (GramIntrinsicTaggedCorePort X.pattern) : ℝ))/
      ((Nat.card (GramIntrinsicTaggedCorePort X.pattern)-1).factorial : ℝ)

 theorem gramNumericAllCoreInputNativeEquiv_rootKernelTerm {δ n : ℕ}
    (X : GramNumericAllCoreInput δ n) (d m : ℕ) (p : ℝ[X]) :
    gramActualLabeledAllCoreKernelTerm (gramNumericAllCoreInputNativeEquiv δ n X) d m p=
      gramNumericStateRootKernelTerm X.2.val d m p:=by
  rcases X with ⟨L,⟨⟨⟨j,W⟩,hf⟩,hj,hd⟩⟩
  change j=n at hj
  subst j
  unfold gramNumericStateRootKernelTerm
  rw [gramNumericStateCoreSeries_rootFunctional]
  rfl

 theorem gramActualLabeledAllCoreNumericEquiv_rootKernelTerm {δ n : ℕ}
    (X : GramActualLabeledAllCoreConfiguration δ n) (d m : ℕ) (p : ℝ[X]) :
    gramNumericStateRootKernelTerm (gramActualLabeledAllCoreNumericEquiv δ n X).2.val d m p=
      gramActualLabeledAllCoreKernelTerm X d m p:=by
  have h:=gramNumericAllCoreInputNativeEquiv_rootKernelTerm
    (gramActualLabeledAllCoreNumericEquiv δ n X) d m p
  change gramActualLabeledAllCoreKernelTerm
    (gramNumericAllCoreInputNativeEquiv δ n ((gramNumericAllCoreInputNativeEquiv δ n).symm X)) d m p=_ at h
  rw [(gramNumericAllCoreInputNativeEquiv δ n).apply_symm_apply X] at h
  exact h.symm

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `strip_resolvent_product` -/

section

/-! # The computed label schedule has exactly the actual strip resolvent

There is one enabled factor per genuine physical segment. Padded labels
contribute one, and the actual terminal length-one/two mask contributes
one. The resulting product depends only on the computed terminal counts,
so no additional label entropy enters this independent local series.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem finiteLabelSegmentRepresentative_prod {T C A : Type*} {N : ℕ}
    [Fintype C] [CommMonoid A] (e : Fin N≃T) (s : T→ C)
    (hs : Function.Surjective s) (w : C→ A) :
    (∏i : Fin N,if finiteLabelSegmentRepresentative e s hs i=i then w (s (e i)) else 1)=
      ∏c : C,w c := by
  let : Fintype {i : Fin N // finiteLabelSegmentRepresentative e s hs i=i}:=Fintype.ofFinite _
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one,mul_one]
  calc
    _=∏i : {i : Fin N // finiteLabelSegmentRepresentative e s hs i=i},w (s (e i.val)):=
      Finset.prod_subtype _ (by intro i;simp) _
    _=_:=(finiteLabelSegmentRepresentativeEquiv e s hs).prod_comp w

noncomputable local instance labeledResolventQuotientFintype
    {T : Type*} [Finite T] (r : Setoid T) : Fintype (Quotient r):=Fintype.ofFinite _

noncomputable def gramActualLabeledStripResolventProduct {δ : ℕ}
    (S : GramActualLabeledShortCoreScheme δ) (Fclean Fdirty : PowerSeries ℝ) : PowerSeries ℝ:=by
  classical
  exact ∏i : S.Label,if S.representative i=i then
    if S.frozen i then 1 else if S.dirty i then Fdirty else Fclean else 1

 theorem gramActualLabeledStripResolventProduct_eq {δ : ℕ}
    (S : GramActualLabeledShortCoreScheme δ) (Fclean Fdirty : PowerSeries ℝ) :
    gramActualLabeledStripResolventProduct S Fclean Fdirty=
      Fclean^S.core.cleanExtensions*Fdirty^S.core.dirtyExtensions := by
  classical
  let w : GramIntrinsicCoreSegmentClass S.pattern→ PowerSeries ℝ:=fun C=>
    if Nat.card (GramIntrinsicSegmentPhysicalEdge S.pattern C) ≤ 2 then 1
    else if gramIntrinsicSegmentIsDirty S.pattern S.pairing C then Fdirty else Fclean
  have hp : gramActualLabeledStripResolventProduct S Fclean Fdirty=∏C,w C:=by
    calc
      _=(∏i : S.Label,if S.representative i=i then w (S.segment i) else 1):=by
        unfold gramActualLabeledStripResolventProduct
        apply Finset.prod_congr rfl
        intro i _
        apply ite_congr rfl
        · intro _
          dsimp only [w]
          apply @ite_congr _ (S.frozen i)
            (Nat.card (GramIntrinsicSegmentPhysicalEdge S.pattern (S.segment i)) ≤ 2)
            _ _ _ _ (Classical.propDecidable (S.frozen i)) (Nat.decLe _ _) rfl
          · intro _;rfl
          · intro _
            exact ite_congr rfl (fun _=>rfl) (fun _=>rfl)
        · intro _;rfl
      _=_:=finiteLabelSegmentRepresentative_prod S.labels.val (gramIntrinsicTaggedCorePortSegment S.pattern)
        (gramIntrinsicTaggedCorePortSegment_surjective S.pattern S.pairing S.length_pos S.attachments_nonempty) w
  rw [hp]
  have hw : ∀C,w C=if C∈S.core.enabledSegments then
      (if gramIntrinsicSegmentIsDirty S.pattern S.pairing C then Fdirty else Fclean) else 1:=by
    intro C
    simp only [GramActualShortCoreScheme.enabledSegments,Finset.mem_filter,Finset.mem_univ,true_and]
    dsimp only [w]
    by_cases h:Nat.card (GramIntrinsicSegmentPhysicalEdge S.pattern C) ≤ 2
    · simp only [ite_eq_left h,ite_eq_right (by omega : ¬2 < Nat.card (GramIntrinsicSegmentPhysicalEdge S.pattern C))]
    · simp only [ite_eq_right h,ite_eq_left (by omega : 2 < Nat.card (GramIntrinsicSegmentPhysicalEdge S.pattern C))]
  simp_rw [hw]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one,mul_one]
  have hf : Finset.univ.filter (fun C : GramIntrinsicCoreSegmentClass S.pattern=>
      C∈S.core.enabledSegments)=S.core.enabledSegments:=by ext C;simp
  rw [hf,Finset.prod_ite]
  simp only [Finset.prod_const]
  change Fdirty^S.core.dirtyExtensions*Fclean^S.core.cleanExtensions=_
  exact mul_comm _ _

/-- The concrete terminal kernel uses its actual mask and true counts. -/
theorem gramActualLabeledStripResolvent_kernel {δ : ℕ}
    (S : GramActualLabeledShortCoreScheme δ) (d m : ℕ) (γ : ℝ) :
    PowerSeries.X^S.core.1.val*
      (gramIndependentGapWeightSeries d m)^S.core.cleanSources*
      (gramLocalTreeWeightSeries d m)^S.core.dirtySources*
      gramActualLabeledStripResolventProduct S
        ((1-PowerSeries.C (gramFiniteFeatureScale d*γ)*PowerSeries.X^2*
          (gramIndependentGapWeightSeries d m)^2)⁻¹)
        ((1-PowerSeries.C γ*PowerSeries.X*gramLocalTreeWeightSeries d m)⁻¹)=
      gramActualLocalStripWeightSeries d m γ S.core.cleanSources S.core.dirtySources
        S.core.cleanExtensions S.core.dirtyExtensions := by
  rw [gramActualLabeledStripResolventProduct_eq]
  unfold gramActualLocalStripWeightSeries
  rw [S.core.source_counts]
  ring

end EllipsoidFitting.Graph.CompressedLiftGram

end
