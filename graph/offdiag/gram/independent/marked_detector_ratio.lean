import graph.offdiag.gram.actual.independent_strip_detector_bound
import graph.offdiag.gram.marked.tagged_trace_kernel
import graph.finite.mp.logarithmic_ratio

/-!
# Marked detector ratio

This module collects the following parts, each in its own section:

- `labeled_detector_mass`: The complete independently resummed marked detector mass
- `detector_support`: Genuine finite support of the independent marked detector
- `marked_detector_ratio`: The inverse-square ratio for the complete independent marked family
-/

/-! ## `labeled_detector_mass` -/

section

/-! # The complete independently resummed marked detector mass

All root-fixed labelings are averaged with their exact factorial
multiplicity. Absolute values are taken only after the whole unbounded
orientation streams have been resummed. This is a bound for the genuine
independent family; its identification with raw words is a separate step.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

 theorem rootFixedFiniteLabels_abs_weighted_average {T : Type*} [Finite T] (z : T)
    (f : RootFixedFiniteLabels T z → ℝ) {C : ℝ} (hf : ∀e,|f e|≤ C) :
    |∑e,f e/((Nat.card T-1).factorial : ℝ)|≤ C:=by
  calc
    _≤∑e,|f e/((Nat.card T-1).factorial : ℝ)|:=Finset.abs_sum_le_sum_abs _ _
    _=∑e,|f e|/((Nat.card T-1).factorial : ℝ):=by
      simp only [abs_div,abs_of_nonneg (show (0 : ℝ)≤((Nat.card T-1).factorial : ℝ) from Nat.cast_nonneg _)]
    _≤∑_e : RootFixedFiniteLabels T z,C/((Nat.card T-1).factorial : ℝ):=
      Finset.sum_le_sum (fun e _=>div_le_div_of_nonneg_right (hf e) (Nat.cast_nonneg _))
    _=C:=rootFixedFiniteLabels_weighted_average z C

 theorem gramActualLabeledShortCoreScheme_abs_sum_le {δ : ℕ}
    (f : GramActualLabeledShortCoreScheme δ → ℝ) {C : ℝ} (hC : 0≤ C) (hf : ∀S,|f S|≤ C) :
    |∑S,f S/((Nat.card (GramIntrinsicTaggedCorePort S.pattern)-1).factorial : ℝ)|≤
      (Nat.card (GramActualTaggedShortCoreScheme δ) : ℝ)*C:=by
  let T:={S : GramActualTaggedShortCoreScheme δ //
    (gramIntrinsicTaggedCorePort_original S.2).1.val+1=S.1.1.val}
  have hcard:Nat.card T≤ Nat.card (GramActualTaggedShortCoreScheme δ):=
    Nat.card_le_card_of_injective (f:=fun t : T=>t.val) Subtype.val_injective
  calc
    _=|∑t : T,∑e : RootFixedFiniteLabels
        (GramIntrinsicTaggedCorePort t.val.1.2.val.1) t.val.2,
          f ⟨t,e⟩/((Nat.card (GramIntrinsicTaggedCorePort t.val.1.2.val.1)-1).factorial : ℝ)|:=by
      conv_lhs => rw [Fintype.sum_sigma]
    _≤∑t : T,|∑e : RootFixedFiniteLabels
        (GramIntrinsicTaggedCorePort t.val.1.2.val.1) t.val.2,
          f ⟨t,e⟩/((Nat.card (GramIntrinsicTaggedCorePort t.val.1.2.val.1)-1).factorial : ℝ)|:=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑_t : T,C:=Finset.sum_le_sum (fun t _=>
      rootFixedFiniteLabels_abs_weighted_average t.val.2 (fun e=>f ⟨t,e⟩) (fun e=>hf ⟨t,e⟩))
    _=(Nat.card T : ℝ)*C:=by simp [Nat.card_eq_fintype_card]
    _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC

noncomputable def gramActualIndependentLabeledStripMoment (δ d m : ℕ) (γ : ℝ) (p : ℝ[X]) : ℝ:=
  ∑S : GramActualLabeledShortCoreScheme δ,
    ((gramMinimalColorWeight S.core.2.val d m*
      ∑'u,mpSeriesRootFunctional p (gramActualIndependentStripKernel S d m γ u))/
        (Nat.card (GramIntrinsicTaggedCorePort S.pattern) : ℝ))/
          ((Nat.card (GramIntrinsicTaggedCorePort S.pattern)-1).factorial : ℝ)

 theorem gramActualIndependentLabeledStripMoment_abs_le (δ n d m : ℕ)
    (hδ : 1≤δ) (hδn : δ≤4*n+4) (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4≤γ) (hγ1 : γ≤3/4) :
    |gramActualIndependentLabeledStripMoment δ d m γ
      ((finiteMPOrthogonal (gramFiniteFeatureScale d) γ (n+1))^2)|≤
      (2048*((n+1 : ℕ) : ℝ)^5*(gramFiniteFeatureScale d*γ)^(n+1))*
        ((d : ℝ)^(2-(δ : ℤ))*(2048*((n+1 : ℕ) : ℝ))^(184*δ)):=by
  let B:ℝ:=8*((n+1 : ℕ) : ℝ)*((4*n+4 : ℕ) : ℝ)^4*(gramFiniteFeatureScale d*γ)^(n+1)
  let Z:ℝ:=64*((2*n+3 : ℕ) : ℝ)
  let W:ℝ:=(d : ℝ)^(2-(δ : ℤ))
  have hscale:0 < gramFiniteFeatureScale d:=(finite_mp_scale_parameters hd hγ0 hγ1).1
  have hγ:0≤γ:=by linarith
  have hB:0≤ B:=by dsimp [B];positivity
  have hZ:0≤ Z:=by dsimp [Z];positivity
  have hW:0≤ W:=zpow_nonneg (Nat.cast_nonneg d) _
  have hρ:(m : ℝ)/(d : ℝ)^2≤1:=by linarith
  have hp (S : GramActualLabeledShortCoreScheme δ) :
      |(gramMinimalColorWeight S.core.2.val d m*
        ∑'u,mpSeriesRootFunctional
          ((finiteMPOrthogonal (gramFiniteFeatureScale d) γ (n+1))^2)
          (gramActualIndependentStripKernel S d m γ u))/
            (Nat.card (GramIntrinsicTaggedCorePort S.pattern) : ℝ)|≤ W*(B*Z^(70*δ)):=by
    have hbase:=gramActualShortCoreScheme_weight_le (by omega : 0 < d) hρ S.core
    have hw:0≤ gramMinimalColorWeight S.core.2.val d m:=by
      unfold gramMinimalColorWeight
      positivity
    have hdet:=gramActualIndependentStripDetector_abs_le S n d m hd hm hcal hγ0 hγ1
    have hN:1≤ Nat.card (GramIntrinsicTaggedCorePort S.pattern):=by
      have hpos:0 < Nat.card (GramIntrinsicTaggedCorePort S.pattern):=
        Nat.card_pos_iff.mpr ⟨⟨S.root⟩,inferInstance⟩
      omega
    rw [abs_div,abs_mul,abs_of_nonneg hw,abs_of_nonneg
      (show (0 : ℝ)≤(Nat.card (GramIntrinsicTaggedCorePort S.pattern) : ℝ) from Nat.cast_nonneg _)]
    apply (div_le_self (mul_nonneg hw (abs_nonneg _)) (by exact_mod_cast hN)).trans
    exact mul_le_mul hbase hdet (abs_nonneg _) hW
  have hsum:=gramActualLabeledShortCoreScheme_abs_sum_le
    (fun S=>(gramMinimalColorWeight S.core.2.val d m*
      ∑'u,mpSeriesRootFunctional
        ((finiteMPOrthogonal (gramFiniteFeatureScale d) γ (n+1))^2)
        (gramActualIndependentStripKernel S d m γ u))/
          (Nat.card (GramIntrinsicTaggedCorePort S.pattern) : ℝ))
    (mul_nonneg hW (mul_nonneg hB (pow_nonneg hZ _))) hp
  have hc: (Nat.card (GramActualTaggedShortCoreScheme δ) : ℝ)≤
      (((56*δ)*(56*δ+1)*(4*(56*δ+1))^(112*δ) : ℕ) : ℝ):=by
    exact_mod_cast gramActualTaggedShortCoreScheme_card_le δ
  have hbudget:=gramTaggedShortCore_scalar_budget n δ (70*δ) hδ hδn le_rfl
  have hBeq:B=2048*((n+1 : ℕ) : ℝ)^5*(gramFiniteFeatureScale d*γ)^(n+1):=by
    dsimp [B]
    push_cast
    ring
  calc
    _≤(Nat.card (GramActualTaggedShortCoreScheme δ) : ℝ)*(W*(B*Z^(70*δ))):=hsum
    _≤((((56*δ)*(56*δ+1)*(4*(56*δ+1))^(112*δ) : ℕ) : ℝ))*(W*(B*Z^(70*δ))):=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hW (mul_nonneg hB (pow_nonneg hZ _)))
    _=B*(W*((((56*δ)*(56*δ+1)*(4*(56*δ+1))^(112*δ) : ℕ) : ℝ)*Z^(70*δ))):=by ring
    _≤ B*(W*(2048*((n+1 : ℕ) : ℝ))^(184*δ)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbudget hW) hB
    _=_:=by rw [hBeq]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `detector_support` -/

section

/-! # Genuine finite support of the independent marked detector

A true terminal of deficit δ has δ at most twice its actual source
length. The signed detector vanishes when this length exceeds its degree.
Thus large δ contribute zero before the bounded-deficit scalar estimate.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

 theorem gramActualShortCoreScheme_deficit_le_twice_length {δ : ℕ}
    (S : GramActualShortCoreScheme δ) : δ≤2*S.1.val:=by
  have hq:0 < S.1.val:=S.2.property.1
  have hS:0 < Nat.card (Quotient S.2.val.1.sample):=by
    apply Nat.card_pos_iff.mpr
    exact ⟨⟨Quotient.mk _ (⟨0,hq⟩ : Fin S.1.val)⟩,inferInstance⟩
  have hn:=gram_dimension_deficit_nonneg S.2.val.1 S.2.val.2.val hq
  have hδ:gramDimensionDeficit S.2.val.1=(δ : ℤ):=by
    have h:=congrArg (fun n : ℕ=>(n : ℤ)) S.2.property.2.2.2.1
    exact (Int.toNat_of_nonneg hn).symm.trans h
  unfold gramDimensionDeficit at hδ
  omega

 theorem gramActualIndependentStripKernel_coeff_eq_zero_of_lt_terminal {δ : ℕ}
    (S : GramActualLabeledShortCoreScheme δ) (d m : ℕ) (γ : ℝ)
    (u : GramActualLabeledStripStreams S) (k : ℕ) (hk:k < S.core.1.val) :
    PowerSeries.coeff k (gramActualIndependentStripKernel S d m γ u)=0:=by
  unfold gramActualIndependentStripKernel
  rw [mul_assoc,mul_assoc,PowerSeries.coeff_X_pow_mul',ite_eq_right (by omega)]

 theorem gramActualIndependentStripDetector_eq_zero_of_lt_terminal {δ : ℕ}
    (S : GramActualLabeledShortCoreScheme δ) (d m : ℕ) (γ : ℝ) (p : ℝ[X])
    (hp:p.natDegree < S.core.1.val) (u : GramActualLabeledStripStreams S) :
    mpSeriesRootFunctional p (gramActualIndependentStripKernel S d m γ u)=0:=by
  unfold mpSeriesRootFunctional
  apply Finset.sum_eq_zero
  intro k hk
  have hkp:k≤ p.natDegree:=by have h:=Finset.mem_range.mp hk;omega
  rw [gramActualIndependentStripKernel_coeff_eq_zero_of_lt_terminal S d m γ u k (by omega),mul_zero]

 theorem gramActualIndependentLabeledStripMoment_eq_zero_of_deficit_gt_degree
    (δ d m : ℕ) (γ : ℝ) (p : ℝ[X]) (hδ:2*p.natDegree < δ) :
    gramActualIndependentLabeledStripMoment δ d m γ p=0:=by
  unfold gramActualIndependentLabeledStripMoment
  apply Finset.sum_eq_zero
  intro S _
  have hq:p.natDegree < S.core.1.val:=by
    have h:=gramActualShortCoreScheme_deficit_le_twice_length S.core
    omega
  simp only [gramActualIndependentStripDetector_eq_zero_of_lt_terminal S d m γ p hq,
    tsum_zero,mul_zero,zero_div]

 theorem gramActualIndependentLabeledStripMoment_square_eq_zero_of_large_deficit
    (δ n d m : ℕ) (γ : ℝ) (hd:2000≤ d) (hγ0:1/4≤γ) (hγ1:γ≤3/4)
    (hδ:4*n+4 < δ) : gramActualIndependentLabeledStripMoment δ d m γ
      ((finiteMPOrthogonal (gramFiniteFeatureScale d) γ (n+1))^2)=0:=by
  apply gramActualIndependentLabeledStripMoment_eq_zero_of_deficit_gt_degree
  have ha:gramFiniteFeatureScale d≠0:=(finite_mp_scale_parameters hd hγ0 hγ1).1.ne'
  rw [finiteMPOrthogonal_square_natDegree ha γ (n+1)]
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `marked_detector_ratio` -/

section

/-! # The inverse-square ratio for the complete independent marked family

The independent whole signed detector is summed by its actual positive
deficit. Deficits outside the polynomial degree vanish. The remaining
scheme masses cost a fixed polynomial per deficit and are absorbed by
the dimension factor after all strip lengths have already been resummed.
-/

open Filter Topology Asymptotics Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

noncomputable def gramActualIndependentPositiveStripMoment (D d m : ℕ) (γ : ℝ) (p : ℝ[X]) : ℝ:=
  ∑δ∈Finset.range D,if δ=0 then 0 else gramActualIndependentLabeledStripMoment δ d m γ p

 theorem gramActualIndependentPositiveStripMoment_abs_le (D n d m : ℕ)
    (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4≤γ) (hγ1 : γ≤3/4) :
    |gramActualIndependentPositiveStripMoment D d m γ
      ((finiteMPOrthogonal (gramFiniteFeatureScale d) γ (n+1))^2)|≤
      2048*((n+1 : ℕ) : ℝ)^5*(gramFiniteFeatureScale d*γ)^(n+1)*
        (∑δ∈Finset.range D,if δ=0 then (0 : ℝ) else
          (d : ℝ)^(2-(δ : ℤ))*(2048*((n : ℝ)+1))^(184*δ)):=by
  let B:ℝ:=2048*((n+1 : ℕ) : ℝ)^5*(gramFiniteFeatureScale d*γ)^(n+1)
  have hscale:0 < gramFiniteFeatureScale d:=(finite_mp_scale_parameters hd hγ0 hγ1).1
  have hγ:0≤γ:=by linarith
  have hB:0≤ B:=by dsimp [B];positivity
  unfold gramActualIndependentPositiveStripMoment
  calc
    _≤∑δ∈Finset.range D,|if δ=0 then (0 : ℝ) else
        gramActualIndependentLabeledStripMoment δ d m γ
          ((finiteMPOrthogonal (gramFiniteFeatureScale d) γ (n+1))^2)|:=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑δ∈Finset.range D,B*(if δ=0 then (0 : ℝ) else
        (d : ℝ)^(2-(δ : ℤ))*(2048*((n : ℝ)+1))^(184*δ)):=by
      apply Finset.sum_le_sum
      intro δ _
      by_cases hz:δ=0
      · simp only [hz,ite_true,abs_zero,mul_zero,le_refl]
      · simp only [hz,ite_false]
        by_cases hδ:δ≤4*n+4
        · simpa only [B,Nat.cast_add,Nat.cast_one] using
            gramActualIndependentLabeledStripMoment_abs_le δ n d m (by omega) hδ hd hm hcal hγ0 hγ1
        · rw [gramActualIndependentLabeledStripMoment_square_eq_zero_of_large_deficit
            δ n d m γ hd hγ0 hγ1 (by omega),abs_zero]
          positivity
    _=_:=by rw [←Finset.mul_sum]

 theorem gramActualIndependentPositiveStripMoment_ratio_le {D n d m : ℕ}
    (hd : 40000≤ d) (hm : 0 < m) (hn:n+1≤ d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4≤γ) (hγ1 : γ≤3/4)
    (hlarge:5005*Real.log (d : ℝ)≤ n+1)
    (hsmall:(2048*((n : ℝ)+1))^184/(d : ℝ)≤1/2) :
    |gramActualIndependentPositiveStripMoment D d m γ
      ((finiteMPOrthogonal (gramFiniteFeatureScale d) γ (n+1))^2)|/
        ((gramFiniteFeatureScale d*γ)^(n+1)*(1001/1000 : ℝ)^(2*(n+1)))≤
          1/(16*(d : ℝ)^2):=by
  have hscale:0 < gramFiniteFeatureScale d:=
    (finite_mp_scale_parameters (by omega : 2000≤ d) hγ0 hγ1).1
  have hγ:0 < γ:=by linarith
  have hden:0 < (gramFiniteFeatureScale d*γ)^(n+1)*(1001/1000 : ℝ)^(2*(n+1)):=by positivity
  exact (div_le_div_of_nonneg_right
    (gramActualIndependentPositiveStripMoment_abs_le D n d m (by omega) hm hcal hγ0 hγ1)
      hden.le).trans (gramMarkedDeficitEnvelope_detector_ratio_le hd hn hlarge
        (mul_pos hscale hγ) hsmall)

 theorem eventually_gramActualIndependentPositiveStripMoment_ratio_le (K : ℝ) :
    ∀ᶠd : ℕ in atTop,∀ (D m n : ℕ) (γ : ℝ),0 < m  → 
      2*((m : ℝ)/(d : ℝ)^2)=γ  →  1/4≤γ  →  γ≤3/4  → 
      5005*Real.log (d : ℝ)≤ n+1  →  ((n+1 : ℕ) : ℝ)≤ K*Real.log (d : ℝ)  → 
      |gramActualIndependentPositiveStripMoment D d m γ
        ((finiteMPOrthogonal (gramFiniteFeatureScale d) γ (n+1))^2)|/
          ((gramFiniteFeatureScale d*γ)^(n+1)*(1001/1000 : ℝ)^(2*(n+1)))≤
            1/(16*(d : ℝ)^2):=by
  have hsmall:=((Real.isLittleO_log_id_atTop.const_mul_left K).comp_tendsto
    tendsto_natCast_atTop_atTop).eventuallyLE
  filter_upwards [eventually_ge_atTop (40000 : ℕ),hsmall,
    eventually_log_degree_polynomial_ratio_le_half K 2048 184 (by norm_num)]
    with d hd hs hp D m n γ hm hcal hγ0 hγ1 hl hu
  have hnd:n+1≤ d:=by
    have hd0:(0 : ℝ)≤ d:=Nat.cast_nonneg d
    have hs':K*Real.log (d : ℝ)≤ d:=
      (le_abs_self _).trans (by simpa only [Function.comp_def,id_eq,Real.norm_eq_abs,abs_of_nonneg hd0] using hs)
    exact_mod_cast hu.trans hs'
  have hnu:(n : ℝ)≤ K*Real.log (d : ℝ):=by
    have h:(n : ℝ)≤((n+1 : ℕ) : ℝ):=by exact_mod_cast Nat.le_succ n
    exact h.trans hu
  exact gramActualIndependentPositiveStripMoment_ratio_le hd hm hnd hcal hγ0 hγ1 hl (hp n hnu)

end EllipsoidFitting.Graph.CompressedLiftGram

end
