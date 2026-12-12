import graph.vertical.fresh.boundary
import graph.vertical.gaussian.pair_collision_probability
import graph.vertical.physical.pair_fiber_identity
import graph.vertical.angular.leverage_decomposition
import graph.h2.centered_generated_label_equiv

/-!
# Boundary linear probability

This module collects the following parts, each in its own section:

- `boundary_entry_probability`
- `boundary_linear_probability`
-/

/-! ## `boundary_entry_probability` -/

section

open MeasureTheory Matrix Polynomial Filter
open scoped Classical BigOperators NNReal ENNReal
set_option maxRecDepth 4096
namespace EllipsoidFitting.Graph.FreshBoundaryEntryProbability
open GaussianLinearHilbertMoment GaussianPairCollisionProbability PhysicalColumnLeverage
  MPInsertion.GaussianIBP H2Covariance GramRankOne
variable {d m : ℕ}

noncomputable def entryRadius (d : ℕ) : ℝ :=(d : ℝ)^(-15/16 : ℝ)

theorem covarianceMomentConstant_nonneg : 0≤ covarianceMomentConstant :=sq_nonneg _

theorem entryRadius_pos {d : ℕ} (hd : 0< d) : 0< entryRadius d :=
  Real.rpow_pos_of_pos (by exact_mod_cast hd) _

theorem h2PairCovariance_tail_le (ν : ℝ≥0) {r : ℝ} (hr : 0< r) :
    ((iidGaussian (Fin m) ν).prod (iidGaussian (Fin m) ν))
      {p | r< |h2PairCovariance ν p.1 p.2| }≤
      ENNReal.ofReal (covarianceMomentConstant*(ν : ℝ)^256*(m : ℝ)^64/r^128) :=
  nonnegative_moment_tail_le _ _ (fun _=>abs_nonneg _) 128
    (integrable_h2PairCovariance_abs128 ν) r _ hr (integral_h2PairCovariance_abs128_le ν)

theorem entryRadius_pow128 {d : ℕ} (hd : 0< d) :
    entryRadius d^128=((d : ℝ)^120)⁻¹ :=by
  have hD : (0 : ℝ)< d :=by exact_mod_cast hd
  unfold entryRadius
  rw [←Real.rpow_mul_natCast hD.le]
  have he : (-15/16 : ℝ)*(128 : ℕ)=-(120 : ℝ) :=by norm_num
  rw [he,Real.rpow_neg hD.le]
  congr 1
  exact Real.rpow_natCast _ 120

theorem covariance_moment_core_le {d m : ℕ} (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2) :
    ((d : ℝ)⁻¹)^256*(m : ℝ)^64/entryRadius d^128≤1/(d : ℝ)^8 :=by
  have hD : (d : ℝ)≠0 :=Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hp :=pow_le_pow_left₀ (Nat.cast_nonneg m) hm 64
  calc
    _ ≤ ((d : ℝ)⁻¹)^256*((d : ℝ)^2)^64/entryRadius d^128 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
    _ = _ :=by rw [entryRadius_pow128 hd,div_inv_eq_mul]; field_simp

theorem h2PairCovariance_tail_le_scaled (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2) :
    ((iidGaussian (Fin m) (d : ℝ≥0)⁻¹).prod (iidGaussian (Fin m) (d : ℝ≥0)⁻¹))
      {p | entryRadius d< |h2PairCovariance (d : ℝ≥0)⁻¹ p.1 p.2| }≤
      ENNReal.ofReal (covarianceMomentConstant/(d : ℝ)^8) :=by
  apply (h2PairCovariance_tail_le (d : ℝ≥0)⁻¹ (entryRadius_pos hd)).trans
  apply ENNReal.ofReal_le_ofReal
  simp only [NNReal.coe_inv,NNReal.coe_natCast]
  calc
    _ = covarianceMomentConstant*(((d : ℝ)⁻¹)^256*(m : ℝ)^64/entryRadius d^128) :=by ring
    _ ≤ covarianceMomentConstant*(1/(d : ℝ)^8) :=mul_le_mul_of_nonneg_left
      (covariance_moment_core_le hd hm) covarianceMomentConstant_nonneg
    _ = _ :=by ring

theorem centeredH2Gram_refresh_offdiag (v : Fin m → Fin d → ℝ) (a b : Fin d) (hab : a≠b)
    (x y : Fin m → ℝ) :
    centeredH2Gram (refreshPhysicalPair v a b x y) a b=h2PairCovariance (d : ℝ≥0)⁻¹ x y :=by
  rw [centeredH2Gram_eq]
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,ite_eq_right hab,smul_eq_mul,
    mul_zero,sub_zero,h2Gram_apply,centeredSquareCoordinate,refreshPhysicalPair_apply_left v a b hab,
    refreshPhysicalPair_apply_right,h2PairCovariance,NNReal.coe_inv,NNReal.coe_natCast,one_div]

theorem measurable_centeredH2Gram_entry (a b : Fin d) :
    Measurable (fun v : Fin m → Fin d → ℝ=>centeredH2Gram v a b) :=by
  unfold centeredH2Gram centeredH2Entry centeredSquareCoordinate
  fun_prop

theorem gaussianSample_fixedPair_entry_tail_le (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2)
    (a b : Fin d) (hab : a≠b) :
    gaussianSample d m {v | entryRadius d< |centeredH2Gram v a b| }≤
      ENNReal.ofReal (covarianceMomentConstant/(d : ℝ)^8) :=by
  have hset : MeasurableSet {v : Fin m → Fin d → ℝ|entryRadius d< |centeredH2Gram v a b| } :=
    measurableSet_lt measurable_const (measurable_centeredH2Gram_entry a b).abs
  apply gaussianSample_probability_le_of_columnPair_fiber hset a b (by
    exact div_nonneg covarianceMomentConstant_nonneg (by positivity))
  intro w
  simpa only [Set.mem_ofPred_eq,centeredH2Gram_refresh_offdiag _ a b hab] using
    h2PairCovariance_tail_le_scaled hd hm

theorem gaussianSample_allPair_entry_tail_le (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2) :
    gaussianSample d m {v | ∃ab∈angularCoordinatePairs d,
      entryRadius d< |centeredH2Gram v ab.1 ab.2| }≤
      ENNReal.ofReal (covarianceMomentConstant/(d : ℝ)^6) :=by
  let bad :=fun ab : Fin d × Fin d=>{v : Fin m → Fin d → ℝ|entryRadius d< |centeredH2Gram v ab.1 ab.2| }
  let C :=covarianceMomentConstant/(d : ℝ)^8
  have hC : 0≤ C :=div_nonneg covarianceMomentConstant_nonneg (by positivity)
  have hsub : {v | ∃ab∈angularCoordinatePairs d,entryRadius d< |centeredH2Gram v ab.1 ab.2| }⊆
      ⋃ab∈angularCoordinatePairs d,bad ab :=by
    rintro v ⟨ab,hab,hv⟩
    exact Set.mem_iUnion.mpr ⟨ab,Set.mem_iUnion.mpr ⟨hab,hv⟩⟩
  have hcard : ((angularCoordinatePairs d).card : ℝ)≤(d : ℝ)^2 :=by
    rw [angularCoordinatePairs_card_real (by omega)]
    have hD : (0 : ℝ)≤ d :=Nat.cast_nonneg d
    nlinarith only [hD]
  have hD : (d : ℝ)≠0 :=Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  calc
    _ ≤ gaussianSample d m (⋃ab∈angularCoordinatePairs d,bad ab) :=measure_mono hsub
    _ ≤ ∑ab∈angularCoordinatePairs d,gaussianSample d m (bad ab) :=measure_biUnion_finset_le _ _
    _ ≤ ∑_ab∈angularCoordinatePairs d,ENNReal.ofReal C :=Finset.sum_le_sum (fun ab hab=>
      gaussianSample_fixedPair_entry_tail_le hd hm ab.1 ab.2 (Finset.mem_offDiag.mp hab).2.2)
    _ = ENNReal.ofReal (((angularCoordinatePairs d).card : ℝ)*C) :=by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>hC),Finset.sum_const,nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((d : ℝ)^2*C) :=ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hcard hC)
    _ = _ :=by congr 1; dsimp [C]; field_simp

def offdiagEntryGood (v : Fin m → Fin d → ℝ) : Prop :=
  ∀a b : Fin d,a≠b → |centeredH2Gram v a b|≤ entryRadius d

theorem gaussianSample_offdiagEntryGood_failure_le (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2) :
    gaussianSample d m {v | ¬offdiagEntryGood v}≤
      ENNReal.ofReal (covarianceMomentConstant/(d : ℝ)^6) :=by
  apply (measure_mono ?_).trans (gaussianSample_allPair_entry_tail_le hd hm)
  intro v hv
  simp only [offdiagEntryGood,not_forall,not_le] at hv
  obtain ⟨a,b,hab,hbad⟩ :=hv
  exact ⟨(a,b),Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,hab⟩,hbad⟩

theorem entry_union_rate_small {D K C : ℝ} (hD : 1≤ D) (hK : 0< K)
    (hlarge : K*C≤ D) : C/D^6≤1/(K*D^2) :=by
  have hD0 : 0< D :=lt_of_lt_of_le zero_lt_one hD
  have h4 : D≤ D^4 :=by
    calc
      _ = D*1 :=by ring
      _ ≤ D*D^3 :=mul_le_mul_of_nonneg_left (one_le_pow₀ hD) hD0.le
      _ = _ :=by ring
  have hm :=mul_le_mul_of_nonneg_right (hlarge.trans h4) (sq_nonneg D)
  apply (div_le_div_iff₀ (pow_pos hD0 6) (mul_pos hK (pow_pos hD0 2))).mpr
  nlinarith only [hm]

theorem eventually_gaussianSample_offdiagEntryGood_failure_small (K : ℝ) (hK : 0< K) :
    ∀ᶠ(d : ℕ) in atTop,∀m : ℕ,(m : ℝ)≤(d : ℝ)^2 →
      gaussianSample d m {v | ¬offdiagEntryGood v}≤ ENNReal.ofReal (1/(K*(d : ℝ)^2)) :=by
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (K*covarianceMomentConstant)))] with d hd
  have hd1 : 1≤ d :=(le_max_left _ _).trans hd
  intro m hm
  apply (gaussianSample_offdiagEntryGood_failure_le (by omega) hm).trans
  apply ENNReal.ofReal_le_ofReal
  apply entry_union_rate_small (by exact_mod_cast hd1) hK
  exact (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hd))

end EllipsoidFitting.Graph.FreshBoundaryEntryProbability

end

/-! ## `boundary_linear_probability` -/

section

open MeasureTheory Matrix Polynomial Filter
open scoped Classical BigOperators NNReal ENNReal
set_option maxRecDepth 4096
namespace EllipsoidFitting.Graph.FreshBoundaryLinearProbability
open GaussianLinearHilbertMoment GaussianProductQuadratic GaussianPairCollisionProbability
  FreshBoundaryEntryProbability FreshBoundaryCovariance PhysicalColumnLeverage
  MPInsertion.GaussianIBP GramRankOne
variable {d m : ℕ}

noncomputable def h2Sum (ν : ℝ≥0) (x : Fin m → ℝ) : ℝ :=∑r : Fin m,(x r^2-(ν : ℝ))
noncomputable def normalizedH2Sum (ν : ℝ≥0) (x : Fin m → ℝ) : ℝ :=(ν : ℝ)*h2Sum ν x

theorem h2Sum_eq_centeredQuadraticVariance (ν : ℝ≥0) (x : Fin m → ℝ) :
    h2Sum ν x=centeredQuadraticVariance ν (1 : Mat m) x :=by
  simp only [h2Sum,centeredQuadraticVariance,Matrix.one_mulVec,dotProduct,Matrix.trace_one,
    Fintype.card_fin,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_two]
  ring

theorem integrable_normalizedH2Sum_abs128 (ν : ℝ≥0) :
    Integrable (fun x : Fin m → ℝ=>|normalizedH2Sum ν x|^128) (iidGaussian (Fin m) ν) :=by
  apply ((integrable_centeredQuadraticVariance_pow ν (1 : Mat m) 128).const_mul ((ν : ℝ)^128)).congr
  filter_upwards [] with x
  simp only [normalizedH2Sum,h2Sum_eq_centeredQuadraticVariance,abs_mul,
    abs_of_nonneg ν.coe_nonneg,mul_pow]
  change (ν : ℝ)^128*centeredQuadraticVariance ν 1 x^(2*64)=
    (ν : ℝ)^128*|centeredQuadraticVariance ν 1 x|^(2*64)
  rw [pow_abs_two_mul]

theorem integral_normalizedH2Sum_abs128_le (ν : ℝ≥0) :
    (∫x : Fin m → ℝ,|normalizedH2Sum ν x|^128 ∂iidGaussian (Fin m) ν)≤
      scalarH2MomentConstant*(ν : ℝ)^256*(m : ℝ)^64 :=by
  have hf : frobInner (1 : Mat m) 1=(m : ℝ) :=by simp [frobInner_eq_sum,Matrix.one_apply]
  have hm :=integral_abs_centeredQuadraticVariance_even_le ν (1 : Mat m) Matrix.isSymm_one 64
  rw [hf] at hm
  simp only [normalizedH2Sum,h2Sum_eq_centeredQuadraticVariance,abs_mul,
    abs_of_nonneg ν.coe_nonneg,mul_pow]
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hm (pow_nonneg ν.coe_nonneg 128)).trans_eq
  unfold scalarH2MomentConstant
  ring

theorem normalizedH2Sum_tail_le_scaled (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2) :
    iidGaussian (Fin m) (d : ℝ≥0)⁻¹ {x | entryRadius d < |normalizedH2Sum (d : ℝ≥0)⁻¹ x| }≤
      ENNReal.ofReal (scalarH2MomentConstant/(d : ℝ)^8) :=by
  have ht :=nonnegative_moment_tail_le (iidGaussian (Fin m) (d : ℝ≥0)⁻¹)
    (fun x=>|normalizedH2Sum (d : ℝ≥0)⁻¹ x|) (fun _=>abs_nonneg _) 128
    (integrable_normalizedH2Sum_abs128 (d : ℝ≥0)⁻¹) (entryRadius d) _ (entryRadius_pos hd)
    (integral_normalizedH2Sum_abs128_le (d : ℝ≥0)⁻¹)
  apply ht.trans
  apply ENNReal.ofReal_le_ofReal
  simp only [NNReal.coe_inv,NNReal.coe_natCast]
  calc
    _ = scalarH2MomentConstant*(((d : ℝ)⁻¹)^256*(m : ℝ)^64/entryRadius d^128) :=by ring
    _ ≤ scalarH2MomentConstant*(1/(d : ℝ)^8) :=mul_le_mul_of_nonneg_left
      (covariance_moment_core_le hd hm) (by unfold scalarH2MomentConstant; positivity)
    _ = _ :=by ring

theorem normalized_columnH2Fluctuation_refresh_same (v : Fin m → Fin d → ℝ)
    (a : Fin d) (x y : Fin m → ℝ) :
    (d : ℝ)⁻¹*columnH2Fluctuation (refreshPhysicalPair v a a x y) a=
      normalizedH2Sum (d : ℝ≥0)⁻¹ y :=by
  simp only [columnH2Fluctuation,centeredSquareCoordinate,refreshPhysicalPair_apply_right,
    normalizedH2Sum,h2Sum,NNReal.coe_inv,NNReal.coe_natCast,one_div]

theorem measurable_normalizedColumnH2Fluctuation (a : Fin d) :
    Measurable (fun v : Fin m → Fin d → ℝ=>(d : ℝ)⁻¹*columnH2Fluctuation v a) :=by
  unfold columnH2Fluctuation centeredSquareCoordinate
  fun_prop

theorem gaussianSample_fixedColumn_linear_tail_le (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2)
    (a : Fin d) :
    gaussianSample d m {v | entryRadius d < |(d : ℝ)⁻¹*columnH2Fluctuation v a| }≤
      ENNReal.ofReal (scalarH2MomentConstant/(d : ℝ)^8) :=by
  have hset : MeasurableSet {v : Fin m → Fin d → ℝ|
      entryRadius d < |(d : ℝ)⁻¹*columnH2Fluctuation v a| } :=
    measurableSet_lt measurable_const (measurable_normalizedColumnH2Fluctuation a).abs
  apply gaussianSample_probability_le_of_columnPair_fiber hset a a (by
    unfold scalarH2MomentConstant; positivity)
  intro w
  have hS : MeasurableSet {y : Fin m → ℝ|
      entryRadius d < |normalizedH2Sum (d : ℝ≥0)⁻¹ y| } :=by
    apply measurableSet_lt measurable_const
    unfold normalizedH2Sum h2Sum
    fun_prop
  have he :=(measurePreserving_snd (μ:=iidGaussian (Fin m) (d : ℝ≥0)⁻¹)
    (ν:=iidGaussian (Fin m) (d : ℝ≥0)⁻¹)).measure_preimage hS.nullMeasurableSet
  have ht :=normalizedH2Sum_tail_le_scaled hd hm
  simpa only [Set.preimage_ofPred_eq,Set.mem_ofPred_eq,normalized_columnH2Fluctuation_refresh_same] using he.trans_le ht

def normalizedColumnGood (v : Fin m → Fin d → ℝ) : Prop :=
  ∀a : Fin d,|(d : ℝ)⁻¹*columnH2Fluctuation v a|≤ entryRadius d

theorem gaussianSample_normalizedColumnGood_failure_le (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2) :
    gaussianSample d m {v | ¬normalizedColumnGood v}≤
      ENNReal.ofReal (scalarH2MomentConstant/(d : ℝ)^7) :=by
  let bad :=fun a : Fin d=>{v : Fin m → Fin d → ℝ|
    entryRadius d < |(d : ℝ)⁻¹*columnH2Fluctuation v a| }
  let C :=scalarH2MomentConstant/(d : ℝ)^8
  have hC : 0≤ C :=by dsimp [C]; unfold scalarH2MomentConstant; positivity
  have hsub : {v : Fin m → Fin d → ℝ | ¬normalizedColumnGood v}⊆⋃a∈Finset.univ,bad a :=by
    intro v hv
    simp only [normalizedColumnGood,not_forall,not_le] at hv
    obtain ⟨a,ha⟩ :=hv
    exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨Finset.mem_univ _,ha⟩⟩
  have hD : (d : ℝ)≠0 :=Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  calc
    _ ≤ gaussianSample d m (⋃a∈Finset.univ,bad a) :=measure_mono hsub
    _ ≤ ∑a : Fin d,gaussianSample d m (bad a) :=measure_biUnion_finset_le _ _
    _ ≤ ∑_a : Fin d,ENNReal.ofReal C :=Finset.sum_le_sum (fun a _=>
      gaussianSample_fixedColumn_linear_tail_le hd hm a)
    _ = ENNReal.ofReal ((d : ℝ)*C) :=by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>hC),Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ = _ :=by congr 1; dsimp [C]; field_simp

theorem eventually_gaussianSample_normalizedColumnGood_failure_small (K : ℝ) (hK : 0< K) :
    ∀ᶠ(d : ℕ) in atTop,∀m : ℕ,(m : ℝ)≤(d : ℝ)^2 →
      gaussianSample d m {v | ¬normalizedColumnGood v}≤ ENNReal.ofReal (1/(K*(d : ℝ)^2)) :=by
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (K*scalarH2MomentConstant)))] with d hd
  have hd1 : 1≤ d :=(le_max_left _ _).trans hd
  have hD0 : (0 : ℝ)< d :=by exact_mod_cast (by omega : 0< d)
  have hD1 : (1 : ℝ)≤ d :=by exact_mod_cast hd1
  have hlarge : K*scalarH2MomentConstant≤(d : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hd))
  have h5 : (d : ℝ)≤(d : ℝ)^5 :=by
    calc
      _ = (d : ℝ)*1 :=by ring
      _ ≤ (d : ℝ)*(d : ℝ)^4 :=mul_le_mul_of_nonneg_left (one_le_pow₀ hD1) hD0.le
      _ = _ :=by ring
  have hm0 :=mul_le_mul_of_nonneg_right (hlarge.trans h5) (sq_nonneg (d : ℝ))
  intro m hm
  apply (gaussianSample_normalizedColumnGood_failure_le (by omega) hm).trans
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_iff₀ (pow_pos hD0 7) (mul_pos hK (pow_pos hD0 2))).mpr
  nlinarith only [hm0]

end EllipsoidFitting.Graph.FreshBoundaryLinearProbability

end
