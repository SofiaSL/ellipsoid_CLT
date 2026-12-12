import proof.polynomial.vertical.recurrent.used
import proof.vertical.long_single_initial_derivative_insertion_adapter
import proof.vertical.long_single_initial_split_mp_norm
import proof.initial.ridge_receiver_moment
import proof.vertical.fresh_split_scalar
import graph.radial.gaussian

/-!
# Radial

This module collects the following parts, each in its own section:

- `radial`: Energy-scaled radial inverse receivers
- `radial_response`: The radial inverse response on the MP event
- `radial_probability`: Probability bound for the signed sparse radial inverse response
- `radial_rate`: The polynomial rate for the actual centered-radius inverse response
- `radial_source`: The radial inverse bound for the full signed vertically stemmed witness
-/

/-! ## `radial` -/

section

/-! # Energy-scaled radial inverse receivers

The passive scale is unchanged by freezing the active radii. We apply
the matrix Stein estimate to the receiver divided by that scale, then
restore it with Cauchy–Schwarz using only its second moment. -/

open Matrix MeasureTheory Filter
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
open ProperRecursion RadialRowDecoupling MPInsertion.GaussianIBP CompressedLiftGram
  Progress.InitialInsertion EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment OriginalEstimatesProof RadialGaussianStein
  FreshQuadraticGate
variable {d m n : ℕ}

noncomputable def relativeSplitCoefficient (H : FramedCombination) (b : Fin m → Bool)
    (e : Fin n ↪ Fin m) (L : (Fin n → Fin d → ℝ) → ℝ)
    (z : (Fin m → Fin d → ℝ) × (Fin m → ℝ)) (r : Fin m) : Mat d :=
  (L (fun i => rebuildFrozenSample b z (e i)))⁻¹ • frozenSplitCoefficient H b z r

theorem relativeSplitCoefficient_actual (H : FramedCombination) (b : Fin m → Bool)
    (e : Fin n ↪ Fin m) (he : ∀i,b (e i)=false) (L : (Fin n → Fin d → ℝ) → ℝ)
    (v : Fin m → Fin d → ℝ) (r : Fin m) :
    relativeSplitCoefficient H b e L (frozenRadialData b v) r =
      (L (fun i => v (e i)))⁻¹ • splitFreshInverseRootCoefficient H v b r := by
  simp only [relativeSplitCoefficient,rebuildFrozenSample_frozenRadialData,he,Bool.false_eq_true,
    ite_false,←splitFreshInverseRootCoefficient_eq_frozen]

private theorem relativeSplitCoefficient_measurable (H : FramedCombination) (b : Fin m → Bool)
    (e : Fin n ↪ Fin m) {L : (Fin n → Fin d → ℝ) → ℝ} (hL : Measurable L) (r : Fin m) :
    Measurable (fun z => relativeSplitCoefficient H b e L z r) :=
  (hL.comp (measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply (e i)).comp (measurable_rebuildFrozenSample b))).inv.smul
    (measurable_frozenSplitCoefficient H b r)

noncomputable def relativeSplitSeries (H : FramedCombination) (b : Fin m → Bool)
    (e : Fin n ↪ Fin m) (L : (Fin n → Fin d → ℝ) → ℝ) (ν : ℝ) :=
  varianceGatedRadialSeries (relativeSplitCoefficient H b e L) (frozenRadialData b) ν

private theorem measurable_relativeSplitSeries (H : FramedCombination) (b : Fin m → Bool)
    (e : Fin n ↪ Fin m) {L : (Fin n → Fin d → ℝ) → ℝ} (hL : Measurable L) (ν : ℝ) :
    Measurable (relativeSplitSeries H b e L ν) := by
  let a := relativeSplitCoefficient H b e L
  let X := frozenRadialData (d:=d) b
  have ha (r) : Measurable (fun v => a (X v) r) :=
    (relativeSplitCoefficient_measurable H b e hL r).comp (measurable_frozenRadialData b)
  have hG : MeasurableSet {v | QFBound (∑r,(a (X v) r)^2) ν} := by
    apply measurableSet_qfBound
    apply Finset.measurable_sum
    intro i _
    apply measurable_pi_iff.mpr
    intro r
    apply measurable_pi_iff.mpr
    intro s
    simp only [pow_two,Matrix.mul_apply]
    exact Finset.measurable_sum _ fun j _ => ((ha i).eval_matrix (i:=r) (j:=j)).mul
      ((ha i).eval_matrix (i:=j) (j:=s))
  apply Measurable.ite hG _ measurable_const
  unfold concreteRadialMatrixSeries matrixSeries
  apply Finset.measurable_sum
  intro i _
  exact ((concreteRadialZeta_measurable d).comp (measurable_pi_apply i)).smul (ha i)

/-- The first moment of the true split response on its relative variance
gate. The scalar source radius costs one power of its RMS size. -/
theorem exists_relativeSplit_good_bound :
    ∃K : ℝ,0< K ∧ ∀(d m n : ℕ),0< d → ∀(H : FramedCombination) (b : Fin m → Bool)
      (e : Fin n ↪ Fin m) (L : (Fin n → Fin d → ℝ) → ℝ), Measurable L → (∀v,0≤ L v) →
      Integrable (fun t => (L t)^2) (gaussianSample d n) → ∀(F R ν : ℝ),0≤ F → 0≤ R → 0≤ν →
      (∫t,(L t)^2 ∂gaussianSample d n) ≤ F^2 →
      (d:ℝ)*(4*(K/d)*ν)^2 ≤ R^4 →
      let V := fun v : Fin m → Fin d → ℝ => L (fun i => v (e i))*‖relativeSplitSeries H b e L ν v‖
      Integrable V (gaussianSample d m) ∧ (∫v,V v ∂gaussianSample d m) ≤ F*R := by
  obtain ⟨K,hK,h⟩ := exists_frozen_coefficient_radial_norm_moment_bound
  refine ⟨K,hK,?_⟩
  intro d m n hd H b e L hL hL0 hI F R ν hF hR hν hLM hN V
  let μ := gaussianSample d m
  let X := fun v : Fin m → Fin d → ℝ => fun i => v (e i)
  let A := relativeSplitCoefficient H b e L
  let Z := relativeSplitSeries H b e L ν
  have hZ : Measurable Z := measurable_relativeSplitSeries H b e hL ν
  have hmp := gaussianSample_select_measurePreserving (d:=d) e
  have hAI := h d m d hd b A (relativeSplitCoefficient_measurable H b e hL)
    (fun z i => (splitFreshInverseRootCoefficient_isSymm H _ b i).smul _)
    (fun z i hi => by simp only [A,relativeSplitCoefficient,frozenSplitCoefficient,
      splitFreshInverseRootCoefficient_eq_zero_of_passive _ _ _ _ hi,smul_zero])
    ν hν 2 (by decide)
  norm_num only [Nat.cast_ofNat,show 2*2=4 by decide] at hAI
  change Integrable (fun v => ‖Z v‖^4) μ ∧ (∫v,‖Z v‖^4 ∂μ) ≤ _ at hAI
  have hZ2 := integrable_norm_pow_of_le hZ.aestronglyMeasurable (by decide : 2≤4) hAI.1
  have hZ2M : (∫v,‖Z v‖^2 ∂μ) ≤ R^2 := by
    have ht := integral_mul_le_of_square_integral_le μ (f:=fun v => (1:ℝ)) (g:=fun v => ‖Z v‖^2)
      (A:=1) (B:=R^2) aestronglyMeasurable_const (hZ.norm.pow_const 2).aestronglyMeasurable
      (fun _ => zero_le_one) (fun _ => sq_nonneg _) (integrable_const _) (by
        simpa only [←pow_mul,show 2*2=4 by decide] using hAI.1) zero_le_one (sq_nonneg _)
      (by simp [μ]) (by simpa only [←pow_mul,show 2*2=4 by decide] using hAI.2.trans hN)
    simpa only [one_mul] using ht
  have hX : Measurable X := hmp.measurable
  have hLI : Integrable (fun v => (L (X v))^2) μ := hmp.integrable_comp_of_integrable hI
  have hLM' : (∫v,(L (X v))^2 ∂μ) ≤ F^2 := by
    have he := integral_map (μ:=μ) hX.aemeasurable (hL.pow_const 2).aestronglyMeasurable
    rw [hmp.map_eq] at he
    exact he ▸ hLM
  constructor
  · apply MemLp.integrable_mul (p:=2) (q:=2)
    · exact (memLp_two_iff_integrable_sq (hL.comp hX).aestronglyMeasurable).mpr hLI
    · exact (memLp_two_iff_integrable_sq hZ.norm.aestronglyMeasurable).mpr hZ2
  · exact integral_mul_le_of_square_integral_le μ (hL.comp hX).aestronglyMeasurable hZ.norm.aestronglyMeasurable
      (fun v => hL0 (X v)) (fun v => norm_nonneg _) hLI hZ2 hF hR hLM' hZ2M

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

/-! ## `radial_response` -/

section

/-! # The radial inverse response on the MP event

The variance gate is imposed on the scale-normalized receiver. On its
complement a scalar Gaussian moment bounds the complete signed series.
-/

open Matrix MeasureTheory Filter
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
open ProperRecursion RadialRowDecoupling MPInsertion.GaussianIBP CompressedLiftGram
  EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment OriginalEstimatesProof
  RadialGaussianStein FreshQuadraticGate
variable {d m n : ℕ}

private theorem scalar_series_bad (v : Fin m → Fin d → ℝ) (q w : Fin m → ℝ) {B J γ : ℝ}
    (hg : 1/4≤γ) (hg' : γ≤3/4) (hm : (m:ℝ)≤(d:ℝ)^2)
    (hG : QFBound (offdiagGram v-(1+γ) • (1:Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ)))
    (hJ : 0< J) (hB : 0≤ B) (hw : ∀i, |w i|≤ B)
    (hbad : ¬ QFBound (∑i,(q i • inverseCoordinateReceiver v i)^2) (40000*(d:ℝ)*J^2)) :
    ‖∑i,w i • (q i • inverseCoordinateReceiver v i)‖ ≤
      (200*B*d/J^127)*∑i,|q i|^128 := by
  have hq (i) : |q i|≤‖q‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm q i
  have hjq : J<‖q‖ := by
    by_contra! h
    exact hbad (weighted_inverseCoordinateReceiver_square_qfBound v q hg hg' hG hJ.le (fun i => (hq i).trans h))
  have hh := norm_sum_smul_inverseCoordinateReceiver_le v (fun i => w i*q i) hg hg' hm hG
    (mul_nonneg hB (norm_nonneg q)) (fun i => by rw [abs_mul]; exact mul_le_mul (hw i) (hq i) (abs_nonneg _) hB)
  simp only [smul_smul]
  apply hh.trans
  have hj : ‖q‖*J^127 ≤ ∑i,|q i|^128 := calc
    _ ≤ ‖q‖*‖q‖^127 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ.le hjq.le 127) (norm_nonneg q)
    _ = ‖q‖^128 := (pow_succ' _ _).symm
    _ ≤ _ := pi_norm_pow_le_sum_abs_pow q 128 (by decide)
  have hb := mul_le_mul_of_nonneg_left hj (show 0 ≤ 200*B*d by positivity)
  field_simp
  nlinarith only [hb]

noncomputable def activeTest (b : Fin m → Bool) (e : Fin n ↪ Fin m)
    (Y : (Fin n → Fin d → ℝ) → Mat d) (v : Fin m → Fin d → ℝ) (r : Fin m) : ℝ :=
  if b r then v r ⬝ᵥ (Y (fun i=>v (e i)) *ᵥ v r) else 0

/-- An integrable majorant for every relative Gaussian coefficient, valid
with an arbitrary measurable passive trace-free source. -/
theorem active_test_sum_bound (b : Fin m → Bool) (e : Fin n ↪ Fin m)
    (he : ∀i,b (e i)=false) (Y : (Fin n → Fin d → ℝ) → Mat d) (hY : Measurable Y)
    (hs : ∀v,(Y v).IsSymm) (ht : ∀v,(Y v).trace=0)
    (L : (Fin n → Fin d → ℝ) → ℝ) (hL : Measurable L) (hLp : ∀v,0< L v)
    (hF : ∀v,frobInner (Y v) (Y v) ≤ (L v)^2) (hI : Integrable (fun t => (L t)^2) (gaussianSample d n)) :
    let S := fun v : Fin m → Fin d → ℝ => let l := L (fun i => v (e i))
      ∑r,l^2*(|activeTest b e Y v r|/l)^128
    Integrable S (gaussianSample d m) ∧
      (∫v,S v ∂gaussianSample d m) ≤
        (m:ℝ)*(2*((514:ℝ)/d)^128 * ∫t,(L t)^2 ∂gaussianSample d n) := by
  intro S
  let f := fun r (v : Fin m → Fin d → ℝ) => let l := L (fun i => v (e i))
    l^2*(|activeTest b e Y v r|/l)^128
  let M := 2*((514:ℝ)/d)^128 * ∫t,(L t)^2 ∂gaussianSample d n
  have h (r) : Integrable (f r) (gaussianSample d m) ∧
      (∫v,f r v ∂gaussianSample d m) ≤ M := by
    cases hr : b r with
    | true =>
      have hne : r∉Set.range e := by
        rintro ⟨j,rfl⟩
        simp [he j] at hr
      simpa only [f,activeTest,hr,ite_true,M,Nat.cast_ofNat,show 2*64=128 by decide,
        show 8*(64:ℝ)+2=514 by norm_num] using selected_quadratic_relative_energy e r hne Y hY hs ht L hL hLp hF hI 64
    | false =>
      simp only [f,activeTest,hr,Bool.false_eq_true,ite_false,abs_zero,zero_div,zero_pow (by decide : 128≠0),mul_zero,integral_zero]
      exact ⟨integrable_const _,mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)⟩
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1),?_⟩
  change (∫v,∑r,f r v ∂gaussianSample d m) ≤ _
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact (Finset.sum_le_sum (fun r _ => (h r).2)).trans_eq (by simp [M])

/-- On the MP event the complete literal radial series is bounded by its
relative Stein term plus the selected Gaussian scalar majorant. -/
theorem relativeSplit_response_on_MP (H : FramedCombination) (b : Fin m → Bool)
    (e : Fin n ↪ Fin m) (he : ∀i,b (e i)=false)
    (L : (Fin n → Fin d → ℝ) → ℝ) (v : Fin m → Fin d → ℝ) (q : Fin m → ℝ)
    {B J γ : ℝ} (hJ : 0< J) (hB : 0≤ B) (hw : ∀i, |concreteRadialZeta d (v i)|≤ B)
    (hg : 1/4≤γ) (hg' : γ≤3/4) (hm : (m:ℝ)≤(d:ℝ)^2)
    (hG : QFBound (offdiagGram v-(1+γ) • (1:Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ)))
    (hC : ∀r,splitFreshInverseRootCoefficient H v b r=q r • inverseCoordinateReceiver v r)
    (hL : 1≤ L (fun i => v (e i))) :
    let l := L (fun i => v (e i))
    let ν := 40000*(d:ℝ)*J^2
    ‖∑r,concreteRadialZeta d (v r) • splitFreshInverseRootCoefficient H v b r‖ ≤
      l*‖relativeSplitSeries H b e L ν v‖ +
        (200*B*d/J^127)*∑r,l^2*(|q r|/l)^128 := by
  intro l ν
  let A := fun r => relativeSplitCoefficient H b e L (frozenRadialData b v) r
  let u := fun r => q r/l
  have hl : 0< l := zero_lt_one.trans_le hL
  have hA (r) : A r = u r • inverseCoordinateReceiver v r := by
    dsimp only [A,u]
    rw [relativeSplitCoefficient_actual _ _ _ he,hC,smul_smul]
    rw [div_eq_inv_mul]
  have hrow (r) : splitFreshInverseRootCoefficient H v b r=l • A r := by
    rw [hA,hC,smul_smul]
    congr 1
    dsimp [u]
    field_simp
  have hser : (∑r,concreteRadialZeta d (v r) • splitFreshInverseRootCoefficient H v b r) =
      l • concreteRadialMatrixSeries A v := by
    simp only [hrow,concreteRadialMatrixSeries,matrixSeries,Finset.smul_sum,smul_smul]
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_comm]
  rw [hser,norm_smul,Real.norm_eq_abs,abs_of_pos hl]
  by_cases hgood : QFBound (∑i,(A i)^2) ν
  · have hZ : relativeSplitSeries H b e L ν v=concreteRadialMatrixSeries A v := ite_eq_left hgood
    rw [hZ]
    exact le_add_of_nonneg_right (by positivity)
  · have hZ : relativeSplitSeries H b e L ν v=0 := ite_eq_right hgood
    rw [hZ,norm_zero,mul_zero,zero_add]
    have hh := scalar_series_bad v u _ hg hg' hm hG hJ hB hw (by simpa only [←hA] using hgood)
    change l*‖∑i,concreteRadialZeta d (v i) • A i‖ ≤ _
    simp_rw [hA]
    apply (mul_le_mul_of_nonneg_left hh hl.le).trans
    have hs : l * ∑i,|u i|^128 ≤ ∑r,l^2*(|q r|/l)^128 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      simp only [u,abs_div,abs_of_pos hl]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hL hl.le] : l≤ l^2)
        (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hs (show 0≤200*B*d/J^127 by positivity)]

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

/-! ## `radial_probability` -/

section

/-! # Probability bound for the signed sparse radial inverse response -/

open Matrix Filter MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
open ProperRecursion RadialRowDecoupling MPInsertion.GaussianIBP CompressedLiftGram
  OriginalEstimatesProof RadialGaussianStein FreshQuadraticGate VerticalTailVariance HorizontalSourceMoments

private noncomputable def passiveScale {d n : ℕ} (P : FramedCombination) (v : Fin n → Fin d → ℝ) : ℝ :=
  1+Real.sqrt (frobInner (evaluateFramed v P) (evaluateFramed v P))

private theorem passiveScale_measurable {d n : ℕ} (P : FramedCombination) :
    Measurable (passiveScale (d:=d) (n:=n) P) := by
  unfold passiveScale
  apply measurable_const.add
  apply Measurable.sqrt
  simp only [frobInner_eq_sum]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((evaluateFramed_measurable P).eval_matrix (i:=i) (j:=j)).mul
      ((evaluateFramed_measurable P).eval_matrix (i:=i) (j:=j))

private theorem passiveScale_budget {d n : ℕ} (P : FramedCombination) {M : ℝ}
    (hM : (∫v : Fin n → Fin d → ℝ,frobInner (evaluateFramed v P) (evaluateFramed v P)
      ∂gaussianSample d n) ≤ M) :
    Integrable (fun v => (passiveScale P v)^2) (gaussianSample d n) ∧
    (∫v : Fin n → Fin d → ℝ,(passiveScale P v)^2 ∂gaussianSample d n) ≤ 2+2*M := by
  let μ := gaussianSample d n
  let E := fun v : Fin n → Fin d → ℝ => frobInner (evaluateFramed v P) (evaluateFramed v P)
  have hi : Integrable E μ := by
    simpa only [pow_one] using VerticalLongFiniteCoefficients.frob_pow_integrable _ (evaluateFramed_isPolyFn P) 1
  have hp (v) : (passiveScale P v)^2 ≤ 2+2*E v := by
    change (1+Real.sqrt (E v))^2 ≤ _
    nlinarith only [sq_nonneg (Real.sqrt (E v)-1),Real.sq_sqrt (frobInner_self_nonneg (evaluateFramed v P))]
  have hI : Integrable (fun v => (2:ℝ)+2*E v) μ := (integrable_const _).add (hi.const_mul _)
  have hh := (hI.mono' ((passiveScale_measurable P).pow_const 2).aestronglyMeasurable
    (.of_forall fun v => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hp v))
  refine ⟨hh,(integral_mono hh hI hp).trans ?_⟩
  rw [integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,integral_const]
  have hprob : IsProbabilityMeasure μ := by unfold μ gaussianSample gaussianPoint; infer_instance
  simp only [probReal_univ,smul_eq_mul,one_mul]
  linarith

theorem exists_sparseRadial_inverse_failure_bound :
    ∃ K B : ℝ,0< K ∧ 0< B ∧ ∀(d m : ℕ),0< d → ∀(γ p J F R δ : ℝ),
      1/4≤γ → γ≤3/4 → (m:ℝ)≤(d:ℝ)^2 → 0< p → p<1 → 0< J → 0≤ F → 0≤ R → 0<δ →
      ∀ H : FramedCombination,
      let P := weightedSourceCombination (sparsePassiveWeight p d) H;
      (∀ n ≤ m, ∀v : Fin n → Fin d → ℝ,(evaluateFramed v P).IsSymm) →
      (∀ n ≤ m, 2+2*(∫v : Fin n → Fin d → ℝ,
        frobInner (evaluateFramed v P) (evaluateFramed v P) ∂gaussianSample d n) ≤ F^2) →
      (d:ℝ)*(4*(K/d)*(40000*d*J^2))^2 ≤ R^4 →
      gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000:ℝ)) ∧
        δ < ‖∑r : Fin m,concreteRadialZeta d (v r) • initialFreshInverseRootCoefficient H v r‖} ≤
        ENNReal.ofReal ((F*R+(200*B*d/J^127)*(m*(2*((514:ℝ)/d)^128*F^2)))/δ) := by
  obtain ⟨K,hK,hgood⟩ := exists_relativeSplit_good_bound
  obtain ⟨B,_,hB,_,hb⟩ := exists_concreteRadialStein_uniform_bounds
  refine ⟨K,B,hK,hB,?_⟩
  intro d m hd γ p J F R δ hg hg' hm hpp hpp' hJ hF hR hδ H P hs hE hν
  let μ := gaussianSample d m
  let C := sparseReceiverSource p (initialRootWeightedSource d H)
  let ν := 40000*(d:ℝ)*J^2
  let G := fun v : Fin m → Fin d → ℝ => QFBound (offdiagGram v-(1+γ) • (1:Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ))
  let M := F*R+(200*B*d/J^127)*(m*(2*((514:ℝ)/d)^128*F^2))
  let w := fun (v : Fin m → Fin d → ℝ) i => concreteRadialZeta d (v i)
  have perMask (b : Fin m → Bool) : ∃g : (Fin m → Fin d → ℝ) → ℝ, Integrable g μ ∧
      (∀v,0≤ g v) ∧ (∫v,g v ∂μ) ≤ M ∧
      ∀v,G v → ‖∑r,w v r • splitFreshInverseRootCoefficient C v b r‖ ≤ g v := by
    obtain ⟨n,e,he⟩ := exists_passiveSampleEmbedding b
    have hm' : n ≤ m := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
    have hpass (i) : b (e i)=false := (he _).mpr ⟨i,rfl⟩
    let L := passiveScale (d:=d) (n:=n) P
    let Y := fun t : Fin n → Fin d → ℝ => evaluateFramed t P
    have hL1 (t) : 1≤ L t := by dsimp [L,passiveScale]; linarith [Real.sqrt_nonneg (frobInner (Y t) (Y t))]
    have hLp (t) := zero_lt_one.trans_le (hL1 t)
    have hbud := passiveScale_budget (d:=d) (n:=n) P le_rfl
    have hLF : (∫t,(L t)^2 ∂gaussianSample d n) ≤ F^2 := hbud.2.trans (hE n hm')
    have hsq (t) : frobInner (Y t) (Y t) ≤ (L t)^2 := by
      change _ ≤ (1+Real.sqrt (frobInner (Y t) (Y t)))^2
      nlinarith only [Real.sq_sqrt (frobInner_self_nonneg (Y t)),Real.sqrt_nonneg (frobInner (Y t) (Y t))]
    have hrel := hgood d m n hd C b e L (passiveScale_measurable P) (fun t => (hLp t).le) hbud.1
      F R ν hF hR (by dsimp [ν]; positivity) hLF hν
    have hsum := active_test_sum_bound b e hpass Y (evaluateFramed_measurable _) (hs n hm')
      (fun v => VerticalMPCollision.evaluateFramed_trace_eq_zero v P) L (passiveScale_measurable P) hLp hsq hbud.1
    let V := fun v : Fin m → Fin d → ℝ => L (fun i => v (e i))*‖relativeSplitSeries C b e L ν v‖
    let S := fun v : Fin m → Fin d → ℝ => let l := L (fun i => v (e i))
      ∑r,l^2*(|activeTest b e Y v r|/l)^128
    let a := 200*B*d/J^127
    have ha : 0≤ a := by dsimp [a]; positivity
    refine ⟨fun v => V v+a*S v, hrel.1.add (hsum.1.const_mul a),?_,?_,?_⟩
    · intro v
      dsimp only [V,S]
      exact add_nonneg (mul_nonneg (hLp _).le (norm_nonneg _)) (mul_nonneg ha (Finset.sum_nonneg
        (fun r _ => mul_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg (abs_nonneg _) (hLp _).le) _))))
    · rw [integral_add hrel.1 (hsum.1.const_mul a),integral_const_mul]
      exact add_le_add hrel.2 (mul_le_mul_of_nonneg_left (hsum.2.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLF (by positivity)) (Nat.cast_nonneg m))) ha)
    · intro v hG
      apply relativeSplit_response_on_MP C b e hpass L v (activeTest b e Y v) hJ hB.le
        (fun i => (hb d (by omega) (v i)).1) hg hg' hm hG _ (hL1 _)
      intro r
      cases hr : b r with
      | true => simpa only [activeTest,hr,ite_true] using sparseReceiver_eq_passive p H e b he v r hr
      | false =>
        rw [splitFreshInverseRootCoefficient_eq_zero_of_passive _ _ _ _ hr]
        simp [activeTest,hr]
  choose g hI hpos hM hbound using perMask
  let U := fun v => ∑b : Fin m → Bool,maskMass p b*g b v
  have hp (b : Fin m → Bool) := maskMass_nonneg hpp.le hpp'.le b
  have hU : Integrable U μ := integrable_finsetSum _ (fun b _ => (hI b).const_mul _)
  have hUi : (∫v,U v ∂μ) ≤ M := by
    unfold U
    rw [integral_finsetSum _ (fun b _ => (hI b).const_mul _)]
    simp_rw [integral_const_mul]
    exact (Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hM b) (hp b))).trans_eq
      (by rw [←Finset.sum_mul]; exact (congrArg (·*M) (maskMass_sum (I:=Fin m) p)).trans (one_mul M))
  apply ((hU.div_const δ).measure_le_integral
    (.of_forall fun v => div_nonneg (Finset.sum_nonneg fun b _ => mul_nonneg (hp b) (hpos b v)) hδ.le)
    (fun v h => ?_)).trans
  · rw [integral_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hUi hδ.le)
  · apply (le_div_iff₀ hδ).mpr
    rw [one_mul]
    apply h.2.le.trans
    rw [initialFreshInverseRoot_sum_eq_sparse hpp hpp' H v]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro b _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp b)]
    exact mul_le_mul_of_nonneg_left (hbound b v h.1) (hp b)

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

/-! ## `radial_rate` -/

section

/-! # The polynomial rate for the actual centered-radius inverse response -/

open Matrix Filter MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
open ProperRecursion RadialRowDecoupling MPInsertion.GaussianIBP CompressedLiftGram
  OriginalEstimatesProof RadialGaussianStein FreshQuadraticGate VerticalTailVariance HorizontalSourceMoments
  EllipsoidFitting.Graph.RemainingScaffold.RadialMatrixMoment

/-- The actual signed centered-radius matrix, with its original inverse receiver.
The inequality uses squared passive Frobenius energy at all smaller row counts. -/
theorem exists_raw_sparseRadial_inverse_rate :
    ∃ C : ℝ,0< C ∧ ∀(d m : ℕ),0< d → ∀(γ p A δ : ℝ),
      1/4≤γ → γ≤3/4 → m ≤ d^2 → 0< p → p<1 → 1≤ A → 0<δ →
      ∀ H : FramedCombination,
      let P := weightedSourceCombination (sparsePassiveWeight p d) H;
      (∀ n ≤ m,∀v : Fin n → Fin d → ℝ,(evaluateFramed v P).IsSymm) →
      (∀ n ≤ m,2+2*(∫v : Fin n → Fin d → ℝ,
        frobInner (evaluateFramed v P) (evaluateFramed v P) ∂gaussianSample d n) ≤ A^2*d) →
      gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000:ℝ)) ∧
        δ < ‖∑r : Fin m,(sqRadius (v r)-1) • initialFreshInverseRootCoefficient H v r‖} ≤
        ENNReal.ofReal (C*A^2/((d:ℝ)^(1/8:ℝ)*δ)) + ENNReal.ofReal ((40:ℝ)^10/(d:ℝ)^3) := by
  obtain ⟨K,B,hK,hB,h⟩ := exists_sparseRadial_inverse_failure_bound
  let k := 160000*K+1
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = 400*B*(514:ℝ)^128 := ⟨_, rfl⟩
  have hk : 0< k := by dsimp [k]; positivity
  have hc : 0< c := by rw [hc_def]; positivity
  refine ⟨k+c,add_pos hk hc,?_⟩
  intro d m hd γ p A δ hg hg' hm hp hp' hA hδ H P hs hE
  let u := (d:ℝ)^(1/8:ℝ)
  have hdR : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hu : 0< u := by dsimp [u]; positivity
  have hu1 : 1≤ u := Real.one_le_rpow hd1 (by norm_num)
  have hu8 : u^8=(d:ℝ) := by
    dsimp [u]
    rw [←Real.rpow_mul_natCast hdR.le]
    norm_num
  let F := A*u^4
  let R := k/u^5
  let J := 1/u^7
  have hF : 0≤ F := mul_nonneg (by linarith) (pow_nonneg hu.le _)
  have hR : 0≤ R := div_nonneg hk.le (pow_nonneg hu.le _)
  have hJ : 0< J := by dsimp [J]; positivity
  have hM : (m:ℝ)≤(d:ℝ)^2 := by exact_mod_cast hm
  have hFsq : F^2=A^2*d := by dsimp [F]; rw [mul_pow,←pow_mul,show 4*2=8 by decide,hu8]
  have hν : (d:ℝ)*(4*(K/d)*(40000*d*J^2))^2 ≤ R^4 := by
    dsimp only [J,R]
    rw [←hu8]
    have hh : (160000*K)^2 ≤ k^4 := by
      have hk' : 1≤ k := by dsimp [k]; linarith
      exact (pow_le_pow_left₀ (by positivity) (by dsimp [k]; linarith : 160000*K≤ k) 2).trans
        (pow_le_pow_right₀ hk' (by decide))
    calc
      _ = (160000*K)^2/u^20 := by field_simp; ring
      _ ≤ k^4/u^20 := div_le_div_of_nonneg_right hh (by positivity)
      _ = _ := by ring
  have hprob := h d m hd γ p J F R δ hg hg' hM hp hp' hJ hF hR hδ H hs
    (fun n hn => (hE n hn).trans_eq hFsq.symm) hν
  have hrate : (F*R+(200*B*d/J^127)*(m*(2*((514:ℝ)/d)^128*F^2)))/δ ≤
      (k+c)*A^2/(u*δ) := by
    have hg0 : F*R ≤ k*A^2/u := calc
      _ = k*A/u := by dsimp [F,R]; field_simp
      _ ≤ _ := by gcongr; nlinarith only [mul_le_mul_of_nonneg_left hA (by linarith : 0≤ A)]
    have hbad : (200*B*d/J^127)*(m*(2*((514:ℝ)/d)^128*F^2)) ≤ c*A^2/u := calc
      _ ≤ (200*B*d/J^127)*((d:ℝ)^2*(2*((514:ℝ)/d)^128*F^2)) := by gcongr
      _ = c*A^2/u^103 := by dsimp only [F,J]; rw [hc_def, ←hu8]; field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hc.le (sq_nonneg A)) hu
        (by simpa only [pow_one] using pow_le_pow_right₀ hu1 (by decide : 1≤103))
    exact (div_le_div_of_nonneg_right (add_le_add hg0 hbad) hδ.le).trans_eq (by ring)
  let μ := gaussianSample d m
  let G := fun v : Fin m → Fin d → ℝ => QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
    (2*Real.sqrt γ*(1001/1000:ℝ))
  let U := fun v : Fin m → Fin d → ℝ => ∑r, (sqRadius (v r)-1) • initialFreshInverseRootCoefficient H v r
  let Z := fun v : Fin m → Fin d → ℝ => ∑r,concreteRadialZeta d (v r) • initialFreshInverseRootCoefficient H v r
  have hs' : {v | G v ∧ δ<‖U v‖} ⊆ {v | G v ∧ δ<‖Z v‖} ∪ {v | ∃i,sqRadius (v i)∉Set.Icc (1/2:ℝ) 2} := by
    intro v hv
    by_cases hbad : ∃i,sqRadius (v i)∉Set.Icc (1/2:ℝ) 2
    · exact Or.inr hbad
    · refine Or.inl ⟨hv.1,?_⟩
      have hz : Z v=U v := by
        apply Finset.sum_congr rfl
        intro i _
        rw [concreteRadialZeta_eq_centered d (not_exists_not.mp hbad i)]
      exact hz.symm ▸ hv.2
  exact ((measure_mono hs').trans (measure_union_le _ _)).trans
    (add_le_add (hprob.trans (ENNReal.ofReal_le_ofReal hrate)) (gaussianSample_annulus_failure_le_cubic hd hm))

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

/-! ## `radial_source` -/

section

/-! # The radial inverse bound for the full signed vertically stemmed witness -/

open Matrix Filter MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer
open Quantitative ProperRecursion RadialRowDecoupling MPInsertion.GaussianIBP CompressedLiftGram
  OriginalEstimatesProof RadialGaussianStein FreshQuadraticGate VerticalTailVariance HorizontalSourceMoments
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied
variable {d m : ℕ}

theorem sparsePassive_symm (H : FramedCombination) (hH : H∈horizontalSpace)
    (p : ℝ) (t : Option ℕ) (v : Fin m → Fin d → ℝ) :
    (evaluateFramed v (weightedSourceCombination (sparsePassiveWeight p d) (sourceMap H t))).IsSymm := by
  rw [evaluate_weightedSourceCombination]
  cases t with
  | none =>
    rw [sourceMap_none]
    apply weightedHorizontalEvaluation_isSymm _ _ _ _ hH
    intro τ σ e
    have he := Fintype.card_congr e.square
    simp only [Fintype.card_fin] at he
    change τ.squares=σ.squares at he
    simp only [sparsePassiveWeight,initialRootExclusionWeight_transposeIso d τ σ e,he]
  | some n =>
    unfold weightedHorizontalEvaluation sourceMap
    rw [Finsupp.linearCombination_mapDomain]
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,sourceShape,Function.comp_def]
    change (∑τ∈H.support,H τ • (sparsePassiveWeight p d (FramedShape.stem n τ.wrap) •
      (FramedShape.stem n τ.wrap).toShape.matrix v)).IsSymm
    show (∑τ∈H.support,_)ᵀ = _
    rw [Matrix.transpose_sum]
    apply Finset.sum_congr rfl
    intro τ _
    simp only [Matrix.transpose_smul]
    rw [(BipartiteShape.matrix_isSymm _ ((FramedShape.stem n τ.wrap).transposeIso
      (FramedShape.stem_boundarySymmetric n (FramedShape.wrap_boundarySymmetric τ))) v).eq]

/-- Dimension-explicit bound for the whole true radial leading sum, at
every recurrent stem depth, under exactly the ordered squared mass bound. -/
theorem exists_root_radial_source_rate :
    ∃C : ℝ,0< C ∧ ∀(d m D S : ℕ),0< d → ∀(γ B δ : ℝ),1/4≤γ → γ≤3/4 →
      (m:ℝ)/(d:ℝ)^2 ≤ γ/2 → m ≤ d^2 → 0<δ → ∀f : DerivationTree →₀ ℝ,
      (∀t∈f.support,Cactus.Proper t) → (∀t∈f.support,t.cost≤ S) → orderedMass γ f≤1 →
      ∀b : ℕ → ℝ, (∀j,|b j|≤ B) → ∀t : Option ℕ,
      let H := sourceMap (properHorizontalPolynomial b D f) t
      let N := D*S+sourceDepthCost t
      let A := 2+16*((D:ℝ)+1)*B*((N:ℝ)+1)
      gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000:ℝ)) ∧
        δ < ‖∑r : Fin m,(sqRadius (v r)-1) • initialFreshInverseRootCoefficient H v r‖} ≤
        ENNReal.ofReal (C*A^2/((d:ℝ)^(1/8:ℝ)*δ)) + ENNReal.ofReal ((40:ℝ)^10/(d:ℝ)^3) := by
  obtain ⟨C,hC,hh⟩ := exists_raw_sparseRadial_inverse_rate
  refine ⟨C,hC,?_⟩
  intro d m D S hd γ B δ hg hg' hcal hm hδ f hf hs hmass b hb t H N A
  have hγ : 0≤γ := by linarith
  have hγ' : γ≤1 := by linarith
  have hB : 0≤ B := (abs_nonneg _).trans (hb 0)
  let u := 8*((D:ℝ)+1)*B*((N:ℝ)+1)
  have hu : 0≤ u := by dsimp only [u]; positivity
  have hA : A=2+2*u := by dsimp only [A,u]; ring
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  obtain ⟨hp,hp'⟩ := sparseRootRate_bounds N
  refine hh d m hd γ (sparseRootRate N) A δ hg hg' hm hp hp' (by rw [hA]; linarith) hδ H
    (fun n _ v => sparsePassive_symm _ (properHorizontalPolynomial_mem_horizontalSpace _ _ _ hf) _ _ v) ?_
  intro n hn
  have hcn := (div_le_div_of_nonneg_right (by exact_mod_cast hn : (n:ℝ) ≤ m) (sq_nonneg (d:ℝ))).trans hcal
  have h := sparsePassive_source_energy (D:=D) hd hγ hγ' hcn f hf hs hmass b hb t
  calc
    _ ≤ 2+2*(2*((D:ℝ)+1)^2*B^2*d*(8*((N:ℝ)+1))^2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left h (by norm_num)) _
    _ = 2+4*u^2*d := by dsimp only [u]; ring
    _ ≤ A^2*d := by rw [hA]; nlinarith only [mul_nonneg hu (Nat.cast_nonneg (α:=ℝ) d),hd1]

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end
