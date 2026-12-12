import graph.polynomial.vertical.column_influence
import proof.polynomial.vertical.feedback
import graph.polynomial.vertical.diagonal

/-!
# Response

This module collects the following parts, each in its own section:

- `fluctuations`: Simultaneous self-normalized fluctuations of the deleted-inverse column pin
- `pins`: Removing the independent part of every physical-column pin
- `response`: The diagonal receiver from restoring one physical column
-/

/-! ## `fluctuations` -/

section

/-! # Simultaneous self-normalized fluctuations of the deleted-inverse column pin -/

open Filter Topology Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph PhysicalColumnLeverage ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport

/-- Every physical column simultaneously, on the actual Gaussian sample and with
its actual deleted inverse. The conditional squared response energy supplies
the normalization. -/
theorem deleted_conditional_pin_good {M : ℕ → ℕ} (H : ℕ → FramedCombination)
    (hH : ∀ᶠ d : ℕ in atTop,∀τ∈(H d).support,τ.RegularColumns) :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) => ∀i,
      let Z := erasePhysicalPair v i i
      |deletedConditionalPinFluctuation (H d) Z i (fun r => v r i)| ≤
        (d:ℝ)^(-(7/10):ℝ)*Real.sqrt (1+deletedConditionalEnergy (H d) Z i)) := by
  let C : ℝ := 8*256^4*4096^2
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/5)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  apply feedback_good_of_rate (by simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
  filter_upwards [eventually_ge_atTop (1:ℕ),hH] with d hd hh
  have hx : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have h := deleted_pin_fluctuations_failure (m:=M d) hd (H d) hh (ρ:=(d:ℝ)^(-(7/10):ℝ)) (Real.rpow_pos_of_pos hx _)
  refine (measure_mono (fun v hv => ?_)).trans (h.trans_eq ?_)
  · push Not at hv
    obtain ⟨i,hi⟩ := hv
    exact ⟨i,lt_of_not_ge hi⟩
  · congr 1
    change (d:ℝ)*(C*(d:ℝ)⁻¹^4/((d:ℝ)^(-(7/10):ℝ))^4)=C*(d:ℝ)^(-(1/5):ℝ)
    have h1 : ((d:ℝ)^(-(7/10):ℝ))^4=(d:ℝ)^(-(14/5):ℝ) := by
      rw [←Real.rpow_mul_natCast hx.le];norm_num
    have h4 : (d:ℝ)⁻¹^4=(d:ℝ)^(-4:ℝ) := by rw [Real.rpow_neg hx.le,Real.rpow_ofNat,inv_pow]
    rw [h1,h4,div_eq_mul_inv,←Real.rpow_neg hx.le,neg_neg]
    calc _=C*((d:ℝ)^((1:ℝ))*(d:ℝ)^(-4:ℝ)*(d:ℝ)^(14/5:ℝ)) := by rw [Real.rpow_one];ring
         _=_ := by rw [←Real.rpow_add hx,←Real.rpow_add hx];norm_num

theorem horizontal_deleted_conditional_pin_good {M : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (hc : ∀ᶠ d : ℕ in atTop,c d 1=0) :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) => ∀i,
      let Z := erasePhysicalPair v i i
      |deletedConditionalPinFluctuation (horizontalSource c d) Z i (fun r => v r i)| ≤
        (d:ℝ)^(-(7/10):ℝ)*Real.sqrt (1+deletedConditionalEnergy (horizontalSource c d) Z i)) := by
  apply deleted_conditional_pin_good
  filter_upwards [hc] with d h τ hτ
  apply InitialRootedWick.horizontal_source_regularColumns
  apply horizontalSpace_support _ τ hτ
  exact properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h)

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `pins` -/

section

/-! # Removing the independent part of every physical-column pin -/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CompressedLiftGram GramRankOne PolynomialDiagonal

local notation "K" => polynomialDegree

noncomputable def directSourceWeight {d m : ℕ} (H : FramedCombination) (p : ℝ[X])
    (v : Fin m → Fin d → ℝ) := aeval (offdiagGram v) p *ᵥ constraintMap v (evaluateFramed v H)

theorem directWeight_measurable {d m : ℕ} (H : FramedCombination) (p : ℝ[X]) :
    Measurable (directSourceWeight (d:=d) (m:=m) H p) := by
  apply Measurable.of_eval
  intro r
  apply Continuous.measurable
  apply IsPolyFn.continuous
  simp only [directSourceWeight,Matrix.mulVec,dotProduct,constraintMap_apply]
  apply IsPolyFn.sum
  intro j _
  apply (offdiagGram_polynomial_isPolyFn p r j).mul
  apply IsPolyFn.sum
  intro a _
  apply (IsPolyFn.coord j a).mul
  exact IsPolyFn.sum _ fun b _ => (evaluateFramed_isPolyFn H a b).mul (IsPolyFn.coord j b)

noncomputable def erasedSourcePin {d m : ℕ} (H : FramedCombination) (p : ℝ[X])
    (v : Fin m → Fin d → ℝ) := erasedPin (directSourceWeight H p) (202*(Real.sqrt d*(K d:ℝ)^2)) v

private theorem all_erasedPin_tail {d m : ℕ} (W : (Fin m → Fin d → ℝ) → Fin m → ℝ) (hW : Measurable W)
    {U R : ℝ} (hR : 0< R) : gaussianSample d m {v | ¬∀i,|erasedPin W U v i|≤ R} ≤
    ENNReal.ofReal ((d:ℝ)*(16^8*((d:ℝ)⁻¹)^8*U^8/R^8)) := by
  let E := fun i : Fin d => {v | R < |erasedPin W U v i|}
  have hh := measure_iUnion_le (μ:=gaussianSample d m) E
  rw [tsum_fintype] at hh
  have hsub : {v | ¬∀i,|erasedPin W U v i|≤ R} ⊆ ⋃i,E i := by
    intro v h
    apply Set.mem_iUnion.mpr
    by_contra! hn
    exact h fun i => le_of_not_gt (hn i)
  apply (measure_mono hsub).trans (hh.trans ?_)
  calc
    _ ≤ ∑_i : Fin d, ENNReal.ofReal (16^8*((d:ℝ)⁻¹)^8*U^8/R^8) := Finset.sum_le_sum fun i _ => erasedPin_tail W hW hR i
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

/-- All independent erased columns are controlled simultaneously for any
measurable family of capped weights. -/
theorem erased_weight_pin_probability {m : ℕ → ℕ}
    (W : (d : ℕ) → (Fin (m d) → Fin d → ℝ) → Fin (m d) → ℝ) (hW : ∀d,Measurable (W d)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∀i,|erasedPin (W d) (202*(Real.sqrt d*(K d:ℝ)^2)) v i|≤(d:ℝ)^(-(1/4):ℝ)) := by
  let C : ℝ := 16^8*202^8
  have hlim := (polynomialDegree.pow_div_dimension 16 (t:=1) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  simp only [Real.rpow_one] at hlim
  have hh := ENNReal.tendsto_ofReal (hlim.const_mul C)
  simp only [mul_zero,ENNReal.ofReal_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh (.of_forall fun _ => zero_le)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  let r := (d:ℝ)^(-(1/4):ℝ)
  have hr : 0< r := Real.rpow_pos_of_pos hd0 _
  have hr8 : r^8=((d:ℝ)⁻¹)^2 := by
    dsimp only [r]
    rw [←Real.rpow_mul_natCast hd0.le,show (-(1/4):ℝ)*(8:ℕ)= -2 by norm_num,
      Real.rpow_neg hd0.le,Real.rpow_ofNat,inv_pow]
  have hs : (Real.sqrt d)^8=(d:ℝ)^4 := by rw [show (8:ℕ)=2*4 by decide,pow_mul,Real.sq_sqrt hd0.le]
  apply (all_erasedPin_tail (W d) (hW d) hr).trans_eq
  congr 1
  dsimp only [Function.comp_apply,C]
  rw [hr8,mul_pow,mul_pow,hs]
  field_simp

/-- The statement applies to the complete retained witness and its actual MP polynomial. -/
theorem erased_source_pin_probability {m : ℕ → ℕ} (H : ℕ → FramedCombination) (p : ℕ → ℝ[X]) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => ∀i,|erasedSourcePin (H d) (p d) v i|≤(d:ℝ)^(-(1/4):ℝ)) :=
  erased_weight_pin_probability (fun d => directSourceWeight (H d) (p d)) (fun _ => directWeight_measurable _ _)

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `response` -/

section

/-! # The diagonal receiver from restoring one physical column -/

open Matrix Polynomial Filter Topology MeasureTheory Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CompressedLiftGram GramRankOne PolynomialDiagonal
local notation "K" => polynomialDegree

noncomputable def centerPin {d : ℕ} (y : Fin d → ℝ) : Fin d → ℝ := fun i => y i-(∑j,y j)/(d:ℝ)

theorem centerPin_sub {d : ℕ} (x y : Fin d → ℝ) : centerPin (x-y)=centerPin x-centerPin y := by
  ext i
  simp only [centerPin,Pi.sub_apply,Finset.sum_sub_distrib,sub_div];abel

theorem actual_coordinates_centered_pins {d m : ℕ} (hd : 0< d) (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    (traceFreeDiagonalCoordinates v)ᵀ *ᵥ w=centerPin (fun i => columnPin d w (fun t => v t i)) := by
  let L := fun r i => centeredSquareCoordinate v (r,i)
  have hL (i : Fin d) : columnPin d w (fun r => v r i)=∑r,L r i*w r := by
    simp only [columnPin_eq,L,centeredSquareCoordinate,one_div]
  ext i
  calc
    _ = ∑r,(L r i-(d:ℝ)⁻¹*∑j,L r j)*w r := by
      simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,traceFreeDiagonalCoordinates,L,
        traceFreeDiagonalCoordinate_eq_centered_square_sub_mean (by omega : d≠0)]
    _ = ∑r,L r i*w r - (d:ℝ)⁻¹*(∑j,∑r,L r j*w r) := by
      rw [Finset.sum_comm (f:=fun j r=>L r j*w r),Finset.mul_sum,←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by rw [←Finset.sum_mul];ring
    _ = _ := by simp only [centerPin,hL,div_eq_mul_inv];ring

noncomputable def diagonalFilter {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ) (p : ℝ[X]) (x : Fin d → ℝ) : Fin d → ℝ :=
  (1-γ) • x - (1-γ)^2 • (centeredPolynomialKernel v γ p *ᵥ x)

theorem diagonalFilter_sub {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ) (p : ℝ[X]) (x y : Fin d → ℝ) :
    diagonalFilter v γ p (x-y)=diagonalFilter v γ p x-diagonalFilter v γ p y := by
  simp only [diagonalFilter,Matrix.mulVec_sub,smul_sub];abel

/-- Each physical column tests only the change in sample weights after its reinsertion. -/
noncomputable def restoredTrialDiagonal {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) : Mat d :=
  let p := verticalDiagonalPolynomial (d:=d) γ
  let W := directSourceWeight H p
  let U := 202*(Real.sqrt d*(K d:ℝ)^2)
  diagonal (diagonalFilter v γ p (centerPin (fun i =>
    columnPin d (W v-erasedColumnWeight W U v i) (fun r => v r i))))

private theorem response_sub_restored {d m : ℕ} (hd : 0< d) (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) :
    let p := verticalDiagonalPolynomial (d:=d) γ
    diagonal (trialCoordinates v γ p (directSourceWeight H p v))-restoredTrialDiagonal v γ H=
      diagonal (diagonalFilter v γ p (centerPin (erasedSourcePin H p v))) := by
  intro p
  let W := directSourceWeight (d:=d) (m:=m) H p
  let z := fun i => columnPin d (W v) (fun r => v r i)
  let e := erasedSourcePin H p v
  have he : (fun i => columnPin d (W v-erasedColumnWeight W (202*(Real.sqrt d*(K d:ℝ)^2)) v i) (fun r => v r i))=z-e := by
    ext i
    simp only [z,e,erasedSourcePin,erasedPin,columnPin_eq,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,W]
  change diagonal (diagonalFilter v γ p ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ W v)) - _ = _
  rw [actual_coordinates_centered_pins hd]
  change diagonal (diagonalFilter v γ p (centerPin z)) -
    diagonal (diagonalFilter v γ p (centerPin (fun i => columnPin d
      (W v-erasedColumnWeight W (202*(Real.sqrt d*(K d:ℝ)^2)) v i) (fun r => v r i)))) = _
  rw [he,centerPin_sub,diagonalFilter_sub,Matrix.diagonal_sub]
  simp only [Pi.sub_apply,sub_sub_cancel,e]

theorem filter_pin_power_bound {d m : ℕ} (hd : 1≤ d) (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : 0≤γ) (hu : γ≤1) (p : ℝ[X]) (s : ℝ) (y : Fin d → ℝ) (hy : ∀i,|y i|≤(d:ℝ)^(-s))
    (hD : ‖centeredPolynomialKernel v γ p‖ ≤ (d:ℝ)^(-1/3:ℝ)) :
    QFBound (diagonal (diagonalFilter v γ p (centerPin y))) (4*(d:ℝ)^(1/6-s)) := by
  let R := (d:ℝ)^(-s)
  have hd' : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ)< d := zero_lt_one.trans_le hd'
  have hR := Real.rpow_nonneg hd0.le (-s)
  have hmean : |(∑j,y j)/(d:ℝ)| ≤ R := by
    rw [abs_div,abs_of_nonneg hd0.le,div_le_iff₀ hd0]
    apply (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun i _ => hy i)).trans_eq ?_)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,R,mul_comm]
  have hcent (i : Fin d) : |centerPin y i|≤2*R := (abs_sub _ _).trans ((add_le_add (hy i) hmean).trans_eq (by ring))
  have he : euclidean (centerPin y)≤ Real.sqrt d*(2*R) := by
    apply (sq_le_sq₀ (euclidean_nonneg _) (by positivity)).mp
    simp only [euclidean_sq,mul_pow,Real.sq_sqrt hd0.le,dotProduct,←sq]
    calc
      _ ≤ ∑ _i : Fin d,(2*R)^2 := Finset.sum_le_sum fun i _ => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcent i) 2
      _ = _ := by simp [mul_pow]
  have hproj := (euclidean_mulVec (centeredPolynomialKernel v γ p) (centerPin y)).trans
    (mul_le_mul hD he (euclidean_nonneg _) (Real.rpow_nonneg hd0.le _))
  have hid : (d:ℝ)^(-1/3:ℝ)*(Real.sqrt d*(2*R))=2*(d:ℝ)^(1/6-s) := by
    rw [Real.sqrt_eq_rpow]
    dsimp only [R]
    calc
      _ = 2*(((d:ℝ)^(-1/3:ℝ)*(d:ℝ)^(1/2:ℝ))*(d:ℝ)^(-s)) := by ring
      _ = _ := by rw [←Real.rpow_add hd0,←Real.rpow_add hd0];congr 1;ring_nf
  have hrle : R≤(d:ℝ)^(1/6-s) := Real.rpow_le_rpow_of_exponent_le hd' (by linarith)
  have h0 : 0≤1-γ := by linarith
  have h1 : 1-γ≤1 := by linarith
  apply diagonal_qf_of_coords
  intro i
  apply (abs_sub _ _).trans
  change |(1-γ)*centerPin y i|+|(1-γ)^2*((centeredPolynomialKernel v γ p *ᵥ centerPin y) i)|≤_
  simp only [abs_mul,abs_of_nonneg h0,abs_of_nonneg (sq_nonneg (1-γ))]
  have h₁ := mul_le_mul h1 ((hcent i).trans (mul_le_mul_of_nonneg_left hrle (by norm_num : (0:ℝ)≤2))) (abs_nonneg _) zero_le_one
  have h₂ := mul_le_mul (pow_le_one₀ h0 h1 (n:=2)) ((abs_coord_le_euclidean _ i).trans (hproj.trans_eq hid)) (abs_nonneg _) zero_le_one
  linarith only [h₁,h₂]

theorem filter_erased_bound {d m : ℕ} (hd : 1≤ d) (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : 0≤γ) (hu : γ≤1) (p : ℝ[X]) (y : Fin d → ℝ) (hy : ∀i,|y i|≤(d:ℝ)^(-(1/4):ℝ))
    (hD : ‖centeredPolynomialKernel v γ p‖ ≤ (d:ℝ)^(-1/3:ℝ)) :
    QFBound (diagonal (diagonalFilter v γ p (centerPin y))) (4*(d:ℝ)^(-(1/12):ℝ)) := by
  simpa only [show (1/6-(1/4):ℝ) = -(1/12) by norm_num] using
    filter_pin_power_bound hd v hγ hu p (1/4) y hy hD

/-- Both diagonal Schur terms of the actual witness may use the restored-column
weight difference at the cost of a vanishing radius. -/
theorem trial_diagonal_sub_restored_probability {m : ℕ → ℕ} (H : ℕ → FramedCombination)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let p := verticalDiagonalPolynomial (d:=d) γ
      QFBound (diagonal (trialCoordinates v γ p (directSourceWeight (H d) p v))-restoredTrialDiagonal v γ (H d))
        (4*(d:ℝ)^(-(1/12):ℝ))) := by
  let p := fun d => verticalDiagonalPolynomial (d:=d) (aspect d (m d))
  apply ((erased_source_pin_probability (m:=m) H p).and (feedback_centered_kernel_gate ha)).mono
  filter_upwards [ha.aspect_range,eventually_ge_atTop (1:ℕ)] with d hg hd v h
  dsimp only
  rw [response_sub_restored hd]
  exact filter_erased_bound hd v (by linarith only [hg.1]) (by linarith only [hg.2]) _ _ h.1 h.2

theorem restored_diagonal_radius_small : (fun d : ℕ => 4*(d:ℝ)^(-(1/12):ℝ)) =o[atTop] inverseDegreeCube K := by
  convert (polynomialDegree.pow_div_dimension 0 (t:=1/12) (by norm_num)).const_mul_left (4:ℝ) using 1
  ext d
  simp [Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv]

end EllipsoidFitting.Quantitative.polynomialWitness

end
