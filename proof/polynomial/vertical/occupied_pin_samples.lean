import proof.polynomial.vertical.derivative
import proof.polynomial.vertical.fresh.pin
import proof.polynomial.vertical.raw
import proof.polynomial.vertical.measured_stem_pins
import proof.polynomial.vertical.vector_transport
import proof.polynomial.vertical.radial_pin

/-!
# Occupied pin samples

This module collects the following parts, each in its own section:

- `stem_gradient_samples`: Uniform normal and creation-coordinate bounds at each calibrated stem
- `measured_stem_probability`: The physical centered-square measurement of every unpropagated proper stem
- `occupied_pin_samples`: Uniform physical-column bounds for signed unpropagated stems
-/

/-! ## `stem_gradient_samples` -/

section

/-! # Uniform normal and creation-coordinate bounds at each calibrated stem -/
open Matrix Filter Topology MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof FreshBoundaryCovariance
  VerticalLongNormalOccupied VerticalLongFiniteCoefficients RemainingScaffold.VerticalLong.SingleHitDefect RemainingScaffold.VerticalLong.DoubleHit
local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

theorem stem_gradient_good {m : ℕ→ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d=>aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) => ∀j≤ T d+1,
      ∑r,(stemGradient (horizontalSource c d) (boundarySourceDepth j) v r)^2≤(d:ℝ)^(1/3:ℝ)) := by
  let C : ℝ := 45*(polynomialSizeCutoff+1)+10
  let A := 256*C^2*(4*C+5)^2*15^2*5^2
  have hlim := (polynomialDegree.pow_div_dimension 11 (t:=1/3) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have he := ENNReal.tendsto_ofReal (hlim.const_mul (3*A))
  simp only [mul_zero,ENNReal.ofReal_zero] at he
  apply feedback_good_of_rate he
  filter_upwards [ha.aspect_range,hc,hv,polynomialDegree.tendsto_degree.eventually_ge_atTop 1,
    PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),eventually_ge_atTop (1:ℕ)] with d hg hc hv hk hcap hd
  let k : ℝ := K d
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let V := 3*(D*S)+1
  let L := T d
  let f := retained (c d) (K d) D S
  let H := horizontalSource c d
  let γ := aspect d (m d)
  let E (j : Fin (L+2)) (v : Fin (m d)→ Fin d→ℝ) := ∑r,(stemGradient H (boundarySourceDepth j.val) v r)^2
  let μ := gaussianSample d (m d)
  let R := (d:ℝ)^(1/3:ℝ)
  have hk1 : 1≤ k := Nat.one_le_cast.mpr hk
  have hR : 0< R := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _
  obtain ⟨hD,hL,hV,_,hW,_⟩ := coordinate_witness_dimensions hk hcap.2.2
  change (D:ℝ)+1≤15*k at hD
  change (L:ℝ)+1≤2*k at hL
  change (V:ℝ)+1≤ C*k^2 at hV
  change 4*(V+L+2:ℝ)+5≤(4*C+5)*k^2 at hW
  rw [retained_leadingVariance_eq _ _ _ _ hc] at hv
  have hcal : (m d:ℝ)/(d:ℝ)^2≤γ/2 := by dsimp [γ,aspect];apply le_of_eq;ring
  have hI (j : Fin (L+2)) : Integrable (E j) μ := stemGradient_integrable _ _
  have hE (j : Fin (L+2)) : (∫v,E j v ∂μ)≤ A*k^10 := by
    let t := boundarySourceDepth j.val
    have he : sourceDepthCost t=j.val := by dsimp only [t];cases j.val <;> rfl
    have h := stem_gradient_energy (D:=D) hd (le_trans (by norm_num) hg.1) (hg.2.trans (by norm_num)) hcal f
      (retained_support_proper _ _ _ _ hc) (retained_support_cost _ _ _ _) hv (activationCoefficients (K d)) (activationCoefficients_abs_le _) t
    have hu : 4*(V+sourceDepthCost t:ℝ)+1≤(4*C+5)*k^2 := by
      have hj : (j.val:ℝ)≤(L:ℝ)+1 := by exact_mod_cast (show j.val≤ L+1 by omega)
      rw [he];linarith only [hj,hW]
    apply h.trans
    calc _ ≤ 256*(C*k^2)^2*((4*C+5)*k^2)^2*(15*k)^2*5^2 := by gcongr
         _ = _ := by dsimp only [A];ring
  let Z (v : Fin (m d)→ Fin d→ℝ) := ∑j,E j v
  have hi : Integrable Z μ := integrable_finsetSum _ (fun j _=>hI j)
  have hsum : (∫v,Z v ∂μ)≤3*k*(A*k^10) := by
    rw [show (∫v,Z v ∂μ)=_ from integral_finsetSum _ (fun j _=>hI j)]
    apply (Finset.sum_le_sum (fun j _=>hE j)).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (by linarith only [hL,hk1]) (by dsimp only [A,C];positivity)
  apply ((hi.div_const R).measure_le_integral (.of_forall fun v => div_nonneg
    (Finset.sum_nonneg fun j _=>Finset.sum_nonneg fun _ _=>sq_nonneg _) hR.le) ?_).trans
  · rw [integral_div]
    exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right hsum hR.le).trans_eq (by dsimp only [R];ring))
  · intro v h
    apply (one_le_div hR).mpr
    by_contra! hh
    apply h
    intro j hj
    let i : Fin (L+2) := ⟨j,by change j≤ L+1 at hj;omega⟩
    exact (Finset.single_le_sum (f:=fun j=>E j v) (fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _) (Finset.mem_univ i)).trans hh.le

theorem stem_normal_good {m : ℕ→ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d=>aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) => ∀j≤ T d+1,
      let n := normalSourceLinear v (boundarySourceDepth j) (horizontalSource c d)
      n ⬝ᵥ n≤(d:ℝ)^(1/3:ℝ)) := by
  apply (raw_input_good c ha hc hv).mono
  exact .of_forall fun d v h j hj => by
    let i : Fin (T d+1+1) := ⟨j,by omega⟩
    let H := horizontalSource c d
    let γ := aspect d (m d)
    have he : normalSourceLinear v (boundarySourceDepth j) H=normalComponent H v (T d+1) i := by
      cases j <;> simp [normalComponent,i,boundarySourceDepth]
    dsimp only
    rw [he]
    apply le_trans (b:=rawInputEntry H v γ (T d+1) i) _ (h i)
    unfold rawInputEntry
    linarith only [frobInner_self_nonneg (finiteCoefficientComponent H v γ (T d+1) i),frobInner_self_nonneg (centeredComponent H v (T d+1) i),
      frobInner_self_nonneg (RemainingScaffold.VerticalLong.SingleHitDefect.principalCreatedSource H v i),frobInner_self_nonneg
        (RemainingScaffold.VerticalLong.SingleHitDefect.centeredDefectSource H v i)]

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `measured_stem_probability` -/

section

/-! # The physical centered-square measurement of every unpropagated proper stem -/
open Matrix Filter Topology MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof FreshBoundaryCovariance
  VerticalLongNormalOccupied VerticalLongFiniteCoefficients RemainingScaffold.FreshQuadraticGate
  CompressedLiftGram GramRankOne MPInverse
local notation "K" => polynomialDegree
local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

private theorem sum_sq_add {n : ℕ} (x y : Fin n→ℝ) :
    ∑i,(x i+y i)^2≤2*(∑i,x i^2)+2*∑i,y i^2 := by
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _=>by nlinarith only [sq_nonneg (x i-y i)]

theorem measured_stem_pins_probability {m : ℕ→ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d=>aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) => ∀j≤ T d,
      (∑i,(measuredColumnPin v i (evaluateFramed v (sourceMap (horizontalSource c d) (boundarySourceDepth j))))^2)≤
        (d:ℝ)^(11/30:ℝ)) := by
  apply (((((stem_gradient_good c ha hc hv).and (stem_normal_good c ha hc hv)).and
    (fresh_stem_pin_energy_good c ha hc hv)).and (hessian_stem_pin_energy_good c ha hc hv)).and (feedback_source_gates c ha hc hv)).mono
  have hl := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<(11/30-1/3))).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hc,hl.eventually_ge_atTop 38,eventually_ge_atTop (1:ℕ)] with d hc hl hd v h j hj
  let H := horizontalSource c d
  let t := boundarySourceDepth j
  let Z := sourceMap H t
  let u := (d:ℝ)^(1/3:ℝ)
  let n := normalSourceLinear v t H
  let g := stemGradient H t v
  let B := centeredSquareCoordinates v
  let x := freshPinVector Z v
  let y := Bᵀ *ᵥ (n+g)
  let z := predecessorPin H v j
  let E (w : Fin d→ℝ) := ∑i,w i^2
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hj' : j≤ T d+1 := Nat.le_succ_of_le hj
  have hn : ∑r,n r^2≤ u := by simpa only [dotProduct,←sq] using h.1.1.1.2 j hj'
  have hg : ∑r,g r^2≤ u := h.1.1.1.1 j hj'
  have hB : ‖Bᵀ‖^2≤2 := by
    rw [realMatrix_l2_opNorm_transpose,←realMatrix_l2_opNorm_transpose_mul_self]
    exact h.2.2.1
  have hy : E y≤8*u := by
    have he := (rectangular_mulVec_energy_le_l2_opNorm Bᵀ (n+g)).trans
      (mul_le_mul_of_nonneg_right hB (vector_energy_nonneg _))
    simp only [dotProduct,←sq,Pi.add_apply] at he
    change E y≤2*∑r,(n r+g r)^2 at he
    linarith only [he,sum_sq_add n g,hn,hg]
  have hp : Real.sqrt (d:ℝ)*((d:ℝ)^(-(1/5):ℝ))^2 ≤ u := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hd0.le,←Real.rpow_add hd0]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  have hx : E x≤ u := (h.1.1.2 j hj').2.trans hp
  have hz : E z≤ u := by
    cases j with
    | zero =>
      change (∑i : Fin d,(0:ℝ)^2)≤ u
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_const_zero]
      exact Real.rpow_nonneg hd0.le _
    | succ s => exact (h.1.2 s (by omega)).2.trans hp
  have hH : H∈horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ hc)
  have hsum : (fun i=>measuredColumnPin v i (evaluateFramed v Z))=x+y+z := measured_stem_pin_split H hH v j
  change E (fun i=>measuredColumnPin v i (evaluateFramed v Z))≤_
  rw [hsum]
  have H₁ : E (x+y)≤2*E x+2*E y := sum_sq_add x y
  have H₂ : E (x+y+z)≤2*E (x+y)+2*E z := sum_sq_add (x+y) z
  have hq : E (x+y+z)≤38*u := by linarith only [hx,hy,hz,H₁,H₂]
  have hdim : 38≤(d:ℝ)^((11/30-1/3):ℝ) := hl
  apply hq.trans ((mul_le_mul_of_nonneg_right hdim (show 0≤ u from Real.rpow_nonneg hd0.le _)).trans_eq ?_)
  dsimp only [u]
  rw [←Real.rpow_add hd0];norm_num

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `occupied_pin_samples` -/

section

/-! # Uniform physical-column bounds for signed unpropagated stems -/

open Matrix Filter Topology MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof FreshBoundaryCovariance
  VerticalLongNormalOccupied VerticalLongFiniteCoefficients RemainingScaffold.FreshQuadraticGate
  CompressedLiftGram GramRankOne MPInverse MPInsertion.GaussianIBP
  HorizontalSourceMoments VerticalTailVariance
local notation "K" => polynomialDegree
local notation "Horizon" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

private noncomputable def occupiedPinInput {d m : ℕ} (H : FramedCombination) (t : Option ℕ)
    (v : Fin m→ Fin d→ℝ) :=
  (∑i,(((centeredSquareCoordinates v)ᵀ *ᵥ stemGradient H t v) i)^2)+
    (normalSourceLinear v t H ⬝ᵥ normalSourceLinear v t H)

private theorem occupiedPinInput_nonneg {d m : ℕ} (H : FramedCombination) (t : Option ℕ)
    (v : Fin m→ Fin d→ℝ) : 0≤ occupiedPinInput H t v :=
  add_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (vector_energy_nonneg _)

private theorem input_integrals {d m : ℕ} (H : FramedCombination) (t : Option ℕ) :
    Integrable (fun v : Fin m→ Fin d→ℝ => ∑i,(((centeredSquareCoordinates v)ᵀ *ᵥ stemGradient H t v) i)^2)
      (gaussianSample d m) ∧ Integrable (fun v : Fin m→ Fin d→ℝ=>normalSourceLinear v t H ⬝ᵥ normalSourceLinear v t H)
      (gaussianSample d m) := by
  constructor
  · apply integrable_finsetSum
    intro i _
    apply IsPolyFn.integrable
    apply IsPolyFn.pow
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,centeredSquareCoordinates]
    apply IsPolyFn.sum
    intro r _
    exact (centeredSquareCoordinate_isPolyFn (r,i)).mul ⟨_,fun _=>rfl⟩
  · simpa only [normalSourceLinear_map,pow_one] using integrable_signedNormalOccupied_energy_pow (d:=d) (m:=m) (sourceMap H t) 1

theorem occupied_stem_input_probability {m : ℕ→ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d=>aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) => ∀j≤ Horizon d+1,
      occupiedPinInput (horizontalSource c d) (boundarySourceDepth j) v≤(d:ℝ)^(-(2/5):ℝ)) := by
  let C : ℝ := 45*(polynomialSizeCutoff+1)+10
  let A := 2^20*C^2*(4*C+5)^3*15^2*5^2
  let B := 256*C^2*(4*C+5)^4*15^2*5^2
  have hC : 0≤ C := by norm_num [C,polynomialSizeCutoff]
  have hA : 0≤ A := by dsimp only [A];positivity
  have hB : 0≤ B := by dsimp only [B];positivity
  have hlim := (polynomialDegree.pow_div_dimension 15 (t:=3/5) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  have he := ENNReal.tendsto_ofReal (hlim.const_mul (3*(A+B)))
  simp only [mul_zero,ENNReal.ofReal_zero] at he
  apply feedback_good_of_rate he
  filter_upwards [ha.aspect_range,hc,hv,polynomialDegree.tendsto_degree.eventually_ge_atTop 1,
    PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),eventually_ge_atTop (1:ℕ)] with d hg hc hv hk hcap hd
  let k : ℝ := K d
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let V := 3*(D*S)+1
  let L := Horizon d
  let f := retained (c d) (K d) D S
  let H := horizontalSource c d
  let γ := aspect d (m d)
  let E (j : Fin (L+2)) := occupiedPinInput H (boundarySourceDepth j.val) (m:=m d) (d:=d)
  let μ := gaussianSample d (m d)
  let R := (d:ℝ)^(-(2/5):ℝ)
  have hk1 : 1≤ k := Nat.one_le_cast.mpr hk
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hR : 0< R := Real.rpow_pos_of_pos hd0 _
  obtain ⟨hD,hL,hV,_,hW,_⟩ := coordinate_witness_dimensions hk hcap.2.2
  change (D:ℝ)+1≤15*k at hD
  change (L:ℝ)+1≤2*k at hL
  change (V:ℝ)+1≤ C*k^2 at hV
  change 4*(V+L+2:ℝ)+5≤(4*C+5)*k^2 at hW
  rw [retained_leadingVariance_eq _ _ _ _ hc] at hv
  have hcal : (m d:ℝ)/(d:ℝ)^2≤γ/2 := by dsimp [γ,aspect];apply le_of_eq;ring
  have hI (j : Fin (L+2)) : Integrable (E j) μ :=
    (input_integrals _ _).1.add (input_integrals _ _).2
  have hE (j : Fin (L+2)) : (∫v,E j v ∂μ)≤(A+B)*k^14/d := by
    let t := boundarySourceDepth j.val
    have he : sourceDepthCost t=j.val := by dsimp only [t];cases j.val <;> rfl
    have hg0 : 0≤γ := le_trans (by norm_num) hg.1
    have hu : γ≤1 := hg.2.trans (by norm_num)
    have hG := stem_gradient_pin_energy (D:=D) hd hg0 hu hcal f
      (retained_support_proper _ _ _ _ hc) (retained_support_cost _ _ _ _) hv (activationCoefficients (K d)) (activationCoefficients_abs_le _) t
    have hN := normal_source_energy (D:=D) (T:=L) hd hg0 hu hcal f
      (retained_support_proper _ _ _ _ hc) (retained_support_cost _ _ _ _) hv (activationCoefficients (K d)) (activationCoefficients_abs_le _) t (by rw [he];omega)
    change _ ≤ 2^20*(V+1:ℝ)^2*(4*(V+sourceDepthCost t)+4:ℝ)^3*(D+1:ℝ)^2*5^2/d at hG
    change _ ≤ (V+1:ℝ)^2*256*((4*(V+L+1)+3:ℕ):ℝ)^4*(D+1:ℝ)^2*5^2/d at hN
    have hW1 : 4*(V+sourceDepthCost t:ℝ)+4≤(4*C+5)*k^2 := by
      have hj : (j.val:ℝ)≤(L:ℝ)+1 := by exact_mod_cast (show j.val≤ L+1 by omega)
      rw [he];linarith only [hj,hW]
    have hW2 : ((4*(V+L+1)+3:ℕ):ℝ)≤(4*C+5)*k^2 := by push_cast;linarith only [hW]
    change (∫v,_+_ ∂μ)≤_
    rw [integral_add (input_integrals _ _).1 (input_integrals _ _).2]
    apply (add_le_add hG hN).trans
    calc _ ≤ 2^20*(C*k^2)^2*((4*C+5)*k^2)^3*(15*k)^2*5^2/d+
        (C*k^2)^2*256*((4*C+5)*k^2)^4*(15*k)^2*5^2/d := by gcongr
         _ = A*k^12/d+B*k^14/d := by dsimp only [A,B];ring
         _ ≤ A*k^14/d+B*k^14/d := by
           exact add_le_add_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (by decide : 12≤14)) hA) hd0.le) _
         _ = _ := by ring
  let Z (v : Fin (m d)→ Fin d→ℝ) := ∑j,E j v
  have hi : Integrable Z μ := integrable_finsetSum _ (fun j _=>hI j)
  have hsum : (∫v,Z v ∂μ)≤3*k*((A+B)*k^14/d) := by
    rw [show (∫v,Z v ∂μ)=_ from integral_finsetSum _ (fun j _=>hI j)]
    apply (Finset.sum_le_sum (fun j _=>hE j)).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (by linarith only [hL,hk1]) (by positivity)
  apply ((hi.div_const R).measure_le_integral (.of_forall fun v => div_nonneg
    (Finset.sum_nonneg fun _ _=>occupiedPinInput_nonneg ..) hR.le) ?_).trans
  · rw [integral_div]
    apply ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right hsum hR.le).trans_eq ?_)
    have hpow : (d:ℝ)*R=(d:ℝ)^(3/5:ℝ) := by
      dsimp only [R];conv_lhs => lhs;rw [←Real.rpow_one (d:ℝ)]
      rw [←Real.rpow_add hd0];norm_num
    rw [←hpow]
    ring
  · intro v h
    apply (one_le_div hR).mpr
    by_contra! hh
    apply h
    intro j hj
    let i : Fin (L+2) := ⟨j,by change j≤ L+1 at hj;omega⟩
    exact (Finset.single_le_sum (f:=fun j=>E j v) (fun _ _=>occupiedPinInput_nonneg ..) (Finset.mem_univ i)).trans hh.le

/-- Every physical-column pin of every proper stem is small on a common sample event. -/
theorem measured_stem_pins_max_probability {m : ℕ→ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d=>aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d)→ Fin d→ℝ) => ∀j≤ Horizon d,∀i,
      |measuredColumnPin v i (evaluateFramed v (sourceMap (horizontalSource c d) (boundarySourceDepth j)))|≤5*(d:ℝ)^(-(1/5):ℝ)) := by
  apply ((((occupied_stem_input_probability c ha hc hv).and (fresh_stem_pins_dimension_good c ha hc hv)).and
    (hessian_stem_pins_dimension_good c ha hc hv)).and (feedback_source_gates c ha hc hv)).mono
  filter_upwards [hc,eventually_ge_atTop (1:ℕ)] with d hc hd v h j hj i
  let R := (d:ℝ)^(-(1/5):ℝ)
  let H := horizontalSource c d
  let t := boundarySourceDepth j
  let B := centeredSquareCoordinates v
  let n := normalSourceLinear v t H
  let g := stemGradient H t v
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hR : 0≤ R := Real.rpow_nonneg hd0.le _
  have hR2 : R^2=(d:ℝ)^(-(2/5):ℝ) := by
    dsimp only [R];rw [←Real.rpow_mul_natCast hd0.le];norm_num
  have hj' : j≤ Horizon d+1 := Nat.le_succ_of_le hj
  have hin := h.1.1.1 j hj'
  change (∑a,((Bᵀ *ᵥ g) a)^2)+(n ⬝ᵥ n)≤_ at hin
  rw [←hR2] at hin
  have hg : |(Bᵀ *ᵥ g) i|≤ R := by
    apply (sq_le_sq₀ (abs_nonneg _) hR).mp
    rw [sq_abs]
    exact (Finset.single_le_sum (f:=fun a=>((Bᵀ *ᵥ g) a)^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)).trans (by linarith only [hin,vector_energy_nonneg n])
  have hB : ‖Bᵀ‖^2≤2 := by
    rw [realMatrix_l2_opNorm_transpose,←realMatrix_l2_opNorm_transpose_mul_self]
    exact h.2.2.1
  have hn : |(Bᵀ *ᵥ n) i|≤2*R := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    have hh := (rectangular_mulVec_energy_le_l2_opNorm Bᵀ n).trans (mul_le_mul_of_nonneg_right hB (vector_energy_nonneg _))
    simp only [dotProduct,←sq] at hh
    have hn0 : n ⬝ᵥ n≤ R^2 := by linarith only [hin,Finset.sum_nonneg (s:=Finset.univ) (f:=fun a=>((Bᵀ *ᵥ g) a)^2) (fun _ _=>sq_nonneg _)]
    simp only [dotProduct,←sq] at hn0
    exact (Finset.single_le_sum (f:=fun a=>((Bᵀ *ᵥ n) a)^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)).trans (by nlinarith only [hh,hn0,sq_nonneg R])
  have hx := h.1.1.2 j hj' i
  have hz : |predecessorPin H v j i|≤ R := by
    cases j with
    | zero => change |(0:ℝ)|≤ R;simpa only [abs_zero] using hR
    | succ s => exact h.1.2 s (by omega) i
  have hH : H∈horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ hc)
  have eq := congrFun (measured_stem_pin_split H hH v j) i
  simp only [Pi.add_apply,Matrix.mulVec_add] at eq
  rw [eq]
  change |freshPinVector (sourceMap H t) v i+((Bᵀ *ᵥ n) i+(Bᵀ *ᵥ g) i)+predecessorPin H v j i|≤5*R
  have h1 := abs_add_le (freshPinVector (sourceMap H t) v i) ((Bᵀ *ᵥ n) i+(Bᵀ *ᵥ g) i)
  have h2 := abs_add_le ((Bᵀ *ᵥ n) i) ((Bᵀ *ᵥ g) i)
  change |freshPinVector (sourceMap H t) v i|≤ R at hx
  exact (abs_add_le ..).trans (by linarith only [h1,h2,hx,hz,hg,hn])

end EllipsoidFitting.Quantitative.polynomialWitness

end
