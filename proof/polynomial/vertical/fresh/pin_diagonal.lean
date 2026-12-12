import proof.polynomial.vertical.column.pin_modes
import proof.polynomial.vertical.scalar.endpoint

/-! # The full-degree Schur diagonal after removing fresh proper-stem pins -/

open Matrix Filter Topology MeasureTheory Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  CompressedLiftGram PolynomialDiagonal MPInverse FreshBoundaryCovariance VerticalLongNormalOccupied
  RemainingScaffold.FreshQuadraticGate
local notation "K" => polynomialDegree
local notation "Horizon" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)
variable {d m : ℕ}

/-- The finite MP inverse with precisely the occupied measurements and the two
recurrence corrections in each graph mode. The original Schur filter is applied last. -/
noncomputable def nonfreshTrialDiagonal (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) : Mat d :=
  let T := Horizon d-2
  let p := verticalDiagonalPolynomial (d:=d) γ
  diagonal (diagonalFilter v γ p (centerPin (inversePinSum T (nonfreshColumnMode H v γ))))

theorem trial_sub_nonfresh_diagonal (hd : 0< d) (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (hH : H∈horizontalSpace) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2)
    (hm : ∀τ∈H.support,τ.squares+(Horizon d-2) ≤ m) :
    let p := verticalDiagonalPolynomial (d:=d) γ
    diagonal (trialCoordinates v γ p (directSourceWeight H p v))-nonfreshTrialDiagonal v γ H =
      diagonal (diagonalFilter v γ p (centerPin (inverseFreshPins H v (Horizon d-2)))) := by
  intro p
  let T := Horizon d-2
  let R := inversePinSum T (nonfreshColumnMode H v γ)
  let x := (fun i => columnPin d (directSourceWeight H p v) (fun r => v r i))
  have hz : x-R=inverseFreshPins H v T := inverse_pin_sub_nonfresh H v γ hH hcal T hm
  change diagonal (diagonalFilter v γ p ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ directSourceWeight H p v))-
    diagonal (diagonalFilter v γ p (centerPin R))=_
  rw [actual_coordinates_centered_pins hd]
  change diagonal (diagonalFilter v γ p (centerPin x))-diagonal (diagonalFilter v γ p (centerPin R))=
    diagonal (diagonalFilter v γ p (centerPin (inverseFreshPins H v T)))
  rw [←hz,centerPin_sub,diagonalFilter_sub,Matrix.diagonal_sub]
  rfl

private theorem inverse_sum_bound (T : ℕ) (w : ℕ → Fin d → ℝ) {r : ℝ} (hr : 0≤ r)
    (hw : ∀j≤ T,∀i,|w j i| ≤ r) (i : Fin d) :
    |inversePinSum T w i|≤(T+1:ℝ)^2*r := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine le_trans (b:=∑_n∈Finset.range (T+1),(T+1:ℝ)*r) (Finset.sum_le_sum (fun n hn => ?_)) ?_
  · apply (Finset.abs_sum_le_sum_abs ..).trans
    refine le_trans (b:=∑_j∈Finset.range (n+1),r) (Finset.sum_le_sum (fun j hj => ?_)) ?_
    · simp only [abs_mul,abs_neg_one_pow,one_mul]
      exact hw j (by have h1:=Finset.mem_range.mp hn;have h2:=Finset.mem_range.mp hj;omega) i
    · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      gcongr
      have h:=Finset.mem_range.mp hn
      omega
  · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)

private theorem filter_smul (v : Fin m → Fin d → ℝ) (γ : ℝ) (p : ℝ[X]) (u : ℝ) (y : Fin d → ℝ) :
    diagonal (diagonalFilter v γ p (centerPin (u • y)))=
      u • diagonal (diagonalFilter v γ p (centerPin y)) := by
  have hc : centerPin (u • y)=u • centerPin y := by
    ext i
    simp only [centerPin,Pi.smul_apply,smul_eq_mul,←Finset.mul_sum]
    ring
  rw [hc]
  unfold diagonalFilter
  rw [mulVec_smul,smul_comm (1-γ) u,smul_comm ((1-γ)^2) u,←smul_sub]
  exact Matrix.diagonal_smul _ _

noncomputable def freshPinDiagonalRadius (d : ℕ) := 16*(K d:ℝ)^2/(d:ℝ)^(1/30:ℝ)
theorem freshPinDiagonalRadius_small : freshPinDiagonalRadius =o[atTop] inverseDegreeCube K := by
  convert (polynomialDegree.pow_div_dimension 2 (t:=1/30) (by norm_num)).const_mul_left (16:ℝ) using 1
  ext d
  unfold freshPinDiagonalRadius
  ring

/-- The signed fresh contribution of all modes of the actual full-degree
inverse is negligible after both Schur filter terms. -/
theorem trial_nonfresh_diagonal_probability {M : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 M (fun d => aspect d (M d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (M d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (M d) → Fin d → ℝ) =>
      let γ := aspect d (M d)
      let p := verticalDiagonalPolynomial (d:=d) γ
      let H := horizontalSource c d
      QFBound (diagonal (trialCoordinates v γ p (directSourceWeight H p v))-nonfreshTrialDiagonal v γ H)
        (freshPinDiagonalRadius d)) := by
  apply ((fresh_stem_pins_dimension_good c ha hc hv).and (feedback_centered_kernel_gate ha)).mono
  filter_upwards [ha.aspect_range,hc,scalar_source_room c ha,PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with d hg hc hm hcap hk hd v h
  let T := Horizon d-2
  let γ := aspect d (M d)
  let H := horizontalSource c d
  let p := verticalDiagonalPolynomial (d:=d) γ
  let z := inverseFreshPins H v T
  let k : ℝ := K d
  let a := 4*k^2
  let y := a⁻¹ • z
  have hk1 : 1≤ k := by dsimp only [k];exact_mod_cast hk
  have ha0 : 0< a := by dsimp only [a];positivity
  have hz : a • y=z := by simp only [y,smul_smul,mul_inv_cancel₀ ha0.ne',one_smul]
  have hT : T≤ K d := (Nat.sub_le ..).trans hcap.2.2
  have hT' : (T+1:ℝ)≤2*k := by have h : (T:ℝ)≤ k := Nat.cast_le.mpr hT;linarith
  have hz' (i : Fin d) : |z i|≤ a*(d:ℝ)^(-(1/5):ℝ) := by
    apply (inverse_sum_bound T _ (Real.rpow_nonneg (Nat.cast_nonneg d) _) (fun j hj => h.1 j (by dsimp only [T] at hj;omega)) i).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    exact (pow_le_pow_left₀ (by positivity) hT' 2).trans_eq (by dsimp only [a];ring)
  have hy (i : Fin d) : |y i|≤(d:ℝ)^(-(1/5):ℝ) := by
    change |a⁻¹*z i|≤_
    rw [abs_mul,abs_of_pos (inv_pos.mpr ha0)]
    exact (mul_le_mul_of_nonneg_left (hz' i) (inv_nonneg.mpr ha0.le)).trans_eq (by rw [←mul_assoc,inv_mul_cancel₀ ha0.ne',one_mul])
  have hf := filter_pin_power_bound hd v (by linarith only [hg.1] : 0≤γ) (by linarith only [hg.2] : γ≤1)
    p (1/5) y hy h.2
  have hH : H∈horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ hc)
  dsimp only
  rw [trial_sub_nonfresh_diagonal hd _ v _ hH (by unfold aspect;ring) (fun τ hτ => (Nat.add_le_add_left (Nat.sub_le ..) _).trans (hm τ hτ))]
  change QFBound (diagonal (diagonalFilter v γ p (centerPin z))) _
  rw [←hz,filter_smul]
  apply (hf.smul a).mono
  rw [abs_of_pos ha0,show (1/6-1/5:ℝ)= -(1/30) by norm_num,Real.rpow_neg (Nat.cast_nonneg _)]
  unfold freshPinDiagonalRadius a k
  exact le_of_eq (by ring)

end EllipsoidFitting.Quantitative.polynomialWitness
