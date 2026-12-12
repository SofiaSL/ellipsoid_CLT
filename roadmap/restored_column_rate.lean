import proof.polynomial.seed
import proof.polynomial.vertical.scalar.endpoint
import proof.polynomial.vertical.propagated_constraints

/-!
# Restored column rate

This module collects the following parts, each in its own section:

- `next_exponent`: Checkpoints for the intermediate degree exponent `1/239`
- `restored_column_rate`: Uniform deleted-column pins and the restored contribution to the two-step Schur response.
-/

/-! ## `next_exponent` -/

section

/-! # Checkpoints for the intermediate degree exponent `1/239`

The production proof now uses the stronger degree schedule. These estimates
retain the statements that led to the seed and direct-mean improvements.
-/

open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.NextExponent
open Quantitative Quantitative.polynomialWitness EllipsoidFitting.Graph ProperRecursion
  OriginalEstimatesProof HorizontalMPEvolution HorizontalSourceMoments VerticalLongNormalOccupied
  CompressedLiftGram ProjectedIdentityRotation VerticalLongFiniteCoefficients FreshBoundaryCovariance

/-- The radial Markov bound at order sixty and radius `d^(-1/70)`.
With `b = d^(-1/70)` the moment numerator contributes `b^(7*29)`, the radius costs `b^60`, and
`d^(-2) = b^140`. The remaining `b^3` absorbs the fixed coefficients. -/
theorem radial_tail_at_seventieth {K Cp Ct : ℝ} (hK : 0 < K) (hCp : 0 < Cp) (hCt : 0 < Ct) :
    ∀ᶠ d : ℕ in atTop,
      (K * 30 * (Cp * ((d : ℝ) ^ (9 / 10 : ℝ) + 1)) / d) ^ 29 * (K * (Ct * d) / d) /
        ((d : ℝ) ^ (-1 / 70 : ℝ) / 2) ^ 60 ≤ (d : ℝ) ^ (-2 : ℝ) / 256 := by
  exact RemainingScaffold.seed_radial_tail_seventieth hK hCp hCt

/-- Dominates the six collision and remainder radii of `seed_collision_response_log_cap_polynomial`.
The existing calculation bounds their sum by the expression on the left. -/
theorem collision_sum_at_seventieth (C : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ J : ℕ, (J : ℝ) ≤ 9 * Real.log (d : ℝ) →
      506207 * ((J : ℝ) + 3) ^ 3 * (d : ℝ) ^ (-1 / 4 : ℝ) + C * (d : ℝ) ^ (-2 : ℝ) ≤
        (d : ℝ) ^ (-1 / 70 : ℝ) := by
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/30)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hbig := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/20 - 1/70)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hl.bound zero_lt_one, hbig.eventually_ge_atTop (506207*12^3 + |C|),
    eventually_ge_atTop (1 : ℕ)] with d hl hb hd J hJ
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hlog : Real.log (d:ℝ) ≤ (d:ℝ)^(1/30:ℝ) := by
    simpa only [Function.comp_apply, Real.norm_of_nonneg (Real.log_nonneg hd1),
      Real.norm_of_nonneg (Real.rpow_nonneg hd0.le _), one_mul] using hl
  have hx := Real.one_le_rpow hd1 (by norm_num : (0:ℝ) ≤ 1/30)
  have hc : ((J:ℝ)+3)^3 ≤ 12^3 * (d:ℝ)^(1/10:ℝ) := by
    calc _ ≤ (12*(d:ℝ)^(1/30:ℝ))^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
         _ = _ := by rw [mul_pow, ← Real.rpow_mul_natCast hd0.le]; norm_num
  have hc' := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hd0.le (-1/4:ℝ))
  rw [mul_assoc, ← Real.rpow_add hd0, show (1/10:ℝ)+(-1/4) = -3/20 by norm_num] at hc'
  have hC := mul_le_mul (le_abs_self C)
    (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (-2:ℝ) ≤ -3/20))
    (Real.rpow_nonneg hd0.le _) (abs_nonneg C)
  change 506207*12^3 + |C| ≤ (d:ℝ)^(3/20 - 1/70:ℝ) at hb
  calc
    _ ≤ (506207*12^3 + |C|)*(d:ℝ)^(-3/20:ℝ) := by linarith only [hc',hC]
    _ ≤ (d:ℝ)^(3/20 - 1/70:ℝ)*(d:ℝ)^(-3/20:ℝ) :=
      mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hd0.le _)
    _ = _ := by rw [← Real.rpow_add hd0]; norm_num

/-- `full_direct_mean_probability` spends one power of `K` on the fourth power of its logarithmic
horizon. Retain that horizon in the last inequality following `inverse_scalar_of_raw_inputs`. -/
theorem direct_mean_with_horizon {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop, c d 1 = 0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (polynomialDegree d) (12 * polynomialDegree d + 2) (polynomialWitness.size d)) ≤ 1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let p := verticalDiagonalPolynomial (d := d) (aspect d (m d))
      let T : ℕ := ⌈1280 * Real.log (d : ℝ)⌉₊
      |sampleAverage (d := d) (directSourceWeight (horizontalSource c d) p v)| ≤
        80 * (d : ℝ) ^ (1 / 6 : ℝ) * (polynomialDegree d : ℝ) ^ 4 * ((T : ℝ) + 2) ^ 4) := by
  exact full_direct_mean_with_horizon c ha hc hv

/-- The fourth power of the rounded logarithmic horizon costs at most `d^(1/1000)`. -/
theorem horizon_cost : ∀ᶠ d : ℕ in atTop,
    ((⌈1280 * Real.log (d : ℝ)⌉₊ : ℝ) + 2) ^ 4 ≤ (d : ℝ) ^ (1 / 1000 : ℝ) := by
  exact horizon_fourth_rpow (by norm_num)

/-- At cap `N ≤ d^(1/116)`, put `x = d^(1/464)` in the horizontal absorption proof. For the
vertical proof use `x = d^(1/348)` and its existing small table treatment through deficit four. -/
theorem profile_absorption_powers {z : ℕ} (hz : 2 ≤ z) :
    (z + 4) + 4 * (15*z + 53) + 464 + 116 + (z - 2) ≤ 464*z ∧
    (z + 1) + 3 * (if z ≤ 4 then 3*z + 55 else 15*z + 259) + 348 + 116 + (z - 2) ≤ 348*z := by
  constructor
  · omega
  · split <;> omega

/-- In order these are the radial spare power, the relative seed and scalar error tests,
the profile-volume test, and the local unpaired fourth-moment budget. The scalar test includes
the `K⁴` mean cost, the horizon cost, and the `K³` comparison with the activation gap. -/
theorem root239_budget :
    (7 * 29 : ℕ) = 60 + 140 + 3 ∧ (3 : ℝ)/239 < 1/70 ∧
    (7 : ℝ)/239 + 1/1000 < 1/30 ∧ (2 : ℝ)/239 + 2/100000 ≤ 1/116 ∧
    (78 : ℝ)/239 + 56/33000 + 46/12000 + 1/1024 ≤ 1/3 := by
  norm_num

end EllipsoidFitting.Roadmap.NextExponent

end

/-! ## `restored_column_rate` -/

section

/-! Uniform deleted-column pins and the restored contribution to the two-step Schur response. -/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical NNReal ENNReal Matrix.Norms.L2Operator

namespace EllipsoidFitting.Roadmap.RestoredColumn

open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof Quantitative.polynomialWitness
  Graph.CompressedLiftGram Graph.CompressedLiftGram.PolynomialDiagonal PhysicalColumnLeverage
  GaussianLinearHilbertMoment GaussianProductQuadratic
open private diagonal_energy from graph.polynomial.vertical.diagonal

variable {d m : ℕ}

private theorem columnPin_tail_even (q : ℕ) (w : Fin m → ℝ) {U R : ℝ} (hw : w ⬝ᵥ w ≤ U^2) (hR : 0< R) :
    iidGaussian (Fin m) (d:ℝ≥0)⁻¹ {x | R < |columnPin d w x|} ≤
      ENNReal.ofReal ((4*(q:ℝ))^(2*q)*((d:ℝ)⁻¹)^(2*q)*U^(2*q)/R^(2*q)) := by
  let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  have hi := integrable_centeredQuadraticVariance_pow (d:ℝ≥0)⁻¹ (diagonal w) (2*q)
  have hm := integral_abs_centeredQuadraticVariance_even_le (d:ℝ≥0)⁻¹ (diagonal w) (Matrix.isSymm_diagonal _) q
  simp only [NNReal.coe_inv,NNReal.coe_natCast,diagonal_energy] at hm
  have he : ∀ x, |columnPin d w x|^(2*q)=(columnPin d w x)^(2*q) := fun _ => (even_two.mul_right q).pow_abs _
  change (∫x,|columnPin d w x|^(2*q) ∂μ)≤_ at hm
  simp_rw [he] at hm
  have hpow : (w ⬝ᵥ w)^q ≤ U^(2*q) := (pow_le_pow_left₀ (by rw [←euclidean_sq];positivity) hw q).trans_eq (by rw [←pow_mul])
  apply ((hi.div_const (R^(2*q))).measure_le_integral (.of_forall fun _ => by exact div_nonneg ((even_two.mul_right q).pow_nonneg _) (by positivity)) (fun x hx => ?_)).trans
  · rw [integral_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (hm.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) (by positivity))
  · apply (one_le_div (pow_pos hR _)).mpr
    change _ ≤ (columnPin d w x)^(2*q)
    rw [←he]
    exact pow_le_pow_left₀ hR.le (le_of_lt hx) _

private theorem erasedPin_tail_even (q : ℕ) (W : (Fin m → Fin d → ℝ) → Fin m → ℝ) (hW : Measurable W)
    {U R : ℝ} (hR : 0< R) (i : Fin d) :
    gaussianSample d m {v | R < |erasedPin W U v i|} ≤
      ENNReal.ofReal ((4*(q:ℝ))^(2*q)*((d:ℝ)⁻¹)^(2*q)*U^(2*q)/R^(2*q)) := by
  have hs := erasedWeight_measurable W hW U i
  have hB : MeasurableSet {v | R < |erasedPin W U v i|} := by
    simp only [erasedPin,columnPin_eq]
    apply measurableSet_lt measurable_const
    fun_prop (disch := assumption)
  apply gaussianSample_probability_le_of_columnPair_fiber hB i i (div_nonneg (mul_nonneg (by positivity) ((even_two.mul_right q).pow_nonneg U)) (by positivity))
  intro z
  let v := (sampleColumnTranspose d m).symm z
  let y := erasedColumnWeight W U v i
  let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  have hy := columnPin_tail_even (d:=d) q y (erasedWeight_energy W U v i) hR
  have he (x t : Fin m → ℝ) : erasedPin W U (refreshPhysicalPair v i i x t) i=columnPin d y t := by
    simp only [erasedPin,erasedColumnWeight,erasePhysicalPair_refresh,refreshPhysicalPair,Function.update_self,y]
  change (μ.prod μ) {z | R < |erasedPin W U (refreshPhysicalPair v i i z.1 z.2) i|}≤_
  simp_rw [he]
  have hmeas : MeasurableSet {x | R < |columnPin d y x|} := by simp only [columnPin_eq];apply measurableSet_lt measurable_const;fun_prop
  exact (measurePreserving_snd (μ:=μ) (ν:=μ)).measure_preimage hmeas.nullMeasurableSet |>.le.trans hy

private theorem all_erasedPin_tail_even (q : ℕ) (W : (Fin m → Fin d → ℝ) → Fin m → ℝ) (hW : Measurable W)
    {U R : ℝ} (hR : 0< R) : gaussianSample d m {v | ¬∀i,|erasedPin W U v i|≤ R} ≤
    ENNReal.ofReal ((d:ℝ)*((4*(q:ℝ))^(2*q)*((d:ℝ)⁻¹)^(2*q)*U^(2*q)/R^(2*q))) := by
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
    _ ≤ ∑_i : Fin d, ENNReal.ofReal ((4*(q:ℝ))^(2*q)*((d:ℝ)⁻¹)^(2*q)*U^(2*q)/R^(2*q)) := Finset.sum_le_sum fun i _ => erasedPin_tail_even q W hW hR i
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

/-- Every physical column can be tested against capped weights computed after deleting that
column. A fixed Gaussian moment of order exceeding the reciprocal exponent pays for all columns. -/
theorem erased_pin_good {m : ℕ → ℕ} (W : (d : ℕ) → (Fin (m d) → Fin d → ℝ) → Fin (m d) → ℝ)
    (hW : ∀ d, Measurable (W d)) {a : ℝ} (ha : 0 < a) :
    GaussianSampleGood (fun d v => ∀ i,
      |erasedPin (W d) ((d:ℝ)^(1/2+a)) v i| ≤ (d:ℝ)^(-1/2+2*a)) := by
  obtain ⟨q, hq⟩ := exists_nat_gt a⁻¹
  have hqa : 1 < a*(q:ℝ) := by simpa only [mul_inv_cancel₀ ha.ne'] using mul_lt_mul_of_pos_left hq ha
  let C := (4*(q:ℝ))^(2*q)
  have ht := ((tendsto_rpow_neg_atTop (by positivity : (0:ℝ)<1)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  rw [mul_zero] at ht
  apply feedback_good_of_rate (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h0 := zero_lt_one.trans_le h1
  apply (all_erasedPin_tail_even q (W d) (hW d) (Real.rpow_pos_of_pos h0 _)).trans
  apply ENNReal.ofReal_le_ofReal
  change (d:ℝ)*(C*((d:ℝ)⁻¹)^(2*q)*((d:ℝ)^(1/2+a))^(2*q)/((d:ℝ)^(-1/2+2*a))^(2*q)) ≤ C*(d:ℝ)^(-(1:ℝ))
  have he : (d:ℝ)*(C*((d:ℝ)⁻¹)^(2*q)*((d:ℝ)^(1/2+a))^(2*q)/((d:ℝ)^(-1/2+2*a))^(2*q)) =
      C*(d:ℝ)^(1-2*(q:ℝ)*a) := by
    rw [←Real.rpow_neg_one, ←Real.rpow_mul_natCast h0.le, ←Real.rpow_mul_natCast h0.le,
      ←Real.rpow_mul_natCast h0.le, div_eq_mul_inv, ←Real.rpow_neg h0.le]
    calc
      _ = C*((d:ℝ)^(1:ℝ)*((d:ℝ)^((-1:ℝ)*(2*q:ℕ))*((d:ℝ)^((1/2+a)*(2*q:ℕ))*(d:ℝ)^(-((-1/2+2*a)*(2*q:ℕ)))))) := by rw [Real.rpow_one]; ring
      _ = _ := by repeat rw [←Real.rpow_add h0]
                  congr 2
                  push_cast
                  ring
  rw [he]
  apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 ?_) (by dsimp [C]; positivity)
  nlinarith only [hqa]

open GramRankOne RemainingScaffold.VerticalLong.SingleHitDefect
open VerticalLongNormalOccupied MPInsertion.GaussianIBP

local notation "T" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- The diagonal response after subtracting capped weights computed without the tested column. -/
noncomputable def restoredDiagonal {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) (U : ℝ) : Mat d :=
  let p := verticalDiagonalPolynomial (d:=d) γ
  let W := directSourceWeight H p
  diagonal (diagonalFilter v γ p (centerPin (fun i =>
    columnPin d (W v-erasedColumnWeight W U v i) (fun r => v r i))))

private theorem trial_sub_restored {d m : ℕ} (hd : 0< d) (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) (U : ℝ) :
    let p := verticalDiagonalPolynomial (d:=d) γ
    diagonal (trialCoordinates v γ p (directSourceWeight H p v))-restoredDiagonal v γ H U=
      diagonal (diagonalFilter v γ p (centerPin (erasedPin (directSourceWeight H p) U v))) := by
  intro p
  let W := directSourceWeight (d:=d) (m:=m) H p
  let z := fun i => columnPin d (W v) (fun r => v r i)
  let e := erasedPin (directSourceWeight H p) U v
  have he : (fun i => columnPin d (W v-erasedColumnWeight W U v i) (fun r => v r i))=z-e := by
    ext i
    simp only [z,e,erasedPin,columnPin_eq,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,W]
  change diagonal (diagonalFilter v γ p ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ W v)) - _ = _
  rw [actual_coordinates_centered_pins hd]
  change diagonal (diagonalFilter v γ p (centerPin z)) -
    diagonal (diagonalFilter v γ p (centerPin (fun i => columnPin d
      (W v-erasedColumnWeight W U v i) (fun r => v r i)))) = _
  rw [he,centerPin_sub,diagonalFilter_sub,Matrix.diagonal_sub]
  simp only [Pi.sub_apply,sub_sub_cancel,e]

/-- The remaining constraint uses the change of the sample weights under column restoration. -/
noncomputable def constraintRemainder {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (H : FramedCombination) (U : ℝ) : Mat d :=
  let a := (1-γ)⁻¹
  let G := offdiagGram v
  let p := verticalDiagonalPolynomial (d:=d) γ
  let w := directSourceWeight H p v
  let t := trialWeights v γ p w
  let z := G⁻¹ *ᵥ (sourceDerivativeInitialCoordinates H v -
    a • constraintMap v (signedCreatedField H v (T d))) + a • t
  verticalTraceFreePart (offdiagLift v z -
    a • (restoredDiagonal v γ H U + (((1 : Fin m → ℝ) ⬝ᵥ w)/(d:ℝ)) • projPerp v (1 : Mat d)))

private theorem constraint_sub_restored_eq {d m : ℕ} (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) (U : ℝ) :
    let p := verticalDiagonalPolynomial (d:=d) γ
    verticalConstraintRemainder v γ H-constraintRemainder v γ H U=
      verticalTraceFreePart ((-(1-γ)⁻¹) •
        (diagonal (trialCoordinates v γ p (directSourceWeight H p v))-restoredDiagonal v γ H U)) := by
  intro p
  unfold verticalConstraintRemainder constraintRemainder directSourceWeight
  rw [←verticalTraceFreePart_sub]
  congr 1
  dsimp only [p]
  module

private theorem filtered_pin_bound {d m : ℕ} (hd : 1≤ d) (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : 0≤γ) (hu : γ≤1) (p : ℝ[X]) (a : ℝ) (ha : 0 ≤ a) (y : Fin d → ℝ) (hy : ∀i,|y i|≤(d:ℝ)^(-1/2+2*a))
    (hD : ‖centeredPolynomialKernel v γ p‖ ≤ (d:ℝ)^(-1/2+a:ℝ)) :
    QFBound (diagonal (diagonalFilter v γ p (centerPin y))) (4*(d:ℝ)^(-1/2+3*a)) := by
  let R := (d:ℝ)^(-1/2+2*a)
  have hd' : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ)< d := zero_lt_one.trans_le hd'
  have hR := Real.rpow_nonneg hd0.le (-1/2+2*a)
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
  have hid : (d:ℝ)^(-1/2+a:ℝ)*(Real.sqrt d*(2*R))=2*(d:ℝ)^(-1/2+3*a) := by
    rw [Real.sqrt_eq_rpow]
    dsimp only [R]
    calc
      _ = 2*(((d:ℝ)^(-1/2+a:ℝ)*(d:ℝ)^(1/2:ℝ))*(d:ℝ)^(-1/2+2*a)) := by ring
      _ = _ := by rw [←Real.rpow_add hd0,←Real.rpow_add hd0];congr 1;ring_nf
  have hrle : R≤(d:ℝ)^(-1/2+3*a) := Real.rpow_le_rpow_of_exponent_le hd' (by linarith)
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


/-- Removing the independent column costs at most 32 d^(-1/2+3a), jointly in dimension.
The weight map and the Schur polynomial use the original sample. -/
theorem constraint_difference_good {m : ℕ → ℕ} (H : ℕ → FramedCombination)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) {a : ℝ} (hap : 0 < a)
    (hgate : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖centeredPolynomialKernel v (aspect d (m d)) (verticalDiagonalPolynomial (d:=d) (aspect d (m d)))‖ ≤ (d:ℝ)^(-1/2+a))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (verticalConstraintRemainder v (aspect d (m d)) (H d) -
        constraintRemainder v (aspect d (m d)) (H d) ((d:ℝ)^(1/2+a))) (32*(d:ℝ)^(-1/2+3*a))) := by
  let p := fun d => verticalDiagonalPolynomial (d:=d) (aspect d (m d))
  apply ((erased_pin_good (fun d => directSourceWeight (H d) (p d)) (fun _ => directWeight_measurable _ _) hap).and hgate).mono
  filter_upwards [eventually_ge_atTop (1:ℕ),ha.aspect_range] with d hd hg v h
  let γ := aspect d (m d)
  have hb : |-(1-γ)⁻¹| ≤ 4 := by
    have hp : 0 < 1-γ := by dsimp [γ]; linarith only [hg.2]
    rw [abs_neg,abs_of_pos (inv_pos.mpr hp)]
    exact (inv_le_comm₀ hp (by norm_num : (0:ℝ)<4)).mpr (by dsimp [γ]; linarith only [hg.2])
  rw [constraint_sub_restored_eq,trial_sub_restored hd]
  have hq := filtered_pin_bound hd v (by dsimp [γ]; linarith only [hg.1] : 0≤γ)
    (by dsimp [γ]; linarith only [hg.2]) (p d) a hap.le _ h.1 h.2
  refine (verticalTraceFreePart_qf hd (hq.smul (-(1-γ)⁻¹))).mono ?_
  have hr := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 4*(d:ℝ)^(-1/2+3*a))
  linarith only [hr]

end EllipsoidFitting.Roadmap.RestoredColumn

end
