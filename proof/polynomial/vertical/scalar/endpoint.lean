import proof.polynomial.vertical.scalar.transport
import quantitative.polynomial
import proof.polynomial.vertical.initial_hilbert
import proof.polynomial.vertical.raw

/-! # The full direct scalar correction at polynomial degree -/

open Filter Topology Matrix Polynomial MeasureTheory Asymptotics
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  HorizontalSourceMoments VerticalLongNormalOccupied CompressedLiftGram ProjectedIdentityRotation
  VerticalLongFiniteCoefficients FreshBoundaryCovariance

local notation "K" => polynomialDegree
local notation "Horizon" => (fun d : ℕ => ⌈1280*Real.log (d:ℝ)⌉₊)

/-- The fourth power of the rounded MP horizon costs at most any fixed positive
power of the dimension. -/
theorem horizon_fourth_rpow {t : ℝ} (ht : 0 < t) :
    ∀ᶠ d : ℕ in atTop, ((Horizon d : ℝ) + 2)^4 ≤ (d : ℝ)^t := by
  have he : 0 < t/4 := by positivity
  have hl := (isLittleO_log_rpow_atTop he).comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  have hx := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hl.bound (by norm_num : (0 : ℝ) < 1/2560), hx.eventually_ge_atTop 6,
    eventually_ge_atTop (1 : ℕ)] with d hl hx hd
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ d by exact_mod_cast hd)
  change ‖Real.log (d : ℝ)‖ ≤ (1/2560) * ‖(d : ℝ)^(t/4)‖ at hl
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg (Real.rpow_nonneg hd0.le _)] at hl
  change 6 ≤ (d : ℝ)^(t/4) at hx
  have hceil := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1280) hlog)
  have hT : (Horizon d : ℝ) + 2 ≤ (d : ℝ)^(t/4) := by dsimp only; linarith only [hl, hx, hceil]
  apply (pow_le_pow_left₀ (by positivity) hT 4).trans_eq
  rw [← Real.rpow_mul_natCast hd0.le]
  norm_num

theorem horizon_fourth : ∀ᶠ d : ℕ in atTop, ((Horizon d:ℝ)+2)^4 ≤ K d := by
  filter_upwards [horizon_fourth_rpow polynomialExponent_pos, eventually_ge_atTop (1 : ℕ)] with d h hd
  exact h.trans (polynomialDegree.bounds hd).1

theorem scalar_source_room {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    ∀ᶠ d : ℕ in atTop, ∀ τ ∈ (horizontalSource c d).support, τ.squares + Horizon d ≤ m d := by
  let C := 45*(polynomialSizeCutoff+1)+10
  have hC : 0< C := by norm_num [C,polynomialSizeCutoff]
  have hr := (polynomialDegree.pow_div_dimension 2 (t:=1) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  simp only [Real.rpow_one] at hr
  filter_upwards [hr.eventually_le_const (inv_pos.mpr hC),feedback_dimensions ha,
    PolynomialPathTail.eventually_cap (κ:=1280) (by norm_num),polynomialDegree.tendsto_degree.eventually_ge_atTop 1,
    eventually_ge_atTop (8:ℕ)] with d hr hm hcap hk hd τ hτ
  let D := 12*K d+2
  let S := polynomialWitness.size d
  let V := 3*(D*S)+1
  have hV := properHorizontalPolynomial_support_vertexCount (activationCoefficients (K d)) D
    (retained (c d) (K d) D S) S (retained_support_cost _ _ _ _) τ hτ
  change τ.squares+(τ.interior+2)≤ V at hV
  obtain ⟨_,_,_,hW,_,_⟩ := coordinate_witness_dimensions hk hcap.2.2
  change (V:ℝ)+(Horizon d:ℝ)+2≤ C*(K d:ℝ)^2 at hW
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr (by omega)
  have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd0).mp hr) hC.le
  rw [←mul_assoc,mul_inv_cancel₀ hC.ne',one_mul] at hh
  have hdim : V+Horizon d+2≤ d := by exact_mod_cast hW.trans hh
  have hh' : (8:ℝ)≤ d := by exact_mod_cast hd
  have hdm : d ≤ m d := by exact_mod_cast (show (d:ℝ) ≤ m d by nlinarith only [hm.1,mul_le_mul_of_nonneg_right hh' hd0.le])
  change τ.squares + Horizon d ≤ m d
  omega

theorem full_direct_mean_with_horizon {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let p := verticalDiagonalPolynomial (d:=d) (aspect d (m d))
      |sampleAverage (d:=d) (directSourceWeight (horizontalSource c d) p v)|≤80*(d:ℝ)^(1/6:ℝ)*(K d:ℝ)^4*((Horizon d:ℝ)+2)^4) := by
  apply ((((raw_forcing_frob_good c ha hc hv).and (used_row_raw_good c ha hc hv)).and
    ((initial_hilbert_probability c ha hc hv).and (measured_stem_gates c ha hc hv))).and (feedback_source_gates c ha hc hv)).mono
  filter_upwards [ha.aspect_range,hc,feedback_dimensions ha,scalar_source_room c ha,
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6-2*polynomialExponent)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (2048^2/4)] with d hg h1 hm hrow hk hd hbig v h
  let γ := aspect d (m d)
  let H := horizontalSource c d
  let k : ℝ := K d
  let a := (d:ℝ)^(1/6:ℝ)
  let L := Horizon d-2
  let U := 16*a*k^4
  have hk1 : 1≤ k := by dsimp only [k];exact_mod_cast hk
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have ha0 : 0< a := Real.rpow_pos_of_pos hd0 _
  have hU : 0≤ U := by dsimp only [U];positivity
  have hU2 : U^2=256*((d:ℝ)^(1/3:ℝ)*k^8) := by
    dsimp only [U,a]
    rw [mul_pow,mul_pow,←Real.rpow_mul_natCast hd0.le,show (1/6:ℝ)*((2:ℕ):ℝ)=1/3 by norm_num];ring
  have hk2 : k^2≤4*a := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (polynomialDegree.bounds hd).2 2).trans
    rw [mul_pow,←Real.rpow_mul_natCast hd0.le]
    change 2048^2/4 ≤ (d:ℝ)^(1/6-2*polynomialExponent) at hbig
    have hsplit : a = (d:ℝ)^(1/6-2*polynomialExponent)*(d:ℝ)^(polynomialExponent*((2:ℕ):ℝ)) := by
      dsimp only [a]; rw [←Real.rpow_add hd0]; congr 1; push_cast; ring
    rw [hsplit]
    have hp := Real.rpow_nonneg hd0.le (polynomialExponent*((2:ℕ):ℝ))
    nlinarith only [mul_le_mul_of_nonneg_right hbig hp, hp]
  have hs : k^6≤ U := by
    have hh := mul_le_mul_of_nonneg_right hk2 (pow_nonneg (zero_le_one.trans hk1) 4)
    dsimp only [U];nlinarith only [hh,mul_nonneg ha0.le (pow_nonneg (zero_le_one.trans hk1) 4)]
  have hL : L≤ Horizon d := Nat.sub_le .. 
  have hb := inverse_scalar_of_raw_inputs H v γ hd hm.2.1
    (properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h1)) (by dsimp only [γ,aspect];ring)
    hg.1 hg.2 h.2.1 L (fun τ hτ => (Nat.add_le_add_left hL τ.squares).trans (hrow τ hτ)) hU
    (fun j hj => (h.1.2.2 j (hj.trans hL)).trans hs) (by
      rw [hU2,horizontalInitialLiftError_eq_usedRow_sub_positive]
      have hh := frob_scaled_sub_young 1 (usedRowCorrection v H) (horizontalPositiveInitialCollision H v)
      have hk8 := one_le_pow₀ hk1 (n:=8)
      have hpos : 0≤(d:ℝ)^(1/3:ℝ) := Real.rpow_nonneg hd0.le _
      nlinarith only [hh,h.1.1.2,h.1.2.1,mul_le_mul_of_nonneg_left hk8 hpos,hpos]) (fun j hj => by
        rw [hU2]; exact h.1.1.1 j (hj.le.trans hL))
  apply hb.trans
  have hpow : (L+2:ℝ)^4 ≤ ((Horizon d:ℝ)+2)^4 := pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hL 2) 4
  calc _ ≤ 5*((Horizon d:ℝ)+2)^4*U := by gcongr
       _ = _ := by dsimp only [U]; ring

theorem full_direct_mean_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let p := verticalDiagonalPolynomial (d:=d) (aspect d (m d))
      |sampleAverage (d:=d) (directSourceWeight (horizontalSource c d) p v)|≤80*(d:ℝ)^(1/6:ℝ)*(K d:ℝ)^5) := by
  apply (full_direct_mean_with_horizon c ha hc hv).mono
  filter_upwards [horizon_fourth] with d hT v h
  exact h.trans (by
    calc _ ≤ 80*(d:ℝ)^(1/6:ℝ)*(K d:ℝ)^4*(K d:ℝ) := by gcongr
         _ = _ := by ring)

noncomputable def directScalarRadius (d : ℕ) : ℝ :=
  (4*444144*80)*((K d:ℝ)^4/(d:ℝ)^(1297/30000:ℝ))

theorem directScalarRadius_small : directScalarRadius =o[atTop] inverseDegreeCube K :=
  (polynomialDegree.pow_div_dimension 4 (t:=1297/30000) (by norm_num)).const_mul_left _

/-- The entire scalar multiple of the centered projected identity in the direct
receiver is negligible at both calibrated aspect ratios. -/
theorem direct_scalar_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let p := verticalDiagonalPolynomial (d:=d) γ
      let w := directSourceWeight (horizontalSource c d) p v
      QFBound (((1-γ)⁻¹*sampleAverage (d:=d) w) • traceFreeIdentity v) (directScalarRadius d)) := by
  apply ((full_direct_mean_with_horizon c ha hc hv).and (identity_projection_probability (a:=21/100) (by norm_num) (by norm_num) ha)).mono
  filter_upwards [ha.aspect_range, horizon_fourth_rpow (by norm_num : (0:ℝ)<1/10000),
    eventually_ge_atTop (1:ℕ)] with d hg hT hd v h
  let γ := aspect d (m d)
  let w := directSourceWeight (horizontalSource c d) (verticalDiagonalPolynomial (d:=d) γ) v
  have hγ0 : 0<1-γ := by dsimp only [γ];linarith only [hg.2]
  have hγ4 : |(1-γ)⁻¹|≤4 := by
    rw [abs_of_pos (inv_pos.mpr hγ0)]
    exact (inv_le_comm₀ hγ0 (by norm_num : (0:ℝ)<4)).mpr (by dsimp only [γ];linarith only [hg.2])
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hscale : (d:ℝ)^(1/6:ℝ)*(d:ℝ)^(1/10000:ℝ)*(d:ℝ)^(-(21/100):ℝ) =
      ((d:ℝ)^(1297/30000:ℝ))⁻¹ := by
    rw [← Real.rpow_add hd0, ← Real.rpow_add hd0, ← Real.rpow_neg hd0.le]
    norm_num
  apply (h.2.2.smul ((1-γ)⁻¹*sampleAverage (d:=d) w)).mono
  rw [abs_mul]
  have hmean := h.1.trans (mul_le_mul_of_nonneg_left hT
    (by positivity : 0 ≤ 80*(d:ℝ)^(1/6:ℝ)*(K d:ℝ)^4))
  have hb := mul_le_mul hγ4 hmean (abs_nonneg _) (by norm_num)
  apply (mul_le_mul_of_nonneg_right hb (by positivity : 0≤444144*(d:ℝ)^(-(21/100):ℝ))).trans_eq
  dsimp only [directScalarRadius]
  rw [div_eq_mul_inv ((K d:ℝ)^4) ((d:ℝ)^(1297/30000:ℝ)), ← hscale]
  ring

/-- This form replaces the remaining propagated-creation scalar in the
alternative inverse-receiver decomposition. -/
theorem propagated_scalar_probability {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let p := verticalDiagonalPolynomial (d:=d) γ
      QFBound (((1-γ)⁻¹*propagatedCreationMean (horizontalSource c d) v p) • traceFreeIdentity v)
        (directScalarRadius d+scalarMeanErrorRadius d)) := by
  apply ((direct_scalar_probability c ha hc hv).and (direct_mean_sub_propagated_probability c ha hc hv)).mono
  exact .of_forall fun d v h => by
    let γ := aspect d (m d)
    let H := horizontalSource c d
    let p := verticalDiagonalPolynomial (d:=d) γ
    let s := sampleAverage (d:=d) (directSourceWeight H p v)
    let z := propagatedCreationMean H v p
    let Y := traceFreeIdentity v
    have he : ((1-γ)⁻¹*s) • Y-((1-γ)⁻¹*(s-z)) • Y=((1-γ)⁻¹*z) • Y := by module
    change QFBound (((1-γ)⁻¹*z) • Y) _
    rw [←he]
    exact h.1.sub h.2

end EllipsoidFitting.Quantitative.polynomialWitness
