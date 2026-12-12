import graph.mp.cyclic_root_series_bound
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Even cyclic detector sum bound

This module collects the following parts, each in its own section:

- `core_power_detector_bound`: Uniform variance compensation for every rooted MP core power
- `core_series_detector_bound`: Signed detector bounds for complete series in the MP core variable
- `even_cyclic_detector_sum_bound`: The full finite even cyclic detector sum costs only a polynomial
-/

/-! ## `core_power_detector_bound` -/

section

/-! # Uniform variance compensation for every rooted MP core power

Both odd and even powers keep their exact square-root variance weight.
The resulting finite-mode bound applies after complete strip families
have been resummed, retaining all signs of the original detector.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

noncomputable def mpCorePowerRootFunctional (M : ℕ → ℝ) (p : ℝ[X]) (j : ℕ) : ℝ :=
  ∑ k∈Finset.range (p.natDegree+1),(k : ℝ)*p.coeff k*
    PowerSeries.coeff k ((mpCoreTreeSeries M)^j)

theorem mpCorePowerRootFunctional_zero (M : ℕ → ℝ) (p : ℝ[X]) :
    mpCorePowerRootFunctional M p 0=0 := by
  apply Finset.sum_eq_zero
  intro k _
  cases k <;> simp [PowerSeries.coeff_one]

theorem mpCorePowerRootFunctional_compensate {γ : ℝ} {M : ℕ → ℝ}
    (hM : IsMPMomentRecurrence γ M) (p : ℝ[X]) (j : ℕ) :
    γ^j*mpCorePowerRootFunctional M p j=
      mpMomentFunctional γ (p.derivative*((X-1)*mpMonicOrthogonal γ j-
        mpMonicOrthogonal γ (j+1))) := by
  rw [←mpCoreTreeSeries_rooted_polynomial_functional hM p j,
    mpCorePowerRootFunctional,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The genuine cyclic boundary identity supplies one full variance
factor before the two neighboring MP modes are bounded. -/
theorem mpCorePowerRootFunctional_detector_compensated_abs_le
    {γ : ℝ} {M : ℕ → ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hM : IsMPMomentRecurrence γ M) (n j : ℕ) :
    |(Real.sqrt γ)^j*mpCorePowerRootFunctional M ((mpOrthogonal γ (n+1))^2) j| ≤
      8*((n+1 : ℕ) : ℝ)*((j+2*n+2 : ℕ) : ℝ)^4*γ^(n+1) := by
  cases j with
  | zero =>
    rw [mpCorePowerRootFunctional_zero,mul_zero,abs_zero]
    positivity
  | succ r =>
    let s:=Real.sqrt γ
    let L:=r+1+2*n+2
    let K : ℝ:=4*((n+1 : ℕ) : ℝ)*(L : ℝ)^4
    have hs0 : 0 < s := Real.sqrt_pos.2 hγ
    have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr hγ1
    have hsq : s^2=γ := Real.sq_sqrt hγ.le
    have hK : 0 ≤ K := by positivity
    have ha : |mpMomentFunctional γ (mpMonicOrthogonal γ (r+1)*
        ((mpOrthogonal γ (n+1))^2).derivative)| ≤ K*s^(r+1+2*n+1) :=
      mpMomentFunctional_monic_square_derivative_abs_le hγ.le hγ1 n (r+1)
    have hb := mpMomentFunctional_monic_square_derivative_abs_le hγ.le hγ1 n r
    have hpoly : 4*((n+1 : ℕ) : ℝ)*((r+2*n+2 : ℕ) : ℝ)^4 ≤ K := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      exact_mod_cast (by dsimp [L];omega : r+2*n+2 ≤ L)
    have hv : γ*s^(r+2*n+1)=s^(r+1)*γ^(n+1) := by
      rw [←hsq,←pow_add,←pow_mul,←pow_add]
      congr 1
      omega
    have hv' : γ*s^(r+1+2*n+1) ≤ s^(r+1)*γ^(n+1) := by
      calc
        _=(γ*s^(r+2*n+1))*s := by
          rw [show r+1+2*n+1=(r+2*n+1)+1 by omega,pow_succ]
          ring
        _≤γ*s^(r+2*n+1) := mul_le_of_le_one_right (by positivity) hs1
        _=_ := hv
    have ha' : γ*|mpMomentFunctional γ (mpMonicOrthogonal γ (r+1)*
        ((mpOrthogonal γ (n+1))^2).derivative)| ≤ K*(s^(r+1)*γ^(n+1)) := by
      calc
        _≤γ*(K*s^(r+1+2*n+1)) := mul_le_mul_of_nonneg_left ha hγ.le
        _=K*(γ*s^(r+1+2*n+1)) := by ring
        _≤_ := mul_le_mul_of_nonneg_left hv' hK
    have hb' : γ*|mpMomentFunctional γ (mpMonicOrthogonal γ r*
        ((mpOrthogonal γ (n+1))^2).derivative)| ≤ K*(s^(r+1)*γ^(n+1)) := by
      calc
        _≤γ*((4*((n+1 : ℕ) : ℝ)*((r+2*n+2 : ℕ) : ℝ)^4)*s^(r+2*n+1)) :=
          mul_le_mul_of_nonneg_left hb hγ.le
        _≤γ*(K*s^(r+2*n+1)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpoly (by positivity)) hγ.le
        _=K*(s^(r+1)*γ^(n+1)) := by rw [←hv];ring
    have hbig : |γ^(r+1)*mpCorePowerRootFunctional M ((mpOrthogonal γ (n+1))^2) (r+1)| ≤
        s^(r+1)*(2*K*γ^(n+1)) := by
      rw [mpCorePowerRootFunctional_compensate hM,
        mpMonicOrthogonal_cyclic_root_kernel γ r]
      rw [mul_comm _ (C γ*_),mul_assoc,mpMomentFunctional_C_mul,add_mul,map_add,
        abs_mul,abs_of_pos hγ]
      calc
        _≤γ*(|mpMomentFunctional γ (mpMonicOrthogonal γ (r+1)*
            ((mpOrthogonal γ (n+1))^2).derivative)|+
          |mpMomentFunctional γ (mpMonicOrthogonal γ r*
            ((mpOrthogonal γ (n+1))^2).derivative)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hγ.le
        _≤ K*(s^(r+1)*γ^(n+1))+K*(s^(r+1)*γ^(n+1)) := by
          rw [mul_add]
          exact add_le_add ha' hb'
        _=_ := by ring
    have hnorm : |γ^(r+1)*mpCorePowerRootFunctional M ((mpOrthogonal γ (n+1))^2) (r+1)|=
        s^(r+1)*|s^(r+1)*mpCorePowerRootFunctional M ((mpOrthogonal γ (n+1))^2) (r+1)| := by
      rw [←hsq,←pow_mul,show 2*(r+1)=(r+1)+(r+1) by omega,pow_add,
        mul_assoc,abs_mul,abs_of_pos (pow_pos hs0 _)]
    rw [hnorm] at hbig
    have hsmall:=(mul_le_mul_iff_right₀ (pow_pos hs0 (r+1))).mp hbig
    convert hsmall using 1
    dsimp only [K,L]
    ring

/-- Only the finite, already-resummed T-mode weights are made absolute.
The original polynomial coefficient signs remain inside every mode. -/
theorem mpCorePowerRootFunctional_weighted_detector_sum_abs_le
    {γ : ℝ} {M : ℕ → ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hM : IsMPMomentRecurrence γ M) (n L : ℕ) (w : ℕ → ℝ) :
    |∑ j∈Finset.range (L+1),w j*(Real.sqrt γ)^j*
        mpCorePowerRootFunctional M ((mpOrthogonal γ (n+1))^2) j| ≤
      (8*((n+1 : ℕ) : ℝ)*((L+2*n+2 : ℕ) : ℝ)^4*γ^(n+1))*
        (∑ j∈Finset.range (L+1),|w j|) := by
  let B : ℝ:=8*((n+1 : ℕ) : ℝ)*((L+2*n+2 : ℕ) : ℝ)^4*γ^(n+1)
  have ht (j : ℕ) (hj : j∈Finset.range (L+1)) :
      |w j*(Real.sqrt γ)^j*mpCorePowerRootFunctional M ((mpOrthogonal γ (n+1))^2) j|≤ B*|w j| := by
    have hjL : j ≤ L := by have hh:=Finset.mem_range.mp hj;omega
    have hp := mpCorePowerRootFunctional_detector_compensated_abs_le hγ hγ1 hM n j
    have hB : 8*((n+1 : ℕ) : ℝ)*((j+2*n+2 : ℕ) : ℝ)^4*γ^(n+1) ≤ B := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hγ.le _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast (show j+2*n+2 ≤ L+2*n+2 by omega)) _
    rw [mul_assoc,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hp.trans hB) (abs_nonneg _)).trans_eq (mul_comm _ _)
  calc
    _≤∑ j∈Finset.range (L+1),|w j*(Real.sqrt γ)^j*
        mpCorePowerRootFunctional M ((mpOrthogonal γ (n+1))^2) j| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ j∈Finset.range (L+1),B*|w j| := Finset.sum_le_sum ht
    _=_ := by rw [Finset.mul_sum]

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `core_series_detector_bound` -/

section

/-! # Signed detector bounds for complete series in the MP core variable

Only finitely many coefficients of the fully resummed core series enter
the original detector. Their weighted norm is taken after substitution
has been identified, retaining every original polynomial coefficient sign.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

noncomputable def mpSeriesRootFunctional (p : ℝ[X]) (S : PowerSeries ℝ) : ℝ :=
  ∑ k∈Finset.range (p.natDegree+1),(k : ℝ)*p.coeff k*PowerSeries.coeff k S

noncomputable def mpSeriesTruncatedNorm (h : ℝ) (L : ℕ) (S : PowerSeries ℝ) : ℝ :=
  ∑ j∈Finset.range (L+1),|PowerSeries.coeff j S| *h^j

theorem mpCoreTreeSeries_pow_coeff_eq_zero (M : ℕ → ℝ) (k j : ℕ) (hkj : k < j) :
    PowerSeries.coeff k ((mpCoreTreeSeries M)^j)=0 := by
  rw [mpCoreTreeSeries,mul_pow,PowerSeries.coeff_X_pow_mul',ite_eq_right (by omega)]

theorem mpCoreSeries_subst_coeff (M : ℕ → ℝ) (S : PowerSeries ℝ)
    (k L : ℕ) (hk : k ≤ L) :
    PowerSeries.coeff k (S.subst (mpCoreTreeSeries M))=
      ∑ j∈Finset.range (L+1),PowerSeries.coeff j S*
        PowerSeries.coeff k ((mpCoreTreeSeries M)^j) := by
  have hc : PowerSeries.constantCoeff (mpCoreTreeSeries M)=0 := by
    simp [mpCoreTreeSeries]
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hc)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro j hj
  by_contra hnot
  have hkj : k < j := by
    have hh : ¬j < L+1 := fun hh => hnot (Finset.mem_range.mpr hh)
    omega
  apply hj
  change PowerSeries.coeff j S*PowerSeries.coeff k ((mpCoreTreeSeries M)^j)=0
  rw [mpCoreTreeSeries_pow_coeff_eq_zero M k j hkj,mul_zero]

/-- The full substitution is converted to a finite T-mode sum before
any mode is estimated. The cutoff is only the actual detector degree. -/
theorem mpSeriesRootFunctional_subst_core (M : ℕ → ℝ) (p : ℝ[X])
    (S : PowerSeries ℝ) (L : ℕ) (hL : p.natDegree ≤ L) :
    mpSeriesRootFunctional p (S.subst (mpCoreTreeSeries M))=
      ∑ j∈Finset.range (L+1),PowerSeries.coeff j S*mpCorePowerRootFunctional M p j := by
  unfold mpSeriesRootFunctional
  calc
    _=∑ k∈Finset.range (p.natDegree+1),∑ j∈Finset.range (L+1),
        PowerSeries.coeff j S*((k : ℝ)*p.coeff k*
          PowerSeries.coeff k ((mpCoreTreeSeries M)^j)) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkL : k ≤ L := by have hh:=Finset.mem_range.mp hk;omega
      rw [mpCoreSeries_subst_coeff M S k L hkL,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _=∑ j∈Finset.range (L+1),∑ k∈Finset.range (p.natDegree+1),
        PowerSeries.coeff j S*((k : ℝ)*p.coeff k*
          PowerSeries.coeff k ((mpCoreTreeSeries M)^j)) := Finset.sum_comm
    _=_ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [mpCorePowerRootFunctional,Finset.mul_sum]

/-- A complete resummed series is controlled by its truncated coefficient
norm at the variance radius, with polynomial detector loss. -/
theorem mpSeriesRootFunctional_subst_core_detector_abs_le
    {γ : ℝ} {M : ℕ → ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hM : IsMPMomentRecurrence γ M) (n : ℕ) (S : PowerSeries ℝ) (L : ℕ)
    (hL : ((mpOrthogonal γ (n+1))^2).natDegree ≤ L) :
    |mpSeriesRootFunctional ((mpOrthogonal γ (n+1))^2) (S.subst (mpCoreTreeSeries M))| ≤
      (8*((n+1 : ℕ) : ℝ)*((L+2*n+2 : ℕ) : ℝ)^4*γ^(n+1))*
        mpSeriesTruncatedNorm (Real.sqrt γ)⁻¹ L S := by
  let s:=Real.sqrt γ
  have hs0 : 0 < s := Real.sqrt_pos.2 hγ
  let w : ℕ → ℝ:=fun j=>PowerSeries.coeff j S*(s⁻¹)^j
  have he : mpSeriesRootFunctional ((mpOrthogonal γ (n+1))^2)
      (S.subst (mpCoreTreeSeries M))=
      ∑ j∈Finset.range (L+1),w j*s^j*
        mpCorePowerRootFunctional M ((mpOrthogonal γ (n+1))^2) j := by
    rw [mpSeriesRootFunctional_subst_core M _ S L hL]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [w]
    rw [mul_assoc (PowerSeries.coeff j S),←mul_pow,inv_mul_cancel₀ hs0.ne',one_pow,mul_one]
  have hw : (∑ j∈Finset.range (L+1),|w j|)=mpSeriesTruncatedNorm s⁻¹ L S := by
    apply Finset.sum_congr rfl
    intro j _
    rw [show w j=PowerSeries.coeff j S*(s⁻¹)^j from rfl,abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hs0.le) j)]
  rw [he]
  have h:=mpCorePowerRootFunctional_weighted_detector_sum_abs_le hγ hγ1 hM n L w
  rw [hw] at h
  exact h

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `even_cyclic_detector_sum_bound` -/

section

/-! # The full finite even cyclic detector sum costs only a polynomial

Every literal core length keeps its required variance compensation. Summing
all admissible positive lengths, including the cyclic 1/(2 ell) root weight,
costs only a sixth-degree polynomial. No graph-family identification is
asserted by this scalar formal-series estimate.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

theorem mpEvenCyclicRootFunctional_weighted_detector_sum_abs_le
    {γ : ℝ} {M : ℕ → ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hM : IsMPMomentRecurrence γ M) (n : ℕ) (w : ℕ → ℝ)
    (hw : ∀ r∈Finset.range (n+1),|w r|≤1) :
    |∑ r∈Finset.range (n+1),w r*
        mpEvenCyclicRootFunctional γ M ((mpOrthogonal γ (n+1))^2) (r+1)| ≤
      8*((n+1 : ℕ) : ℝ)^2*((4*n+4 : ℕ) : ℝ)^4*γ^(n+1) := by
  let A : ℝ := 8*((n+1 : ℕ) : ℝ)*((4*n+4 : ℕ) : ℝ)^4*γ^(n+1)
  have ht (r : ℕ) (hr : r∈Finset.range (n+1)) :
      |w r*mpEvenCyclicRootFunctional γ M ((mpOrthogonal γ (n+1))^2) (r+1)|≤ A := by
    have hrn : r≤ n := by have hh := Finset.mem_range.mp hr;omega
    have hbase : ((2*(r+1)+2*n+2 : ℕ) : ℝ)≤((4*n+4 : ℕ) : ℝ) := by
      exact_mod_cast (show 2*(r+1)+2*n+2≤4*n+4 by omega)
    have hpoly := pow_le_pow_left₀ (Nat.cast_nonneg (2*(r+1)+2*n+2)) hbase 4
    rw [abs_mul]
    calc
      _≤1*|mpEvenCyclicRootFunctional γ M ((mpOrthogonal γ (n+1))^2) (r+1)| :=
        mul_le_mul_of_nonneg_right (hw r hr) (abs_nonneg _)
      _=|mpEvenCyclicRootFunctional γ M ((mpOrthogonal γ (n+1))^2) (r+1)| := one_mul _
      _≤8*((n+1 : ℕ) : ℝ)*((2*(r+1)+2*n+2 : ℕ) : ℝ)^4*γ^(n+1) :=
        mpEvenCyclicRootFunctional_detector_abs_le hγ hγ1 hM n r
      _≤ A := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpoly (by positivity)) (pow_nonneg hγ.le _)
  calc
    _≤∑ r∈Finset.range (n+1),|w r*
        mpEvenCyclicRootFunctional γ M ((mpOrthogonal γ (n+1))^2) (r+1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑ _r∈Finset.range (n+1),A := Finset.sum_le_sum ht
    _=((n+1 : ℕ) : ℝ)*A := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    _=_ := by dsimp [A];ring

theorem mpEvenCyclicRootFunctional_unrooted_detector_sum_abs_le
    {γ : ℝ} {M : ℕ → ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hM : IsMPMomentRecurrence γ M) (n : ℕ) :
    |∑ r∈Finset.range (n+1),((2*(r+1) : ℕ) : ℝ)⁻¹*
        mpEvenCyclicRootFunctional γ M ((mpOrthogonal γ (n+1))^2) (r+1)| ≤
      8*((n+1 : ℕ) : ℝ)^2*((4*n+4 : ℕ) : ℝ)^4*γ^(n+1) := by
  apply mpEvenCyclicRootFunctional_weighted_detector_sum_abs_le hγ hγ1 hM
  intro r _
  rw [abs_of_nonneg (by positivity : 0≤((2*(r+1) : ℕ) : ℝ)⁻¹)]
  have hb : (1 : ℝ)≤((2*(r+1) : ℕ) : ℝ) := by exact_mod_cast (show 1≤2*(r+1) by omega)
  simpa only [inv_one] using inv_anti₀ (by norm_num : (0 : ℝ)<1) hb

end EllipsoidFitting.Graph.MPInverse

end
