import graph.original.estimates
import graph.semicircle.recurrence

/-! # Polynomial propagation of the actual activation's horizontal collision errors

The nonlinear Chebyshev coefficients have weighted squared mass at most 16. On a
thin spectral edge, their weighted sum of the exact collision convolutions costs
a factor linear in the activation degree, using its inverse-cube approximation
error to the ReLU.
-/

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative OriginalEstimatesProof

private theorem sum_nonlinear_modes (N : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (2 + N) => 2 ≤ j.val), g j.val =
      ∑ i ∈ Finset.range N, g (i + 2) := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun j => if 2 ≤ j then g j else 0),
    Finset.sum_range_add]
  simp [Finset.sum_range_succ, Nat.add_comm 2]

/-- The degree-weighted energy of the actual nonlinear coefficients, for any finite cutoff. -/
theorem activation_nonlinear_energy (K N : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (2 + N) => 2 ≤ j.val),
      (j.val : ℝ)^2 * (activationCoefficients K j.val)^2 ≤ 16 := by
  rw [sum_nonlinear_modes N (fun j => (j : ℝ)^2 * (activationCoefficients K j)^2)]
  have h := positiveLocalizedOffspringCoefficients_quadratic_bound K N
  simpa [positiveLocalizedOffspringCoefficients_nonlinear, activationCoefficients,
    Nat.cast_add] using h

/-- Mode-dependent Euclidean operator radii enter the activation error through their
quadratically weighted sum. The coefficient factor four is independent of the degree. -/
theorem activation_horizon_of_mode_errors {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (K : ℕ) (f : DerivationTree →₀ ℝ) (e : ℕ → ℝ)
    (hmodes : ∀ j, 2 ≤ j → j ≤ 12*K+2 → QFBound (semicircleError f j v) (e j)) :
    QFBound (horizonErr (activationCoefficients K 0) (positiveLocalizedActivation K)
        (evaluate v f) (evaluateFramed v (properHorizontalPolynomial (activationCoefficients K)
          (12*K+2) f)))
      (4 * Real.sqrt (∑ j ∈ Finset.univ.filter (fun j : Fin (12*K+2+1) => 2 ≤ j.val),
        (e j.val / (j.val : ℝ))^2)) := by
  let J := Finset.univ.filter (fun j : Fin (12*K+2+1) => 2 ≤ j.val)
  let b := activationCoefficients K
  rw [positiveLocalizedActivation_eq_variancePolynomial, horizonErr_variancePolynomial v _
    (activationCoefficients_one K)]
  have hs := QFBound.sum J (fun j hj =>
    (hmodes j.val (Finset.mem_filter.mp hj).2 (Nat.le_of_lt_succ j.isLt)).smul (b j.val))
  apply hs.mono
  let x := fun j : Fin (12*K+2+1) => (j.val : ℝ) * |b j.val|
  let y := fun j : Fin (12*K+2+1) => e j.val / (j.val : ℝ)
  have hx : ∑ j ∈ J, x j ^ 2 ≤ 16 := by
    have h := activation_nonlinear_energy K (12*K+1)
    rw [show 2+(12*K+1) = 12*K+2+1 by omega] at h
    simpa only [J, x, b, mul_pow, sq_abs] using h
  have hxy : ∑ j ∈ J, |b j.val| * e j.val = ∑ j ∈ J, x j * y j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
    have hj0 : (j.val : ℝ) ≠ 0 := by exact_mod_cast (show j.val ≠ 0 by omega)
    dsimp [x, y]
    field_simp
  rw [hxy]
  have hy : 0 ≤ ∑ j ∈ J, (y j)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h := (Finset.sum_mul_sq_le_sq_mul_sq J x y).trans (mul_le_mul_of_nonneg_right hx hy)
  have hroot := Real.le_sqrt_of_sq_le h
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show Real.sqrt 16 = 4 by norm_num] at hroot
  exact hroot

/-- On a thin spectral edge the Chebyshev convolution grows quadratically in the
mode index when every full, signed collision matrix has norm at most `r`. -/
private theorem mode_bound_of_collision_norms {d m D j : ℕ} (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) {τ r : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hscale : (D : ℝ)^2 * τ ≤ 1) (hr : 0 ≤ r) (hj : 0 < j) (hjD : j ≤ D)
    (hQ : QFBound (evaluate v f) (2 + τ))
    (hc : ∀ s ∈ Finset.Ico 1 D, ‖semicircleCollision f s v‖ ≤ r) :
    QFBound (semicircleError f j v) ((j : ℝ)^2 * Real.exp 2 * r) := by
  let R := 1 + τ/2
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hspec : QFBound (evaluate v f) (2*R) := by
    rw [show 2 * R = 2 + τ by dsimp [R]; ring]
    exact hQ
  have hD : (D : ℝ) * Real.sqrt τ ≤ 1 := by
    have hsq : ((D : ℝ) * Real.sqrt τ)^2 ≤ 1 := by rwa [mul_pow, Real.sq_sqrt hτ]
    nlinarith [sq_nonneg ((D : ℝ) * Real.sqrt τ - 1)]
  have hratio (n : ℕ) (hn : n ≤ D) : chebRatio R ^ n ≤ Real.exp 2 := by
    apply (chebRatio_edge_pow_le_exp hτ hτ1 n).trans
    apply Real.exp_le_exp.mpr
    linarith only [hD, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn : (n : ℝ) ≤ D) (Real.sqrt_nonneg τ)]
  have hsub : Finset.Ico 1 j ⊆ Finset.Ico 1 D := Finset.Ico_subset_Ico_right hjD
  apply (semicircleError_QFBound_of_collisions_chebRatio f hj v hR hspec (fun _ => r)
    (fun s hs => hc s (hsub hs))).mono
  calc
    _ ≤ (Finset.Ico 1 j).card • ((j : ℝ) * Real.exp 2 * r) := by
      apply Finset.sum_le_card_nsmul
      intro s hs
      have h₁ : j-1-s+1 ≤ j := by omega
      have h₂ : j-1-s ≤ D := by omega
      apply mul_le_mul_of_nonneg_right _ hr
      exact mul_le_mul (Nat.cast_le.mpr h₁) (hratio _ h₂)
        (pow_nonneg (zero_le_one.trans (one_le_chebRatio hR)) _) (Nat.cast_nonneg _)
    _ ≤ (j : ℝ) * ((j : ℝ) * Real.exp 2 * r) := by
      rw [Nat.card_Ico, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
    _ = _ := by ring

/-- Witness-specific collision bound for the full activation horizon. All the
collisions retain their signed coefficients and the backtracking subtraction.
The transfer loses only `4 exp(2) D √(D+1)` at degree `D = 12 K + 2`. -/
theorem activation_horizon_of_collision_norms {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (K : ℕ) (f : DerivationTree →₀ ℝ) {τ r : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hscale : ((12*K+2 : ℕ) : ℝ)^2 * τ ≤ 1) (hr : 0 ≤ r)
    (hQ : QFBound (evaluate v f) (2 + τ))
    (hc : ∀ s ∈ Finset.Ico 1 (12*K+2), ‖semicircleCollision f s v‖ ≤ r) :
    let D := 12*K+2
    QFBound (horizonErr (activationCoefficients K 0) (positiveLocalizedActivation K)
        (evaluate v f) (evaluateFramed v (properHorizontalPolynomial (activationCoefficients K) D f)))
      (4 * (Real.sqrt ((D : ℝ)+1) * D * Real.exp 2 * r)) := by
  let D := 12*K+2
  let J := Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val)
  let e := fun j : ℕ => (j : ℝ)^2 * Real.exp 2 * r
  have hmode : ∀ j, 2 ≤ j → j ≤ D → QFBound (semicircleError f j v) (e j) :=
    fun j hj hjD => mode_bound_of_collision_norms v f hτ hτ1 hscale hr (by omega) hjD hQ hc
  apply (activation_horizon_of_mode_errors v K f e hmode).mono
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  have hcount : (J.card : ℝ) ≤ (D : ℝ)+1 := by
    have h := Finset.card_le_univ J
    simpa using (Nat.cast_le.mpr h : (J.card : ℝ) ≤ Fintype.card (Fin (D+1)))
  calc
    _ ≤ J.card • ((D : ℝ) * Real.exp 2 * r)^2 := by
      apply Finset.sum_le_card_nsmul
      intro j hj
      have hj₂ : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
      have hj₀ : (j.val : ℝ) ≠ 0 := by exact_mod_cast (show j.val ≠ 0 by omega)
      have hquot : e j.val / (j.val : ℝ) = (j.val : ℝ) * Real.exp 2 * r := by
        dsimp [e]; field_simp
      rw [hquot]
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)) (Real.exp_nonneg _)) hr
    _ ≤ ((D : ℝ)+1) * ((D : ℝ) * Real.exp 2 * r)^2 := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcount (sq_nonneg _)
    _ = (Real.sqrt ((D : ℝ)+1) * D * Real.exp 2 * r)^2 := by
      simp only [mul_pow, Real.sq_sqrt (show 0 ≤ (D : ℝ)+1 by positivity)]
      ring

private theorem relu_nonlinear_weighted_abs {j : ℕ} (hj : 2 ≤ j) :
    (j : ℝ)^2 * |chebCoeff outerF j| ≤ 8 := by
  let k := (j-2)/2
  have h : j = 2*k+2 ∨ j = 2*k+3 := by dsimp [k]; omega
  rcases h with h | h
  · rw [h, chebCoeff_outerF_even, abs_div, abs_mul, abs_pow]
    rw [abs_of_pos (show 0 < Real.pi * (2 * (k : ℝ)+1) * (2*k+5) by positivity)]
    norm_num only [abs_neg, abs_one, one_pow, one_mul, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hk := Nat.cast_nonneg (α := ℝ) k
    have hpi := mul_le_mul_of_nonneg_right (le_of_lt Real.pi_gt_three)
      (show 0 ≤ (2*(k:ℝ)+1)*(2*k+5) by positivity)
    nlinarith [sq_nonneg (k:ℝ)]
  · rw [h, chebCoeff_outerF_odd, abs_zero, mul_zero]
    norm_num

/-- The finite coefficient error from the limiting ReLU has absolute mass at
most `90000 / (2 K + 1)`. Bessel uses its actual squared approximation error. -/
private theorem activation_relu_l1_error (K : ℕ)
    (J : Finset (Fin (12*K+2+1))) (hJ : ∀ j ∈ J, 2 ≤ j.val) :
    (∑ j ∈ J, |activationCoefficients K j.val - chebCoeff outerF j.val|) *
      (2*(K : ℝ)+1) ≤ 90000 := by
  let p := positiveLocalizedActivation K
  let t := 2*(K:ℝ)+1
  let err := fun j : Fin (12*K+2+1) => activationCoefficients K j.val - chebCoeff outerF j.val
  have ht : 0 < t := by dsimp [t]; positivity
  have hF := continuous_outerF
  have hb := sum_chebCoeff_sq_le_integral_sq (f := fun x => p.eval x - outerF x)
    (by fun_prop) (J.image Fin.val)
  rw [Finset.sum_image (fun _ _ _ _ he => Fin.ext he)] at hb
  have hsub (j : Fin (12*K+2+1)) (hj : j ∈ J) :
      chebCoeff (fun x => p.eval x - outerF x) j.val = err j := by
    have hne : j.val ≠ 1 := by have := hJ j hj; omega
    simp only [err, activationCoefficients, ite_eq_right hne, chebCoeff, sub_mul]
    exact integral_sub
      (integrable_mul_semicircleDensity (g := fun x => p.eval x * (Chebyshev.U ℝ j.val).eval (x/2))
        (by fun_prop))
      (integrable_mul_semicircleDensity (g := fun x => outerF x * (Chebyshev.U ℝ j.val).eval (x/2))
        (by fun_prop))
  have hsum : ∑ j ∈ J, (err j)^2 ≤ (4 * 16386 ^ 2 + 8 * 16386 + 9) / t^3 := by
    calc
      _ = ∑ j ∈ J, (chebCoeff (fun x => p.eval x - outerF x) j.val)^2 := by
        exact Finset.sum_congr rfl (fun j hj => by rw [hsub j hj])
      _ ≤ _ := hb.trans (positiveLocalizedActivation_squaredError_le K)
  have hcount : (J.card : ℝ) ≤ 6*t := by
    have h := (Nat.cast_le.mpr (Finset.card_le_univ J) :
      (J.card : ℝ) ≤ Fintype.card (Fin (12*K+2+1)))
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
    dsimp [t]; linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq J (fun j => |err j|) (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, sq_abs, Finset.sum_const, nsmul_eq_mul] at hcs
  have hbound := hcs.trans (mul_le_mul hsum hcount (Nat.cast_nonneg _) (by positivity))
  change (∑ j ∈ J, |err j|)*t ≤ 90000
  have hsquare : ((∑ j ∈ J, |err j|)*t)^2 ≤ 90000^2 := by
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_right hbound (sq_nonneg t)).trans
    field_simp
    nlinarith only [pow_pos ht 3]
  nlinarith only [hsquare, sq_nonneg ((∑ j ∈ J, |err j|)*t-90000)]

/-- At the constructed activation degree `D=12 K+2`, the absolute nonlinear
coefficient sum weighted by `j²` grows at most linearly in `D`. -/
theorem activation_second_weighted_abs (K : ℕ) :
    let D := 12*K+2
    (∑ j ∈ Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val),
      (j.val : ℝ)^2 * |activationCoefficients K j.val|) ≤ 540008 * ((D : ℝ)+1) := by
  let D := 12*K+2
  let J := Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val)
  let t := 2*(K:ℝ)+1
  let u := (D : ℝ)+1
  let err := fun j : Fin (D+1) => |activationCoefficients K j.val - chebCoeff outerF j.val|
  have hsum := activation_relu_l1_error K J (fun _ hj => (Finset.mem_filter.mp hj).2)
  change (∑ j ∈ J, err j)*t ≤ 90000 at hsum
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hut : u ≤ 6*t := by dsimp [u,D,t]; push_cast; linarith
  have hcount : (J.card : ℝ) ≤ u := by
    have h := Finset.card_le_univ J
    simpa [u] using (Nat.cast_le.mpr h : (J.card : ℝ) ≤ Fintype.card (Fin (D+1)))
  change (∑ j ∈ J, _) ≤ 540008*u
  calc
    _ ≤ ∑ j ∈ J, (8 + (u*(6*t))*err j) := by
      apply Finset.sum_le_sum
      intro j hj
      have ha : |activationCoefficients K j.val| ≤ |chebCoeff outerF j.val| + err j := by
        simpa only [err, add_sub_cancel] using abs_add_le (chebCoeff outerF j.val)
          (activationCoefficients K j.val - chebCoeff outerF j.val)
      have hju : (j.val : ℝ) ≤ u := by
        exact (Nat.cast_lt.mpr j.isLt).le.trans_eq (by simp [u])
      have hp : (j.val : ℝ)^2 ≤ u*(6*t) := by
        rw [pow_two]
        exact mul_le_mul hju (hju.trans hut) (Nat.cast_nonneg _) hu
      calc
        _ ≤ (j.val : ℝ)^2 * (|chebCoeff outerF j.val| + err j) :=
          mul_le_mul_of_nonneg_left ha (sq_nonneg _)
        _ ≤ _ := by
          rw [mul_add]
          exact add_le_add (relu_nonlinear_weighted_abs (Finset.mem_filter.mp hj).2)
            (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      nlinarith only [hcount, mul_le_mul_of_nonneg_left hsum hu]

/-- Combining the exact ReLU comparison with the collision convolution makes
the propagation cost linear in the actual activation degree. -/
theorem activation_horizon_linear_of_collision_norms {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (K : ℕ) (f : DerivationTree →₀ ℝ) {τ r : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hscale : ((12*K+2 : ℕ) : ℝ)^2 * τ ≤ 1) (hr : 0 ≤ r)
    (hQ : QFBound (evaluate v f) (2 + τ))
    (hc : ∀ s ∈ Finset.Ico 1 (12*K+2), ‖semicircleCollision f s v‖ ≤ r) :
    let D := 12*K+2
    QFBound (horizonErr (activationCoefficients K 0) (positiveLocalizedActivation K)
        (evaluate v f) (evaluateFramed v (properHorizontalPolynomial (activationCoefficients K) D f)))
      (540008 * ((D : ℝ)+1) * Real.exp 2 * r) := by
  let D := 12*K+2
  let J := Finset.univ.filter (fun j : Fin (D+1) => 2 ≤ j.val)
  have hm (j : Fin (D+1)) (hj : j ∈ J) := mode_bound_of_collision_norms v f hτ hτ1
    hscale hr (show 0 < j.val by have := (Finset.mem_filter.mp hj).2; omega)
    (Nat.le_of_lt_succ j.isLt) hQ hc
  dsimp only
  rw [positiveLocalizedActivation_eq_variancePolynomial, horizonErr_variancePolynomial v _
    (activationCoefficients_one K)]
  apply (QFBound.sum J (fun j hj => (hm j hj).smul (activationCoefficients K j.val))).mono
  calc
    _ = (∑ j ∈ J, (j.val : ℝ)^2 * |activationCoefficients K j.val|) * (Real.exp 2*r) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := by
      rw [mul_assoc (540008*((D:ℝ)+1))]
      exact mul_le_mul_of_nonneg_right (activation_second_weighted_abs K) (by positivity)

/-- The Gaussian failure event for the polynomial horizon is covered by the seed
spectral-edge failure and the failure of a full signed collision norm. -/
theorem activation_horizon_failure_le_collision_failure (d m K : ℕ)
    (f : DerivationTree →₀ ℝ) {τ r : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hscale : ((12*K+2 : ℕ) : ℝ)^2 * τ ≤ 1) (hr : 0 ≤ r) :
    let D := 12*K+2
    gaussianSample d m {v | ¬ QFBound (horizonErr (activationCoefficients K 0)
        (positiveLocalizedActivation K) (evaluate v f) (evaluateFramed v
          (properHorizontalPolynomial (activationCoefficients K) D f)))
      (540008 * ((D : ℝ)+1) * Real.exp 2 * r)} ≤
      gaussianSample d m {v | ¬ QFBound (evaluate v f) (2 + τ)} +
      gaussianSample d m {v | ∃ s ∈ Finset.Ico 1 D, r < ‖semicircleCollision f s v‖} := by
  dsimp only
  apply le_trans (measure_mono ?_) (measure_union_le _ _)
  intro v hv
  by_contra hout
  apply hv
  apply activation_horizon_linear_of_collision_norms v K f hτ hτ1 hscale hr
  · by_contra hQ
    exact hout (Or.inl hQ)
  · intro s hs
    exact le_of_not_gt (fun h => hout (Or.inr ⟨s, hs, h⟩))

end EllipsoidFitting.Graph.ProperRecursion
