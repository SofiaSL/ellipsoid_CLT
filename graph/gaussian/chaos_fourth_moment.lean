import graph.vertical.gaussian.gradient_smoothing
import graph.gaussian.hermite_differentiation
import Mathlib.MeasureTheory.Function.L2Space

/-! # Fourth moments for homogeneous Gaussian polynomials

For a finite family of polynomials of Hermite degree n, the second moment of
the sum of their squares is at most 9ⁿ times the square of its mean. Gaussian
integration by parts applied to P³ and the number operator gives
the scalar induction, and Cauchy–Schwarz gives the vector-valued version. -/

open MeasureTheory Polynomial Matrix
open scoped BigOperators Classical ENNReal
namespace EllipsoidFitting.Graph.GaussianPolynomialEnergy
open GaussianMehler
variable {d m : ℕ}

/-- The number operator acts by the total Hermite degree. -/
theorem chaos_number (n : ℕ) (P : SamplePoly d m) (hP : P∈chaosSubmodule d n) :
    numberOperator P = (n:ℝ) • P := by
  change ∑ r,creationOperator d r (MvPolynomial.pderiv r P)=(n:ℝ) • P
  apply Submodule.span_induction (p:=fun P _ => ∑r,creationOperator d r (MvPolynomial.pderiv r P)=(n:ℝ) • P) ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨k,hk,rfl⟩
    have H (r : Fin m × Fin d) : creationOperator d r (MvPolynomial.pderiv r (hermiteTensorPolynomial d k))=
        (k r:ℝ) • hermiteTensorPolynomial d k := by
      rw [pderiv_hermiteTensorPolynomial,map_smul]
      by_cases hr : k r=0
      · simp [hr]
      · rw [creation_hermiteTensorPolynomial]
        simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr)]
    simp_rw [H]
    rw [←Finset.sum_smul,←Nat.cast_sum,hk]
  · simp
  · intro x y _ _ hx hy
    simp only [map_add,Finset.sum_add_distrib,hx,hy,smul_add]
  · intro c x _ hx
    simp only [Derivation.map_smul,map_smul,←Finset.smul_sum,hx,smul_comm _ c]

private theorem squared_mean_nonneg (P : SamplePoly d m) : 0 ≤ expectation d m (P^2) := by
  simp only [expectation, LinearMap.coe_mk, AddHom.coe_mk]
  exact integral_nonneg fun _ => by rw [map_pow]; exact sq_nonneg _

private theorem fourth_mean_nonneg (P : SamplePoly d m) : 0 ≤ expectation d m (P^4) := by
  rw [show P^4 = (P^2)^2 by ring]
  exact squared_mean_nonneg _

/-- Cauchy–Schwarz applied to the two squared Gaussian polynomials. -/
private theorem mean_sq_square_le (P Q : SamplePoly d m) :
    expectation d m (P^2 * Q^2) ≤ Real.sqrt (expectation d m (P^4)) *
      Real.sqrt (expectation d m (Q^4)) := by
  let u (W : SamplePoly d m) (v : Fin m → Fin d → ℝ) :=
    (MvPolynomial.eval (fun x => v x.1 x.2) W)^2
  have hp (W : SamplePoly d m) : IsPolyFn (u W) :=
    ⟨W^2, fun _ => (map_pow _ _ _).symm⟩
  have hL (W : SamplePoly d m) : MemLp (u W) (ENNReal.ofReal 2) (gaussianSample d m) := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq (hp W).continuous.aestronglyMeasurable).2 ((hp W).pow 2).integrable
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg
    (by norm_num [Real.holderConjugate_iff] : (2:ℝ).HolderConjugate 2)
    (.of_forall fun x => (sq_nonneg _ : 0 ≤ u P x)) (.of_forall fun x => (sq_nonneg _ : 0 ≤ u Q x))
    (hL P) (hL Q)
  have c (W : SamplePoly d m) : (∫ v, (u W v)^(2:ℝ) ∂gaussianSample d m) = expectation d m (W^4) := by
    simp only [expectation, LinearMap.coe_mk, AddHom.coe_mk]
    apply integral_congr_ae
    filter_upwards with v
    simp only [u, Real.rpow_two, map_pow]
    ring
  rw [c P,c Q,←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at hh
  simpa only [expectation,LinearMap.coe_mk,AddHom.coe_mk,map_mul,map_pow,u] using hh

private theorem zero_chaos_eval (P : SamplePoly d m) (hP : P ∈ chaosSubmodule d 0)
    (x : Fin m × Fin d → ℝ) : MvPolynomial.eval x P = MvPolynomial.eval 0 P := by
  apply Submodule.span_induction (p := fun P _ => MvPolynomial.eval x P = MvPolynomial.eval 0 P) ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨k,hk,rfl⟩
    have hk0 (i : Fin m × Fin d) : k i = 0 := by
      have hh := Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ i)
      omega
    rw [hermiteTensorPolynomial_eval d k x,hermiteTensorPolynomial_eval d k 0]
    simp [hk0]
  · simp
  · intro A B _ _ ha hb
    simp [ha,hb]
  · intro c A _ ha
    simp [MvPolynomial.smul_eval,ha]

/-- For the real Gaussian product sample, a polynomial in homogeneous
chaos n satisfies ‖P‖₄² ≤ 3ⁿ ‖P‖₂². -/
theorem sqrt_fourth_le_three_pow (n : ℕ) (P : SamplePoly d m) (hP : P ∈ chaosSubmodule d n) :
    Real.sqrt (expectation d m (P^4)) ≤ (3:ℝ)^n * expectation d m (P^2) := by
  induction n generalizing P with
  | zero =>
    have hc (k : ℕ) : expectation d m (P^k) = (MvPolynomial.eval 0 P)^k := by
      change (∫ v : Fin m → Fin d → ℝ, MvPolynomial.eval (fun x => v x.1 x.2) (P^k) ∂gaussianSample d m) = _
      simp only [map_pow,zero_chaos_eval P hP]
      simp
    rw [hc 4,hc 2,pow_zero,one_mul,show (MvPolynomial.eval 0 P)^4 = ((MvPolynomial.eval 0 P)^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  | succ n ih =>
    let N : ℝ := n+1
    let D (i : Fin m × Fin d) := MvPolynomial.pderiv i P
    let R := Real.sqrt (expectation d m (P^4))
    have hN : 0 < N := by dsimp [N]; positivity
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hRs : R^2 = expectation d m (P^4) := Real.sq_sqrt (fourth_mean_nonneg _)
    have he : numberOperator P = N • P := by simpa only [N,Nat.cast_succ] using chaos_number (n+1) P hP
    have hgrad := gradient_energy_of_number_eigenvector P N he
    change (d:ℝ)⁻¹ * ∑ i, expectation d m ((D i)^2) = N * expectation d m (P^2) at hgrad
    have hp3 (i : Fin m × Fin d) : MvPolynomial.pderiv i (P^3) * MvPolynomial.pderiv i P =
        (3:ℝ) • (P^2 * (D i)^2) := by
      simp only [MvPolynomial.pderiv_pow,MvPolynomial.smul_eq_C_mul,D]
      norm_num only [Nat.reduceSub, Nat.cast_ofNat, map_ofNat]
      ring
    have hdir := expectation_mul_numberOperator (P^3) P
    rw [he, mul_smul_comm, map_smul,smul_eq_mul,show P^3*P=P^4 by ring] at hdir
    simp only [hp3,map_smul,smul_eq_mul,← Finset.mul_sum] at hdir
    have hs : (∑ i, expectation d m (P^2 * (D i)^2)) ≤
        R*((3:ℝ)^n * ∑ i, expectation d m ((D i)^2)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      exact (mean_sq_square_le P (D i)).trans (mul_le_mul_of_nonneg_left
        (ih (D i) (pderiv_mem_chaosSubmodule d (n+1) P hP i)) hR)
    have hb : N*(R*R) ≤ N*(R*((3:ℝ)^(n+1)*expectation d m (P^2))) := by
      calc
        N*(R*R) = (d:ℝ)⁻¹*(3*∑ i, expectation d m (P^2 * (D i)^2)) := by rw [←sq,hRs]; exact hdir
        _ ≤ (d:ℝ)⁻¹*(3*(R*(3^n*∑ i, expectation d m ((D i)^2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity)
        _ = _ := by
          rw [pow_succ]
          linear_combination (3*R*(3:ℝ)^n) * hgrad
    rcases hR.eq_or_lt with hz|hp
    · change R ≤ _
      rw [←hz]
      exact mul_nonneg (by positivity) (squared_mean_nonneg _)
    · exact le_of_mul_le_mul_left (le_of_mul_le_mul_left hb hN) hp

/-- Fourth moment of a finite family of homogeneous Gaussian polynomials. -/
theorem fourth_hilbert_le_nine_pow {I : Type} [Fintype I] (n : ℕ)
    (P : I → SamplePoly d m) (hP : ∀ i, P i ∈ chaosSubmodule d n) :
    expectation d m ((∑ i, (P i)^2)^2) ≤ (9:ℝ)^n * (expectation d m (∑ i, (P i)^2))^2 := by
  calc
    _ = ∑ i, ∑ j, expectation d m ((P i)^2 * (P j)^2) := by rw [sq,Finset.sum_mul]; simp only [Finset.mul_sum,map_sum]
    _ ≤ ∑ i, ∑ j, (3^n*expectation d m ((P i)^2)) * (3^n*expectation d m ((P j)^2)) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact (mean_sq_square_le (P i) (P j)).trans
        (mul_le_mul (sqrt_fourth_le_three_pow n _ (hP i)) (sqrt_fourth_le_three_pow n _ (hP j))
          (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (squared_mean_nonneg _)))
    _ = _ := by
      rw [map_sum,show (9:ℝ)^n = (3^n)^2 by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num]
      simp only [← Finset.mul_sum,← Finset.sum_mul]
      ring
end EllipsoidFitting.Graph.GaussianPolynomialEnergy
