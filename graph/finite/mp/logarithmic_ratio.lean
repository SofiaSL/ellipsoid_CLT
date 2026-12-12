import graph.mp.orthogonal_window_criterion
import quantitative.scalars

/-!
# Logarithmic ratio

This module collects the following parts, each in its own section:

- `orthogonal_polynomial`: Orthogonal detectors tuned to the exact finite-label MP baseline
- `coefficient_bound`: Coarse coefficients of the actual finite MP detector
- `window_transfer`: The exact finite matching window implies the original target window
- `window_detector`: Actual two-sided spectral detection with the finite matching polynomial
- `parameter_bounds`: Uniform finite-baseline parameters and exact detector variance
- `high_defect_gain`: Dimension suppression of a logarithmic high-defect cutoff
- `logarithmic_ratio`: The exact finite MP leading mass pays the full probability budget
-/

/-! ## `orthogonal_polynomial` -/

section

/-! # Orthogonal detectors tuned to the exact finite-label MP baseline

The true finite matching normalization is a=1-1/d, with effective aspect
γ/a. Scaling the actual polynomial before the signed moment sum preserves
its exact Jacobi cancellation, with no coefficient perturbation error.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

noncomputable def finiteMPOrthogonal (a γ : ℝ) (n : ℕ) : ℝ[X] :=
  C (a^n)*(mpOrthogonal (γ/a) n).comp (C a⁻¹*X)

/-- Exact pullback to the finite baseline's spectral variable. -/
theorem finiteMPOrthogonal_comp_scale {a : ℝ} (ha : a≠0) (γ : ℝ) (n : ℕ) :
    (finiteMPOrthogonal a γ n).comp (C a*X)=C (a^n)*mpOrthogonal (γ/a) n := by
  have hscale : ((C a⁻¹*X : ℝ[X]).comp (C a*X))=X := by
    simp only [mul_comp,C_comp,X_comp]
    rw [←mul_assoc,←map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
  simp only [finiteMPOrthogonal,mul_comp,C_comp,comp_assoc,hscale,comp_X]

theorem finiteMPOrthogonal_square_functional {a : ℝ} (ha : a≠0) (γ : ℝ) (n : ℕ) :
    mpMomentFunctional (γ/a) (((finiteMPOrthogonal a γ n).comp (C a*X))^2)=
      (a*γ)^n*∑ j∈Finset.range (n+1),(γ/a)^j := by
  rw [finiteMPOrthogonal_comp_scale ha,mul_pow,←map_pow,mpMomentFunctional_C_mul,
    mpMomentFunctional_propagator_square]
  have hp : (a^n)^2*(γ/a)^n=(a*γ)^n := by
    rw [←pow_mul,show n*2=2*n by omega,pow_mul,←mul_pow]
    congr 1
    field_simp [ha]
  rw [←mul_assoc,hp]

/-- The exact square mass keeps only a constant geometric factor even at
finite dimension, where γ/a can be slightly larger than3/4. -/
theorem finiteMPOrthogonal_square_functional_le {a γ : ℝ} (ha : 0 < a)
    (hγ : 0 ≤ γ) (hγa : γ/a ≤ 4/5) (n : ℕ) :
    mpMomentFunctional (γ/a) (((finiteMPOrthogonal a γ n).comp (C a*X))^2) ≤ 5*(a*γ)^n := by
  rw [finiteMPOrthogonal_square_functional (ne_of_gt ha)]
  have hpos : 0 ≤ γ/a := div_nonneg hγ ha.le
  have hs := MPForcedRecurrence.finite_geometric_mass_le hpos
    (show γ/a < 1 by linarith) (Finset.range (n+1))
  have hi : (1-γ/a)⁻¹ ≤ 5 := by
    have hh := inv_anti₀ (by norm_num : (0 : ℝ) < 1/5) (show (1/5 : ℝ) ≤ 1-γ/a by linarith)
    norm_num at hh
    exact hh
  have hm := mul_le_mul_of_nonneg_left (hs.trans hi) (pow_nonneg (mul_nonneg ha.le hγ) n)
  nlinarith only [hm]

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `coefficient_bound` -/

section

/-! # Coarse coefficients of the actual finite MP detector

Absolute coefficients are used only for the separate high-defect tail.
The low-defect signed clean-attachment sum keeps its exact cancellation.
-/

open Polynomial Finset.HasAntidiagonal
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

@[simp] theorem finiteMPOrthogonal_zero (a γ : ℝ) : finiteMPOrthogonal a γ 0=1 := by
  simp [finiteMPOrthogonal]

theorem finiteMPOrthogonal_one {a : ℝ} (ha : a≠0) (γ : ℝ) :
    finiteMPOrthogonal a γ 1=X-C (a+γ) := by
  apply Polynomial.funext
  intro x
  simp only [finiteMPOrthogonal,pow_one,mpOrthogonal_one,eval_mul,eval_C,eval_comp,
    eval_sub,eval_X]
  field_simp [ha]

theorem finiteMPOrthogonal_add_two {a : ℝ} (ha : a≠0) (γ : ℝ) (n : ℕ) :
    finiteMPOrthogonal a γ (n+2)=
      (X-C (a+γ))*finiteMPOrthogonal a γ (n+1)-C (a*γ)*finiteMPOrthogonal a γ n := by
  apply Polynomial.funext
  intro x
  have h1 : a^(n+2)*(a⁻¹*x-(1+γ/a))=(x-(a+γ))*a^(n+1) := by
    simp only [pow_succ]
    field_simp [ha]
  have h2 : a^(n+2)*(γ/a)=(a*γ)*a^n := by
    simp only [pow_succ]
    field_simp [ha]
  simp only [finiteMPOrthogonal,mpOrthogonal_add_two,eval_mul,eval_sub,eval_C,
    eval_comp,eval_X]
  calc
    _=(a^(n+2)*(a⁻¹*x-(1+γ/a)))*(mpOrthogonal (γ/a) (n+1)).eval (a⁻¹*x)-
      (a^(n+2)*(γ/a))*(mpOrthogonal (γ/a) n).eval (a⁻¹*x) := by ring
    _=_ := by rw [h1,h2];ring

theorem finiteMPOrthogonal_isMonicOfDegree {a : ℝ} (ha : a≠0) (γ : ℝ) (n : ℕ) :
    IsMonicOfDegree (finiteMPOrthogonal a γ n) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [finiteMPOrthogonal_one ha];exact isMonicOfDegree_X_sub_one (a+γ)
  | more n ih0 ih1 =>
    rw [finiteMPOrthogonal_add_two ha]
    have hp : IsMonicOfDegree ((X-C (a+γ))*finiteMPOrthogonal a γ (n+1)) (n+2) := by
      convert (isMonicOfDegree_X_sub_one (a+γ)).mul ih1 using 1
      omega
    apply hp.sub
    exact (natDegree_C_mul_le _ _).trans_lt (by rw [ih0.natDegree_eq];omega)

theorem finiteMPOrthogonal_natDegree {a : ℝ} (ha : a≠0) (γ : ℝ) (n : ℕ) :
    (finiteMPOrthogonal a γ n).natDegree=n :=
  (finiteMPOrthogonal_isMonicOfDegree ha γ n).natDegree_eq

/-- Each coefficient has an elementary degree-exponential envelope;
there is no coefficient estimate in the low-defect resummation. -/
theorem finiteMPOrthogonal_abs_coeff_le {a γ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (n j : ℕ) :
    |(finiteMPOrthogonal a γ n).coeff j| ≤ (4 : ℝ)^n := by
  have hab : |a+γ| ≤ 2 := by rw [abs_of_nonneg (by linarith)];linarith
  have hac : |a*γ| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg ha.le hγ0)]
    exact mul_le_one₀ ha1 hγ0 hγ1
  induction n using Nat.twoStepInduction generalizing j with
  | zero => simp only [finiteMPOrthogonal_zero,coeff_one,pow_zero];split_ifs <;> norm_num
  | one =>
    rw [finiteMPOrthogonal_one ha.ne',coeff_sub,pow_one]
    have hX : |(X : ℝ[X]).coeff j| ≤ 1 := by
      simp only [coeff_X]
      split_ifs <;> norm_num
    have hC : |(C (a+γ) : ℝ[X]).coeff j| ≤ 2 := by
      by_cases hj : j=0
      · subst j
        simpa only [coeff_C_zero] using hab
      · simp [coeff_C,hj]
    exact (abs_sub _ _).trans ((add_le_add hX hC).trans (by norm_num))
  | more n ih0 ih1 =>
    have hX : |(X*finiteMPOrthogonal a γ (n+1)).coeff j| ≤ (4 : ℝ)^(n+1) := by
      cases j with
      | zero => simp
      | succ j => simpa only [coeff_X_mul] using ih1 j
    rw [finiteMPOrthogonal_add_two ha.ne',sub_mul,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul]
    calc
      _ ≤ |(X*finiteMPOrthogonal a γ (n+1)).coeff j|+
        |a+γ| *|(finiteMPOrthogonal a γ (n+1)).coeff j|+
          |a*γ| *|(finiteMPOrthogonal a γ n).coeff j| := by
        have hh := (abs_sub
          ((X*finiteMPOrthogonal a γ (n+1)).coeff j-(a+γ)*(finiteMPOrthogonal a γ (n+1)).coeff j)
          ((a*γ)*(finiteMPOrthogonal a γ n).coeff j)).trans
            (add_le_add (abs_sub ((X*finiteMPOrthogonal a γ (n+1)).coeff j)
              ((a+γ)*(finiteMPOrthogonal a γ (n+1)).coeff j))
                (le_refl |(a*γ)*(finiteMPOrthogonal a γ n).coeff j|))
        simpa only [abs_mul] using hh
      _ ≤ (4 : ℝ)^(n+1)+2*4^(n+1)+1*4^n := by
        exact add_le_add (add_le_add hX (mul_le_mul hab (ih1 j) (abs_nonneg _) (by norm_num)))
          (mul_le_mul hac (ih0 j) (abs_nonneg _) (by norm_num))
      _ ≤ (4 : ℝ)^(n+2) := by simp only [pow_succ];nlinarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) n]

theorem finiteMPOrthogonal_square_natDegree {a : ℝ} (ha : a≠0) (γ : ℝ) (n : ℕ) :
    ((finiteMPOrthogonal a γ n)^2).natDegree=2*n := by
  rw [natDegree_pow,finiteMPOrthogonal_natDegree ha]

theorem finiteMPOrthogonal_square_abs_coeff_le {a γ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (n j : ℕ) :
    |((finiteMPOrthogonal a γ n)^2).coeff j| ≤ (j+1 : ℕ)*(16 : ℝ)^n := by
  rw [pow_two,coeff_mul]
  calc
    _ ≤ ∑ x∈antidiagonal j,|(finiteMPOrthogonal a γ n).coeff x.1*
      (finiteMPOrthogonal a γ n).coeff x.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x∈antidiagonal j,(16 : ℝ)^n := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul]
      have hh := mul_le_mul (finiteMPOrthogonal_abs_coeff_le ha ha1 hγ0 hγ1 n x.1)
        (finiteMPOrthogonal_abs_coeff_le ha ha1 hγ0 hγ1 n x.2) (abs_nonneg _) (by positivity)
      convert hh using 1
      rw [←mul_pow]
      norm_num
    _=_ := by simp only [Finset.sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul]

/-- A full coefficient envelope is harmless on the separately truncated
large-defect sector. -/
theorem finiteMPOrthogonal_square_abs_coeff_sum_le {a γ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (n : ℕ) :
    (∑ j∈Finset.range (((finiteMPOrthogonal a γ n)^2).natDegree+1),
      |((finiteMPOrthogonal a γ n)^2).coeff j|) ≤
        ((2*n+1 : ℕ) : ℝ)^2*(16 : ℝ)^n := by
  rw [finiteMPOrthogonal_square_natDegree ha.ne']
  calc
    _ ≤ ∑ _j∈Finset.range (2*n+1),((2*n+1 : ℕ) : ℝ)*(16 : ℝ)^n := by
      apply Finset.sum_le_sum
      intro j hj
      apply (finiteMPOrthogonal_square_abs_coeff_le ha ha1 hγ0 hγ1 n j).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (by have hh := Finset.mem_range.mp hj;omega : j+1 ≤ 2*n+1)
    _=_ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul];ring

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `window_transfer` -/

section

/-! # The exact finite matching window implies the original target window

The finite baseline is centered at a+γ with variance aγ. A slightly narrower
MP window for A/a fits inside the original window once1-a≤1/2000.
-/

open Matrix Polynomial
open scoped Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.MPInverse

/-- The finite rescaling consumes only a fixed part of the original
spectral slack; no polynomial coefficient perturbation is used. -/
theorem finite_mp_window_implies_original {m : ℕ} {A : Mat m} {a γ : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hdef : 1-a ≤ 1/2000) (hγ : 1/4 ≤ γ)
    (hwin : QFBound (a⁻¹ • A-(1+γ/a) • (1 : Mat m))
      (2*Real.sqrt (γ/a)*(2001/2000 : ℝ))) :
    QFBound (A-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) := by
  have hγ0 : 0 ≤ γ := by linarith
  have hν : 0 ≤ γ/a := div_nonneg hγ0 ha.le
  have he : (a*Real.sqrt (γ/a))^2=a*γ := by
    rw [mul_pow,Real.sq_sqrt hν]
    field_simp [ne_of_gt ha]
  have hs : a*Real.sqrt (γ/a) ≤ Real.sqrt γ := by
    apply (sq_le_sq₀ (mul_nonneg ha.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [he,Real.sq_sqrt hγ0]
    exact mul_le_of_le_one_left hγ0 ha1
  have hhalf : (1/2 : ℝ) ≤ Real.sqrt γ := by
    nlinarith [Real.sq_sqrt hγ0,Real.sqrt_nonneg γ]
  have hcenter : a*(1+γ/a)=a+γ := by
    field_simp [ne_of_gt ha]
  have hscaled := hwin.smul a
  rw [smul_sub,smul_smul,smul_smul,mul_inv_cancel₀ (ne_of_gt ha),one_smul,hcenter,
    abs_of_pos ha] at hscaled
  have hI : QFBound (1 : Mat m) 1 := by
    refine ⟨Matrix.isSymm_one,?_⟩
    intro x
    have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    simpa only [Matrix.one_mulVec,one_mul,abs_of_nonneg hx] using (le_rfl : x ⬝ᵥ x ≤ x ⬝ᵥ x)
  have hsum := hscaled.add (hI.smul (a-1))
  have hid : A-(a+γ) • (1 : Mat m)+(a-1) • (1 : Mat m)=A-(1+γ) • (1 : Mat m) := by module
  rw [hid,abs_of_nonpos (show a-1 ≤ 0 by linarith),mul_one] at hsum
  apply hsum.mono
  nlinarith only [hs,hhalf,hdef]

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `window_detector` -/

section

/-! # Actual two-sided spectral detection with the finite matching polynomial

The detector is normalized to the exact finite-label leading law. Its
threshold retains the full variance factor; the target spectral window
remains the original one.
-/

open Matrix Polynomial
open scoped Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.MPInverse

theorem finiteMPOrthogonal_aeval {m : ℕ} (A : Mat m) (a γ : ℝ) (n : ℕ) :
    aeval A (finiteMPOrthogonal a γ n)=a^n • aeval (a⁻¹ • A) (mpOrthogonal (γ/a) n) := by
  simp only [finiteMPOrthogonal,map_mul,aeval_C,aeval_comp,aeval_X,
    Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]

noncomputable def finiteMPDetectorThreshold (a γ : ℝ) (n : ℕ) : ℝ :=
  (a*Real.sqrt (γ/a)*(1001/1000 : ℝ))^n

theorem finiteMPDetectorThreshold_pos {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) (n : ℕ) :
    0 < finiteMPDetectorThreshold a γ n := by
  unfold finiteMPDetectorThreshold
  exact pow_pos (mul_pos (mul_pos ha (Real.sqrt_pos.mpr (div_pos hγ ha))) (by norm_num)) n

/-- Either bad original spectral edge forces growth of the exact
finite-baseline polynomial; no finite-dimensional moment bound is assumed. -/
theorem finiteMPOrthogonal_norm_lower_of_window_failure {m : ℕ} {A : Mat m}
    (hA : A.IsSymm) {a γ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hdef : 1-a ≤ 1/2000) (hγ : 1/4 ≤ γ) (n : ℕ)
    (hfail : ¬QFBound (A-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ))) :
    finiteMPDetectorThreshold a γ n ≤ ‖aeval A (finiteMPOrthogonal a γ n)‖ := by
  have hν : 0 < γ/a := div_pos (by linarith) ha
  have hscaled : ¬QFBound (a⁻¹ • A-(1+γ/a) • (1 : Mat m))
      (2*Real.sqrt (γ/a)*(2001/2000 : ℝ)) := by
    intro hwin
    exact hfail (finite_mp_window_implies_original ha ha1 hdef hγ hwin)
  have hh := mpOrthogonal_norm_lower_of_window_failure (hA.smul a⁻¹) hν
    (by norm_num : (1 : ℝ) ≤ 2001/2000) n hscaled
  have hm := mul_le_mul_of_nonneg_left hh (pow_nonneg ha.le n)
  rw [finiteMPOrthogonal_aeval,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ha.le n)]
  unfold finiteMPDetectorThreshold
  have hid : a*Real.sqrt (γ/a)*(1001/1000 : ℝ)=
      a*(Real.sqrt (γ/a)*(2*(2001/2000 : ℝ)-1)) := by ring
  rw [hid,mul_pow]
  exact hm

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `parameter_bounds` -/

section

/-! # Uniform finite-baseline parameters and exact detector variance

These deterministic estimates use the original aspect window. The entire
finite variance factor cancels algebraically in the later Markov ratio.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.MPInverse

theorem finite_mp_scale_parameters {d : ℕ} (hd : 2000 ≤ d)
    {γ : ℝ} (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) :
    let a : ℝ := 1-(d : ℝ)⁻¹
    0 < a ∧ a ≤ 1 ∧ 1-a ≤ 1/2000 ∧ 1/4 ≤ γ/a ∧ γ/a ≤ 4/5 := by
  dsimp only
  have hdR : (2000 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hi0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr hdpos.le
  have hi : (d : ℝ)⁻¹ ≤ 1/2000 := by
    have hh := inv_anti₀ (by norm_num : (0 : ℝ) < 2000) hdR
    norm_num at hh
    exact hh
  have ha : 0 < 1-(d : ℝ)⁻¹ := by linarith
  refine ⟨ha,by linarith,by linarith,?_,?_⟩
  · apply (le_div_iff₀ ha).mpr
    nlinarith only [hi0,hγ0]
  · apply (div_le_iff₀ ha).mpr
    nlinarith only [hi,hγ1]

/-- Exact square normalization: no finite-a error or coefficient envelope
is introduced when comparing the true numerator with its detector. -/
theorem finiteMPDetectorThreshold_sq {a γ : ℝ} (ha : 0 < a) (hγ : 0 ≤ γ) (n : ℕ) :
    (finiteMPDetectorThreshold a γ n)^2=(a*γ)^n*(1001/1000 : ℝ)^(2*n) := by
  have hν : 0 ≤ γ/a := div_nonneg hγ ha.le
  have hv : (a*Real.sqrt (γ/a))^2=a*γ := by
    rw [mul_pow,Real.sq_sqrt hν]
    field_simp [ne_of_gt ha]
  unfold finiteMPDetectorThreshold
  rw [←pow_mul,show n*2=2*n by omega,pow_mul,mul_pow,hv,mul_pow,←pow_mul]

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `high_defect_gain` -/

section

/-! # Dimension suppression of a logarithmic high-defect cutoff

The cutoff grows only logarithmically in the detector degree. This permits
crude raw-mate enumeration on the high-defect sector while the actual
small-defect terms retain their signed attachment expansion.
-/

open Filter Topology
namespace EllipsoidFitting.Graph.MPInverse

noncomputable def finiteMPHighDefectBase (n : ℕ) : ℝ := 128*(8*(n : ℝ)+4)
noncomputable def finiteMPHighDefectCutoff (K : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil (8*K*Real.log (finiteMPHighDefectBase n))+10

/-- The deliberately coarse envelope is suppressed by d^-8 after the
literal high-defect cutoff, for every logarithmically bounded degree. -/
theorem finite_mp_high_defect_gain {d n : ℕ} {K : ℝ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (hdegree : (n : ℝ) ≤ K*Real.log (d : ℝ)) :
    (finiteMPHighDefectBase n)^(6*n+2)*
      (d : ℝ)^(2-(finiteMPHighDefectCutoff K n : ℤ)) ≤ (d : ℝ)^(-8 : ℤ) := by
  let B := finiteMPHighDefectBase n
  let D := finiteMPHighDefectCutoff K n
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := zero_lt_one.trans_le hdR
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB1 : (1 : ℝ) ≤ B := by dsimp only [B,finiteMPHighDefectBase];nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hdR
  have hD : 8*K*Real.log B+10 ≤ (D : ℝ) := by
    have hh := Nat.le_ceil (8*K*Real.log B)
    dsimp only [D,finiteMPHighDefectCutoff,B]
    push_cast
    linarith
  have hE : ((6*n+2 : ℕ) : ℝ) ≤ 8*K*Real.log (d : ℝ) := by
    push_cast
    nlinarith only [hdegree,hnR]
  have he : B^(6*n+2)*(d : ℝ)^(2-(D : ℤ))=
      Real.exp (Real.log B*((6*n+2 : ℕ) : ℝ)+
        Real.log (d : ℝ)*(2-(D : ℝ))) := by
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos hB0,
      ←Real.rpow_intCast,Real.rpow_def_of_pos hd0,←Real.exp_add]
    congr 1
    push_cast
    ring
  change B^(6*n+2)*(d : ℝ)^(2-(D : ℤ)) ≤ _
  rw [he,←Real.rpow_intCast,Real.rpow_def_of_pos hd0]
  apply Real.exp_le_exp.mpr
  have hh1 := mul_le_mul_of_nonneg_left hE hlogB
  have hh2 := mul_le_mul_of_nonneg_left hD hlogd
  norm_num only [Int.cast_neg,Int.cast_ofNat]
  nlinarith only [hh1,hh2]

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `logarithmic_ratio` -/

section

/-! # The exact finite MP leading mass pays the full probability budget

A logarithmic detector degree suppresses the genuine m-dimensional
leading trace after its exact finite variance has canceled.
-/

open Filter Topology
namespace EllipsoidFitting.Graph.MPInverse

/-- A concrete lower bound for the detector's fixed logarithmic gain. -/
theorem finite_mp_log_detector_gain :
    (1/1001 : ℝ) ≤ Real.log (1001/1000 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos
    (by norm_num : (0 : ℝ) < (1001/1000 : ℝ)⁻¹)
  rw [Real.log_inv] at h
  norm_num at h ⊢
  linarith

/-- The leading trace alone is already smaller than one sixteenth of the
inverse-square target, uniformly at every later detector degree. -/
theorem finite_mp_leading_ratio_le {d m n : ℕ} (hd : 80 ≤ d)
    (hm : (m : ℝ) ≤ (d : ℝ)^2)
    (hn : 5005*Real.log (d : ℝ) ≤ n) :
    5*(m : ℝ)/(1001/1000 : ℝ)^(2*n) ≤ 1/(16*(d : ℝ)^2) := by
  have hdR : (80 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
  have hgain := finite_mp_log_detector_gain
  have hgain0 : 0 ≤ Real.log (1001/1000 : ℝ) := by linarith
  have hexp : Real.log (d : ℝ)*10 ≤
      Real.log (1001/1000 : ℝ)*((2*n : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hgain0)
    have h2 := mul_le_mul_of_nonneg_right hgain (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10010) hlog)
    push_cast
    nlinarith only [h1,h2]
  have hp : (d : ℝ)^10 ≤ (1001/1000 : ℝ)^(2*n) := by
    calc
      _ = Real.exp (Real.log (d : ℝ)*10) := by
        rw [←Real.rpow_natCast,Real.rpow_def_of_pos hd0]
        norm_num
      _ ≤ Real.exp (Real.log (1001/1000 : ℝ)*((2*n : ℕ) : ℝ)) :=
        Real.exp_le_exp.mpr hexp
      _ = _ := by rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1001/1000)]
  have hd6 : (80 : ℝ) ≤ (d : ℝ)^6 :=
    hdR.trans (le_self_pow₀ hd1 (by decide : 6≠0))
  calc
    _ ≤ 5*(d : ℝ)^2/(1001/1000 : ℝ)^(2*n) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num))
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1001/1000) _)
    _ ≤ 5*(d : ℝ)^2/(d : ℝ)^10 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hd0 _) hp
    _ ≤ _ := by
      apply (div_le_div_iff₀ (pow_pos hd0 _) (by positivity : (0 : ℝ) < 16*(d : ℝ)^2)).mpr
      have hh := mul_le_mul_of_nonneg_right hd6 (pow_nonneg hd0.le 4)
      nlinarith only [hh,show (d : ℝ)^6*(d : ℝ)^4=(d : ℝ)^10 by ring]

/-- The bound applies to every degree beyond any sufficiently large
logarithmic multiplier, including a max with an existing target cap. -/
theorem eventually_finite_mp_leading_ratio_le (κ : ℝ) (hκ : 5005 ≤ κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m n : ℕ), (m : ℝ) ≤ (d : ℝ)^2 →
      κ*Real.log (d : ℝ) ≤ n →
      5*(m : ℝ)/(1001/1000 : ℝ)^(2*n) ≤ 1/(16*(d : ℝ)^2) := by
  filter_upwards [eventually_ge_atTop (80 : ℕ)] with d hd m n hm hn
  apply finite_mp_leading_ratio_le hd hm
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  exact (mul_le_mul_of_nonneg_right hκ (Real.log_nonneg hd1)).trans hn

end EllipsoidFitting.Graph.MPInverse

end
