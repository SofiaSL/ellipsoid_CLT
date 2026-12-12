import proof.vertical.long_masked_creation_moment

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal

namespace EllipsoidFitting.Graph.GaussianCreationMoment
open GaussianMehler GaussianPolynomialEnergy

variable {σ A : Type} [Fintype σ] [Fintype A]

noncomputable def contractCreationTensor (d : ℕ)
    (H : σ → (σ × A) → MvPolynomial σ ℝ) : σ → A → MvPolynomial σ ℝ :=
  fun i a => divergencePolynomial d H (i,a)

omit [Fintype A] in
theorem contractCreationTensor_mem_chaos (d D : ℕ)
    (H : σ → (σ × A) → MvPolynomial σ ℝ)
    (hH : ∀ i a, H i a ∈ chaosSubmodule d D) (i : σ) (a : A) :
    contractCreationTensor d H i a ∈ chaosSubmodule d (D+1) :=
  divergence_mem_chaos d D H hH (i,a)

theorem contractCreationTensor_energy (d : ℕ)
    (H : σ → (σ × A) → MvPolynomial σ ℝ) :
    fieldEnergyPolynomial (contractCreationTensor d H) = divergenceEnergyPolynomial d H := by
  simp only [fieldEnergyPolynomial, contractCreationTensor, divergenceEnergyPolynomial,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem threefoldCreation_integral_moment_le (d D : ℕ)
    (H : σ → (σ × (σ × A)) → MvPolynomial σ ℝ)
    (hH : ∀ i a, H i a ∈ chaosSubmodule d D) (q : ℕ) :
    (∫ x, MvPolynomial.eval x (divergenceEnergyPolynomial d
      (contractCreationTensor d (contractCreationTensor d H))) ^ q
        ∂GaussianLinearHilbertMoment.iidGaussian σ (d : ℝ≥0)⁻¹) ≤
      (512 * (q : ℝ)^3 * (D+3 : ℝ)^3 / (d : ℝ)^3)^q *
        ∫ x, MvPolynomial.eval x (fieldEnergyPolynomial H) ^ q
          ∂GaussianLinearHilbertMoment.iidGaussian σ (d : ℝ≥0)⁻¹ := by
  let C : ℝ := 8 * (q : ℝ) * (D+3 : ℝ) / d
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcap (L : ℕ) (hL : L+1 ≤ D+3) :
      (8 * (q : ℝ) * (L+1 : ℝ) / d)^q ≤ C^q := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [C]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hL)
        (by positivity : (0 : ℝ) ≤ 8*(q : ℝ))) (Nat.cast_nonneg d)
  have hstep {B : Type} [Fintype B] (L : ℕ)
      (F : σ → B → MvPolynomial σ ℝ) (hF : ∀ i b, F i b ∈ chaosSubmodule d L)
      (hL : L+1 ≤ D+3) :
      (∫ x, MvPolynomial.eval x (divergenceEnergyPolynomial d F)^q
        ∂GaussianLinearHilbertMoment.iidGaussian σ (d : ℝ≥0)⁻¹) ≤
        C^q * ∫ x, MvPolynomial.eval x (fieldEnergyPolynomial F)^q
          ∂GaussianLinearHilbertMoment.iidGaussian σ (d : ℝ≥0)⁻¹ := by
    apply (integral_divergenceEnergy_pow_le d L F hF q).trans
    apply mul_le_mul_of_nonneg_right (hcap L hL)
    apply integral_nonneg
    intro x
    change 0 ≤ MvPolynomial.eval x (fieldEnergyPolynomial F)^q
    rw [eval_fieldEnergyPolynomial]
    positivity
  have hH1 := contractCreationTensor_mem_chaos d D H hH
  have hH2 := contractCreationTensor_mem_chaos d (D+1) (contractCreationTensor d H) hH1
  have h0 := hstep (B := σ × (σ × A)) D H hH (by omega)
  have h1 := hstep (B := σ × A) (D+1) (contractCreationTensor d H) hH1 (by omega)
  have h2 := hstep (B := A) (D+1+1) (contractCreationTensor d (contractCreationTensor d H)) hH2 (by omega)
  simp only [contractCreationTensor_energy] at h1 h2
  have hcoef : C*C*C = 512 * (q : ℝ)^3 * (D+3 : ℝ)^3 / (d : ℝ)^3 := by
    dsimp [C]
    ring
  calc
    _ ≤ C^q * (C^q * (C^q * ∫ x, MvPolynomial.eval x (fieldEnergyPolynomial H)^q
        ∂GaussianLinearHilbertMoment.iidGaussian σ (d : ℝ≥0)⁻¹)) :=
      h2.trans (mul_le_mul_of_nonneg_left
        (h1.trans (mul_le_mul_of_nonneg_left h0 (pow_nonneg hC q))) (pow_nonneg hC q))
    _ = (C*C*C)^q * ∫ x, MvPolynomial.eval x (fieldEnergyPolynomial H)^q
        ∂GaussianLinearHilbertMoment.iidGaussian σ (d : ℝ≥0)⁻¹ := by simp only [mul_pow, mul_assoc]
    _ = _ := by rw [hcoef]

theorem constant_mem_chaos_zero (d : ℕ) (c : ℝ) :
    (MvPolynomial.C c : MvPolynomial σ ℝ) ∈ chaosSubmodule d 0 := by
  have h := hermiteTensor_mem_chaosSubmodule d (fun _ : σ => 0)
  have he : hermiteTensorPolynomial d (fun _ : σ => 0) = (1 : MvPolynomial σ ℝ) := by
    apply MvPolynomial.funext
    intro x
    simp only [hermiteTensorPolynomial_eval, sampleHermite_zero, eval_one, Finset.prod_const_one,
      map_one]
  simp only [Finset.sum_const_zero, he] at h
  simpa only [MvPolynomial.smul_eq_C_mul, mul_one] using (chaosSubmodule d 0).smul_mem c h

noncomputable def cubicHermitePolynomial (d : ℕ) (a b c : σ) : MvPolynomial σ ℝ :=
  creationOperator d a (creationOperator d b (creationOperator d c 1))

noncomputable def cubicHermiteFeature (d : ℕ) (x : σ → ℝ) (a b c : σ) : ℝ :=
  x a*x b*x c - (d : ℝ)⁻¹ *
    ((if a=b then x c else 0) + (if a=c then x b else 0) + (if b=c then x a else 0))

omit [Fintype σ] in
theorem cubicHermitePolynomial_eval (d : ℕ) (a b c : σ) (x : σ → ℝ) :
    MvPolynomial.eval x (cubicHermitePolynomial d a b c) = cubicHermiteFeature d x a b c := by
  have hc : creationOperator d c (1 : MvPolynomial σ ℝ) = MvPolynomial.X c := by
    unfold creationOperator
    simp only [LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.pderiv_one,
      smul_zero, sub_zero, mul_one]
  have hb : creationOperator d b (MvPolynomial.X c) =
      MvPolynomial.X b * MvPolynomial.X c -
        (d : ℝ)⁻¹ • (if b=c then (1 : MvPolynomial σ ℝ) else 0) := by
    unfold creationOperator
    simp only [LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.pderiv_X, Pi.single_apply]
    congr 2
    exact if_congr (eq_comm) rfl rfl
  unfold cubicHermitePolynomial
  rw [hc, hb, creationOperator_eval]
  unfold cubicHermiteFeature
  by_cases hab : a=b <;> by_cases hac : a=c <;> by_cases hbc : b=c <;>
    simp only [hbc, hab, hac, ite_true, ite_false,
      MvPolynomial.pderiv_mul, Derivation.map_smul, MvPolynomial.pderiv_X,
      MvPolynomial.pderiv_one, map_zero, map_one, map_sub, map_add, map_mul,
      MvPolynomial.eval_X, MvPolynomial.smul_eval, Pi.single_apply] <;>
    simp_all only [map_zero, eq_comm, ite_true, ite_false, smul_zero, mul_zero, zero_mul,
      add_zero, zero_add, sub_zero, mul_one, one_mul] <;> ring

omit [Fintype σ] in
theorem eval_creation_triple_C (d : ℕ) (a b c : σ) (t : ℝ) (x : σ → ℝ) :
    MvPolynomial.eval x (creationOperator d a
      (creationOperator d b (creationOperator d c (MvPolynomial.C t)))) =
        t * cubicHermiteFeature d x a b c := by
  have ht : (MvPolynomial.C t : MvPolynomial σ ℝ) = t • 1 := by
    simp only [MvPolynomial.smul_eq_C_mul, mul_one]
  rw [ht, map_smul, map_smul, map_smul, MvPolynomial.smul_eval]
  exact congrArg (t * ·) (cubicHermitePolynomial_eval d a b c x)

noncomputable def cubicTensorPolynomial (d : ℕ) (T : A → σ → σ → σ → ℝ) (i : A) :
    MvPolynomial σ ℝ :=
  ∑ a, ∑ b, ∑ c, MvPolynomial.C (T i a b c) * cubicHermitePolynomial d a b c

noncomputable def cubicTensorValue (d : ℕ) (T : A → σ → σ → σ → ℝ) (x : σ → ℝ) (i : A) : ℝ :=
  ∑ a, ∑ b, ∑ c, T i a b c * cubicHermiteFeature d x a b c

omit [Fintype A] in
theorem cubicTensorPolynomial_eval (d : ℕ) (T : A → σ → σ → σ → ℝ) (x : σ → ℝ) (i : A) :
    MvPolynomial.eval x (cubicTensorPolynomial d T i) = cubicTensorValue d T x i := by
  unfold cubicTensorPolynomial cubicTensorValue
  simp only [map_sum, map_mul, MvPolynomial.eval_C, cubicHermitePolynomial_eval]

noncomputable def constantCubicField (T : A → σ → σ → σ → ℝ) :
    σ → (σ × (σ × A)) → MvPolynomial σ ℝ :=
  fun c bi => MvPolynomial.C (T bi.2.2 bi.2.1 bi.1 c)

omit [Fintype A] in
theorem constantCubicField_contraction (d : ℕ) (T : A → σ → σ → σ → ℝ) (i : A) :
    divergencePolynomial d (contractCreationTensor d (contractCreationTensor d (constantCubicField T))) i =
      cubicTensorPolynomial d T i := by
  have hconst (c : ℝ) : (MvPolynomial.C c : MvPolynomial σ ℝ) = c • 1 := by
    simp only [MvPolynomial.smul_eq_C_mul, mul_one]
  unfold contractCreationTensor
  unfold divergencePolynomial
  unfold constantCubicField cubicTensorPolynomial
  simp only [map_sum]
  simp_rw [hconst, map_smul]
  simp only [cubicHermitePolynomial, MvPolynomial.smul_eq_C_mul, mul_one]

theorem constantCubicField_energy (T : A → σ → σ → σ → ℝ) (x : σ → ℝ) :
    MvPolynomial.eval x (fieldEnergyPolynomial (constantCubicField T)) =
      ∑ i, ∑ a, ∑ b, ∑ c, (T i a b c)^2 := by
  simp only [eval_fieldEnergyPolynomial, constantCubicField, MvPolynomial.eval_C,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (f := fun b i => ∑ c, (T i _ b c)^2)]
  rw [Finset.sum_comm]

theorem integrable_cubicTensorEnergy_pow (d : ℕ) (T : A → σ → σ → σ → ℝ) (q : ℕ) :
    Integrable (fun x => (∑ i, cubicTensorValue d T x i ^ 2)^q)
      (GaussianLinearHilbertMoment.iidGaussian σ (d : ℝ≥0)⁻¹) := by
  have hh := EllipsoidFitting.Graph.GaussianLinearHilbertMoment.integrable_iid_polynomial_eval (d : ℝ≥0)⁻¹
    ((∑ i, cubicTensorPolynomial d T i ^ 2)^q)
  simpa only [map_pow, map_sum, cubicTensorPolynomial_eval] using hh

theorem integral_cubicTensorEnergy_pow_le (d : ℕ) (T : A → σ → σ → σ → ℝ) (q : ℕ) :
    (∫ x, (∑ i, cubicTensorValue d T x i ^ 2)^q ∂GaussianLinearHilbertMoment.iidGaussian σ (d : ℝ≥0)⁻¹) ≤
      (13824 * (q : ℝ)^3 / (d : ℝ)^3)^q * (∑ i, ∑ a, ∑ b, ∑ c, (T i a b c)^2)^q := by
  have hT : ∀ i a, constantCubicField T i a ∈ chaosSubmodule d 0 := by
    intro i a
    exact constant_mem_chaos_zero d _
  have hh := threefoldCreation_integral_moment_le d 0 (constantCubicField T) hT q
  simp only [eval_divergenceEnergyPolynomial, constantCubicField_contraction,
    cubicTensorPolynomial_eval, constantCubicField_energy, integral_const,
    probReal_univ, one_smul, Nat.cast_zero, zero_add] at hh
  have hc : 512*(q : ℝ)^3*(3 : ℝ)^3/(d : ℝ)^3 = 13824*(q : ℝ)^3/(d : ℝ)^3 := by ring
  rwa [hc] at hh

theorem integral_gaussianPoint_cubicTensorEnergy_pow_le {d : ℕ}
    (T : A → Fin d → Fin d → Fin d → ℝ) (q : ℕ) :
    (∫ x, (∑ i, cubicTensorValue d T x i ^ 2)^q ∂gaussianPoint d) ≤
      (13824 * (q : ℝ)^3 / (d : ℝ)^3)^q * (∑ i, ∑ a, ∑ b, ∑ c, (T i a b c)^2)^q := by
  rw [show gaussianPoint d = GaussianLinearHilbertMoment.iidGaussian (Fin d) (d : ℝ≥0)⁻¹ from rfl]
  exact integral_cubicTensorEnergy_pow_le d T q

theorem integrable_gaussianPoint_cubicTensorEnergy_pow {d : ℕ}
    (T : A → Fin d → Fin d → Fin d → ℝ) (q : ℕ) :
    Integrable (fun x => (∑ i, cubicTensorValue d T x i ^ 2)^q) (gaussianPoint d) := by
  rw [show gaussianPoint d = GaussianLinearHilbertMoment.iidGaussian (Fin d) (d : ℝ≥0)⁻¹ from rfl]
  exact integrable_cubicTensorEnergy_pow d T q

end EllipsoidFitting.Graph.GaussianCreationMoment

