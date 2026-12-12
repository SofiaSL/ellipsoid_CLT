import graph.polynomial.vertical.column_influence
import graph.polynomial.vertical.column_bias_opening
import graph.polynomial.vertical.column
import graph.polynomial.vertical.column_quadratic_score

/-!
# Centered pair energy

This module collects the following parts, each in its own section:

- `column_mixed_influence`: Column replacement cost of the diagonal coefficients of a measured polynomial
- `column_trace_update`: Gaussian tests for the trace of an inverse Gram update
- `column_fourier_integrable`: Integrability of an exterior Fourier coefficient times a fresh quadratic
- `centered_pair_energy`: Centered quadratic energy from a single physical replacement
-/

/-! ## `column_mixed_influence` -/

section

/-! # Column replacement cost of the diagonal coefficients of a measured polynomial -/
open MeasureTheory Matrix
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open ProperRecursion OriginalEstimatesProof GaussianLinearHilbertMoment GaussianPolynomialEnergy GaussianProductQuadratic
  MPInsertion.GaussianIBP CompressedLiftGram VerticalLongNormalOccupied GaussianMehler
variable {d m : ℕ}

noncomputable def sourceSquarePolynomial (H : FramedCombination) (i : Fin d) (s r : Fin m) : SamplePoly d m :=
  (1/2:ℝ) • MvPolynomial.pderiv (r,i) (MvPolynomial.pderiv (r,i) (sourceConstraintRow s (framedPolynomial d m H)))

theorem sourceSquarePolynomial_eval (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (v : Fin m→ Fin d→ℝ) (i : Fin d) (s r : Fin m) :
    rawEval (sourceSquarePolynomial H i s r) v=sourceSquareCoefficient H v i s r := by
  let P := sourceConstraintRow s (framedPolynomial d m H)
  let Z := restoredMeasurement H v i
  obtain ⟨K,hK,c,h,_⟩ := restored_weight_degrees H hH v i (1:Mat m)
  have he (x : Fin m→ℝ) : Z x s=centeredQuadraticVariance (d:ℝ≥0)⁻¹ (K s) x+c s := by
    simpa only [one_mulVec,Pi.add_apply] using congrFun (h x) s
  have hp : freezeColumn v i P=centeredPoly d (K s)+MvPolynomial.C (c s) := by
    apply MvPolynomial.funext
    intro x
    simpa only [P,Z,restoredMeasurement,freezeColumn_eval,input_eval,centeredPoly_eval,map_add,MvPolynomial.eval_C] using he x
  have hD : freezeColumn v i (MvPolynomial.pderiv (r,i) (MvPolynomial.pderiv (r,i) P))=MvPolynomial.C (2*K s r r) := by
    rw [←freezeColumn_partial,←freezeColumn_partial,hp,map_add,MvPolynomial.pderiv_C,add_zero,centered_derivative_twice _ _ (hK s)]
  have hd := congrArg (MvPolynomial.eval (fun t => v t i)) hD
  rw [freezeColumn_eval,restoreColumn_actual,MvPolynomial.eval_C] at hd
  simp only [rawEval,sourceSquarePolynomial,MvPolynomial.smul_eval]
  change (1/2:ℝ) • MvPolynomial.eval (fun p : Fin m×Fin d => v p.1 p.2)
      (MvPolynomial.pderiv (r,i) (MvPolynomial.pderiv (r,i) P))=Z (Pi.single r 1) s-Z 0 s
  rw [hd,he,he]
  simp only [centeredQuadraticVariance,single_dotProduct,mulVec_single_one,zero_dotProduct,Matrix.col_apply,smul_eq_mul]
  ring

private theorem coefficient_quadratic (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (Z : Fin m→ Fin d→ℝ) {i j : Fin d} (hij : i≠j) (s r : Fin m) :
    QuadraticColumnFiber (sourceSquarePolynomial (m:=m) H i s r) Z j := by
  let P := sourceSquarePolynomial H i s r
  obtain ⟨A,hA⟩ := pairSquareResponse_quadratic H hH Z hij s r
  let C := sourceSquareCoefficient H (restoreColumn Z j 0) i s r
  refine ⟨centeredPoly d A,centered_mem d A,C+(d:ℝ)⁻¹*A.trace,?_,?_⟩
  · apply MvPolynomial.funext
    intro x
    rw [freezeColumn_eval]
    change rawEval P (restoreColumn Z j x)=_
    rw [sourceSquarePolynomial_eval H hH,map_add,centeredPoly_eval,MvPolynomial.eval_C]
    have hh := hA x
    change sourceSquareCoefficient H (restoreColumn Z j x) i s r-C=x ⬝ᵥ (A *ᵥ x) at hh
    simp only [centeredQuadraticVariance,NNReal.coe_inv,NNReal.coe_natCast]
    linarith only [hh]
  · simp only [centeredPoly_eval,centered_quadratic_mean_zero]

noncomputable def coefficientRefreshCost (H : FramedCombination) (v : Fin m→ Fin d→ℝ) (i j : Fin d) : ℝ :=
  ∫x,frobInner (sourceSquareCoefficient H (restoreColumn v j x) i-sourceSquareCoefficient H v i)
    (sourceSquareCoefficient H (restoreColumn v j x) i-sourceSquareCoefficient H v i) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹

theorem coefficientRefreshCost_sum (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (v : Fin m→ Fin d→ℝ) (i j : Fin d) :
    coefficientRefreshCost H v i j=∑s,∑r,singleColumnCost (sourceSquarePolynomial H i s r) v j := by
  let P := fun s r => sourceSquarePolynomial (m:=m) H i s r
  let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  have hI (s r : Fin m) : Integrable (fun x => (rawEval (P s r) (restoreColumn v j x)-rawEval (P s r) v)^2) μ := by
    apply (integrable_iid_polynomial_eval (d:ℝ≥0)⁻¹ ((freezeColumn v j (P s r)-MvPolynomial.C (rawEval (P s r) v))^2)).congr
    apply Filter.Eventually.of_forall;intro x
    change MvPolynomial.eval x ((freezeColumn v j (P s r)-MvPolynomial.C (rawEval (P s r) v))^2)=_
    rw [map_pow,map_sub,freezeColumn_eval,MvPolynomial.eval_C];rfl
  simp only [coefficientRefreshCost,frobInner_eq_sum,Matrix.sub_apply,←sq,←sourceSquarePolynomial_eval H hH]
  rw [integral_finsetSum _ (fun s _=>integrable_finsetSum _ (fun r _=>hI s r))]
  simp_rw [integral_finsetSum _ (fun r _=>hI _ r)]
  rfl

theorem coefficientRefreshCost_integrable (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (i j : Fin d) : Integrable (fun v : Fin m→ Fin d→ℝ => coefficientRefreshCost H v i j) (gaussianSample d m) := by
  simp_rw [coefficientRefreshCost_sum H hH]
  exact integrable_finsetSum _ (fun s _=>integrable_finsetSum _ (fun r _=>singleCost_integrable _ j))

private theorem diagonal_triple_sum (E : (Fin m×Fin d)→(Fin m×Fin d)→(Fin m×Fin d)→ Fin m→ℝ)
    (hn : ∀a b c s,0≤ E a b c s) :
    (∑i : Fin d,∑j∈Finset.univ.erase i,∑s : Fin m,∑r : Fin m,∑a : Fin m,E (a,j) (r,i) (r,i) s)≤
    ∑a : Fin m,∑j : Fin d,∑r : Fin m,∑i : Fin d,∑t : Fin m,∑k : Fin d,∑s : Fin m,E (a,j) (r,i) (t,k) s := by
  calc
    _ ≤ ∑i : Fin d,∑j : Fin d,∑s : Fin m,∑r : Fin m,∑a : Fin m,E (a,j) (r,i) (r,i) s := by
      apply Finset.sum_le_sum;intro i _
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      intro j _ _
      exact Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>hn _ _ _ _
    _ = ∑a : Fin m,∑j : Fin d,∑r : Fin m,∑i : Fin d,∑s : Fin m,E (a,j) (r,i) (r,i) s := by
      let e : (Fin d × Fin d × Fin m × Fin m × Fin m) ≃ (Fin m × Fin d × Fin m × Fin d × Fin m) :=
        ⟨fun ⟨i,j,s,r,a⟩=>⟨a,j,r,i,s⟩,fun ⟨a,j,r,i,s⟩=>⟨i,j,s,r,a⟩,fun _=>rfl,fun _=>rfl⟩
      let f : (Fin d × Fin d × Fin m × Fin m × Fin m) → ℝ := fun z=>E (z.2.2.2.2,z.2.1) (z.2.2.2.1,z.1) (z.2.2.2.1,z.1) z.2.2.1
      let g : (Fin m × Fin d × Fin m × Fin d × Fin m) → ℝ := fun z=>E (z.1,z.2.1) (z.2.2.1,z.2.2.2.1) (z.2.2.1,z.2.2.2.1) z.2.2.2.2
      have h : (∑z,f z)=∑z,g z := Fintype.sum_equiv e f g (fun z=>rfl)
      simpa only [Fintype.sum_prod_type,f,g] using h
    _ ≤ _ := by
      apply Finset.sum_le_sum;intro a _
      apply Finset.sum_le_sum;intro j _
      apply Finset.sum_le_sum;intro r _
      apply Finset.sum_le_sum;intro i _
      apply (Finset.single_le_sum (f:=fun k => ∑s,E (a,j) (r,i) (r,k) s) (fun k _=>Finset.sum_nonneg (fun s _=>hn _ _ _ _)) (Finset.mem_univ i)).trans
      exact Finset.single_le_sum (f:=fun t=>∑k,∑s,E (a,j) (r,i) (t,k) s)
        (fun t _=>Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg fun _ _=>hn _ _ _ _)) (Finset.mem_univ r)

theorem coefficient_refresh_energy (hd : 0< d) (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns) :
    let B := fun s => sourceConstraintRow s (framedPolynomial d m H)
    (∑i : Fin d,∑j∈Finset.univ.erase i,(∫v : Fin m→ Fin d→ℝ,coefficientRefreshCost H v i j ∂gaussianSample d m))≤
      (d:ℝ)⁻¹ * expectation d m (hilbertEnergyPolynomial (gradientFamily (gradientFamily (gradientFamily B)))) := by
  intro B
  let E := fun (a b c : Fin m×Fin d) (s : Fin m) => expectation d m ((MvPolynomial.pderiv a (MvPolynomial.pderiv b (MvPolynomial.pderiv c (B s))))^2)
  have hn (a b c : Fin m×Fin d) (s : Fin m) : 0≤ E a b c s := expectation_nonneg _ (fun _=>by rw [map_pow];positivity)
  have he (i j : Fin d) (hij : j∈Finset.univ.erase i) :
      (∫v : Fin m→ Fin d→ℝ,coefficientRefreshCost H v i j ∂gaussianSample d m)≤
        (d:ℝ)⁻¹*∑s : Fin m,∑r : Fin m,∑a : Fin m,E (a,j) (r,i) (r,i) s := by
    simp_rw [coefficientRefreshCost_sum H hH]
    rw [integral_finsetSum _ (fun s _=>integrable_finsetSum _ (fun r _=>singleCost_integrable _ _))]
    simp_rw [integral_finsetSum _ (fun r _=>singleCost_integrable _ _),
      integral_singleCost_quadratic hd _ j (fun v=>coefficient_quadratic H hH v (Finset.ne_of_mem_erase hij).symm _ _)]
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum;intro s _
    apply Finset.sum_le_sum;intro r _
    apply Finset.sum_le_sum;intro a _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change expectation d m ((MvPolynomial.pderiv (a,j) ((1/2:ℝ) • MvPolynomial.pderiv (r,i)
      (MvPolynomial.pderiv (r,i) (B s))))^2)≤ E (a,j) (r,i) (r,i) s
    rw [Derivation.map_smul,_root_.smul_pow,map_smul,smul_eq_mul]
    exact mul_le_of_le_one_left (hn (a,j) (r,i) (r,i) s) (by norm_num)

  apply (Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j hj=>he i j hj).trans
  simp only [←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [hilbertEnergyPolynomial,gradientFamily,map_sum,Fintype.sum_prod_type]
  exact diagonal_triple_sum E hn

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_trace_update` -/

section

/-! # Gaussian tests for the trace of an inverse Gram update -/

open Matrix MeasureTheory
open scoped BigOperators Classical NNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open CompressedLiftGram CompressedLiftGram.PolynomialDiagonal GaussianLinearHilbertMoment
variable {d m : ℕ}

def receiverTensor (Z : Fin m → Fin d → ℝ) (A C : Mat m) (s : Fin m) (j : Fin m × Fin d) : ℝ :=
  Z s j.2*(A *ᵥ fun t => C t j.1) s

def receiverMass (C : Mat m) := ∑r,∑s,C s r^2

theorem receiverMass_one : receiverMass (1:Mat m)=(m:ℝ) := by simp [receiverMass,Matrix.one_apply,ite_pow]

theorem receiverTensor_energy (Z : Fin m → Fin d → ℝ) (A C : Mat m) (hZ : rowEnergiesWithin Z 2) :
    coefficientEnergy (receiverTensor Z A C)≤2*‖A‖^2*receiverMass C := by
  change (∑j : Fin m × Fin d,∑s,(Z s j.2*(A *ᵥ fun t => C t j.1) s)^2)≤_
  rw [Fintype.sum_prod_type]
  simp only [mul_pow]
  have hs r : (∑j,∑s,Z s j^2*(A *ᵥ fun t => C t r) s^2) ≤2*‖A‖^2*(∑s,C s r^2) := by
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul]
    have h := rectangular_mulVec_energy_le_l2_opNorm A (fun t => C t r)
    simp only [dotProduct,←sq] at h
    calc
      _ ≤ ∑s,2*(A *ᵥ fun t => C t r) s^2 := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hZ s) (sq_nonneg _)
      _ ≤ _ := by rw [←Finset.mul_sum,mul_assoc];exact mul_le_mul_of_nonneg_left h (by norm_num)
  simpa only [receiverMass,Finset.mul_sum] using Finset.sum_le_sum (s:=Finset.univ) (fun r _ => hs r)

theorem tensor_test_eq (Z : Fin m → Fin d → ℝ) (A C : Mat m) (x : Fin m → ℝ) :
    hilbertEnergy (receiverTensor Z A C) x=∑r,euclidean ((columnCross Z x)ᵀ *ᵥ (A *ᵥ fun s => C s r))^2 := by
  simp only [hilbertEnergy,Fintype.sum_prod_type,euclidean_sq,dotProduct,←sq]
  apply Finset.sum_congr rfl;intro r _
  apply Finset.sum_congr rfl;intro j _
  congr 1
  simp only [linearForm,receiverTensor,columnCross,mulVec,transpose_apply,dotProduct]
  exact Finset.sum_congr rfl (fun s _ => by ring)

theorem tensor_test_one (Z : Fin m → Fin d → ℝ) (A : Mat m) (x : Fin m → ℝ) :
    hilbertEnergy (receiverTensor Z A 1) x=∑r,euclidean ((columnCross Z x)ᵀ *ᵥ (A *ᵥ Pi.single r 1))^2 := by
  rw [tensor_test_eq]
  apply Finset.sum_congr rfl;intro r _
  have h : (fun s : Fin m => (1:Mat m) s r)=Pi.single r 1 := by ext s;simp [Matrix.one_apply,Pi.single_apply,eq_comm]
  rw [h]

theorem tensor_measurable {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → Fin m → Fin d → ℝ)
    (A C : Ω → Mat m) (hZ : ∀s j,Measurable (fun v => Z v s j))
    (hA : ∀s t,Measurable (fun v => A v s t)) (hC : ∀s r,Measurable (fun v => C v s r)) (s : Fin m) (j : Fin m × Fin d) :
    Measurable (fun v => receiverTensor (Z v) (A v) (C v) s j) := by
  apply (hZ s j.2).mul
  simp only [mulVec,dotProduct]
  apply Finset.measurable_fun_sum;intro t _
  exact (hA s t).mul (hC t j.1)

theorem trace_update_bound (G B : Mat m) (Z : Fin m → Fin d → ℝ) (x : Fin m → ℝ) (C : Mat m)
    (hG : IsUnit G.det) (hB : IsUnit B.det) (hp : B.PosSemidef) (hS : G.IsSymm)
    (hu : G=B+(2:ℝ) • ((columnCross Z x)*(columnCross Z x)ᵀ)) :
    |(∑r,(G⁻¹ *ᵥ (fun s => C s r)) r)-(∑r,(B⁻¹ *ᵥ (fun s => C s r)) r)|≤
      2*Real.sqrt (hilbertEnergy (receiverTensor Z B⁻¹ 1) x)*Real.sqrt (hilbertEnergy (receiverTensor Z B⁻¹ C) x) := by
  let E := columnCross Z x
  let a := fun r => euclidean (Eᵀ *ᵥ (B⁻¹ *ᵥ Pi.single r 1))
  let b := fun r => euclidean (Eᵀ *ᵥ (B⁻¹ *ᵥ fun s => C s r))
  have h r : |(G⁻¹ *ᵥ (fun s => C s r)) r-(B⁻¹ *ᵥ (fun s => C s r)) r|≤2*a r*b r := by
    have hh := cross_inverse_pin_le G B E hG hB hp hS hu (Pi.single r 1) (B⁻¹ *ᵥ fun s => C s r)
    have hBi : B *ᵥ (B⁻¹ *ᵥ fun s => C s r)=(fun s => C s r) := by rw [mulVec_mulVec,mul_nonsing_inv _ hB,one_mulVec]
    rw [hBi,single_dotProduct,one_mul,Pi.sub_apply] at hh
    exact hh
  rw [tensor_test_eq Z B⁻¹ C,tensor_test_one,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun r _ => h r)).trans ?_)
  have hl := (le_abs_self (a ⬝ᵥ b)).trans (abs_dot_euclidean a b)
  have hn (f : Fin m → ℝ) : euclidean f=Real.sqrt (∑r,f r^2) := by
    rw [←Real.sqrt_sq (euclidean_nonneg f),euclidean_sq];simp [dotProduct,sq]
  change (∑r,2*a r*b r)≤2*Real.sqrt (∑r,a r^2)*Real.sqrt (∑r,b r^2)
  simp_rw [mul_assoc,←Finset.mul_sum]
  rw [←hn a,←hn b]
  exact mul_le_mul_of_nonneg_left hl (by norm_num)

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `column_fourier_integrable` -/

section

/-! # Integrability of an exterior Fourier coefficient times a fresh quadratic -/

open Matrix MeasureTheory
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open GaussianProductQuadratic GaussianLinearHilbertMoment
variable {m d : ℕ}

theorem columnFourierSum_poly (f : FourierIndex d m → ℝ) : IsPolyFn (columnFourierSum f) := by
  exact IsPolyFn.sum _ (fun t _ => (coordinateHermite_isPolyFn t).smul (f t))

private theorem product_polynomial_memLp (f : (Fin m → Fin d → ℝ) → ℝ) (hf : IsPolyFn f)
    (P : MvPolynomial (Fin m) ℝ) :
    let F := fun z : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => f z.1*MvPolynomial.eval z.2 P
    Measurable F ∧ MemLp F 2 ((gaussianSample d m).prod (iidGaussian (Fin m) (d:ℝ≥0)⁻¹)) := by
  intro F
  have hm : Measurable F := (hf.continuous.measurable.comp measurable_fst).mul (P.continuous_eval.measurable.comp measurable_snd)
  refine ⟨hm,(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_⟩
  have h := (hf.pow 2).integrable.mul_prod (integrable_iid_polynomial_eval (d:ℝ≥0)⁻¹ (P^2))
  simpa only [F,mul_pow,map_pow] using h

theorem fourier_quadratic_measurable_integrable (B : Fin m → Fin m → FourierIndex d m → ℝ) :
    let F := fun z : (Fin m → Fin d → ℝ) × (Fin m → ℝ) =>
      centeredQuadraticVariance (d:ℝ≥0)⁻¹ (fun a b => columnFourierSum (B a b) z.1) z.2
    Measurable F ∧ Integrable (fun z => F z^2) ((gaussianSample d m).prod (iidGaussian (Fin m) (d:ℝ≥0)⁻¹)) := by
  intro F
  let P := fun a b : Fin m => (MvPolynomial.X a*MvPolynomial.X b-
    MvPolynomial.C (if b=a then (d:ℝ)⁻¹ else 0) : MvPolynomial (Fin m) ℝ)
  let S := fun a b (z : (Fin m → Fin d → ℝ) × (Fin m → ℝ)) =>
    columnFourierSum (B a b) z.1*MvPolynomial.eval z.2 (P a b)
  have he (z : (Fin m → Fin d → ℝ) × (Fin m → ℝ)) : F z=∑a,∑b,S a b z := by
    simp only [F,centeredQuadraticVariance,NNReal.coe_inv,NNReal.coe_natCast,S,P,map_sub,map_mul,
      MvPolynomial.eval_X,MvPolynomial.eval_C,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,dotProduct,mulVec,Matrix.trace,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro a _
    · exact Finset.sum_congr rfl (fun b _ => by ring)
    · change (d:ℝ)⁻¹*columnFourierSum (B a a) z.1=columnFourierSum (B a a) z.1*(d:ℝ)⁻¹
      ring
  have h (a b : Fin m) := product_polynomial_memLp _ (columnFourierSum_poly (B a b)) (P a b)
  have hf : Measurable F := by
    simp_rw [show F=fun z => ∑a,∑b,S a b z from funext he]
    exact Finset.measurable_sum _ (fun a _ => Finset.measurable_sum _ (fun b _ => (h a b).1))
  have hl : MemLp F 2 ((gaussianSample d m).prod (iidGaussian (Fin m) (d:ℝ≥0)⁻¹)) := by
    rw [show F=fun z => ∑a,∑b,S a b z from funext he]
    exact memLp_finsetSum _ (fun a _ => memLp_finsetSum _ (fun b _ => (h a b).2))
  exact ⟨hf,(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hl⟩

theorem fourier_quadratic_matrix_integrable
    (Q : (Fin m → Fin d → ℝ) → (Fin m → ℝ) → Mat m)
    (hq : ∀s r, ∃B : Fin m → Fin m → FourierIndex d m → ℝ, ∀v x,
      Q v x s r=centeredQuadraticVariance (d:ℝ≥0)⁻¹ (fun a b => columnFourierSum (B a b) v) x) :
    (∀s r,Measurable (fun z : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => Q z.1 z.2 s r)) ∧
    Integrable (fun z : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => receiverMass (Q z.1 z.2))
      ((gaussianSample d m).prod (iidGaussian (Fin m) (d:ℝ≥0)⁻¹)) ∧
    Integrable (fun v => ∫x,receiverMass (Q v x) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) (gaussianSample d m) := by
  have h (s r : Fin m) :
      Measurable (fun z : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => Q z.1 z.2 s r) ∧
      Integrable (fun z : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => Q z.1 z.2 s r^2)
        ((gaussianSample d m).prod (iidGaussian (Fin m) (d:ℝ≥0)⁻¹)) := by
    obtain ⟨B,hB⟩ := hq s r
    simp_rw [hB]
    exact fourier_quadratic_measurable_integrable B
  have hi : Integrable (fun z : (Fin m → Fin d → ℝ) × (Fin m → ℝ) => receiverMass (Q z.1 z.2))
      ((gaussianSample d m).prod (iidGaussian (Fin m) (d:ℝ≥0)⁻¹)) :=
    integrable_finsetSum _ (fun r _ => integrable_finsetSum _ (fun s _ => (h s r).2))
  exact ⟨fun s r => (h s r).1,hi,hi.integral_prod_left⟩

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `centered_pair_energy` -/

section

/-! # Centered quadratic energy from a single physical replacement -/

open Matrix MeasureTheory
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open GaussianLinearHilbertMoment GaussianProductQuadratic ProperRecursion GaussianCreationMoment
variable {d m : ℕ}

private theorem centered_quadratic_shift (A : Mat m) (z : ℝ) :
    let q := centeredQuadraticVariance (d:ℝ≥0)⁻¹ A
    let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
    Integrable (fun x => (q x-z)^2) μ ∧
    (∫x,q x^2 ∂μ)≤∫x,(q x-z)^2 ∂μ := by
  intro q μ
  have h1 : Integrable q μ := by simpa only [pow_one] using integrable_centeredQuadraticVariance_pow (d:ℝ≥0)⁻¹ A 1
  have h2 : Integrable (fun x => q x^2) μ := integrable_centeredQuadraticVariance_pow _ A 2
  have he (x : Fin m → ℝ) : (q x-z)^2=(q x^2+(-(2*z))*q x)+z^2 := by ring
  simp_rw [he]
  have hi := h2.add (h1.const_mul (-(2*z)))
  refine ⟨hi.add (integrable_const _),?_⟩
  rw [integral_add (f:=fun x => q x^2+(-(2*z))*q x) (g:=fun _ => z^2) hi (integrable_const _),
    integral_add h2 (h1.const_mul _),integral_const_mul,integral_const,probReal_univ,one_smul,
    show (∫x,q x ∂μ)=0 from centered_quadratic_mean_zero d A,mul_zero,add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem centered_pair_energy_le_refresh (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) {i j : Fin d} (hij : i≠j) :
    (∫x,receiverMass (centeredPairResponse H v i j x) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹)≤
      coefficientRefreshCost H v i j := by
  let μ := iidGaussian (Fin m) (d:ℝ≥0)⁻¹
  let q := centeredPairResponse H v i j
  let y := fun r => v r j
  have hdif (x : Fin m → ℝ) : sourceSquareCoefficient H (restoreColumn v j x) i-sourceSquareCoefficient H v i=q x-q y := by
    simp only [q,centeredPairResponse,pairSquareResponse,y,restoreColumn_actual];abel
  have hq (s r : Fin m) : ∃A : Mat m,∀x,q x s r=centeredQuadraticVariance (d:ℝ≥0)⁻¹ A x :=
    centeredPairResponse_quadratic H hH v hij s r
  have hi (s r : Fin m) : Integrable (fun x => q x s r^2) μ := by
    obtain ⟨A,hA⟩ := hq s r
    simp_rw [hA];exact integrable_centeredQuadraticVariance_pow _ A 2
  have hs (s r : Fin m) : Integrable (fun x => (q x s r-q y s r)^2) μ ∧
      (∫x,q x s r^2 ∂μ)≤∫x,(q x s r-q y s r)^2 ∂μ := by
    obtain ⟨A,hA⟩ := hq s r
    simp_rw [hA]
    exact centered_quadratic_shift (d:=d) A _
  change (∫x,∑r,∑s,q x s r^2 ∂μ)≤_
  simp only [coefficientRefreshCost,hdif,frobInner_eq_sum,Matrix.sub_apply,←sq]
  change _≤∫x,∑s,∑r,(q x s r-q y s r)^2 ∂μ
  rw [integral_finsetSum _ (fun r _=>integrable_finsetSum _ (fun s _ => hi s r)),
    integral_finsetSum _ (fun s _=>integrable_finsetSum _ (fun r _ => (hs s r).1))]
  simp_rw [integral_finsetSum _ (fun s _ => hi s _),integral_finsetSum _ (fun r _ => (hs _ r).1)]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun s _=>Finset.sum_le_sum (fun r _ => (hs s r).2))

theorem centered_pair_mean_energy_le_refresh (H : FramedCombination) (hH : ∀τ∈H.support,τ.RegularColumns)
    {i j : Fin d} (hij : i≠j) :
    (∫v : Fin m → Fin d → ℝ,(∫x,receiverMass (centeredPairResponse H v i j x) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) ∂gaussianSample d m)
    ≤∫v,coefficientRefreshCost H v i j ∂gaussianSample d m := by
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (coefficientRefreshCost_integrable H hH i j)
  exact Filter.Eventually.of_forall (fun v => centered_pair_energy_le_refresh H hH v hij)

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end
