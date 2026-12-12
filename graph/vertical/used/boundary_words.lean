import graph.vertical.row.creation_hilbert_moment
import graph.vertical.row.number
import graph.vertical.fresh.boundary
import graph.vertical.normal.occupied
import graph.vertical.finite.forcing_eventual
import graph.vertical.used.boundary
import graph.vertical.normal.vector_moment_tools
import graph.vertical.fresh.boundary_unrestricted_response
import graph.vertical.signed_normal_occupied_high_moment

/-!
# Boundary words

This module collects the following parts, each in its own section:

- `boundary_field_moments`
- `boundary_response`
- `boundary_probability`
- `boundary_row_contraction`
- `boundary_source_hilbert_moment`
- `boundary_weighted_slice`
- `boundary_words`
-/

/-! ## `boundary_field_moments` -/

section

open Polynomial MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.UsedBoundaryMoments
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
variable {d m : ℕ}

abbrev RowBoundary := Fin m × (Fin d × Fin d)

noncomputable def selectedCreationField (pick : RowBoundary (d:=d) (m:=m) → Fin m × Fin d)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m) :
    RowBoundary (d:=d) (m:=m) → SamplePoly d m := fun b => creationOperator d (pick b) (P b)

noncomputable def selectedCreationMask (pick : RowBoundary (d:=d) (m:=m) → Fin m × Fin d)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m) :
    (Fin m × Fin d) → RowBoundary (d:=d) (m:=m) → SamplePoly d m :=
  fun p b => if p=pick b then P b else 0

theorem selectedCreationMask_energy (pick : RowBoundary (d:=d) (m:=m) → Fin m × Fin d)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m) :
    fieldEnergyPolynomial (selectedCreationMask pick P)=hilbertEnergyPolynomial P := by
  simp [fieldEnergyPolynomial, selectedCreationMask, hilbertEnergyPolynomial]

theorem selectedCreationMask_divergence (pick : RowBoundary (d:=d) (m:=m) → Fin m × Fin d)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m) (b : RowBoundary (d:=d) (m:=m)) :
    divergencePolynomial d (selectedCreationMask pick P) b=selectedCreationField pick P b := by
  unfold divergencePolynomial selectedCreationMask selectedCreationField
  rw [Finset.sum_eq_single (pick b)]
  · simp
  · intro p _ hp
    simp only [ite_eq_right hp, map_zero]
  · intro hp
    exact (hp (Finset.mem_univ (pick b))).elim

theorem selectedCreationField_mem (D : ℕ)
    (pick : RowBoundary (d:=d) (m:=m) → Fin m × Fin d)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m)
    (hP : ∀b, P b∈chaosSubmodule d D) (b : RowBoundary (d:=d) (m:=m)) :
    selectedCreationField pick P b∈chaosSubmodule d (D+1) :=
  creation_mem_chaosSubmodule d D (P b) (hP b) (pick b)

/-- A boundary-coordinate creation mask retains the receiver row and
matrix indices, and costs no sample or physical dimension. -/
theorem selectedCreationField_moment_le (D : ℕ)
    (pick : RowBoundary (d:=d) (m:=m) → Fin m × Fin d)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m)
    (hP : ∀b, P b∈chaosSubmodule d D) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (selectedCreationField pick P)^q) ≤
      (8*(q : ℝ)*(D+1 : ℝ)/d)^q*expectation d m (hilbertEnergyPolynomial P^q) := by
  have hm : ∀p b, selectedCreationMask pick P p b∈chaosSubmodule d D := by
    intro p b
    unfold selectedCreationMask
    split_ifs
    · exact hP b
    · exact Submodule.zero_mem _
  have hh := divergence_chaos_moment_le D (selectedCreationMask pick P) hm q
  simpa only [selectedCreationMask_energy, divergenceEnergyPolynomial,
    selectedCreationMask_divergence, hilbertEnergyPolynomial] using hh

noncomputable def selectedDerivativeField (pick : RowBoundary (d:=d) (m:=m) → Fin m × Fin d)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m) :
    RowBoundary (d:=d) (m:=m) → SamplePoly d m := fun b => MvPolynomial.pderiv (pick b) (P b)

theorem selectedDerivativeField_mem (D : ℕ)
    (pick : RowBoundary (d:=d) (m:=m) → Fin m × Fin d)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m)
    (hP : ∀b, P b∈chaosSubmodule d D) (b : RowBoundary (d:=d) (m:=m)) :
    selectedDerivativeField pick P b∈chaosSubmodule d (D-1) :=
  pderiv_mem_chaosSubmodule d D (P b) (hP b) (pick b)

/-- Taking the specified source boundary derivative only selects terms
from the full proved Hilbert gradient; no index count is introduced. -/
theorem selectedDerivativeField_moment_le (hd : 0< d) (D : ℕ)
    (pick : RowBoundary (d:=d) (m:=m) → Fin m × Fin d)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m)
    (hP : ∀b, P b∈chaosSubmodule d D) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (selectedDerivativeField pick P)^q) ≤
      (4*(d : ℝ)*(D+1 : ℝ))^q*expectation d m (hilbertEnergyPolynomial P^q) := by
  have he : expectation d m (hilbertEnergyPolynomial (selectedDerivativeField pick P)^q) ≤
      expectation d m (gradientEnergyPolynomial P^q) := by
    apply integral_mono (integrable_eval _) (integrable_eval _)
    intro v
    simp only [map_pow, hilbertEnergyPolynomial, gradientEnergyPolynomial, map_sum,
      map_pow, selectedDerivativeField]
    apply pow_le_pow_left₀ (by positivity)
    apply Finset.sum_le_sum
    intro b _
    exact Finset.single_le_sum (fun p _ => sq_nonneg
      (MvPolynomial.eval (fun rc => v rc.1 rc.2) (MvPolynomial.pderiv p (P b))))
      (Finset.mem_univ (pick b))
  exact he.trans (gradient_chaos_moment_le hd D P hP q)

noncomputable def rowNumberField (K : Fin d × Fin d → SamplePoly d m) :
    RowBoundary (d:=d) (m:=m) → SamplePoly d m :=
  fun b => divergencePolynomial d (rowGradientField K) b

theorem rowNumberField_apply (K : Fin d × Fin d → SamplePoly d m)
    (r : Fin m) (ij : Fin d × Fin d) :
    rowNumberField K (r,ij)=rowNumberOperator r (K ij) := by
  simp only [rowNumberField, rowGradientField, rowField_divergence, rowNumberOperator,
    creationOperator, LinearMap.coe_mk, AddHom.coe_mk]

theorem rowNumberField_mem (D : ℕ) (hD : 1≤ D)
    (K : Fin d × Fin d → SamplePoly d m) (hK : ∀ij, K ij∈chaosSubmodule d D)
    (b : RowBoundary (d:=d) (m:=m)) : rowNumberField K b∈chaosSubmodule d D := by
  have hh : ∀p b, rowGradientField K p b∈chaosSubmodule d (D-1) := by
    apply rowField_mem_chaos
    intro r a ij
    exact pderiv_mem_chaosSubmodule d D (K ij) (hK ij) (r,a)
  have hm := divergence_mem_chaos d (D-1) (rowGradientField K) hh b
  simpa only [Nat.sub_add_cancel hD, rowNumberField] using hm

/-- The occupied-source row-number field has no sample-count loss:
one creation cancels the full gradient's dimension factor. -/
theorem rowNumberField_moment_le (hd : 0< d) (D : ℕ)
    (K : Fin d × Fin d → SamplePoly d m) (hK : ∀ij, K ij∈chaosSubmodule d D) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (rowNumberField K)^q) ≤
      (32*(q : ℝ)*(D+1 : ℝ)^2)^q*expectation d m (hilbertEnergyPolynomial K^q) := by
  have hG : ∀p b, rowGradientField K p b∈chaosSubmodule d (D-1) := by
    apply rowField_mem_chaos
    intro r a ij
    exact pderiv_mem_chaosSubmodule d D (K ij) (hK ij) (r,a)
  have hh := divergence_chaos_moment_le (D-1) (rowGradientField K) hG q
  rw [rowGradientField_energy] at hh
  change expectation d m (hilbertEnergyPolynomial (rowNumberField K)^q)≤_ at hh
  have hcoef : (8*(q : ℝ)*((D-1)+1 : ℕ)/d)^q ≤ (8*(q : ℝ)*(D+1 : ℝ)/d)^q := by
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0≤8*(q : ℝ))
    exact_mod_cast (show D-1+1≤ D+1 by omega)
  push_cast at hcoef
  have hn : 0≤ expectation d m (gradientEnergyPolynomial K^q) := by
    apply expectation_nonneg
    intro v
    simp only [map_pow, gradientEnergyPolynomial, map_sum]
    positivity
  have hg := gradient_chaos_moment_le hd D K hK q
  have hh' := hh.trans (mul_le_mul_of_nonneg_right hcoef hn)
  apply (hh'.trans (mul_le_mul_of_nonneg_left hg (by positivity : 0≤(8*(q : ℝ)*(D+1 : ℝ)/d)^q))).trans_eq
  have hdR : (d : ℝ)≠0 := by exact_mod_cast hd.ne'
  rw [←mul_assoc, ←mul_pow]
  congr 2
  field_simp [hdR]
  ring!

end EllipsoidFitting.Graph.UsedBoundaryMoments

end

/-! ## `boundary_response` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.FreshBoundaryUsedRows
open ProperRecursion CompressedLiftGram OriginalEstimatesProof FreshBoundaryCovariance
  FreshBoundaryPairContractions PairLinearization HorizontalMPEvolution
  VerticalLongFiniteCoefficients MPForcedRecurrence VerticalLongNormalOccupied
variable {d m : ℕ}

theorem boundaryPairUsedRows_isSymm (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    (boundaryPairUsedRows τ v).IsSymm := by
  apply Matrix.ext
  intro i j
  change boundaryPairUsedRows τ v j i=boundaryPairUsedRows τ v i j
  have hb (c : Fin (τ.interior+2) ↪ Fin d) :
      boundaryPairMatch τ c j i ↔ boundaryPairMatch τ c i j := by
    unfold boundaryPairMatch
    tauto
  by_cases hij : i=j
  · subst j; rfl
  simp only [boundaryPairUsedRows, hij, Ne.symm hij, ite_false, hb]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro c _
  split_ifs
  · congr 1
    apply Finset.sum_congr rfl
    intro a _
    simp only [pairRemainder, mul_comm, add_comm]
  · rfl

theorem boundaryPairUsedRows_isPolyFn (τ : FramedShape) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => boundaryPairUsedRows τ v i j) := by
  unfold boundaryPairUsedRows
  split_ifs with hij
  · exact IsPolyFn.const 0
  · apply IsPolyFn.sum
    intro s _
    apply IsPolyFn.sum
    intro c _
    split_ifs
    · apply IsPolyFn.mul _ (τ.toShape.labelingWeight_isPolyFn s c)
      apply IsPolyFn.sum
      intro r _
      refine ⟨MvPolynomial.X (r,i)^2*MvPolynomial.X (r,j)^2-
        MvPolynomial.C (1/(d : ℝ)^2), fun v => ?_⟩
      simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]
      linarith only [pair_square d (v r i) (v r j)]
    · exact IsPolyFn.const 0

private theorem used_initial_diag (H : FramedCombination) (v : Fin m → Fin d → ℝ) (i : Fin d) :
    usedRowsBoundaryPairInitial H v i i=0 := by
  simp only [usedRowsBoundaryPairInitial, boundaryInitialOf, Matrix.neg_apply,
    Matrix.sum_apply, Matrix.smul_apply, boundaryPairUsedRows, ite_true,
    smul_eq_mul, mul_zero, Finset.sum_const_zero, neg_zero]

private theorem used_forcing_diag (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (n : ℕ) (i : Fin d) : usedRowsBoundaryPairForcing H v n i i=0 := by
  cases n <;> simp only [usedRowsBoundaryPairForcing, boundaryForcingOf, Matrix.neg_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, boundaryPairUsedRows, ite_true,
    smul_eq_mul, mul_zero, Finset.sum_const_zero, neg_zero, add_zero]

theorem usedRowsBoundaryPairRawResponse_isSymm (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    (usedRowsBoundaryPairRawResponse H v γ T).IsSymm := by
  have hs (F : FramedShape → Mat d) (hF : ∀τ, (F τ).IsSymm) :
      (∑τ∈H.support, H τ • F τ).IsSymm := by
    change (∑τ∈H.support, H τ • F τ)ᵀ=_
    simp only [Matrix.transpose_sum, Matrix.transpose_smul]
    apply Finset.sum_congr rfl
    intro τ _
    rw [hF τ]
  apply rawPrimitiveConvolution_isSymm
  intro j _
  apply forcingPrimitive_isSymm
  · apply Matrix.IsSymm.neg
    exact hs _ (fun τ => boundaryPairUsedRows_isSymm τ v)
  · intro r _
    cases r <;> apply Matrix.IsSymm.neg <;>
      exact hs _ (fun τ =>
        ((boundaryPairUsedRows_isSymm _ v).smul _).add (boundaryPairUsedRows_isSymm _ v))

noncomputable def usedRowsComponent (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (T : ℕ) (j : Fin (T+1)) : Mat d :=
  if j.val=0 then usedRowsBoundaryPairInitial H v else usedRowsBoundaryPairForcing H v (j.val-1)

noncomputable def usedRowsMomentSum (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (T : ℕ) : ℝ := ∑j : Fin (T+1), frobInner (usedRowsComponent H v T j) (usedRowsComponent H v T j)^16

theorem usedRowsComponent_isPolyFn (H : FramedCombination) (T : ℕ) (j : Fin (T+1))
    (a b : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ => usedRowsComponent H v T j a b) := by
  have hi : IsPolyFn (fun v : Fin m → Fin d → ℝ => usedRowsBoundaryPairInitial H v a b) := by
    simp only [usedRowsBoundaryPairInitial, boundaryInitialOf, Matrix.neg_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simpa only [neg_one_mul] using (IsPolyFn.sum H.support (fun τ _ =>
      (boundaryPairUsedRows_isPolyFn (m:=m) τ a b).smul (H τ))).smul (-1)
  have he (r : ℕ) : IsPolyFn (fun v : Fin m → Fin d → ℝ => usedRowsBoundaryPairForcing H v r a b) := by
    cases r <;> simp only [usedRowsBoundaryPairForcing, boundaryForcingOf, Matrix.neg_apply,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] <;>
      simpa only [neg_one_mul] using (IsPolyFn.sum H.support (fun τ _ =>
        (((boundaryPairUsedRows_isPolyFn (m:=m) _ a b).smul _).add
          (boundaryPairUsedRows_isPolyFn (m:=m) _ a b)).smul (H τ))).smul (-1)
  unfold usedRowsComponent
  split_ifs
  · exact hi
  · exact he _

theorem usedRowsMomentSum_integrable (H : FramedCombination) (T : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ => usedRowsMomentSum H v T) (gaussianSample d m) :=
  integrable_finsetSum _ (fun j _ => frob_pow_integrable _ (usedRowsComponent_isPolyFn H T j) 16)

theorem usedRowsMomentSum_nonneg (H : FramedCombination) (v : Fin m → Fin d → ℝ) (T : ℕ) :
    0≤ usedRowsMomentSum H v T := Finset.sum_nonneg (fun _ _ => by positivity)

theorem integral_usedRowsMomentSum_le (H : FramedCombination) (T : ℕ) (B : ℝ)
    (hi : (∫v : Fin m → Fin d → ℝ, frobInner (usedRowsBoundaryPairInitial H v)
      (usedRowsBoundaryPairInitial H v)^16 ∂gaussianSample d m)≤ B)
    (he : ∀r< T, (∫v : Fin m → Fin d → ℝ, frobInner (usedRowsBoundaryPairForcing H v r)
      (usedRowsBoundaryPairForcing H v r)^16 ∂gaussianSample d m)≤ B) :
    (∫v : Fin m → Fin d → ℝ, usedRowsMomentSum H v T ∂gaussianSample d m)≤(T+1 : ℝ)*B := by
  rw [show (fun v : Fin m → Fin d → ℝ => usedRowsMomentSum H v T)=
    fun v => ∑j : Fin (T+1), frobInner (usedRowsComponent H v T j) (usedRowsComponent H v T j)^16 from rfl]
  rw [integral_finsetSum _ (fun j _ => frob_pow_integrable _ (usedRowsComponent_isPolyFn H T j) 16)]
  calc
    _ ≤ ∑_j : Fin (T+1), B := by
      apply Finset.sum_le_sum
      intro j _
      unfold usedRowsComponent
      by_cases hj : j.val=0
      · simpa only [hj, ite_true] using hi
      · simp only [hj, ite_false]
        exact he (j.val-1) (by have hh := j.isLt; omega)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem usedRowsBoundaryPairRawResponse_zero (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    usedRowsBoundaryPairRawResponse 0 v γ T=0 := by
  have hi : usedRowsBoundaryPairInitial (0 : FramedCombination) v=0 := by
    simp only [usedRowsBoundaryPairInitial, boundaryInitialOf, Finsupp.support_zero,
      Finset.sum_empty, neg_zero]
  have he : usedRowsBoundaryPairForcing (0 : FramedCombination) v=fun _ => (0 : Mat d) := by
    funext r
    cases r <;> simp only [usedRowsBoundaryPairForcing, boundaryForcingOf,
      Finsupp.support_zero, Finset.sum_empty, neg_zero]
  have hp (r : ℕ) : forcingPrimitive (usedRowsBoundaryPairInitial (0 : FramedCombination) v)
      (usedRowsBoundaryPairForcing (0 : FramedCombination) v) r=0 := by
    rw [hi, he]
    induction r with
    | zero => rfl
    | succ r ih => simp only [forcingPrimitive_succ, ih, sub_zero]
  simp only [usedRowsBoundaryPairRawResponse, rawPrimitiveConvolution, hp, map_zero,
    smul_zero, Finset.sum_const_zero]

/-- The full literal used-row primitive retains both endpoint modes.
Its moment cost is polynomial in the actual cutoff. -/
theorem usedRowsBoundaryPairRawResponse_frob_sixteen_le_on_gate
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (T : ℕ) :
    frobInner (usedRowsBoundaryPairRawResponse H v γ T)
      (usedRowsBoundaryPairRawResponse H v γ T)^16 ≤
      primitiveFrobConstant^32*(T+1 : ℝ)^79*usedRowsMomentSum H v T := by
  let B : ℝ := ∑j : Fin (T+1), frobInner (usedRowsComponent H v T j) (usedRowsComponent H v T j)
  have hB : 0≤ B := Finset.sum_nonneg (fun _ _ => frobInner_self_nonneg _)
  have hi : frobInner (usedRowsBoundaryPairInitial H v) (usedRowsBoundaryPairInitial H v)≤ B := by
    simpa only [B, usedRowsComponent, Fin.val_zero, ite_true] using
      (Finset.single_le_sum (s:=Finset.univ) (f:=fun j : Fin (T+1) =>
        frobInner (usedRowsComponent H v T j) (usedRowsComponent H v T j))
        (fun _ _ => frobInner_self_nonneg _) (Finset.mem_univ (0 : Fin (T+1))))
  have he (r : ℕ) (hr : r< T) :
      frobInner (usedRowsBoundaryPairForcing H v r) (usedRowsBoundaryPairForcing H v r)≤ B := by
    let j : Fin (T+1) := ⟨r+1, by omega⟩
    have hh := Finset.single_le_sum (s:=Finset.univ) (f:=fun j : Fin (T+1) =>
      frobInner (usedRowsComponent H v T j) (usedRowsComponent H v T j))
      (fun _ _ => frobInner_self_nonneg _) (Finset.mem_univ j)
    simpa only [B, usedRowsComponent, j, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] using hh
  have hio : offdiagProjection d (usedRowsBoundaryPairInitial H v)=usedRowsBoundaryPairInitial H v :=
    offdiagProjection_eq_self_of_diag_zero _ (used_initial_diag H v)
  have heo (r : ℕ) : offdiagProjection d (usedRowsBoundaryPairForcing H v r)=usedRowsBoundaryPairForcing H v r :=
    offdiagProjection_eq_self_of_diag_zero _ (used_forcing_diag H v r)
  have hh := finite_forcing_response_frob_le v hγ hγ1 hG _ _ T hB hio (fun r _ => heo r) hi he
  change frobInner (usedRowsBoundaryPairRawResponse H v γ T)
    (usedRowsBoundaryPairRawResponse H v γ T)≤_ at hh
  have hp := pow_le_pow_left₀ (frobInner_self_nonneg _) hh 16
  have hj := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s:=(Finset.univ : Finset (Fin (T+1)))) (p:=(16 : ℝ)) (by norm_num)
    (fun j _ => frobInner_self_nonneg (usedRowsComponent H v T j))
  norm_num only [show (16 : ℝ)-1=15 by norm_num, Real.rpow_ofNat,
    Finset.card_univ, Fintype.card_fin] at hj
  simp only [Nat.cast_add, Nat.cast_one] at hj
  have hm := mul_le_mul_of_nonneg_left hj
    (show 0≤(primitiveFrobConstant^2*(T+1 : ℝ)^4)^16 by positivity)
  apply hp.trans
  dsimp only [B] at hm ⊢
  generalize (T+1 : ℝ)=t at hm ⊢
  convert hm using 1 <;> simp only [mul_pow, ←pow_mul, usedRowsMomentSum]
  ring

end EllipsoidFitting.Graph.FreshBoundaryUsedRows

end

/-! ## `boundary_probability` -/

section

open Polynomial Matrix MeasureTheory Filter
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FreshBoundaryUsedRows
open OriginalEstimatesProof.CorePhysical
open ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  VerticalLongFiniteCoefficients MPForcedRecurrence CompressedLiftGram FreshBoundaryCovariance
variable {d m Dv T : ℕ}

/-- The literal used-row initial/later forcing under its actual
MP spectral gate, with the full primitive convolution already applied. -/
theorem usedRowsBoundaryPairRawResponse_coarse_failure_le_of_moments
    (hd : 0 < d) (H : FramedCombination) {A γ : ℝ} (hApos : 0< A)
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hMean : (∫v : Fin m → Fin d → ℝ, usedRowsMomentSum H v T ∂gaussianSample d m) ≤
      (T+1 : ℝ)*(d : ℝ)^17*((2 : ℝ)^64*(Dv+T+2 : ℝ)^4*(A*4^Dv)/d)^32)
    (hnumeric : primitiveFrobConstant ^ 32 * (T + 1 : ℝ) ^ 80 *
      ((2 : ℝ)^64 * (Dv + T + 2 : ℝ) ^ 4) ^ 32 ≤ (d : ℝ) / 64) :
    gaussianSample d m {v | QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
        (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
      ¬QFBound (usedRowsBoundaryPairRawResponse H v γ T)
        (A * 4 ^ Dv * (d : ℝ) ^ (-3 / 8 : ℝ))} ≤
      ENNReal.ofReal (1 / (64 * (d : ℝ) ^ 2)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let F : ℝ := A * 4 ^ Dv
  let C : ℝ := (2 : ℝ)^64 * (Dv + T + 2 : ℝ) ^ 4
  let R : ℝ := F * (d : ℝ) ^ (-3 / 8 : ℝ)
  let K : ℝ := primitiveFrobConstant ^ 32 * (T + 1 : ℝ) ^ 79
  have hF : 0 < F := by dsimp [F]; positivity
  have hR : 0 < R := mul_pos hF (Real.rpow_pos_of_pos hdR _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hi := ((usedRowsMomentSum_integrable (d := d) (m := m) H T).const_mul K).div_const (R ^ 32)
  have hsub (v : Fin m → Fin d → ℝ) (hv :
      QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
        (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
      ¬QFBound (usedRowsBoundaryPairRawResponse H v γ T) R) :
      1 ≤ K * usedRowsMomentSum H v T / R ^ 32 := by
    have hbad : R ^ 2 < frobInner (usedRowsBoundaryPairRawResponse H v γ T)
        (usedRowsBoundaryPairRawResponse H v γ T) := by
      apply lt_of_not_ge
      intro hh
      exact hv.2 (QFBound_of_frobInner_self_le
        (usedRowsBoundaryPairRawResponse_isSymm H v γ T) hR.le hh)
    have hp := pow_le_pow_left₀ (sq_nonneg R) hbad.le 16
    have hresp := usedRowsBoundaryPairRawResponse_frob_sixteen_le_on_gate H v hγ hγ1 hv.1 T
    apply (le_div_iff₀ (pow_pos hR _)).mpr
    simpa only [one_mul, ← pow_mul] using hp.trans hresp
  have hmeasure : gaussianSample d m {v |
      QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
        (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
      ¬QFBound (usedRowsBoundaryPairRawResponse H v γ T) R} ≤
      ENNReal.ofReal (∫ v : Fin m → Fin d → ℝ,
        K * usedRowsMomentSum H v T / R ^ 32 ∂gaussianSample d m) :=
    hi.measure_le_integral
      (Filter.Eventually.of_forall (fun v => div_nonneg
        (mul_nonneg hK (usedRowsMomentSum_nonneg H v T)) (pow_nonneg hR.le 32))) hsub
  apply hmeasure.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div, integral_const_mul]
  have hMean' : (∫ v : Fin m → Fin d → ℝ, usedRowsMomentSum H v T ∂gaussianSample d m) ≤
      (T + 1 : ℝ) * (d : ℝ) ^ 17 * (C * F / d) ^ 32 := hMean
  have hupper := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMean' hK)
    (pow_nonneg hR.le 32)
  apply hupper.trans
  calc
    _ = primitiveFrobConstant ^ 32 * (T + 1 : ℝ) ^ 80 *
        ((d : ℝ) ^ 17 * (C * F / d) ^ 32 / (F * (d : ℝ) ^ (-3 / 8 : ℝ)) ^ 32) := by
      dsimp only [K, R]
      rw [show (T + 1 : ℝ) ^ 80 = (T + 1 : ℝ) ^ 79 * (T + 1 : ℝ) from pow_succ _ _]
      simp only [div_eq_mul_inv, mul_assoc]
    _ = (primitiveFrobConstant ^ 32 * (T + 1 : ℝ) ^ 80 * C ^ 32) *
        (d : ℝ) ^ (-3 : ℝ) := by
      rw [finite_forcing_moment_quotient hdR hF]
      simp only [mul_assoc]
    _ ≤ ((d : ℝ) / 64) * (d : ℝ) ^ (-3 : ℝ) :=
      mul_le_mul_of_nonneg_right hnumeric (Real.rpow_nonneg hdR.le _)
    _ = 1 / (64 * (d : ℝ) ^ 2) := by
      rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num,
        Real.rpow_neg hdR.le, Real.rpow_ofNat]
      field_simp [hdR.ne']

end EllipsoidFitting.Graph.FreshBoundaryUsedRows

end

/-! ## `boundary_row_contraction` -/

section

open Polynomial MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.UsedBoundaryMoments
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
variable {d m : ℕ}

noncomputable def boundaryEndMask (pick : Fin d × Fin d → Fin d)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m) :
    (Fin m × Fin d) → (Fin d × Fin d) → SamplePoly d m :=
  fun p ij => if p.2=pick ij then P (p.1,ij) else 0

noncomputable def boundaryEndCreation (pick : Fin d × Fin d → Fin d)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m) :
    (Fin d × Fin d) → SamplePoly d m :=
  fun ij => ∑r : Fin m, creationOperator d (r,pick ij) (P (r,ij))

theorem boundaryEndMask_energy (pick : Fin d × Fin d → Fin d)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m) :
    fieldEnergyPolynomial (boundaryEndMask pick P)=hilbertEnergyPolynomial P := by
  simp only [fieldEnergyPolynomial, Fintype.sum_prod_type, boundaryEndMask,
    ite_pow, zero_pow (by decide : (2 : ℕ)≠0), hilbertEnergyPolynomial]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem boundaryEndMask_divergence (pick : Fin d × Fin d → Fin d)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m) (ij : Fin d × Fin d) :
    divergencePolynomial d (boundaryEndMask pick P) ij=boundaryEndCreation pick P ij := by
  simp only [divergencePolynomial, Fintype.sum_prod_type, boundaryEndCreation]
  apply Finset.sum_congr rfl
  intro r _
  have ht (a : Fin d) : creationOperator d (r,a) (boundaryEndMask pick P (r,a) ij)=
      if a=pick ij then creationOperator d (r,pick ij) (P (r,ij)) else 0 := by
    by_cases ha : a=pick ij
    · subst a
      simp only [boundaryEndMask, ite_true]
    · simp only [boundaryEndMask, ha, ite_false, map_zero]
  simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem boundaryEndCreation_mem (D : ℕ) (pick : Fin d × Fin d → Fin d)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m)
    (hP : ∀b, P b∈chaosSubmodule d D) (ij : Fin d × Fin d) :
    boundaryEndCreation pick P ij∈chaosSubmodule d (D+1) := by
  apply Submodule.sum_mem
  intro r _
  exact creation_mem_chaosSubmodule d D (P (r,ij)) (hP (r,ij)) (r,pick ij)

/-- The final creation is one global divergence: it sums the actual row r
and retains output i,j, with no Cauchy sample-count factor. -/
theorem boundaryEndCreation_moment_le (D : ℕ) (pick : Fin d × Fin d → Fin d)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m)
    (hP : ∀b, P b∈chaosSubmodule d D) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (boundaryEndCreation pick P)^q) ≤
      (8*(q : ℝ)*(D+1 : ℝ)/d)^q*expectation d m (hilbertEnergyPolynomial P^q) := by
  have hm : ∀p ij, boundaryEndMask pick P p ij∈chaosSubmodule d D := by
    intro p ij
    unfold boundaryEndMask
    split_ifs
    · exact hP _
    · exact Submodule.zero_mem _
  have hh := divergence_chaos_moment_le D (boundaryEndMask pick P) hm q
  simpa only [boundaryEndMask_energy, divergenceEnergyPolynomial,
    boundaryEndMask_divergence, hilbertEnergyPolynomial] using hh

noncomputable def boundaryRowSum (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m) :
    (Fin d × Fin d) → SamplePoly d m := fun ij => ∑r : Fin m, P (r,ij)

/-- Zero-creation branches really do sum rows without a divergence.
Their exact m factor is retained and later funded by m≤ d². -/
theorem boundaryRowSum_moment_le
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (boundaryRowSum P)^q) ≤
      (m : ℝ)^q*expectation d m (hilbertEnergyPolynomial P^q) := by
  have hpoint (v : Fin m → Fin d → ℝ) :
      MvPolynomial.eval (fun rc => v rc.1 rc.2) (hilbertEnergyPolynomial (boundaryRowSum P)) ≤
        (m : ℝ)*MvPolynomial.eval (fun rc => v rc.1 rc.2) (hilbertEnergyPolynomial P) := by
    simp only [hilbertEnergyPolynomial, map_sum, map_pow, boundaryRowSum,
      Fintype.sum_prod_type, Finset.mul_sum]
    rw [Finset.sum_comm (f:=fun r i => ∑j : Fin d,
      (m : ℝ)*MvPolynomial.eval (fun rc => v rc.1 rc.2) (P (r,(i,j)))^2)]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun r => MvPolynomial.eval (fun rc => v rc.1 rc.2) (P (r,(i,j)))) (fun _ => (1 : ℝ))
    simpa only [mul_one, one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ←Finset.mul_sum, mul_comm] using hh
  have he : expectation d m (hilbertEnergyPolynomial (boundaryRowSum P)^q) ≤
      expectation d m ((m : ℝ)^q • hilbertEnergyPolynomial P^q) := by
    apply integral_mono (integrable_eval _) (integrable_eval _)
    intro v
    simp only [map_pow, MvPolynomial.smul_eval]
    have hh := pow_le_pow_left₀
      (by simp only [hilbertEnergyPolynomial, map_sum, map_pow]; positivity) (hpoint v) q
    simpa only [mul_pow] using hh
  simpa only [map_smul, smul_eq_mul] using he

end EllipsoidFitting.Graph.UsedBoundaryMoments

end

/-! ## `boundary_source_hilbert_moment` -/

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.UsedBoundaryMoments
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  HorizontalSpaceSupport HorizontalStemExpansion HorizontalSourceMoments
  VerticalLongNormalOccupied VerticalLongFiniteCoefficients CompressedLiftGram GramRankOne MiddleMomentTools HorizontalMPEvolution
variable {d m Dv T : ℕ}

private theorem fixedWord32_small_mono {D R : ℕ} (hDR : D ≤ R)
    (hsmall : (2*(fixedWordCoreBase (32*R) : ℝ))/d ≤ 1/2) :
    (2*(fixedWordCoreBase (32*D) : ℝ))/d ≤ 1/2 := by
  have hm := fixedWordCoreBase_mono (Nat.mul_le_mul_left 32 hDR)
  have hc : (2 : ℝ)*(fixedWordCoreBase (32*D) : ℝ) ≤
      2*(fixedWordCoreBase (32*R) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hm
  exact (div_le_div_of_nonneg_right hc (Nat.cast_nonneg d)).trans hsmall

/-- The same literal original source and every actual signed later stem
have a fixed32 operator moment; no exponential in the stem depth is paid. -/
theorem integral_sourceMap_norm32_of_support_le (hd : 0 < d)
    (H : FramedCombination)
    (hgrammar : ∀τ ∈ H.support, ProperHorizontalShape τ)
    (hsymm : ∀v : Fin m → Fin d → ℝ, (evaluateFramed v H).IsSymm)
    (hsize : ∀τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d ≤ 1/2)
    (depth : Option ℕ) (hdepth : ∀r, depth=some r → r ≤ T) :
    (∫v : Fin m → Fin d → ℝ, ‖evaluateFramed v (sourceMap H depth)‖^32
      ∂gaussianSample d m) ≤ (d : ℝ)*(4*(A*4^Dv))^32 := by
  have hfour : (1 : ℝ) ≤ 4^Dv := one_le_pow₀ (by norm_num)
  cases depth with
  | none =>
    rw [sourceMap_none]
    have hsm := fixedWord32_small_mono (d:=d) (by omega : Dv ≤ Dv+T+2) hsmall
    have hsm' : (fixedWordCoreBase (32*Dv) : ℝ)/d ≤ 1/2 := by
      apply le_trans _ hsm
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
      linarith [Nat.cast_nonneg (fixedWordCoreBase (32*Dv)) (α:=ℝ)]
    have htrace := abs_integral_horizontal_trace_pow_le H (by decide : 0 < 32) hd
      hgrammar hsize hcal hγ (by linarith : γ ≤ 1) hsm'
    have ht : Integrable (fun v : Fin m → Fin d → ℝ => (evaluateFramed v H^32).trace)
        (gaussianSample d m) := (IsPolyFn.trace_pow (evaluateFramed_isPolyFn H) 32).integrable
    have hh : (∫v : Fin m → Fin d → ℝ, ‖evaluateFramed v H‖^32 ∂gaussianSample d m) ≤
        (d : ℝ)*(A*4^Dv)^32 := by
      apply ((integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => by positivity)) ht
        (Filter.Eventually.of_forall (fun v => norm_even_le_symmetric_trace
          (hsymm v) (by decide : 0 < 16)))).trans (le_abs_self _)).trans
      apply htrace.trans
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
      apply pow_le_pow_left₀ (mul_nonneg (finiteCoefficientL1_nonneg H) (by positivity))
      exact mul_le_mul_of_nonneg_right hL1 (by positivity)
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [mul_nonneg hA (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) Dv)]
  | some r =>
    have hr : r ≤ T := hdepth r rfl
    let f := horizontalStemExpansion H r
    have hfL : finiteCoefficientL1 f ≤ A := (horizontalStemExpansion_l1_le H r).trans hL1
    have hcost : ∀t ∈ f.support, t.cost ≤ Dv+r+1 := by
      intro t ht
      have hv := horizontalStemExpansion_support_vertexCount_of_support H hgrammar Dv r hsize t ht
      rw [Cactus.encode_vertexCount] at hv
      omega
    have hmass : (∑t ∈ f.support, |f t| *(7/8 : ℝ)^t.cost) ≤ A := by
      apply le_trans _ hfL
      apply Finset.sum_le_sum
      intro t _
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
    have htrace := geometric_proper_trace_moment (by decide : 0 < 32) hd f
      (horizontalStemExpansion_support_proper H r) hcost hcal hγ hγ1
      (fixedWord32_small_mono (by omega : Dv+r+1 ≤ Dv+T+2) hsmall)
    have hnorm : (∫v : Fin m → Fin d → ℝ, ‖evaluate v f‖^32 ∂gaussianSample d m) ≤
        (d : ℝ)*(4*A)^32 := by
      apply le_trans (integral_mono_of_nonneg
        (Filter.Eventually.of_forall (fun _ => pow_nonneg (norm_nonneg _) 32))
        (evaluate_trace_pow_integrable f 32) (Filter.Eventually.of_forall (fun v =>
          (by have h := norm_even_le_symmetric_trace (q := 16) (evaluate_isSymm f v) (by norm_num); rwa [show 2 * 16 = 32 by norm_num] at h))))
      exact (le_abs_self _).trans (htrace.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hmass (by norm_num)) 32)
        (Nat.cast_nonneg d)))
    have he (v : Fin m → Fin d → ℝ) :
        evaluateFramed v (sourceMap H (some r)) = evaluate v f := by
      rw [evaluate_sourceMap_some]
      exact (evaluate_horizontalStemExpansion_of_support H hgrammar v r).symm
    simp_rw [he]
    apply hnorm.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hA hfour) (by norm_num)


/-- The actual source Frobenius moment needed for the unrestricted
boundary multiplier. The only dimension loss is written explicitly. -/
theorem integral_sourceMap_frob16_of_support_le (hd : 0 < d)
    (H : FramedCombination)
    (hgrammar : ∀τ ∈ H.support, ProperHorizontalShape τ)
    (hsymm : ∀v : Fin m → Fin d → ℝ, (evaluateFramed v H).IsSymm)
    (hsize : ∀τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+T+2)) : ℝ))/d ≤ 1/2)
    (depth : Option ℕ) (hdepth : ∀r, depth=some r → r ≤ T) :
    (∫v : Fin m → Fin d → ℝ,
      frobInner (evaluateFramed v (sourceMap H depth)) (evaluateFramed v (sourceMap H depth))^16
      ∂gaussianSample d m) ≤ (d : ℝ)^17*(4*(A*4^Dv))^32 := by
  have hpoint (v : Fin m → Fin d → ℝ) :
      frobInner (evaluateFramed v (sourceMap H depth)) (evaluateFramed v (sourceMap H depth))^16 ≤
        (d : ℝ)^16*‖evaluateFramed v (sourceMap H depth)‖^32 := by
    have hh := pow_le_pow_left₀ (frobInner_self_nonneg _)
      (frobInner_self_le_dim_mul_opNorm_sq (evaluateFramed v (sourceMap H depth))) 16
    simpa only [mul_pow, ←pow_mul] using hh
  have hint := (integrable_polynomial_matrix_norm_pow
    (fun v : Fin m → Fin d → ℝ => evaluateFramed v (sourceMap H depth))
    (evaluateFramed_isPolyFn _) 32).const_mul ((d : ℝ)^16)
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => by positivity))
    hint (Filter.Eventually.of_forall hpoint)).trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left
    (integral_sourceMap_norm32_of_support_le hd H hgrammar hsymm hsize hA hL1 hγ hγ1 hcal hsmall depth hdepth)
    (by positivity : 0 ≤ (d : ℝ)^16)).trans_eq
  ring


end EllipsoidFitting.Graph.UsedBoundaryMoments

end

/-! ## `boundary_weighted_slice` -/

section

open Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.FreshBoundaryCovariance
open ProperRecursion HorizontalSourceMoments HomogeneousSourceSlices

theorem weightedSourceCombination_apply (w : FramedShape → ℝ)
    (H : FramedCombination) (τ : FramedShape) :
    weightedSourceCombination w H τ=w τ*H τ :=by
  classical
  by_cases h : H τ=0 <;>
    simp [weightedSourceCombination,Finset.sum_apply',Finsupp.single_apply,
      Finsupp.mem_support_iff,h]

theorem weightedSourceCombination_compose (w z : FramedShape → ℝ)
    (H : FramedCombination) :
    weightedSourceCombination w (weightedSourceCombination z H)=
      weightedSourceCombination (fun τ=>w τ*z τ) H :=by
  ext τ
  simp only [weightedSourceCombination_apply]
  ring

/-- The literal root coefficient weighting commutes with homogeneous source
selection, retaining all original coefficient collisions. -/
theorem rootBoundaryWeightedSource_squareSlice (H : FramedCombination)
    (d n : ℕ) (depth : Option ℕ) :
    rootBoundaryWeightedSource (framedSquareSlice H n) d depth=
      framedSquareSlice (rootBoundaryWeightedSource H d depth) n :=by
  ext τ
  simp only [rootBoundaryWeightedSource,weightedSourceCombination_apply,
    framedSquareSlice,Finsupp.filter_apply]
  split_ifs <;> simp

/-- A homogeneous slice of the actual root-weighted input has symmetric
evaluation directly from the original horizontal-space source. -/
theorem evaluate_rootBoundaryWeightedSource_squareSlice_isSymm {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (H : FramedCombination) (hH : H∈horizontalSpace)
    (n : ℕ) (depth : Option ℕ) :
    (evaluateFramed v (rootBoundaryWeightedSource (framedSquareSlice H n) d depth)).IsSymm :=by
  rw [rootBoundaryWeightedSource,framedSquareSlice_eq_weightedSourceCombination,
    weightedSourceCombination_compose,evaluate_weightedSourceCombination]
  apply weightedHorizontalEvaluation_isSymm v _ ?_ H hH
  intro ν μ e
  have hs :=Fintype.card_congr e.square
  simp only [Fintype.card_fin] at hs
  change ν.squares=μ.squares at hs
  rw [hs,rootBoundaryWeight_transposeIso depth ν μ e]

theorem evaluate_squareSlice_rootBoundaryWeightedSource_isSymm {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (H : FramedCombination) (hH : H∈horizontalSpace)
    (n : ℕ) (depth : Option ℕ) :
    (evaluateFramed v (framedSquareSlice (rootBoundaryWeightedSource H d depth) n)).IsSymm :=by
  rw [←rootBoundaryWeightedSource_squareSlice]
  exact evaluate_rootBoundaryWeightedSource_squareSlice_isSymm v H hH n depth

end EllipsoidFitting.Graph.FreshBoundaryCovariance

end

/-! ## `boundary_words` -/

section

open Polynomial MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.UsedBoundaryMoments
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
variable {d m : ℕ}

abbrev BoundaryAxis := Fin 2

def boundaryPick (axis : BoundaryAxis) (ij : Fin d × Fin d) : Fin d :=
  if axis=0 then ij.1 else ij.2

def pickedCoordinate (axis : BoundaryAxis) (b : RowBoundary (d:=d) (m:=m)) : Fin m × Fin d :=
  (b.1,boundaryPick axis b.2)

noncomputable def boundaryDerivativeWord (w : List BoundaryAxis)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m) :
    RowBoundary (d:=d) (m:=m) → SamplePoly d m :=
  w.foldr (fun axis Q => selectedDerivativeField (pickedCoordinate axis) Q) P

noncomputable def boundaryCreationWordField (w : List BoundaryAxis)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m) :
    RowBoundary (d:=d) (m:=m) → SamplePoly d m :=
  w.foldr (fun axis Q => selectedCreationField (pickedCoordinate axis) Q) P

noncomputable def boundaryCreationWordResponse (w : List BoundaryAxis)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m) :
    (Fin d × Fin d) → SamplePoly d m :=
  match w with
  | [] => boundaryRowSum P
  | axis::tail => boundaryEndCreation (boundaryPick axis) (boundaryCreationWordField tail P)

noncomputable def usedBranchResponse (cw dw : List BoundaryAxis)
    (K : Fin d × Fin d → SamplePoly d m) :
    (Fin d × Fin d) → SamplePoly d m :=
  boundaryCreationWordResponse cw (boundaryDerivativeWord dw (rowNumberField K))

@[simp] theorem boundaryDerivativeWord_nil
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m) : boundaryDerivativeWord [] P=P := rfl

@[simp] theorem boundaryDerivativeWord_cons (axis : BoundaryAxis) (w : List BoundaryAxis)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m) :
    boundaryDerivativeWord (axis::w) P=
      selectedDerivativeField (pickedCoordinate axis) (boundaryDerivativeWord w P) := rfl

@[simp] theorem boundaryCreationWordField_nil
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m) : boundaryCreationWordField [] P=P := rfl

@[simp] theorem boundaryCreationWordField_cons (axis : BoundaryAxis) (w : List BoundaryAxis)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m) :
    boundaryCreationWordField (axis::w) P=
      selectedCreationField (pickedCoordinate axis) (boundaryCreationWordField w P) := rfl

/-- The receiver-row contraction is delayed until the final creation. -/
theorem boundaryCreationWordResponse_apply (w : List BoundaryAxis)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m) (ij : Fin d × Fin d) :
    boundaryCreationWordResponse w P ij=∑r : Fin m, boundaryCreationWordField w P (r,ij) := by
  cases w with
  | nil => rfl
  | cons axis tail => rfl

end EllipsoidFitting.Graph.UsedBoundaryMoments

end
