import graph.vertical.used.boundary_words
import graph.vertical.used.boundary
import graph.vertical.normal.vector_moment_tools

/-!
# Boundary source transport

This module collects the following parts, each in its own section:

- `boundary_branch_encoding`
- `boundary_branch_scalars`
- `boundary_word_moments`
- `boundary_branch_moments`
- `boundary_finite_moment`
- `boundary_encoded_moment`
- `boundary_source_transport`
-/

/-! ## `boundary_branch_encoding` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
set_option maxRecDepth 4096
namespace EllipsoidFitting.Graph.UsedBoundaryMoments
open GaussianPolynomialEnergy GaussianMehler MPInsertion.GaussianIBP FreshBoundaryUsedRows
variable {d m : ℕ}

abbrev UsedBoundaryBranch := (Fin 3 × Fin 3) ⊕ (BoundaryAxis × Fin 3)

def branchAmplitude : UsedBoundaryBranch → ℕ
  | .inl ab => Nat.choose 2 ab.1.val*Nat.choose 2 ab.2.val
  | .inr aa => Nat.choose 2 aa.2.val

def branchVariancePower : UsedBoundaryBranch → ℕ
  | .inl ab => ab.1.val+ab.2.val
  | .inr aa => aa.2.val+1

def branchCreationWord : UsedBoundaryBranch → List BoundaryAxis
  | .inl ab => List.replicate (2-ab.1.val) 0++List.replicate (2-ab.2.val) 1
  | .inr aa => List.replicate (2-aa.2.val) aa.1

def branchDerivativeWord : UsedBoundaryBranch → List BoundaryAxis
  | .inl ab => List.replicate ab.2.val 1++List.replicate ab.1.val 0
  | .inr aa => List.replicate aa.2.val aa.1

def branchTotalOrder : UsedBoundaryBranch → ℕ
  | .inl _ => 4
  | .inr _ => 2

def branchVarianceOffset : UsedBoundaryBranch → ℕ
  | .inl _ => 0
  | .inr _ => 1

noncomputable def branchCoefficient (d : ℕ) (b : UsedBoundaryBranch) : ℝ :=
  (branchAmplitude b : ℝ)*((d : ℝ)⁻¹)^branchVariancePower b

theorem usedBoundaryBranch_card : Fintype.card UsedBoundaryBranch=15 :=by
  norm_num [UsedBoundaryBranch,BoundaryAxis]

/-- The fifteen actual branches have bounded numerical coefficients and
exact derivative/creation/variance counts. -/
theorem branch_word_ledger (b : UsedBoundaryBranch) :
    branchAmplitude b≤4 ∧ (branchCreationWord b).length≤4 ∧
    (branchDerivativeWord b).length≤4 ∧ branchVariancePower b≤4 ∧
    (branchCreationWord b).length+(branchDerivativeWord b).length=branchTotalOrder b ∧
    branchVariancePower b=(branchDerivativeWord b).length+branchVarianceOffset b :=by
  rcases b with ⟨a,b⟩|⟨axis,a⟩
  · fin_cases a <;> fin_cases b <;>
      norm_num [branchAmplitude,branchCreationWord,branchDerivativeWord,branchVariancePower,
        branchTotalOrder,branchVarianceOffset,Nat.choose]
  · fin_cases axis <;> fin_cases a <;>
      norm_num [branchAmplitude,branchCreationWord,branchDerivativeWord,branchVariancePower,
        branchTotalOrder,branchVarianceOffset,Nat.choose]

theorem branchCoefficient_nonneg (d : ℕ) (b : UsedBoundaryBranch) : 0≤ branchCoefficient d b :=by
  unfold branchCoefficient
  positivity

theorem branchCoefficient_le (d : ℕ) (b : UsedBoundaryBranch) :
    branchCoefficient d b≤4*((d : ℝ)⁻¹)^branchVariancePower b :=by
  unfold branchCoefficient
  have ha : (branchAmplitude b : ℝ)≤4 :=by exact_mod_cast (branch_word_ledger b).1
  exact mul_le_mul_of_nonneg_right ha (by positivity)

theorem branch_energy_degree_balance (b : UsedBoundaryBranch) :
    2*branchVariancePower b+(branchCreationWord b).length=
      4+(branchDerivativeWord b).length :=by
  rcases b with ⟨a,b⟩|⟨axis,a⟩
  · fin_cases a <;> fin_cases b <;>
      norm_num [branchCreationWord,branchDerivativeWord,branchVariancePower]
  · fin_cases axis <;> fin_cases a <;>
      norm_num [branchCreationWord,branchDerivativeWord,branchVariancePower]

theorem usedBranchResponse_apply_eq_sum (cw dw : List BoundaryAxis)
    (K : Fin d × Fin d → SamplePoly d m) (ij : Fin d × Fin d) :
    usedBranchResponse cw dw K ij=∑r : Fin m,
      boundaryCreationWordField cw (boundaryDerivativeWord dw (rowNumberField K)) (r,ij) :=by
  rw [usedBranchResponse,boundaryCreationWordResponse_apply]

theorem usedBoundaryNormalPolynomial_eq_branches (K : Fin d × Fin d → SamplePoly d m)
    (r : Fin m) (ij : Fin d × Fin d) :
    usedBoundaryNormalPolynomial r ij.1 ij.2 (rowNumberOperator r (K ij))=
      ∑b : UsedBoundaryBranch,branchCoefficient d b •
        boundaryCreationWordField (branchCreationWord b)
          (boundaryDerivativeWord (branchDerivativeWord b) (rowNumberField K)) (r,ij) :=by
  have hc (i : Fin m × Fin d) (P : SamplePoly d m) : creationOperator d i P=gaussianCreation i P :=rfl
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_succ]
  norm_num [branchCoefficient,branchAmplitude,branchVariancePower,branchCreationWord,
    branchDerivativeWord,boundaryCreationWordField,
    boundaryDerivativeWord,selectedCreationField,selectedDerivativeField,pickedCoordinate,
    boundaryPick,rowNumberField_apply,hc]
  unfold usedBoundaryNormalPolynomial doubleBoundaryNormal
  module

/-- The receiver-row sum of the literal normal ordering is exactly the
finite sum of the masked creation/derivative branch responses. -/
theorem sum_usedBoundaryNormalPolynomial_eq_branches
    (K : Fin d × Fin d → SamplePoly d m) (ij : Fin d × Fin d) :
    (∑r : Fin m,usedBoundaryNormalPolynomial r ij.1 ij.2 (rowNumberOperator r (K ij)))=
      (∑b : UsedBoundaryBranch,branchCoefficient d b •
        usedBranchResponse (branchCreationWord b) (branchDerivativeWord b) K) ij :=by
  simp only [Finset.sum_apply,Pi.smul_apply,usedBranchResponse_apply_eq_sum,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  exact usedBoundaryNormalPolynomial_eq_branches K r ij

noncomputable def encodedUsedRowsPolynomial (K : Fin d × Fin d → SamplePoly d m)
    (ij : Fin d × Fin d) : SamplePoly d m :=
  if ij.1=ij.2 then 0 else (1/4 : ℝ) •
    ((∑b : UsedBoundaryBranch,branchCoefficient d b •
      usedBranchResponse (branchCreationWord b) (branchDerivativeWord b) K) ij+
    (∑b : UsedBoundaryBranch,branchCoefficient d b •
      usedBranchResponse (branchCreationWord b) (branchDerivativeWord b)
        (fun ab=>K (ab.2,ab.1))) ij)

theorem usedRowsNormalPolynomial_eq_branch_encoding
    (H : ProperRecursion.FramedCombination) (ij : Fin d × Fin d) :
    usedRowsNormalPolynomial H ij.1 ij.2=
      encodedUsedRowsPolynomial (fun ab=>OriginalEstimatesProof.framedPolynomial d m H ab.1 ab.2) ij :=by
  unfold usedRowsNormalPolynomial encodedUsedRowsPolynomial
  split_ifs
  · rfl
  · rw [Finset.sum_add_distrib]
    have hi :=sum_usedBoundaryNormalPolynomial_eq_branches
      (fun ab : Fin d × Fin d=>OriginalEstimatesProof.framedPolynomial d m H ab.1 ab.2) ij
    have hj :=sum_usedBoundaryNormalPolynomial_eq_branches
      (fun ab : Fin d × Fin d=>OriginalEstimatesProof.framedPolynomial d m H ab.2 ab.1) ij
    simpa only [rowNumberPolyMatrix_apply] using
      congrArg (fun P : SamplePoly d m=>(1/4 : ℝ) • P) (congrArg₂ (·+·) hi hj)

/-- Both actual source orientations and the quarter occupancy factor are
retained inside one explicitly indexed finite branch polynomial. -/
theorem boundaryPairUsedRows_signed_eq_branch_eval
    (H : ProperRecursion.FramedCombination) (hH : ∀τ∈H.support,τ.DegreeFourRows)
    (v : Fin m → Fin d → ℝ) (ij : Fin d × Fin d) :
    (∑τ∈H.support,H τ • FreshBoundaryCovariance.boundaryPairUsedRows τ v) ij.1 ij.2=
      MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (encodedUsedRowsPolynomial (fun ab=>OriginalEstimatesProof.framedPolynomial d m H ab.1 ab.2) ij) :=by
  rw [boundaryPairUsedRows_signed_eq_normal_eval H hH v ij.1 ij.2,
    usedRowsNormalPolynomial_eq_branch_encoding]

end EllipsoidFitting.Graph.UsedBoundaryMoments

end

/-! ## `boundary_branch_scalars` -/

section

open Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.UsedBoundaryMoments

/-- The exact variance/derivative/creation balance pays every branch,
including a deliberately retained d² row-sum allowance. -/
theorem branch_scalar_le {D B α : ℝ} {c k e : ℕ}
    (hD : 1≤ D) (hB : 1≤ B) (hα0 : 0≤α) (hα4 : α≤4)
    (hdegree : c+k≤4) (hbalance : 2*e+c=4+k) :
    α^2*(D⁻¹)^(2*e)*D^2*(B/D)^c*(B*D)^k*B^2≤16*B^6/D^2 :=by
  have hD0 : D≠0 :=(lt_of_lt_of_le zero_lt_one hD).ne'
  have hc : (D⁻¹)^(2*e)*D^2*(D⁻¹)^c*D^k=(D⁻¹)^2 :=by
    calc
      _ = (D⁻¹)^(2*e+c)*D^(2+k) :=by rw [pow_add,pow_add]; ring
      _ = _ :=by
        rw [hbalance,show 4+k=2+(2+k) by omega,pow_add,mul_assoc,←mul_pow,
          inv_mul_cancel₀ hD0,one_pow,mul_one]
  have hp : B^c*B^k*B^2≤ B^6 :=by
    rw [←pow_add,←pow_add]
    exact pow_le_pow_right₀ hB (by omega)
  have ha : α^2≤(4 : ℝ)^2 :=pow_le_pow_left₀ hα0 hα4 2
  calc
    _ = α^2*(B^c*B^k*B^2)*((D⁻¹)^(2*e)*D^2*(D⁻¹)^c*D^k) :=by
      simp only [div_eq_mul_inv,mul_pow]
      ring
    _ = α^2*(B^c*B^k*B^2)*(D⁻¹)^2 :=by rw [hc]
    _ ≤ (4 : ℝ)^2*B^6*(D⁻¹)^2 :=mul_le_mul_of_nonneg_right
      (mul_le_mul ha hp (by positivity) (sq_nonneg _)) (sq_nonneg _)
    _ = _ :=by rw [show (4 : ℝ)^2=16 by norm_num,div_eq_mul_inv,inv_pow]

theorem actual_branch_scalar_le {d : ℕ} (hd : 1≤ d) {B : ℝ} (hB : 1≤ B)
    (b : UsedBoundaryBranch) :
    (branchAmplitude b : ℝ)^2*((d : ℝ)⁻¹)^(2*branchVariancePower b)*(d : ℝ)^2*
      (B/(d : ℝ))^(branchCreationWord b).length*
      (B*(d : ℝ))^(branchDerivativeWord b).length*B^2≤16*B^6/(d : ℝ)^2 :=by
  have hsum : (branchCreationWord b).length+(branchDerivativeWord b).length≤4 :=by
    rw [(branch_word_ledger b).2.2.2.2.1]
    cases b <;> simp only [branchTotalOrder] <;> omega
  apply branch_scalar_le (by exact_mod_cast hd) hB (Nat.cast_nonneg _) _ hsum
    (branch_energy_degree_balance b)
  exact_mod_cast (branch_word_ledger b).1

theorem branchCoefficient_scalar_le {d : ℕ} (hd : 1≤ d) {B : ℝ} (hB : 1≤ B)
    (b : UsedBoundaryBranch) :
    (branchCoefficient d b)^2*(d : ℝ)^2*
      (B/(d : ℝ))^(branchCreationWord b).length*
      (B*(d : ℝ))^(branchDerivativeWord b).length*B^2≤16*B^6/(d : ℝ)^2 :=by
  rw [branchCoefficient,mul_pow,←pow_mul,
    show branchVariancePower b*2=2*branchVariancePower b by omega]
  exact actual_branch_scalar_le hd hB b

end EllipsoidFitting.Graph.UsedBoundaryMoments

end

/-! ## `boundary_word_moments` -/

section

open Polynomial MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.UsedBoundaryMoments
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
variable {d m : ℕ}

private theorem energy_expectation_nonneg
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m) (q : ℕ) :
    0≤ expectation d m (hilbertEnergyPolynomial P^q) := by
  apply expectation_nonneg
  intro v
  simp only [map_pow, hilbertEnergyPolynomial, map_sum]
  positivity

theorem rowNumberField_mem_all (D : ℕ)
    (K : Fin d × Fin d → SamplePoly d m) (hK : ∀ij, K ij∈chaosSubmodule d D)
    (b : RowBoundary (d:=d) (m:=m)) : rowNumberField K b∈chaosSubmodule d D := by
  by_cases hD : 1≤ D
  · exact rowNumberField_mem D hD K hK b
  · have he : D=0 := by omega
    subst D
    rw [rowNumberField_apply]
    have hz (a : Fin d) := pderiv_eq_zero_of_chaos_zero d (K b.2) (hK b.2) (b.1,a)
    simp only [rowNumberOperator, hz, map_zero, mul_zero, smul_zero, sub_zero,
      Finset.sum_const_zero, Submodule.zero_mem]

theorem boundaryDerivativeWord_mem (w : List BoundaryAxis) (D : ℕ)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m)
    (hP : ∀b,P b∈chaosSubmodule d D) (b : RowBoundary (d:=d) (m:=m)) :
    boundaryDerivativeWord w P b∈chaosSubmodule d (D-w.length) := by
  induction w generalizing b with
  | nil => simpa only [boundaryDerivativeWord_nil,List.length_nil,Nat.sub_zero] using hP b
  | cons axis tail ih =>
    have hh := selectedDerivativeField_mem (D-tail.length) (pickedCoordinate axis)
      (boundaryDerivativeWord tail P) ih b
    simpa only [boundaryDerivativeWord_cons,List.length_cons,Nat.sub_sub,Nat.add_comm 1] using hh

theorem boundaryDerivativeWord_moment_le (hd : 0< d) (w : List BoundaryAxis) (D : ℕ)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m)
    (hP : ∀b,P b∈chaosSubmodule d D) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (boundaryDerivativeWord w P)^q) ≤
      ((4*(d : ℝ)*(D+1 : ℝ))^w.length)^q*
        expectation d m (hilbertEnergyPolynomial P^q) := by
  induction w with
  | nil => simp only [boundaryDerivativeWord_nil,List.length_nil,pow_zero,one_pow,one_mul,le_refl]
  | cons axis tail ih =>
    have ht := boundaryDerivativeWord_mem tail D P hP
    have hs := selectedDerivativeField_moment_le hd (D-tail.length) (pickedCoordinate axis)
      (boundaryDerivativeWord tail P) ht q
    have hc : (4*(d : ℝ)*((D-tail.length)+1 : ℕ))^q≤(4*(d : ℝ)*(D+1 : ℝ))^q := by
      apply pow_le_pow_left₀ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0≤4*(d : ℝ))
      exact_mod_cast (show D-tail.length+1≤ D+1 by omega)
    push_cast at hc
    have hs' := hs.trans (mul_le_mul_of_nonneg_right hc (energy_expectation_nonneg _ q))
    have hh := hs'.trans (mul_le_mul_of_nonneg_left ih (by positivity :
      0≤(4*(d : ℝ)*(D+1 : ℝ))^q))
    apply hh.trans_eq
    rw [←mul_assoc, ←mul_pow, ←pow_succ']
    rfl

theorem boundaryCreationWordField_mem (w : List BoundaryAxis) (D : ℕ)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m)
    (hP : ∀b,P b∈chaosSubmodule d D) (b : RowBoundary (d:=d) (m:=m)) :
    boundaryCreationWordField w P b∈chaosSubmodule d (D+w.length) := by
  induction w generalizing b with
  | nil => simpa only [boundaryCreationWordField_nil,List.length_nil,Nat.add_zero] using hP b
  | cons axis tail ih =>
    have hh := selectedCreationField_mem (D+tail.length) (pickedCoordinate axis)
      (boundaryCreationWordField tail P) ih b
    simpa only [boundaryCreationWordField_cons,List.length_cons,Nat.add_assoc] using hh

theorem boundaryCreationWordField_moment_le (w : List BoundaryAxis) (D M : ℕ)
    (hM : D+w.length≤ M)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m)
    (hP : ∀b,P b∈chaosSubmodule d D) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (boundaryCreationWordField w P)^q) ≤
      ((8*(q : ℝ)*(M+1 : ℝ)/d)^w.length)^q*
        expectation d m (hilbertEnergyPolynomial P^q) := by
  induction w with
  | nil => simp only [boundaryCreationWordField_nil,List.length_nil,pow_zero,one_pow,one_mul,le_refl]
  | cons axis tail ih =>
    have ht := boundaryCreationWordField_mem tail D P hP
    have hs := selectedCreationField_moment_le (D+tail.length) (pickedCoordinate axis)
      (boundaryCreationWordField tail P) ht q
    push_cast at hs
    have hc : (8*(q : ℝ)*(D+tail.length+1 : ℕ)/d)^q≤(8*(q : ℝ)*(M+1 : ℝ)/d)^q := by
      apply pow_le_pow_left₀ (by positivity)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0≤8*(q : ℝ))
      exact_mod_cast (show D+tail.length+1≤ M+1 by simp only [List.length_cons] at hM; omega)
    push_cast at hc
    have hs' := hs.trans (mul_le_mul_of_nonneg_right hc (energy_expectation_nonneg _ q))
    have hh := hs'.trans (mul_le_mul_of_nonneg_left (ih (by simp only [List.length_cons] at hM; omega))
      (by positivity : 0≤(8*(q : ℝ)*(M+1 : ℝ)/d)^q))
    apply hh.trans_eq
    rw [←mul_assoc, ←mul_pow, ←pow_succ']
    rfl

/-- Nonempty creation words contract the receiver row through one actual
creation divergence, with no factor of the number of rows. -/
theorem boundaryCreationWordResponse_moment_le (w : List BoundaryAxis) (hw : w≠[])
    (D M : ℕ) (hM : D+w.length≤ M)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m)
    (hP : ∀b,P b∈chaosSubmodule d D) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (boundaryCreationWordResponse w P)^q) ≤
      ((8*(q : ℝ)*(M+1 : ℝ)/d)^w.length)^q*
        expectation d m (hilbertEnergyPolynomial P^q) := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons axis tail =>
    have ht := boundaryCreationWordField_mem tail D P hP
    have hs := boundaryEndCreation_moment_le (D+tail.length) (boundaryPick axis)
      (boundaryCreationWordField tail P) ht q
    push_cast at hs
    have hc : (8*(q : ℝ)*(D+tail.length+1 : ℕ)/d)^q≤(8*(q : ℝ)*(M+1 : ℝ)/d)^q := by
      apply pow_le_pow_left₀ (by positivity)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0≤8*(q : ℝ))
      exact_mod_cast (show D+tail.length+1≤ M+1 by simp only [List.length_cons] at hM; omega)
    push_cast at hc
    have hs' := hs.trans (mul_le_mul_of_nonneg_right hc (energy_expectation_nonneg _ q))
    have ht' := boundaryCreationWordField_moment_le tail D M (by simp only [List.length_cons] at hM; omega) P hP q
    have hh := hs'.trans (mul_le_mul_of_nonneg_left ht' (by positivity :
      0≤(8*(q : ℝ)*(M+1 : ℝ)/d)^q))
    apply hh.trans_eq
    rw [←mul_assoc, ←mul_pow, ←pow_succ']
    rfl

end EllipsoidFitting.Graph.UsedBoundaryMoments

end

/-! ## `boundary_branch_moments` -/

section

open Polynomial MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.UsedBoundaryMoments
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
variable {d m : ℕ}

noncomputable def usedMomentBase (q D : ℕ) : ℝ := 8*(q+1 : ℝ)*(D+5 : ℝ)

theorem hs_nonneg {A : Type*} [Fintype A] (P : A→ SamplePoly d m) (q : ℕ) :
    0≤ expectation d m (hilbertEnergyPolynomial P^q) := by
  apply expectation_nonneg
  intro v
  simp only [map_pow,hilbertEnergyPolynomial,map_sum]
  positivity

theorem usedMomentBase_ge_one (q D : ℕ) : 1≤ usedMomentBase q D := by
  unfold usedMomentBase
  nlinarith [Nat.cast_nonneg q (α:=ℝ),Nat.cast_nonneg D (α:=ℝ)]

theorem usedMomentBase_creation (q D : ℕ) : 8*(q : ℝ)*(D+5 : ℝ)≤ usedMomentBase q D := by
  unfold usedMomentBase
  nlinarith [Nat.cast_nonneg D (α:=ℝ)]

theorem usedMomentBase_gradient (q D : ℕ) : 4*(D+1 : ℝ)≤ usedMomentBase q D := by
  unfold usedMomentBase
  nlinarith [Nat.cast_nonneg q (α:=ℝ),Nat.cast_nonneg D (α:=ℝ),
    mul_nonneg (Nat.cast_nonneg q (α:=ℝ)) (Nat.cast_nonneg D (α:=ℝ))]

theorem usedMomentBase_rowNumber (q D : ℕ) :
    32*(q : ℝ)*(D+1 : ℝ)^2≤(usedMomentBase q D)^2 := by
  have hq : 32*(q : ℝ)≤(8*(q+1 : ℝ))^2 := by nlinarith [sq_nonneg (q : ℝ)]
  have hD : (D+1 : ℝ)^2≤(D+5 : ℝ)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have h := mul_le_mul hq hD (by positivity : 0≤(D+1 : ℝ)^2)
    (by positivity : 0≤(8*(q+1 : ℝ))^2)
  simpa only [usedMomentBase,mul_pow] using h

theorem boundaryDerivativeWord_moment_base_le (hd : 0< d) (w : List BoundaryAxis) (D : ℕ)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m)
    (hP : ∀b,P b∈chaosSubmodule d D) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (boundaryDerivativeWord w P)^q) ≤
      (((usedMomentBase q D)*(d : ℝ))^w.length)^q*
        expectation d m (hilbertEnergyPolynomial P^q) := by
  apply (boundaryDerivativeWord_moment_le hd w D P hP q).trans
  apply mul_le_mul_of_nonneg_right _ (hs_nonneg P q)
  apply pow_le_pow_left₀ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  have h := mul_le_mul_of_nonneg_right (usedMomentBase_gradient q D) (Nat.cast_nonneg d)
  simpa only [mul_assoc,mul_comm,mul_left_comm] using h

/-- This deliberately pays the available d² energy for every row response.
The empty word needs it; nonempty words have a stronger divergence bound. -/
theorem boundaryCreationWordResponse_moment_base_le
    (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2)
    (w : List BoundaryAxis) (D E : ℕ) (hE : E≤ D) (hw : w.length≤4)
    (P : RowBoundary (d:=d) (m:=m) → SamplePoly d m)
    (hP : ∀b,P b∈chaosSubmodule d E) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (boundaryCreationWordResponse w P)^q) ≤
      ((d : ℝ)^2*((usedMomentBase q D)/(d : ℝ))^w.length)^q*
        expectation d m (hilbertEnergyPolynomial P^q) := by
  by_cases hz : w=[]
  · subst w
    have hh := boundaryRowSum_moment_le P q
    apply hh.trans
    simp only [List.length_nil,pow_zero,mul_one]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg m) hm q) (hs_nonneg P q)
  · have hh := boundaryCreationWordResponse_moment_le w hz E (D+4) (by omega) P hP q
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (hs_nonneg P q)
    apply pow_le_pow_left₀ (by positivity)
    have hc : (8*(q : ℝ)*(D+4+1 : ℝ)/(d : ℝ))^w.length≤
        ((usedMomentBase q D)/(d : ℝ))^w.length := by
      apply pow_le_pow_left₀ (by positivity)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
      simpa only [show (D+4+1 : ℝ)=(D+5 : ℝ) by ring!] using usedMomentBase_creation q D
    have hd1 : (1 : ℝ)≤(d : ℝ)^2 := by
      have h : (1 : ℝ)≤ d := by exact_mod_cast hd
      nlinarith
    have ht := mul_le_mul_of_nonneg_right hd1
      (pow_nonneg (div_nonneg (le_trans (by norm_num) (usedMomentBase_ge_one q D)) (Nat.cast_nonneg d)) w.length)
    simp only [one_mul] at ht
    simpa only [Nat.cast_add,Nat.cast_ofNat] using hc.trans ht

theorem usedBranchResponse_moment_base_le
    (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2)
    (cw dw : List BoundaryAxis) (hc : cw.length≤4) (D : ℕ)
    (K : Fin d × Fin d → SamplePoly d m) (hK : ∀ij,K ij∈chaosSubmodule d D) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (usedBranchResponse cw dw K)^q) ≤
      ((d : ℝ)^2*((usedMomentBase q D)/(d : ℝ))^cw.length*
        ((usedMomentBase q D)*(d : ℝ))^dw.length*(usedMomentBase q D)^2)^q*
        expectation d m (hilbertEnergyPolynomial K^q) := by
  let B : ℝ := usedMomentBase q D
  have hN := rowNumberField_mem_all D K hK
  have hD := boundaryDerivativeWord_mem dw D (rowNumberField K) hN
  have hC := boundaryCreationWordResponse_moment_base_le hd hm cw D (D-dw.length)
    (Nat.sub_le D dw.length) hc (boundaryDerivativeWord dw (rowNumberField K)) hD q
  have hD' := boundaryDerivativeWord_moment_base_le hd dw D (rowNumberField K) hN q
  have hN' := rowNumberField_moment_le hd D K hK q
  have hN'' : expectation d m (hilbertEnergyPolynomial (rowNumberField K)^q) ≤
      (B^2)^q*expectation d m (hilbertEnergyPolynomial K^q) := by
    apply hN'.trans
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (usedMomentBase_rowNumber q D) q) (hs_nonneg K q)
  have hh := hC.trans (mul_le_mul_of_nonneg_left hD' (by dsimp [B,usedMomentBase]; positivity))
  have hh' := hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hN'' (by dsimp [B,usedMomentBase]; positivity))
    (by dsimp [B,usedMomentBase]; positivity))
  apply hh'.trans_eq
  simp only [←mul_assoc,←mul_pow,B]

end EllipsoidFitting.Graph.UsedBoundaryMoments

end

/-! ## `boundary_finite_moment` -/

section

open Polynomial MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.UsedBoundaryMoments
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
variable {d m : ℕ}

theorem expectation_hs_smul {A : Type*} [Fintype A]
    (c : ℝ) (P : A→ SamplePoly d m) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (fun a=>c • P a)^q)=
      (c^2)^q*expectation d m (hilbertEnergyPolynomial P^q) := by
  simp only [expectation,LinearMap.coe_mk,AddHom.coe_mk,hilbertEnergyPolynomial,map_pow,map_sum,MvPolynomial.smul_eval,
    mul_pow,←Finset.mul_sum,integral_const_mul]

theorem actual_usedBranch_moment_le (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2)
    (D : ℕ) (K : Fin d × Fin d→ SamplePoly d m)
    (hK : ∀ij,K ij∈chaosSubmodule d D) (q : ℕ) (b : UsedBoundaryBranch) :
    expectation d m (hilbertEnergyPolynomial (fun ij=>branchCoefficient d b •
      usedBranchResponse (branchCreationWord b) (branchDerivativeWord b) K ij)^q) ≤
      (16*(usedMomentBase q D)^6/(d : ℝ)^2)^q*
        expectation d m (hilbertEnergyPolynomial K^q) := by
  rw [expectation_hs_smul]
  have hh := usedBranchResponse_moment_base_le hd hm (branchCreationWord b)
    (branchDerivativeWord b) (branch_word_ledger b).2.1 D K hK q
  have hm' := mul_le_mul_of_nonneg_left hh (pow_nonneg (sq_nonneg (branchCoefficient d b)) q)
  apply hm'.trans
  rw [←mul_assoc,←mul_pow]
  apply mul_le_mul_of_nonneg_right _ (hs_nonneg K q)
  apply pow_le_pow_left₀ (by dsimp [usedMomentBase]; positivity)
  simpa only [mul_assoc] using branchCoefficient_scalar_le (by omega : 1≤ d)
    (usedMomentBase_ge_one q D) b

/-- Finite Hilbert sums use only the number of terms, never an output
or receiver dimension. This is used for the literal fifteen branches. -/
theorem finite_hilbert_sum_sixteen_le {I A : Type*} [Fintype A]
    (s : Finset I) (w : I→ A→ℝ) :
    (∑a : A,(∑i∈s,w i a)^2)^16≤
      (s.card : ℝ)^31*∑i∈s,(∑a : A,(w i a)^2)^16 := by
  have hp : (∑a : A,(∑i∈s,w i a)^2)≤(s.card : ℝ)*∑i∈s,∑a : A,(w i a)^2 := by
    have hpoint (a : A) : (∑i∈s,w i a)^2≤(s.card : ℝ)*∑i∈s,(w i a)^2 := by
      have hh := Finset.sum_mul_sq_le_sq_mul_sq s (fun i=>w i a) (fun _=>(1 : ℝ))
      simpa only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul,mul_comm] using hh
    calc
      _≤∑a : A,(s.card : ℝ)*∑i∈s,(w i a)^2 := Finset.sum_le_sum (fun a _=>hpoint a)
      _=_ := by rw [←Finset.mul_sum,Finset.sum_comm]
  have hpow := pow_le_pow_left₀ (by positivity) hp 16
  have hj := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s:=s) (f:=fun i=>∑a : A,(w i a)^2) (p:=(16 : ℝ))
    (by norm_num) (fun i _=>Finset.sum_nonneg (fun a _=>sq_nonneg (w i a)))
  norm_num only [show (16 : ℝ)-1=15 by norm_num,Real.rpow_ofNat] at hj
  apply hpow.trans
  rw [mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left hj (pow_nonneg (Nat.cast_nonneg s.card) 16))
  rw [←mul_assoc,←pow_add]

noncomputable def usedBranchSum (K : Fin d × Fin d→ SamplePoly d m) :
    Fin d × Fin d→ SamplePoly d m :=
  ∑b : UsedBoundaryBranch,branchCoefficient d b •
    usedBranchResponse (branchCreationWord b) (branchDerivativeWord b) K

theorem usedBranchSum_moment_sixteen_le (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2)
    (D : ℕ) (K : Fin d × Fin d→ SamplePoly d m)
    (hK : ∀ij,K ij∈chaosSubmodule d D) :
    expectation d m (hilbertEnergyPolynomial (usedBranchSum K)^16) ≤
      (15 : ℝ)^32*(16*(usedMomentBase 16 D)^6/(d : ℝ)^2)^16*
        expectation d m (hilbertEnergyPolynomial K^16) := by
  let P : UsedBoundaryBranch→(Fin d×Fin d)→ SamplePoly d m := fun b ij=>
    branchCoefficient d b • usedBranchResponse (branchCreationWord b) (branchDerivativeWord b) K ij
  have hp : expectation d m (hilbertEnergyPolynomial (usedBranchSum K)^16) ≤
      expectation d m (((15 : ℝ)^31) • ∑b : UsedBoundaryBranch,hilbertEnergyPolynomial (P b)^16) := by
    apply integral_mono (integrable_eval _) (integrable_eval _)
    intro v
    simpa only [usedBranchSum,hilbertEnergyPolynomial,map_pow,map_sum,Finset.sum_apply,
      Pi.smul_apply,MvPolynomial.smul_eval,smul_eq_mul,Finset.card_univ,usedBoundaryBranch_card,Nat.cast_ofNat,P]
      using finite_hilbert_sum_sixteen_le (Finset.univ : Finset UsedBoundaryBranch)
        (fun b ij=>MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P b ij))
  simp only [map_smul,map_sum,smul_eq_mul] at hp
  have hs : (∑b : UsedBoundaryBranch,expectation d m (hilbertEnergyPolynomial (P b)^16))≤
      (15 : ℝ)*((16*(usedMomentBase 16 D)^6/(d : ℝ)^2)^16*
        expectation d m (hilbertEnergyPolynomial K^16)) := by
    have hh := Finset.sum_le_sum (s:=(Finset.univ : Finset UsedBoundaryBranch))
      (fun b _=>actual_usedBranch_moment_le hd hm D K hK 16 b)
    simpa only [Finset.sum_const,Finset.card_univ,usedBoundaryBranch_card,Nat.cast_ofNat,nsmul_eq_mul,P] using hh
  apply (hp.trans (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ)≤15^31))).trans_eq
  ring!

end EllipsoidFitting.Graph.UsedBoundaryMoments

end

/-! ## `boundary_encoded_moment` -/

section

open Polynomial MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.UsedBoundaryMoments
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
variable {d m : ℕ}

theorem hilbertEnergyPolynomial_transpose
    (K : Fin d × Fin d→ SamplePoly d m) :
    hilbertEnergyPolynomial (fun ij : Fin d × Fin d=>K (ij.2,ij.1))=hilbertEnergyPolynomial K :=by
  simp only [hilbertEnergyPolynomial,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

private theorem encoded_point_energy_le (K : Fin d × Fin d→ SamplePoly d m)
    (v : Fin m→ Fin d→ℝ) :
    MvPolynomial.eval (fun rc=>v rc.1 rc.2) (hilbertEnergyPolynomial (encodedUsedRowsPolynomial K))≤
      2*(MvPolynomial.eval (fun rc=>v rc.1 rc.2) (hilbertEnergyPolynomial (usedBranchSum K))+
        MvPolynomial.eval (fun rc=>v rc.1 rc.2)
          (hilbertEnergyPolynomial (usedBranchSum (fun ij=>K (ij.2,ij.1))))) :=by
  simp only [hilbertEnergyPolynomial,map_sum,map_pow]
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ij _
  by_cases h : ij.1=ij.2
  · simp only [encodedUsedRowsPolynomial,ite_eq_left h,map_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
    positivity
  · simp only [encodedUsedRowsPolynomial,ite_eq_right h]
    change (MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        ((1/4 : ℝ) • (usedBranchSum K ij+usedBranchSum (fun ab=>K (ab.2,ab.1)) ij)))^2≤_
    simp only [MvPolynomial.smul_eval,map_add]
    nlinarith [sq_nonneg (MvPolynomial.eval (fun rc=>v rc.1 rc.2) (usedBranchSum K ij)-
      MvPolynomial.eval (fun rc=>v rc.1 rc.2) (usedBranchSum (fun ab=>K (ab.2,ab.1)) ij))]

/-- The literal off-diagonal quarter sum of both orientations has a
dimension-free finite-branch Hilbert moment. -/
theorem encodedUsedRowsPolynomial_moment_sixteen_le
    (hd : 0< d) (hm : (m : ℝ)≤(d : ℝ)^2)
    (D : ℕ) (K : Fin d × Fin d→ SamplePoly d m)
    (hK : ∀ij,K ij∈chaosSubmodule d D) :
    expectation d m (hilbertEnergyPolynomial (encodedUsedRowsPolynomial K)^16)≤
      (16384*(usedMomentBase 16 D)^6/(d : ℝ)^2)^16*
        expectation d m (hilbertEnergyPolynomial K^16) :=by
  let V :=usedBranchSum K
  let W :=usedBranchSum (fun ij=>K (ij.2,ij.1))
  have hp : expectation d m (hilbertEnergyPolynomial (encodedUsedRowsPolynomial K)^16)≤
      expectation d m ((2^31 : ℝ) • (hilbertEnergyPolynomial V^16+hilbertEnergyPolynomial W^16)) :=by
    apply integral_mono (integrable_eval _) (integrable_eval _)
    intro v
    have hV : 0≤ MvPolynomial.eval (fun rc=>v rc.1 rc.2) (hilbertEnergyPolynomial V) :=by
      simp only [hilbertEnergyPolynomial,map_sum,map_pow]
      positivity
    have hW : 0≤ MvPolynomial.eval (fun rc=>v rc.1 rc.2) (hilbertEnergyPolynomial W) :=by
      simp only [hilbertEnergyPolynomial,map_sum,map_pow]
      positivity
    have hE : 0≤ MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (hilbertEnergyPolynomial (encodedUsedRowsPolynomial K)) :=by
      simp only [hilbertEnergyPolynomial,map_sum,map_pow]
      exact Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    have hh :=pow_le_pow_left₀ hE
      (encoded_point_energy_le K v) 16
    rw [mul_pow] at hh
    have hj :=add_pow_le hV hW 16
    have hsum :=hh.trans (mul_le_mul_of_nonneg_left hj (by norm_num : (0 : ℝ)≤2^16))
    norm_num only [show (16 : ℕ)-1=15 by omega,←mul_assoc,
      show (2 : ℝ)^16*2^15=2^31 by norm_num] at hsum
    simpa only [map_pow,MvPolynomial.smul_eval,map_add,V,W,
      show (2 : ℝ)^31=2147483648 by norm_num] using hsum
  have hV :=usedBranchSum_moment_sixteen_le hd hm D K hK
  have hW :=usedBranchSum_moment_sixteen_le hd hm D (fun ij=>K (ij.2,ij.1))
    (fun ij=>hK (ij.2,ij.1))
  rw [hilbertEnergyPolynomial_transpose] at hW
  simp only [map_smul,map_add,smul_eq_mul] at hp
  have he : 0≤ expectation d m (hilbertEnergyPolynomial K^16) :=by
    apply expectation_nonneg
    intro v
    simp only [map_pow,hilbertEnergyPolynomial,map_sum]
    positivity
  apply (hp.trans (mul_le_mul_of_nonneg_left (add_le_add hV hW) (by norm_num : (0 : ℝ)≤2^31))).trans
  calc
    _=(14400*(usedMomentBase 16 D)^6/(d : ℝ)^2)^16*
        expectation d m (hilbertEnergyPolynomial K^16) :=by simp only [div_pow,mul_pow]; ring
    _≤_ :=by
      apply mul_le_mul_of_nonneg_right _ he
      apply pow_le_pow_left₀ (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      gcongr
      norm_num

end EllipsoidFitting.Graph.UsedBoundaryMoments

end

/-! ## `boundary_source_transport` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.UsedBoundaryMoments
open ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport HomogeneousSourceSlices
  VerticalLongNormalOccupied FreshBoundaryCovariance FreshBoundaryUsedRows GaussianPolynomialEnergy
  GaussianMehler MPInsertion.GaussianIBP
variable {d m Dv T : ℕ}

noncomputable def usedSourceLinear (v : Fin m→ Fin d→ℝ) (depth : Option ℕ) :
    FramedCombination→ₗ[ℝ] Mat d :=
  Finsupp.linearCombination ℝ (fun τ=>boundaryPairUsedRows (sourceShape depth τ) v)

theorem usedSourceLinear_map (H : FramedCombination) (v : Fin m→ Fin d→ℝ) (depth : Option ℕ) :
    usedSourceLinear v depth H=
      ∑σ∈(sourceMap H depth).support,(sourceMap H depth) σ • boundaryPairUsedRows σ v := by
  change _=Finsupp.linearCombination ℝ (fun σ=>boundaryPairUsedRows σ v) (sourceMap H depth)
  rw [sourceMap,Finsupp.linearCombination_mapDomain]
  rfl

theorem usedSourceLinear_eq_eval (H : FramedCombination) (depth : Option ℕ)
    (hrow : ∀σ∈(sourceMap H depth).support,σ.DegreeFourRows)
    (v : Fin m→ Fin d→ℝ) (ij : Fin d×Fin d) :
    usedSourceLinear v depth H ij.1 ij.2=
      MvPolynomial.eval (fun rc=>v rc.1 rc.2)
        (encodedUsedRowsPolynomial (fun ab=>framedPolynomial d m (sourceMap H depth) ab.1 ab.2) ij) := by
  rw [usedSourceLinear_map]
  exact boundaryPairUsedRows_signed_eq_branch_eval _ hrow v ij

theorem usedSourceLinear_sum_slices (H : FramedCombination) (S : ℕ)
    (hS : ∀τ∈H.support,τ.squares≤ S) (v : Fin m→ Fin d→ℝ) (depth : Option ℕ) :
    usedSourceLinear v depth H=
      ∑n∈Finset.range (S+1),usedSourceLinear v depth (framedSquareSlice H n) := by
  rw [←map_sum,sum_framedSquareSlice H S hS]

theorem usedSourceLinear_entry_isPolyFn (H : FramedCombination) (depth : Option ℕ)
    (hrow : ∀σ∈(sourceMap H depth).support,σ.DegreeFourRows) (i j : Fin d) :
    IsPolyFn (fun v : Fin m→ Fin d→ℝ=>usedSourceLinear v depth H i j) := by
  exact ⟨encodedUsedRowsPolynomial (fun ab=>framedPolynomial d m (sourceMap H depth) ab.1 ab.2) (i,j),
    fun v=>usedSourceLinear_eq_eval H depth hrow v (i,j)⟩

/-- Integral form of the output-index-free finite Hilbert sum estimate. -/
theorem integral_hilbert_sum_sixteen_le {Ω I A : Type*} [MeasurableSpace Ω] [Fintype A]
    (μ : Measure Ω) (s : Finset I) (w : I→Ω→ A→ℝ) (M R : ℝ)
    (hI : ∀i∈s,Integrable (fun x=>(∑a : A,(w i x a)^2)^16) μ)
    (hMom : ∀i∈s,(∫x,(∑a : A,(w i x a)^2)^16 ∂μ)≤ M*R^32) :
    (∫x,(∑a : A,(∑i∈s,w i x a)^2)^16 ∂μ)≤ M*((s.card : ℝ)*R)^32 := by
  have hh := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun x=>pow_nonneg (Finset.sum_nonneg (fun a _=>sq_nonneg _)) 16))
    ((integrable_finsetSum s hI).const_mul ((s.card : ℝ)^31))
    (Filter.Eventually.of_forall (fun x=>finite_hilbert_sum_sixteen_le s (fun i=>w i x)))
  rw [integral_const_mul,integral_finsetSum s hI] at hh
  have hs := Finset.sum_le_sum (s:=s) hMom
  simp only [Finset.sum_const,nsmul_eq_mul] at hs
  have hmul := mul_le_mul_of_nonneg_left hs (pow_nonneg (Nat.cast_nonneg s.card) 31)
  apply hh.trans (hmul.trans_eq _)
  rw [mul_pow,pow_succ]
  ring!

end EllipsoidFitting.Graph.UsedBoundaryMoments

end
