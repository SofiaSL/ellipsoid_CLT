import graph.vertical.gram_column_number
import graph.vertical.occupied_receiver_transfer
import graph.vertical.fresh.coordinate
import graph.vertical.signed_normal_occupied_high_moment
import graph.vertical.used.boundary_source_transport

/-!
# Long single occupied branch moments

This module collects the following parts, each in its own section:

- `long_single_number_kernel`
- `long_single_number_ward`
- `long_single_occupied_source`
- `long_single_occupied_rows`
- `long_single_occupied_fields`
- `long_single_occupied_branches`
- `long_single_occupied_branch_moments`
-/

/-! ## `long_single_number_kernel` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP MPInsertion CompressedLiftGram
variable {d m : ℕ}

/-- The exact source-vector number chain rule, including the kernel
Hessian and every derivative of the source vector. -/
theorem eval_columnNumber_polynomial_vector (c : Fin d)
    (G : PolyMat (Fin m×Fin d) m) (P : Fin m → SamplePoly d m)
    (z : Fin m×Fin d → ℝ) (p : ℝ[X]) (r : Fin m) :
    MvPolynomial.eval z (columnNumberOperator c (∑s : Fin m,(aeval G p) r s*P s))=
      (∑s : Fin m,matrixInsertion (evalPolyMatrix z G) p
        (evalPolyMatrix z (columnNumberPolyMatrix c G)) r s*MvPolynomial.eval z (P s))+
      (∑s : Fin m,(aeval (evalPolyMatrix z G) p) r s*
        MvPolynomial.eval z (columnNumberOperator c (P s)))-
      (d : ℝ)⁻¹*(∑t : Fin m,∑s : Fin m,matrixSecondInsertion (evalPolyMatrix z G) p
        (evalPolyMatrix z (partialPolyMatrix (t,c) G)) r s*MvPolynomial.eval z (P s))-
      (2*(d : ℝ)⁻¹)*(∑t : Fin m,∑s : Fin m,
        matrixInsertion (evalPolyMatrix z G) p
          (evalPolyMatrix z (partialPolyMatrix (t,c) G)) r s*
            MvPolynomial.eval z (MvPolynomial.pderiv (t,c) (P s))) := by
  let H : PolyMat (Fin m×Fin d) m := fun s _ => P s
  have hh := congrArg (fun K : Mat m => K r r)
    (eval_columnNumber_matrix_polynomial_source c G H z p)
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul] at hh
  exact hh

/-- The Gaussian number direction of the literal Gram is a marked-column
Gram with its exact diagonal sample contraction. -/
theorem columnNumber_offdiagGram_eq_marked_column (c : Fin d) (s t : Fin m) :
    columnNumberOperator c (offdiagGramPolynomial d m s t)=
      (4 : ℝ) • ((MvPolynomial.X (s,c)*MvPolynomial.X (t,c)-
        (d : ℝ)⁻¹ • (if s=t then 1 else 0))*
          ∑b : Fin d,if b=c then 0 else MvPolynomial.X (s,b)*MvPolynomial.X (t,b)) := by
  have hword (a b : Fin d) (hab : a≠b) :
      columnNumberOperator c (MvPolynomial.X (s,a)*MvPolynomial.X (s,b)*
        MvPolynomial.X (t,a)*MvPolynomial.X (t,b) : SamplePoly d m)=
        (if a=c then (2 : ℝ) • ((MvPolynomial.X (s,c)*MvPolynomial.X (t,c)-
          (d : ℝ)⁻¹ • (if s=t then 1 else 0))*
          (MvPolynomial.X (s,b)*MvPolynomial.X (t,b))) else 0)+
        (if b=c then (2 : ℝ) • ((MvPolynomial.X (s,c)*MvPolynomial.X (t,c)-
          (d : ℝ)⁻¹ • (if s=t then 1 else 0))*
          (MvPolynomial.X (s,a)*MvPolynomial.X (t,a))) else 0) := by
    have he : (MvPolynomial.X (s,a)*MvPolynomial.X (s,b)*
        MvPolynomial.X (t,a)*MvPolynomial.X (t,b) : SamplePoly d m)=
      (MvPolynomial.X (s,a)*MvPolynomial.X (t,a))*(MvPolynomial.X (s,b)*MvPolynomial.X (t,b)) := by ring
    rw [he]
    by_cases hac : a=c
    · subst a
      rw [columnNumberOperator_mul_fresh_right c _ _ (column_pair_fresh c b (Ne.symm hab) s t),
        columnNumber_pair]
      simp only [ite_true,ite_eq_right (Ne.symm hab),add_zero,
        smul_sub,sub_mul,smul_mul_assoc,smul_smul]
    · by_cases hbc : b=c
      · subst b
        rw [mul_comm,columnNumberOperator_mul_fresh_right c _ _ (column_pair_fresh c a hab s t),
          columnNumber_pair]
        simp only [ite_true,ite_eq_right hac,zero_add,smul_sub,sub_mul,
          smul_mul_assoc,smul_smul]
      · have hf (r : Fin m) : MvPolynomial.pderiv (r,c)
            ((MvPolynomial.X (s,a)*MvPolynomial.X (t,a))*
              (MvPolynomial.X (s,b)*MvPolynomial.X (t,b)) : SamplePoly d m)=0 := by
          rw [MvPolynomial.pderiv_mul,column_pair_fresh c a hac s t r,
            column_pair_fresh c b hbc s t r]
          simp only [zero_mul,mul_zero,add_zero]
        rw [columnNumberOperator_zero_of_fresh c _ hf]
        simp only [ite_eq_right hac,ite_eq_right hbc,zero_add]
  change (columnNumberLinear c) (offdiagGramPolynomial d m s t)=_
  simp only [offdiagGramPolynomial,map_sum,apply_ite,map_zero]
  change (∑a : Fin d,∑b : Fin d,if a=b then 0 else
    columnNumberOperator c (MvPolynomial.X (s,a)*MvPolynomial.X (s,b)*
      MvPolynomial.X (t,a)*MvPolynomial.X (t,b)))=_
  have hsum : (∑a : Fin d,∑b : Fin d,if a=b then (0 : SamplePoly d m) else
    columnNumberOperator c (MvPolynomial.X (s,a)*MvPolynomial.X (s,b)*
      MvPolynomial.X (t,a)*MvPolynomial.X (t,b)))=
    (∑a : Fin d,∑b : Fin d,
      ((if a=c ∧ b≠c then (2 : ℝ) • ((MvPolynomial.X (s,c)*MvPolynomial.X (t,c)-
          (d : ℝ)⁻¹ • (if s=t then 1 else 0))*
          (MvPolynomial.X (s,b)*MvPolynomial.X (t,b))) else 0)+
       (if b=c ∧ a≠c then (2 : ℝ) • ((MvPolynomial.X (s,c)*MvPolynomial.X (t,c)-
          (d : ℝ)⁻¹ • (if s=t then 1 else 0))*
          (MvPolynomial.X (s,a)*MvPolynomial.X (t,a))) else 0))) := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases hab : a=b
    · subst b
      by_cases hac : a=c <;> simp [hac]
    · rw [ite_eq_right hab,hword a b hab]
      by_cases hac : a=c <;> by_cases hbc : b=c <;> simp_all
  rw [hsum]
  simp only [Finset.sum_add_distrib,ite_and,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [ite_not,Finset.mul_sum,Finset.smul_sum,mul_ite,smul_ite,mul_zero,smul_zero]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> module

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong

end

/-! ## `long_single_number_ward` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong
open GaussianPolynomialEnergy MPInsertion.GaussianIBP
variable {d m : ℕ}

/-- Number transfer through the full offdiagonal lift includes a true
constant mode and a derivative on the full remaining test. -/
theorem columnNumber_lifted_test (r : Fin m) (i j : Fin d) (hij : i≠j)
    (Q : SamplePoly d m) :
    columnNumberOperator i (MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*Q)=
      MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*columnNumberOperator i Q+
        MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*Q-
          (2*(d : ℝ)⁻¹) • (MvPolynomial.X (r,j)*MvPolynomial.pderiv (r,i) Q) := by
  have hf (s : Fin m) : MvPolynomial.pderiv (s,i) (MvPolynomial.X (r,j) : SamplePoly d m)=0 := by
    apply MvPolynomial.pderiv_X_of_ne
    intro he
    exact hij (congrArg Prod.snd he).symm
  have hn : columnNumberOperator i (MvPolynomial.X (r,i)*MvPolynomial.X (r,j) : SamplePoly d m)=
      MvPolynomial.X (r,i)*MvPolynomial.X (r,j) := by
    rw [columnNumberOperator_mul_fresh_right i _ _ hf,columnNumberOperator_X]
    simp only [ite_true]
  have hc : (∑s : Fin m,MvPolynomial.pderiv (s,i)
      (MvPolynomial.X (r,i)*MvPolynomial.X (r,j) : SamplePoly d m)*
        MvPolynomial.pderiv (s,i) Q)=MvPolynomial.X (r,j)*MvPolynomial.pderiv (r,i) Q := by
    simp only [MvPolynomial.pderiv_mul,hf,mul_zero,add_zero,
      MvPolynomial.pderiv_X,Pi.single_apply,Prod.mk.injEq,and_true,ite_mul,
      one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [columnNumberOperator_mul,hn,hc]
  ring

/-- Exact selected-source Ward transfer. The arbitrary polynomial test
may contain the complete response kernel and every other moment copy. -/
theorem expectation_source_number_lifted_test (r : Fin m) (i j : Fin d) (hij : i≠j)
    (P Q : SamplePoly d m) :
    expectation d m (MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*columnNumberOperator i P*Q)=
      expectation d m (P*(MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*columnNumberOperator i Q+
        MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*Q-
          (2*(d : ℝ)⁻¹) • (MvPolynomial.X (r,j)*MvPolynomial.pderiv (r,i) Q))) := by
  have he : MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*columnNumberOperator i P*Q=
      columnNumberOperator i P*(MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*Q) := by ring
  rw [he,expectation_columnNumber_mul,columnNumber_lifted_test r i j hij]

/-- Both selected endpoints together contribute exactly one constant
mode, not two; all receiver and full-test derivatives remain explicit. -/
theorem half_pair_columnNumber_lifted_test (r : Fin m) (i j : Fin d) (hij : i≠j)
    (Q : SamplePoly d m) :
    (1/2 : ℝ) • (columnNumberOperator i (MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*Q)+
      columnNumberOperator j (MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*Q))=
      MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*Q+
        (1/2 : ℝ) • (MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*
          (columnNumberOperator i Q+columnNumberOperator j Q))-
        (d : ℝ)⁻¹ • (MvPolynomial.X (r,j)*MvPolynomial.pderiv (r,i) Q+
          MvPolynomial.X (r,i)*MvPolynomial.pderiv (r,j) Q) := by
  have hj := columnNumber_lifted_test r j i (Ne.symm hij) Q
  rw [mul_comm (MvPolynomial.X (r,j)) (MvPolynomial.X (r,i))] at hj
  rw [columnNumber_lifted_test r i j hij,hj]
  simp only [mul_add]
  module

/-- The complete two-endpoint selected-source Ward identity, with the
exact half-number coefficient and one full plain-response constant mode. -/
theorem expectation_half_pair_source_number_lifted_test
    (r : Fin m) (i j : Fin d) (hij : i≠j) (P Q : SamplePoly d m) :
    expectation d m (MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*
      ((1/2 : ℝ) • (columnNumberOperator i P+columnNumberOperator j P))*Q)=
      expectation d m (P*(MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*Q+
        (1/2 : ℝ) • (MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*
          (columnNumberOperator i Q+columnNumberOperator j Q))-
        (d : ℝ)⁻¹ • (MvPolynomial.X (r,j)*MvPolynomial.pderiv (r,i) Q+
          MvPolynomial.X (r,i)*MvPolynomial.pderiv (r,j) Q))) := by
  rw [←half_pair_columnNumber_lifted_test r i j hij]
  have he : MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*
      ((1/2 : ℝ) • (columnNumberOperator i P+columnNumberOperator j P))*Q=
      (1/2 : ℝ) • (columnNumberOperator i P*(MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*Q)+
        columnNumberOperator j P*(MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*Q)) := by
    simp only [MvPolynomial.smul_eq_C_mul]
    ring
  rw [he]
  simp only [map_smul,map_add,mul_smul_comm,mul_add,expectation_columnNumber_mul]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong

end

/-! ## `long_single_occupied_source` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy ProperRecursion OriginalEstimatesProof

variable {d m : ℕ}

noncomputable def signedOccupiedSourceMatrix (H : FramedCombination) (r : Fin m) :
    PolyMat (Fin m × Fin d) d :=
  ∑τ∈H.support, H τ • occupiedSourceMatrixPolynomial τ r

theorem signedOccupiedSourceMatrix_eq_quarter_rowNumber (H : FramedCombination)
    (hH : ∀τ∈H.support, τ.DegreeFourRows) (r : Fin m) :
    signedOccupiedSourceMatrix (d:=d) H r=
      (1/4 : ℝ) • rowNumberPolyMatrix r (framedPolynomial d m H) := by
  simp only [signedOccupiedSourceMatrix, framedPolynomial, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum, map_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [rowNumber_source_matrix τ (hH τ hτ) r]
  module

theorem signedOccupiedSourceMatrix_row_degree (H : FramedCombination)
    (hH : ∀τ∈H.support, τ.DegreeFourRows) (r : Fin m) (a j : Fin d) :
    rowNumberOperator r (signedOccupiedSourceMatrix H r a j)=
      (4 : ℝ) • signedOccupiedSourceMatrix H r a j := by
  have he := congrArg (fun K : PolyMat (Fin m × Fin d) d => K a j)
    (show rowNumberPolyMatrix r (signedOccupiedSourceMatrix H r)=
      (4 : ℝ) • signedOccupiedSourceMatrix H r from by
        simp only [signedOccupiedSourceMatrix, map_sum, map_smul]
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro τ hτ
        rw [rowNumber_occupiedSourceMatrix τ (hH τ hτ) r]
        module)
  simpa only [rowNumberPolyMatrix_apply, Matrix.smul_apply] using he

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `long_single_occupied_rows` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment UsedBoundaryMoments

variable {d m : ℕ} {A : Type*} [Fintype A]

private theorem hs_nonneg (P : A→ SamplePoly d m) (q : ℕ) :
    0≤ expectation d m (hilbertEnergyPolynomial P^q) := by
  apply expectation_nonneg
  intro v
  simp only [map_pow, hilbertEnergyPolynomial, map_sum]
  positivity

noncomputable def occupiedRowGradient (P : Fin m × A→ SamplePoly d m) :
    (Fin m × Fin d) → A → SamplePoly d m :=
  fun p a => MvPolynomial.pderiv p (P (p.1,a))

theorem occupiedRowGradient_energy_le (P : Fin m × A→ SamplePoly d m)
    (v : Fin m→ Fin d→ℝ) :
    MvPolynomial.eval (fun rc=>v rc.1 rc.2) (fieldEnergyPolynomial (occupiedRowGradient P))≤
      MvPolynomial.eval (fun rc=>v rc.1 rc.2) (gradientEnergyPolynomial P) := by
  simp only [fieldEnergyPolynomial, gradientEnergyPolynomial, occupiedRowGradient,
    map_sum, map_pow, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  calc
    _ ≤ ∑a : A, ∑s : Fin m, ∑b : Fin d, ∑r : Fin m,
        (MvPolynomial.eval (fun rc=>v rc.1 rc.2)
          (MvPolynomial.pderiv (s,b) (P (r,a))))^2 := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro s _
      apply Finset.sum_le_sum
      intro b _
      exact Finset.single_le_sum (fun (r : Fin m) _=>sq_nonneg
        (MvPolynomial.eval (fun rc=>v rc.1 rc.2) (MvPolynomial.pderiv (s,b) (P (r,a)))))
        (Finset.mem_univ s)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      calc
        _ = ∑s : Fin m, ∑r : Fin m, ∑b : Fin d,
            (MvPolynomial.eval (fun rc=>v rc.1 rc.2)
              (MvPolynomial.pderiv (s,b) (P (r,a))))^2 := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.sum_comm]
        _ = _ := Finset.sum_comm

theorem occupiedRowGradient_moment_le (hd : 0< d) (D : ℕ)
    (P : Fin m × A→ SamplePoly d m) (hP : ∀ra, P ra∈chaosSubmodule d D) (q : ℕ) :
    expectation d m (fieldEnergyPolynomial (occupiedRowGradient P)^q)≤
      (4*(d : ℝ)*(D+1 : ℝ))^q*expectation d m (hilbertEnergyPolynomial P^q) := by
  apply le_trans _ (gradient_chaos_moment_le hd D P hP q)
  apply integral_mono (integrable_eval _) (integrable_eval _)
  intro v
  simp only [map_pow]
  exact pow_le_pow_left₀ (by simp only [fieldEnergyPolynomial, map_sum, map_pow]; positivity)
    (occupiedRowGradient_energy_le P v) q

omit [Fintype A] in
theorem divergence_occupiedRowGradient (P : Fin m × A→ SamplePoly d m)
    (k : ℝ) (hrow : ∀r a, rowNumberOperator r (P (r,a))=k • P (r,a)) (a : A) :
    divergencePolynomial d (occupiedRowGradient P) a=
      k • ∑r : Fin m, P (r,a) := by
  simp only [divergencePolynomial, occupiedRowGradient, Fintype.sum_prod_type]
  change (∑r : Fin m, rowNumberOperator r (P (r,a)))=_
  simp only [hrow, Finset.smul_sum]

/-- A field with a nonzero fixed receiver-row chaos degree can be summed
over its occupied rows without paying the number of sample rows. -/
theorem occupied_row_sum_moment_le (hd : 0< d) (D : ℕ)
    (P : Fin m × A→ SamplePoly d m) (hP : ∀ra, P ra∈chaosSubmodule d D)
    (k : ℝ) (hk : 1≤ k)
    (hrow : ∀r a, rowNumberOperator r (P (r,a))=k • P (r,a)) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (fun a=>∑r : Fin m, P (r,a))^q)≤
      (32*(q : ℝ)*(D+1 : ℝ)^2)^q*expectation d m (hilbertEnergyPolynomial P^q) := by
  have hgrad : ∀p a, occupiedRowGradient P p a∈chaosSubmodule d (D-1) := by
    intro p a
    exact pderiv_mem_chaosSubmodule d D _ (hP (p.1,a)) p
  have hh := divergence_chaos_moment_le (D-1) (occupiedRowGradient P) hgrad q
  have he : divergenceEnergyPolynomial d (occupiedRowGradient P)=
      hilbertEnergyPolynomial (fun a=>k • ∑r : Fin m, P (r,a)) := by
    simp only [divergenceEnergyPolynomial, hilbertEnergyPolynomial, divergence_occupiedRowGradient P k hrow]
  rw [he, expectation_hs_smul] at hh
  have hn := hs_nonneg (fun a=>∑r : Fin m, P (r,a)) q
  have hl : expectation d m (hilbertEnergyPolynomial (fun a=>∑r : Fin m, P (r,a))^q)≤
      (k^2)^q*expectation d m (hilbertEnergyPolynomial (fun a=>∑r : Fin m, P (r,a))^q) := by
    apply le_mul_of_one_le_left hn
    exact one_le_pow₀ (by nlinarith : 1≤ k^2)
  have hg := occupiedRowGradient_moment_le hd D P hP q
  have hdegree : ((D-1+1 : ℕ) : ℝ)≤(D+1 : ℝ) := by exact_mod_cast (show D-1+1≤ D+1 by omega)
  have hc : (8*(q : ℝ)*(D-1+1 : ℕ)/d)^q≤(8*(q : ℝ)*(D+1 : ℝ)/d)^q := by
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
    exact mul_le_mul_of_nonneg_left hdegree (by positivity)
  push_cast at hc
  have hgn : 0≤ expectation d m (fieldEnergyPolynomial (occupiedRowGradient P)^q) := by
    apply expectation_nonneg
    intro v
    simp only [map_pow, fieldEnergyPolynomial, map_sum]
    positivity
  have hh' := hh.trans (mul_le_mul_of_nonneg_right hc hgn)
  apply (hl.trans (hh'.trans (mul_le_mul_of_nonneg_left hg (by positivity)))).trans_eq
  rw [←mul_assoc, ←mul_pow]
  congr 2
  have hd0 : (d : ℝ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hd0]
  ring

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `long_single_occupied_fields` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment UsedBoundaryMoments

variable {d m : ℕ}

abbrev QuadraticRowVector := Fin m × Fin d

noncomputable def quadraticRepeat (V : QuadraticRowVector (d:=d) (m:=m)→ SamplePoly d m)
    (b : RowBoundary (d:=d) (m:=m)) : SamplePoly d m := V (b.1,b.2.2)

theorem quadraticRepeat_energy (V : QuadraticRowVector (d:=d) (m:=m)→ SamplePoly d m) :
    hilbertEnergyPolynomial (quadraticRepeat V)=(d : ℝ) • hilbertEnergyPolynomial V := by
  simp only [hilbertEnergyPolynomial, quadraticRepeat, Fintype.sum_prod_type,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ←Finset.smul_sum,
    Nat.cast_smul_eq_nsmul]

theorem quadraticRepeat_moment (V : QuadraticRowVector (d:=d) (m:=m)→ SamplePoly d m) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (quadraticRepeat V)^q)=
      (d : ℝ)^q*expectation d m (hilbertEnergyPolynomial V^q) := by
  rw [quadraticRepeat_energy]
  simp only [expectation, LinearMap.coe_mk, AddHom.coe_mk, map_pow, MvPolynomial.smul_eval,
    mul_pow, integral_const_mul]

noncomputable def quadraticContract (P : RowBoundary (d:=d) (m:=m)→ SamplePoly d m)
    (rj : QuadraticRowVector (d:=d) (m:=m)) : SamplePoly d m :=
  ∑a : Fin d, P (rj.1,(a,rj.2))

theorem quadraticContract_moment_le (P : RowBoundary (d:=d) (m:=m)→ SamplePoly d m) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (quadraticContract P)^q)≤
      (d : ℝ)^q*expectation d m (hilbertEnergyPolynomial P^q) := by
  have hp : expectation d m (hilbertEnergyPolynomial (quadraticContract P)^q)≤
      expectation d m (((d : ℝ)^q) • hilbertEnergyPolynomial P^q) := by
    apply integral_mono (integrable_eval _) (integrable_eval _)
    intro v
    simp only [map_pow, MvPolynomial.smul_eval, ←mul_pow]
    apply pow_le_pow_left₀ (by simp only [hilbertEnergyPolynomial, map_sum, map_pow]; positivity)
    simp only [hilbertEnergyPolynomial, quadraticContract, map_sum, map_pow,
      Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [Finset.sum_comm (f:=fun a j=> (d : ℝ)*
      (MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (r,(a,j))))^2)]
    apply Finset.sum_le_sum
    intro j _
    have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun a=>MvPolynomial.eval (fun rc=>v rc.1 rc.2) (P (r,(a,j)))) (fun _=>(1 : ℝ))
    simpa only [mul_one, one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ←Finset.mul_sum, mul_comm] using hh
  simpa only [map_smul, smul_eq_mul] using hp

noncomputable def quadraticInnerCreation (P : RowBoundary (d:=d) (m:=m)→ SamplePoly d m)
    (rj : QuadraticRowVector (d:=d) (m:=m)) : SamplePoly d m :=
  ∑a : Fin d, creationOperator d (rj.1,a) (P (rj.1,(a,rj.2)))

theorem quadraticInnerCreation_mem (D : ℕ)
    (P : RowBoundary (d:=d) (m:=m)→ SamplePoly d m)
    (hP : ∀b, P b∈chaosSubmodule d D) (rj : QuadraticRowVector (d:=d) (m:=m)) :
    quadraticInnerCreation P rj∈chaosSubmodule d (D+1) := by
  apply Submodule.sum_mem
  intro a _
  exact creation_mem_chaosSubmodule d D _ (hP _) _

theorem quadraticInnerCreation_moment_le (D : ℕ)
    (P : RowBoundary (d:=d) (m:=m)→ SamplePoly d m)
    (hP : ∀b, P b∈chaosSubmodule d D) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (quadraticInnerCreation P)^q)≤
      (8*(q : ℝ)*(D+1 : ℝ)/d)^q*expectation d m (hilbertEnergyPolynomial P^q) := by
  let F := rowField (fun r a j=>P (r,(a,j)))
  have hF : ∀p rj, F p rj∈chaosSubmodule d D := by
    apply rowField_mem_chaos
    intro r a j
    exact hP _
  have hh := divergence_chaos_moment_le D F hF q
  have he : fieldEnergyPolynomial F=hilbertEnergyPolynomial P := by
    rw [show F=rowField (fun r a j=>P (r,(a,j))) from rfl, rowField_energy]
    simp only [hilbertEnergyPolynomial, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
  have hdv : divergenceEnergyPolynomial d F=hilbertEnergyPolynomial (quadraticInnerCreation P) := by
    simp only [divergenceEnergyPolynomial, hilbertEnergyPolynomial, F, Fintype.sum_prod_type, rowField_divergence,
      quadraticInnerCreation]
  rwa [he, hdv] at hh

noncomputable def quadraticInnerDerivative (P : RowBoundary (d:=d) (m:=m)→ SamplePoly d m) :
    QuadraticRowVector (d:=d) (m:=m)→ SamplePoly d m :=
  quadraticContract (selectedDerivativeField (fun b=>(b.1,b.2.1)) P)

theorem quadraticInnerDerivative_mem (D : ℕ)
    (P : RowBoundary (d:=d) (m:=m)→ SamplePoly d m)
    (hP : ∀b, P b∈chaosSubmodule d D) (rj : QuadraticRowVector (d:=d) (m:=m)) :
    quadraticInnerDerivative P rj∈chaosSubmodule d (D-1) := by
  unfold quadraticInnerDerivative quadraticContract selectedDerivativeField
  apply Submodule.sum_mem
  intro a _
  exact pderiv_mem_chaosSubmodule d D _ (hP _) _

theorem quadraticInnerDerivative_moment_le (hd : 0< d) (D : ℕ)
    (P : RowBoundary (d:=d) (m:=m)→ SamplePoly d m)
    (hP : ∀b, P b∈chaosSubmodule d D) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (quadraticInnerDerivative P)^q)≤
      (4*(d : ℝ)^2*(D+1 : ℝ))^q*expectation d m (hilbertEnergyPolynomial P^q) := by
  have hc := quadraticContract_moment_le
    (selectedDerivativeField (fun b=>(b.1,b.2.1)) P) q
  have hg := selectedDerivativeField_moment_le hd D (fun b=>(b.1,b.2.1)) P hP q
  apply (hc.trans (mul_le_mul_of_nonneg_left hg (by positivity))).trans_eq
  simp only [←mul_assoc, ←mul_pow]
  congr 2
  ring

noncomputable def quadraticMatchedDerivative
    (V : QuadraticRowVector (d:=d) (m:=m)→ SamplePoly d m)
    (b : RowBoundary (d:=d) (m:=m)) : SamplePoly d m :=
  MvPolynomial.pderiv (b.1,b.2.1) (V (b.1,b.2.2))

theorem quadraticMatchedDerivative_mem (D : ℕ)
    (V : QuadraticRowVector (d:=d) (m:=m)→ SamplePoly d m)
    (hV : ∀rj, V rj∈chaosSubmodule d D) (b : RowBoundary (d:=d) (m:=m)) :
    quadraticMatchedDerivative V b∈chaosSubmodule d (D-1) :=
  pderiv_mem_chaosSubmodule d D _ (hV _) _

theorem quadraticMatchedDerivative_moment_le (hd : 0< d) (D : ℕ)
    (V : QuadraticRowVector (d:=d) (m:=m)→ SamplePoly d m)
    (hV : ∀rj, V rj∈chaosSubmodule d D) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (quadraticMatchedDerivative V)^q)≤
      (4*(d : ℝ)*(D+1 : ℝ))^q*expectation d m (hilbertEnergyPolynomial V^q) := by
  have he : hilbertEnergyPolynomial (quadraticMatchedDerivative V)=
      fieldEnergyPolynomial (occupiedRowGradient V) := by
    simp only [hilbertEnergyPolynomial, fieldEnergyPolynomial, quadraticMatchedDerivative,
      occupiedRowGradient, Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
  rw [he]
  exact occupiedRowGradient_moment_le hd D V hV q

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `long_single_occupied_branches` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment UsedBoundaryMoments

variable {d m : ℕ}

noncomputable def quadraticOuterCreation
    (V : QuadraticRowVector (d:=d) (m:=m)→ SamplePoly d m) :
    RowBoundary (d:=d) (m:=m)→ SamplePoly d m :=
  selectedCreationField (fun b=>(b.1,b.2.1)) (quadraticRepeat V)

theorem quadraticOuterCreation_mem (D : ℕ)
    (V : QuadraticRowVector (d:=d) (m:=m)→ SamplePoly d m)
    (hV : ∀rj, V rj∈chaosSubmodule d D) (b : RowBoundary (d:=d) (m:=m)) :
    quadraticOuterCreation V b∈chaosSubmodule d (D+1) :=
  selectedCreationField_mem D _ _ (fun _rb=>hV _) b

theorem quadraticOuterCreation_moment_le (hd : 0< d) (D : ℕ)
    (V : QuadraticRowVector (d:=d) (m:=m)→ SamplePoly d m)
    (hV : ∀rj, V rj∈chaosSubmodule d D) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (quadraticOuterCreation V)^q)≤
      (8*(q : ℝ)*(D+1 : ℝ))^q*expectation d m (hilbertEnergyPolynomial V^q) := by
  have hh := selectedCreationField_moment_le D (fun b=>(b.1,b.2.1))
    (quadraticRepeat V) (fun rb=>hV _) q
  rw [quadraticRepeat_moment] at hh
  apply hh.trans_eq
  rw [←mul_assoc, ←mul_pow]
  congr 2
  have hd0 : (d : ℝ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hd0]

noncomputable def occupiedQuadraticBranch
    (P : RowBoundary (d:=d) (m:=m)→ SamplePoly d m) :
    Fin 4 → RowBoundary (d:=d) (m:=m)→ SamplePoly d m :=
  ![quadraticOuterCreation (quadraticInnerCreation P),
    fun b=>(d : ℝ)⁻¹ • quadraticOuterCreation (quadraticInnerDerivative P) b,
    fun b=>(d : ℝ)⁻¹ • quadraticMatchedDerivative (quadraticInnerCreation P) b,
    fun b=>((d : ℝ)⁻¹)^2 • quadraticMatchedDerivative (quadraticInnerDerivative P) b]

def occupiedQuadraticBranchDegree (D : ℕ) : Fin 4→ℕ := ![D+2,D,D,D-2]
def occupiedQuadraticBranchRowDegree : Fin 4→ℝ := ![6,4,4,2]

theorem occupiedQuadraticBranch_mem (D : ℕ) (hD : 2≤ D)
    (P : RowBoundary (d:=d) (m:=m)→ SamplePoly d m)
    (hP : ∀b, P b∈chaosSubmodule d D) (c : Fin 4) (b : RowBoundary (d:=d) (m:=m)) :
    occupiedQuadraticBranch P c b∈chaosSubmodule d (occupiedQuadraticBranchDegree D c) := by
  fin_cases c
  · exact quadraticOuterCreation_mem (D+1) _ (quadraticInnerCreation_mem D P hP) b
  · have hh := quadraticOuterCreation_mem (D-1) _ (quadraticInnerDerivative_mem D P hP) b
    have hm := (chaosSubmodule d (D-1+1)).smul_mem (d : ℝ)⁻¹ hh
    change (d : ℝ)⁻¹ • quadraticOuterCreation (quadraticInnerDerivative P) b∈chaosSubmodule d D
    simpa only [Nat.sub_add_cancel (by omega : 1≤ D)] using hm
  · have hh := quadraticMatchedDerivative_mem (D+1) _ (quadraticInnerCreation_mem D P hP) b
    exact (chaosSubmodule d D).smul_mem _ (by simpa only [Nat.add_sub_cancel] using hh)
  · have hh := quadraticMatchedDerivative_mem (D-1) _ (quadraticInnerDerivative_mem D P hP) b
    exact (chaosSubmodule d (D-2)).smul_mem _ (by simpa only [Nat.sub_sub] using hh)

theorem quadraticInnerCreation_row_degree
    (P : RowBoundary (d:=d) (m:=m)→ SamplePoly d m)
    (hrow : ∀r ij, rowNumberOperator r (P (r,ij))=(4 : ℝ) • P (r,ij))
    (r : Fin m) (j : Fin d) :
    rowNumberOperator r (quadraticInnerCreation P (r,j))=
      (5 : ℝ) • quadraticInnerCreation P (r,j) := by
  unfold quadraticInnerCreation
  rw [rowNumberOperator_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change rowNumberOperator r (gaussianCreation (r,a) (P (r,(a,j))))=
    (5 : ℝ) • gaussianCreation (r,a) (P (r,(a,j)))
  simpa only [show (4 : ℝ)+1=5 by norm_num] using
    rowNumber_creation_eigenvector r a _ 4 (hrow r (a,j))

theorem quadraticInnerDerivative_row_degree
    (P : RowBoundary (d:=d) (m:=m)→ SamplePoly d m)
    (hrow : ∀r ij, rowNumberOperator r (P (r,ij))=(4 : ℝ) • P (r,ij))
    (r : Fin m) (j : Fin d) :
    rowNumberOperator r (quadraticInnerDerivative P (r,j))=
      (3 : ℝ) • quadraticInnerDerivative P (r,j) := by
  unfold quadraticInnerDerivative quadraticContract selectedDerivativeField
  rw [rowNumberOperator_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simpa only [show (4 : ℝ)-1=3 by norm_num] using
    rowNumber_pderiv_eigenvector r _ 4 (hrow r (a,j)) a

theorem occupiedQuadraticBranch_row_degree
    (P : RowBoundary (d:=d) (m:=m)→ SamplePoly d m)
    (hrow : ∀r ij, rowNumberOperator r (P (r,ij))=(4 : ℝ) • P (r,ij))
    (c : Fin 4) (r : Fin m) (ij : Fin d×Fin d) :
    rowNumberOperator r (occupiedQuadraticBranch P c (r,ij))=
      occupiedQuadraticBranchRowDegree c • occupiedQuadraticBranch P c (r,ij) := by
  have hC := quadraticInnerCreation_row_degree P hrow r ij.2
  have hD := quadraticInnerDerivative_row_degree P hrow r ij.2
  fin_cases c
  · change rowNumberOperator r (gaussianCreation (r,ij.1) (quadraticInnerCreation P (r,ij.2)))=
      (6 : ℝ) • gaussianCreation (r,ij.1) (quadraticInnerCreation P (r,ij.2))
    simpa only [show (5 : ℝ)+1=6 by norm_num] using rowNumber_creation_eigenvector r ij.1 _ 5 hC
  · change rowNumberOperator r ((d : ℝ)⁻¹ • gaussianCreation (r,ij.1) (quadraticInnerDerivative P (r,ij.2)))=
      (4 : ℝ) • ((d : ℝ)⁻¹ • gaussianCreation (r,ij.1) (quadraticInnerDerivative P (r,ij.2)))
    rw [rowNumberOperator_smul, rowNumber_creation_eigenvector r ij.1 _ 3 hD]
    norm_num only [show (3 : ℝ)+1=4 by norm_num]
    module
  · change rowNumberOperator r ((d : ℝ)⁻¹ • MvPolynomial.pderiv (r,ij.1) (quadraticInnerCreation P (r,ij.2)))=
      (4 : ℝ) • ((d : ℝ)⁻¹ • MvPolynomial.pderiv (r,ij.1) (quadraticInnerCreation P (r,ij.2)))
    rw [rowNumberOperator_smul, rowNumber_pderiv_eigenvector r _ 5 hC ij.1]
    norm_num only [show (5 : ℝ)-1=4 by norm_num]
    module
  · change rowNumberOperator r (((d : ℝ)⁻¹)^2 • MvPolynomial.pderiv (r,ij.1) (quadraticInnerDerivative P (r,ij.2)))=
      (2 : ℝ) • (((d : ℝ)⁻¹)^2 • MvPolynomial.pderiv (r,ij.1) (quadraticInnerDerivative P (r,ij.2)))
    rw [rowNumberOperator_smul, rowNumber_pderiv_eigenvector r _ 3 hD ij.1]
    norm_num only [show (3 : ℝ)-1=2 by norm_num]
    module

private theorem coordinate_mul_eq_creation_add_derivative (p : Fin m×Fin d) (Q : SamplePoly d m) :
    MvPolynomial.X p*Q=creationOperator d p Q+(d : ℝ)⁻¹ • MvPolynomial.pderiv p Q := by
  change _=gaussianCreation p Q+_
  unfold gaussianCreation
  abel

theorem occupiedQuadraticBranch_sum
    (P : RowBoundary (d:=d) (m:=m)→ SamplePoly d m)
    (r : Fin m) (ij : Fin d×Fin d) :
    (∑c : Fin 4, occupiedQuadraticBranch P c (r,ij))=
      ∑a : Fin d, MvPolynomial.X (r,ij.1)*MvPolynomial.X (r,a)*P (r,(a,ij.2)) := by
  have hinner : (∑a : Fin d, MvPolynomial.X (r,a)*P (r,(a,ij.2)))=
      quadraticInnerCreation P (r,ij.2)+(d : ℝ)⁻¹ • quadraticInnerDerivative P (r,ij.2) := by
    simp only [coordinate_mul_eq_creation_add_derivative, Finset.sum_add_distrib,
      Finset.smul_sum, quadraticInnerCreation, quadraticInnerDerivative, quadraticContract,
      selectedDerivativeField]
  have he := coordinate_mul_eq_creation_add_derivative (r,ij.1)
    (∑a : Fin d, MvPolynomial.X (r,a)*P (r,(a,ij.2)))
  rw [hinner] at he
  simp only [map_add, map_smul, Derivation.map_smul, smul_add] at he
  simp only [occupiedQuadraticBranch, Fin.sum_univ_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero]
  simp only [quadraticOuterCreation, selectedCreationField, quadraticRepeat,
    quadraticMatchedDerivative]
  simp only [mul_assoc]
  rw [←Finset.mul_sum, hinner, he]
  module

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `long_single_occupied_branch_moments` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment UsedBoundaryMoments

variable {d m : ℕ}

private theorem coefficient_small (hd : 0< d) (D : ℕ) :
    16384*(D+2 : ℝ)*(D+1 : ℝ)/(d : ℝ)≤2^20*(D+3 : ℝ)^2 ∧
    512*(D : ℝ)*(D+1 : ℝ)≤2^20*(D+3 : ℝ)^2 ∧
    512*(D+2 : ℝ)*(D+1 : ℝ)/(d : ℝ)^2≤2^20*(D+3 : ℝ)^2 ∧
    16*(D : ℝ)*(D+1 : ℝ)/(d : ℝ)≤2^20*(D+3 : ℝ)^2 := by
  have hdR : (1 : ℝ)≤ d := by exact_mod_cast hd
  have hD : (0 : ℝ)≤ D := Nat.cast_nonneg D
  have hs : (1 : ℝ)≤(d : ℝ)^2 := by nlinarith
  constructor
  · exact (div_le_self (by positivity) hdR).trans (by nlinarith [sq_nonneg (D : ℝ)])
  constructor
  · nlinarith [sq_nonneg (D : ℝ)]
  constructor
  · exact (div_le_self (by positivity) hs).trans (by nlinarith [sq_nonneg (D : ℝ)])
  · exact (div_le_self (by positivity) hdR).trans (by nlinarith [sq_nonneg (D : ℝ)])

/-- Each literal ordinary-coordinate branch has polynomial-degree cost and
no sample-count loss before its occupied-row summation. -/
theorem occupiedQuadraticBranch_moment_sixteen_le (hd : 0< d) (D : ℕ) (hD : 2≤ D)
    (P : RowBoundary (d:=d) (m:=m)→ SamplePoly d m)
    (hP : ∀b, P b∈chaosSubmodule d D) (c : Fin 4) :
    expectation d m (hilbertEnergyPolynomial (occupiedQuadraticBranch P c)^16)≤
      (2^20*(D+3 : ℝ)^2)^16*expectation d m (hilbertEnergyPolynomial P^16) := by
  have hd0 : (d : ℝ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
  have hsub : (D-1 : ℕ)+1=D := Nat.sub_add_cancel (by omega)
  have hn := UsedBoundaryMoments.hs_nonneg P 16
  have hC := quadraticInnerCreation_moment_le D P hP 16
  have hA := quadraticInnerDerivative_moment_le hd D P hP 16
  have hCm := quadraticInnerCreation_mem D P hP
  have hAm := quadraticInnerDerivative_mem D P hP
  fin_cases c
  · have hh := quadraticOuterCreation_moment_le hd (D+1) _ hCm 16
    have hb := hh.trans (mul_le_mul_of_nonneg_left hC (by positivity))
    rw [←mul_assoc, ←mul_pow] at hb
    push_cast at hb
    have he' : (8*(16 : ℝ)*((D : ℝ)+1+1))*(8*16*(D+1 : ℝ)/d)=
        16384*(D+2 : ℝ)*(D+1 : ℝ)/d := by ring
    rw [he'] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (coefficient_small hd D).1 16) hn)
  · change expectation d m (hilbertEnergyPolynomial
      (fun b=>(d : ℝ)⁻¹ • quadraticOuterCreation (quadraticInnerDerivative P) b)^16)≤_
    rw [expectation_hs_smul]
    have hh := quadraticOuterCreation_moment_le hd (D-1) _ hAm 16
    have hb := hh.trans (mul_le_mul_of_nonneg_left hA (by positivity))
    have hb' := mul_le_mul_of_nonneg_left hb (by positivity : 0≤(((d : ℝ)⁻¹)^2)^16)
    rw [←mul_assoc, ←mul_assoc, ←mul_pow, ←mul_pow] at hb'
    push_cast at hb'
    have hs : (D-1+1 : ℕ)=D := hsub
    have hc : ((d : ℝ)⁻¹)^2*(8*(16 : ℝ)*(D-1+1 : ℕ))*(4*(d : ℝ)^2*(D+1 : ℝ))=
        512*(D : ℝ)*(D+1 : ℝ) := by rw [hs]; field_simp [hd0]; ring
    push_cast at hc
    rw [hc] at hb'
    exact hb'.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (coefficient_small hd D).2.1 16) hn)
  · change expectation d m (hilbertEnergyPolynomial
      (fun b=>(d : ℝ)⁻¹ • quadraticMatchedDerivative (quadraticInnerCreation P) b)^16)≤_
    rw [expectation_hs_smul]
    have hh := quadraticMatchedDerivative_moment_le hd (D+1) _ hCm 16
    have hb := hh.trans (mul_le_mul_of_nonneg_left hC (by positivity))
    have hb' := mul_le_mul_of_nonneg_left hb (by positivity : 0≤(((d : ℝ)⁻¹)^2)^16)
    rw [←mul_assoc, ←mul_assoc, ←mul_pow, ←mul_pow] at hb'
    push_cast at hb'
    have hc : ((d : ℝ)⁻¹)^2*(4*(d : ℝ)*((D : ℝ)+1+1))*(8*16*(D+1 : ℝ)/d)=
        512*(D+2 : ℝ)*(D+1 : ℝ)/(d : ℝ)^2 := by field_simp [hd0]; ring
    rw [hc] at hb'
    exact hb'.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (coefficient_small hd D).2.2.1 16) hn)
  · change expectation d m (hilbertEnergyPolynomial
      (fun b=>((d : ℝ)⁻¹)^2 • quadraticMatchedDerivative (quadraticInnerDerivative P) b)^16)≤_
    rw [expectation_hs_smul]
    have hh := quadraticMatchedDerivative_moment_le hd (D-1) _ hAm 16
    have hb := hh.trans (mul_le_mul_of_nonneg_left hA (by positivity))
    have hb' := mul_le_mul_of_nonneg_left hb (by positivity : 0≤((((d : ℝ)⁻¹)^2)^2)^16)
    rw [←mul_assoc, ←mul_assoc, ←mul_pow, ←mul_pow] at hb'
    have hs : (D-1+1 : ℕ)=D := hsub
    have hc : (((d : ℝ)⁻¹)^2)^2*(4*(d : ℝ)*(D-1+1 : ℕ))*(4*(d : ℝ)^2*(D+1 : ℝ))=
        16*(D : ℝ)*(D+1 : ℝ)/(d : ℝ) := by rw [hs]; field_simp [hd0]; ring
    push_cast at hc
    rw [hc] at hb'
    exact hb'.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (coefficient_small hd D).2.2.2 16) hn)

theorem occupiedQuadraticBranch_row_sum_moment_sixteen_le (hd : 0< d) (D : ℕ) (hD : 2≤ D)
    (P : RowBoundary (d:=d) (m:=m)→ SamplePoly d m)
    (hP : ∀b, P b∈chaosSubmodule d D)
    (hrow : ∀r ij, rowNumberOperator r (P (r,ij))=(4 : ℝ) • P (r,ij)) (c : Fin 4) :
    expectation d m (hilbertEnergyPolynomial
      (fun ij=>∑r : Fin m, occupiedQuadraticBranch P c (r,ij))^16)≤
      (2^29*(D+3 : ℝ)^4)^16*expectation d m (hilbertEnergyPolynomial P^16) := by
  have hk : 1≤ occupiedQuadraticBranchRowDegree c := by fin_cases c <;> norm_num [occupiedQuadraticBranchRowDegree]
  have hh := occupied_row_sum_moment_le hd (occupiedQuadraticBranchDegree D c)
    (occupiedQuadraticBranch P c) (occupiedQuadraticBranch_mem D hD P hP c)
    (occupiedQuadraticBranchRowDegree c) hk (occupiedQuadraticBranch_row_degree P hrow c) 16
  have hb := occupiedQuadraticBranch_moment_sixteen_le hd D hD P hP c
  have hdg : (occupiedQuadraticBranchDegree D c+1 : ℝ)≤(D+3 : ℝ) := by
    have hnat : occupiedQuadraticBranchDegree D c+1≤ D+3 := by
      fin_cases c <;> norm_num [occupiedQuadraticBranchDegree]
      omega
    exact_mod_cast hnat
  have hc : (32*(16 : ℝ)*(occupiedQuadraticBranchDegree D c+1 : ℝ)^2)^16≤
      (512*(D+3 : ℝ)^2)^16 := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [sq_nonneg (D+3 : ℝ), pow_le_pow_left₀ (by positivity) hdg 2]
  have hn := UsedBoundaryMoments.hs_nonneg (occupiedQuadraticBranch P c) 16
  have hh' := hh.trans (mul_le_mul_of_nonneg_right hc hn)
  apply (hh'.trans (mul_le_mul_of_nonneg_left hb (by positivity))).trans_eq
  rw [←mul_assoc, ←mul_pow]
  congr 2
  ring

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
