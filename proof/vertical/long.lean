import proof.vertical.long_masked_creation_moment
import graph.vertical.used.boundary_words
import graph.vertical.fresh.coordinate
import graph.vertical.used.boundary_source_transport

/-!
# Long

This module collects the following parts, each in its own section:

- `long_contact_creation_moment`
- `long_number_moment`
- `long_column_moment`
- `long_double_coefficient_moment`
- `long_double_constants`
- `long_single_coefficient_moment`
-/

/-! ## `long_contact_creation_moment` -/

section

open Polynomial MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.GaussianCreationMoment
open GaussianMehler GaussianPolynomialEnergy
variable {d m : ℕ}

noncomputable def sameRowSecondFirstField
    (F : Fin m → Fin d → Fin d → Fin d → SamplePoly d m) :
    (Fin m × Fin d) → (Fin m × (Fin d × Fin d)) → SamplePoly d m :=
  rowField (fun r v ab => F r ab.1 ab.2 v)

noncomputable def sameRowSecondLastField
    (F : Fin m → Fin d → Fin d → Fin d → SamplePoly d m)
    (sel : Fin d × Fin d → Fin d) :
    (Fin m × Fin d) → (Fin d × Fin d) → SamplePoly d m :=
  globalSelectedCreationField (sameRowSecondFirstField F) sel

theorem sameRowSecondFirstField_energy
    (F : Fin m → Fin d → Fin d → Fin d → SamplePoly d m) :
    fieldEnergyPolynomial (sameRowSecondFirstField F)=
      ∑r : Fin m, ∑a : Fin d, ∑b : Fin d, ∑v : Fin d, F r a b v^2 := by
  rw [sameRowSecondFirstField, rowField_energy]
  simp only [Fintype.sum_prod_type]

theorem sameRowSecond_divergence
    (F : Fin m → Fin d → Fin d → Fin d → SamplePoly d m)
    (sel : Fin d × Fin d → Fin d) (a b : Fin d) :
    divergencePolynomial d (sameRowSecondLastField F sel) (a,b)=
      ∑r : Fin m, creationOperator d (r,sel (a,b))
        (∑v : Fin d, creationOperator d (r,v) (F r a b v)) := by
  simp only [sameRowSecondLastField, globalSelectedCreationField_divergence,
    sameRowSecondFirstField, rowField_divergence]

/-- A cross-contact branch retains one source boundary sum and one
prescribed output creation. The global final creation sums fresh rows. -/
theorem sameRowSecondCreation_moment_le (D : ℕ)
    (F : Fin m → Fin d → Fin d → Fin d → SamplePoly d m)
    (hF : ∀r a b v, F r a b v ∈ chaosSubmodule d D)
    (sel : Fin d × Fin d → Fin d) (q : ℕ) :
    expectation d m (divergenceEnergyPolynomial d (sameRowSecondLastField F sel)^q) ≤
      (64*(q : ℝ)^2*(D+2 : ℝ)^2/(d : ℝ)^2)^q *
        expectation d m ((∑r : Fin m, ∑a : Fin d, ∑b : Fin d,
          ∑v : Fin d, F r a b v^2)^q) := by
  let C : ℝ := 8*(q : ℝ)*(D+2 : ℝ)/d
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have h0 : ∀p b, sameRowSecondFirstField F p b ∈ chaosSubmodule d D := by
    apply rowField_mem_chaos
    intro r v ab
    exact hF _ _ _ _
  have h1 := globalSelectedCreationField_mem_chaos D _ h0 sel
  have hs0 := divergence_chaos_moment_le D (sameRowSecondFirstField F) h0 q
  have hs1 := divergence_chaos_moment_le (D+1) (sameRowSecondLastField F sel) h1 q
  rw [sameRowSecondFirstField_energy] at hs0
  simp only [sameRowSecondLastField, globalSelectedCreationField_energy] at hs1
  have he : 0 ≤ expectation d m ((∑r : Fin m, ∑a : Fin d, ∑b : Fin d,
      ∑v : Fin d, F r a b v^2)^q) := by
    apply expectation_nonneg
    intro v
    simp only [map_pow, map_sum]
    positivity
  have hs0' : expectation d m (divergenceEnergyPolynomial d (sameRowSecondFirstField F)^q) ≤
      C^q * expectation d m ((∑r : Fin m, ∑a : Fin d, ∑b : Fin d,
        ∑v : Fin d, F r a b v^2)^q) := by
    apply hs0.trans
    apply mul_le_mul_of_nonneg_right _ he
    apply pow_le_pow_left₀ (by positivity)
    dsimp [C]
    gcongr
    norm_num
  have hs1' : expectation d m (divergenceEnergyPolynomial d (sameRowSecondLastField F sel)^q) ≤
      C^q * expectation d m (divergenceEnergyPolynomial d (sameRowSecondFirstField F)^q) := by
    simpa only [sameRowSecondLastField, Nat.cast_add, Nat.cast_one,
      show (D : ℝ)+1+1=(D : ℝ)+2 by ring, C] using hs1
  calc
    _ ≤ C^q*(C^q*expectation d m ((∑r : Fin m, ∑a : Fin d, ∑b : Fin d,
        ∑v : Fin d, F r a b v^2)^q)) :=
      hs1'.trans (mul_le_mul_of_nonneg_left hs0' (pow_nonneg hC q))
    _ = (64*(q : ℝ)^2*(D+2 : ℝ)^2/(d : ℝ)^2)^q *
        expectation d m ((∑r : Fin m, ∑a : Fin d, ∑b : Fin d,
          ∑v : Fin d, F r a b v^2)^q) := by
      have hc : C*C=64*(q : ℝ)^2*(D+2 : ℝ)^2/(d : ℝ)^2 := by dsimp [C]; ring
      rw [← hc, mul_pow]
      ring

theorem contactFirstCoefficient_energy_moment_le
    (F : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m)
    (sourcePick : Fin d × Fin d → Fin d) (q : ℕ) :
    expectation d m ((∑r : Fin m, ∑a : Fin d, ∑b : Fin d,
      ∑v : Fin d, F r a b (sourcePick (a,b)) v^2)^q) ≤
      expectation d m ((∑r : Fin m, ∑a : Fin d, ∑b : Fin d,
        ∑u : Fin d, ∑v : Fin d, F r a b u v^2)^q) := by
  apply integral_mono (integrable_eval _) (integrable_eval _)
  intro x
  simp only [map_pow, map_sum]
  apply pow_le_pow_left₀ (by positivity)
  apply Finset.sum_le_sum
  intro r _
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  exact Finset.single_le_sum
    (fun u _ => Finset.sum_nonneg (fun v _ => sq_nonneg
      (MvPolynomial.eval (fun rc => x rc.1 rc.2) (F r a b u v))))
    (Finset.mem_univ (sourcePick (a,b)))

theorem contactSecondCoefficient_energy_moment_le
    (F : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m)
    (sourcePick : Fin d × Fin d → Fin d) (q : ℕ) :
    expectation d m ((∑r : Fin m, ∑a : Fin d, ∑b : Fin d,
      ∑u : Fin d, F r a b u (sourcePick (a,b))^2)^q) ≤
      expectation d m ((∑r : Fin m, ∑a : Fin d, ∑b : Fin d,
        ∑u : Fin d, ∑v : Fin d, F r a b u v^2)^q) := by
  apply integral_mono (integrable_eval _) (integrable_eval _)
  intro x
  simp only [map_pow, map_sum]
  apply pow_le_pow_left₀ (by positivity)
  apply Finset.sum_le_sum
  intro r _
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  apply Finset.sum_le_sum
  intro u _
  exact Finset.single_le_sum
    (fun v _ => sq_nonneg (MvPolynomial.eval (fun rc => x rc.1 rc.2) (F r a b u v)))
    (Finset.mem_univ (sourcePick (a,b)))

/-- Selecting the first source boundary is a literal coordinate slice of
the whole coefficient tensor, so it incurs no dimension-counting loss. -/
theorem sameRowContactFirstCreation_moment_le (D : ℕ)
    (F : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m)
    (hF : ∀r a b u v, F r a b u v ∈ chaosSubmodule d D)
    (sourcePick outSel : Fin d × Fin d → Fin d) (q : ℕ) :
    expectation d m (divergenceEnergyPolynomial d
      (sameRowSecondLastField (fun r a b v => F r a b (sourcePick (a,b)) v) outSel)^q) ≤
      (64*(q : ℝ)^2*(D+2 : ℝ)^2/(d : ℝ)^2)^q *
        expectation d m ((∑r : Fin m, ∑a : Fin d, ∑b : Fin d,
          ∑u : Fin d, ∑v : Fin d, F r a b u v^2)^q) := by
  have h := sameRowSecondCreation_moment_le D
    (fun r a b v => F r a b (sourcePick (a,b)) v)
    (fun r a b v => hF r a b (sourcePick (a,b)) v) outSel q
  exact h.trans (mul_le_mul_of_nonneg_left
    (contactFirstCoefficient_energy_moment_le F sourcePick q) (by positivity))

/-- The second source-boundary contact is controlled by the same entire
coefficient tensor and the same two-creation moment factor. -/
theorem sameRowContactSecondCreation_moment_le (D : ℕ)
    (F : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m)
    (hF : ∀r a b u v, F r a b u v ∈ chaosSubmodule d D)
    (sourcePick outSel : Fin d × Fin d → Fin d) (q : ℕ) :
    expectation d m (divergenceEnergyPolynomial d
      (sameRowSecondLastField (fun r a b u => F r a b u (sourcePick (a,b))) outSel)^q) ≤
      (64*(q : ℝ)^2*(D+2 : ℝ)^2/(d : ℝ)^2)^q *
        expectation d m ((∑r : Fin m, ∑a : Fin d, ∑b : Fin d,
          ∑u : Fin d, ∑v : Fin d, F r a b u v^2)^q) := by
  have h := sameRowSecondCreation_moment_le D
    (fun r a b u => F r a b u (sourcePick (a,b)))
    (fun r a b u => hF r a b u (sourcePick (a,b))) outSel q
  exact h.trans (mul_le_mul_of_nonneg_left
    (contactSecondCoefficient_energy_moment_le F sourcePick q) (by positivity))

end EllipsoidFitting.Graph.GaussianCreationMoment

end

/-! ## `long_number_moment` -/

section

open Polynomial MeasureTheory Matrix
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.DoubleHitMoments
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP

variable {d m : ℕ} {B C : Type*} [Fintype B] [Fintype C]

/-- A partition of the Gaussian coordinates into literal number-operator blocks. -/
noncomputable def blockGradientField (block : Fin m × Fin d → C)
    (P : B → SamplePoly d m) :
    (Fin m × Fin d) → (C × B) → SamplePoly d m :=
  fun p cb => if block p = cb.1 then MvPolynomial.pderiv p (P cb.2) else 0

noncomputable def blockNumberField (block : Fin m × Fin d → C)
    (P : B → SamplePoly d m) : C × B → SamplePoly d m :=
  divergencePolynomial d (blockGradientField block P)

theorem blockGradientField_energy (block : Fin m × Fin d → C)
    (P : B → SamplePoly d m) :
    fieldEnergyPolynomial (blockGradientField block P) = gradientEnergyPolynomial P := by
  simp only [fieldEnergyPolynomial, Fintype.sum_prod_type, blockGradientField,
    ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [Fintype B] [Fintype C] in
theorem blockNumberField_mem (block : Fin m × Fin d → C)
    (D : ℕ) (hD : 1 ≤ D) (P : B → SamplePoly d m)
    (hP : ∀ b, P b ∈ chaosSubmodule d D) (cb : C × B) :
    blockNumberField block P cb ∈ chaosSubmodule d D := by
  have hg : ∀ p cb, blockGradientField block P p cb ∈ chaosSubmodule d (D-1) := by
    intro p cb
    unfold blockGradientField
    split_ifs
    · exact pderiv_mem_chaosSubmodule d D (P cb.2) (hP cb.2) p
    · exact Submodule.zero_mem _
  have hh := divergence_mem_chaos d (D-1) (blockGradientField block P) hg cb
  simpa only [Nat.sub_add_cancel hD, blockNumberField] using hh

/-- Number-field moments have a polynomial degree cost and no block-count loss. -/
theorem blockNumberField_moment_le (hd : 0 < d) (block : Fin m × Fin d → C)
    (D : ℕ) (P : B → SamplePoly d m)
    (hP : ∀ b, P b ∈ chaosSubmodule d D) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (blockNumberField block P)^q) ≤
      (32*(q : ℝ)*(D+1 : ℝ)^2)^q * expectation d m (hilbertEnergyPolynomial P^q) := by
  have hg : ∀ p cb, blockGradientField block P p cb ∈ chaosSubmodule d (D-1) := by
    intro p cb
    unfold blockGradientField
    split_ifs
    · exact pderiv_mem_chaosSubmodule d D (P cb.2) (hP cb.2) p
    · exact Submodule.zero_mem _
  have hh := divergence_chaos_moment_le (D-1) (blockGradientField block P) hg q
  rw [blockGradientField_energy] at hh
  change expectation d m (hilbertEnergyPolynomial (blockNumberField block P)^q) ≤ _ at hh
  have hc : (8*(q : ℝ)*((D-1)+1 : ℕ)/d)^q ≤ (8*(q : ℝ)*(D+1 : ℝ)/d)^q := by
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 8*(q : ℝ))
    exact_mod_cast (show D-1+1 ≤ D+1 by omega)
  push_cast at hc
  have hn : 0 ≤ expectation d m (gradientEnergyPolynomial P^q) := by
    apply expectation_nonneg
    intro v
    simp only [map_pow, gradientEnergyPolynomial, map_sum]
    positivity
  have hh' := hh.trans (mul_le_mul_of_nonneg_right hc hn)
  have ht := gradient_chaos_moment_le hd D P hP q
  apply (hh'.trans (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ (8*(q : ℝ)*(D+1 : ℝ)/d)^q))).trans_eq
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [← mul_assoc, ← mul_pow]
  congr 2
  field_simp [hdR]
  ring!

omit [Fintype B] in
theorem blockNumberField_column (P : B → SamplePoly d m) (c : Fin d) (b : B) :
    blockNumberField Prod.snd P (c,b) = columnNumberOperator c (P b) := by
  simp only [blockNumberField, divergencePolynomial, Fintype.sum_prod_type,
    blockGradientField, columnNumberOperator, creationOperator, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro r _
  have hh (a : Fin d) :
      gaussianCreation (r,a) (if a=c then MvPolynomial.pderiv (r,a) (P b) else 0) =
        if a=c then gaussianCreation (r,c) (MvPolynomial.pderiv (r,c) (P b)) else 0 := by
    by_cases ha : a=c
    · subst a; simp only [ite_true]
    · simp only [ha, ite_false, gaussianCreation_zero]
  change (∑ a : Fin d, gaussianCreation (r,a)
    (if a=c then MvPolynomial.pderiv (r,a) (P b) else 0)) =
      gaussianCreation (r,c) (MvPolynomial.pderiv (r,c) (P b))
  simp only [hh, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype B] in
theorem blockNumberField_row (P : B → SamplePoly d m) (r : Fin m) (b : B) :
    blockNumberField Prod.fst P (r,b) = rowNumberOperator r (P b) := by
  simp only [blockNumberField, divergencePolynomial, Fintype.sum_prod_type,
    blockGradientField, creationOperator, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have hh (r' : Fin m) :
      gaussianCreation (r',a) (if r'=r then MvPolynomial.pderiv (r',a) (P b) else 0) =
        if r'=r then gaussianCreation (r,a) (MvPolynomial.pderiv (r,a) (P b)) else 0 := by
    by_cases hr : r'=r
    · subst r'; simp only [ite_true]
    · simp only [hr, ite_false, gaussianCreation_zero]
  change (∑ r' : Fin m, gaussianCreation (r',a)
    (if r'=r then MvPolynomial.pderiv (r',a) (P b) else 0)) =
      gaussianCreation (r,a) (MvPolynomial.pderiv (r,a) (P b))
  simp only [hh, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

noncomputable def selectedBlockNumberField (block : Fin m × Fin d → C) (pick : B → C)
    (P : B → SamplePoly d m) : B → SamplePoly d m :=
  fun b => blockNumberField block P (pick b,b)

theorem selectedBlockNumberField_moment_le (hd : 0 < d)
    (block : Fin m × Fin d → C) (pick : B → C) (D : ℕ)
    (P : B → SamplePoly d m) (hP : ∀ b, P b ∈ chaosSubmodule d D) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (selectedBlockNumberField block pick P)^q) ≤
      (32*(q : ℝ)*(D+1 : ℝ)^2)^q * expectation d m (hilbertEnergyPolynomial P^q) := by
  apply le_trans _ (blockNumberField_moment_le hd block D P hP q)
  apply integral_mono (integrable_eval _) (integrable_eval _)
  intro v
  simp only [map_pow, hilbertEnergyPolynomial, map_sum, map_pow,
    selectedBlockNumberField, Fintype.sum_prod_type]
  apply pow_le_pow_left₀ (by positivity)
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro b _
  exact Finset.single_le_sum (fun c _ => sq_nonneg
    (MvPolynomial.eval (fun rc => v rc.1 rc.2) (blockNumberField block P (c,b))))
    (Finset.mem_univ (pick b))

end EllipsoidFitting.Graph.DoubleHitMoments

end

/-! ## `long_column_moment` -/

section

open Polynomial MeasureTheory Matrix
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.DoubleHitMoments
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
open UsedBoundaryMoments

variable {d m : ℕ} {B : Type*} [Fintype B]

theorem hs_sixteen_nonneg (P : B → SamplePoly d m) :
    0 ≤ expectation d m (hilbertEnergyPolynomial P^16) := by
  apply expectation_nonneg
  intro v
  simp only [map_pow, hilbertEnergyPolynomial, map_sum]
  positivity

theorem hs_add_sixteen_le (P Q : B → SamplePoly d m) :
    expectation d m (hilbertEnergyPolynomial (fun b => P b+Q b)^16) ≤
      (2 : ℝ)^31 * (expectation d m (hilbertEnergyPolynomial P^16)+
        expectation d m (hilbertEnergyPolynomial Q^16)) := by
  have hp : expectation d m (hilbertEnergyPolynomial (fun b => P b+Q b)^16) ≤
      expectation d m ((2^31 : ℝ) •
        (hilbertEnergyPolynomial P^16+hilbertEnergyPolynomial Q^16)) := by
    apply integral_mono (integrable_eval _) (integrable_eval _)
    intro v
    let ev := MvPolynomial.eval (fun rc : Fin m × Fin d => v rc.1 rc.2)
    have hP : 0 ≤ ev (hilbertEnergyPolynomial P) := by
      simp only [ev, hilbertEnergyPolynomial, map_sum, map_pow]; positivity
    have hQ : 0 ≤ ev (hilbertEnergyPolynomial Q) := by
      simp only [ev, hilbertEnergyPolynomial, map_sum, map_pow]; positivity
    have hpoint : ev (hilbertEnergyPolynomial (fun b => P b+Q b)) ≤
        2*(ev (hilbertEnergyPolynomial P)+ev (hilbertEnergyPolynomial Q)) := by
      simp only [ev, hilbertEnergyPolynomial, map_sum, map_pow, map_add,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro b _
      nlinarith [sq_nonneg (MvPolynomial.eval (fun rc => v rc.1 rc.2) (P b)-
        MvPolynomial.eval (fun rc => v rc.1 rc.2) (Q b))]
    have he : 0 ≤ ev (hilbertEnergyPolynomial (fun b => P b+Q b)) := by
      simp only [ev, hilbertEnergyPolynomial, map_sum, map_pow]; positivity
    have hh := pow_le_pow_left₀ he hpoint 16
    rw [mul_pow] at hh
    have hj := add_pow_le hP hQ 16
    have ht := hh.trans (mul_le_mul_of_nonneg_left hj (by norm_num : (0 : ℝ) ≤ 2^16))
    norm_num only [show (16 : ℕ)-1=15 by omega, ← mul_assoc,
      show (2 : ℝ)^16*2^15=2^31 by norm_num] at ht
    simpa only [ev, map_pow, MvPolynomial.smul_eval, map_add,
      show (2 : ℝ)^31=2147483648 by norm_num] using ht
  simpa only [map_smul, map_add, smul_eq_mul] using hp

noncomputable def columnOccupancyField (P : B → SamplePoly d m) :
    Fin d × B → SamplePoly d m := fun cb => columnOccupancyLinear cb.1 (P cb.2)

omit [Fintype B] in
theorem columnOccupancyField_eq (P : B → SamplePoly d m) (cb : Fin d × B) :
    columnOccupancyField P cb =
      (3/2 : ℝ) • blockNumberField Prod.snd P cb +
        (-1/2 : ℝ) • selectedBlockNumberField Prod.snd Prod.fst
          (blockNumberField Prod.snd P) cb := by
  rcases cb with ⟨c,b⟩
  simp only [columnOccupancyField, selectedBlockNumberField, blockNumberField_column,
    columnOccupancyLinear, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, columnNumberLinear, LinearMap.coe_mk, AddHom.coe_mk]
  module

omit [Fintype B] in
theorem columnOccupancyField_mem (D : ℕ) (hD : 1 ≤ D)
    (P : B → SamplePoly d m) (hP : ∀ b, P b ∈ chaosSubmodule d D)
    (cb : Fin d × B) : columnOccupancyField P cb ∈ chaosSubmodule d D := by
  rw [columnOccupancyField_eq]
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ _ (blockNumberField_mem Prod.snd D hD P hP cb)
  · apply Submodule.smul_mem
    exact blockNumberField_mem Prod.snd D hD (blockNumberField Prod.snd P)
      (blockNumberField_mem Prod.snd D hD P hP) (cb.1,cb)

noncomputable def columnOccupancyMomentConstant (D : ℕ) : ℝ :=
  36*(512*(D+1 : ℝ)^2+1)^2

/-- The complete column-occupancy field retains every old column but
introduces no dimension factor. Its cost is polynomial in source degree. -/
theorem columnOccupancyField_moment_sixteen_le (hd : 0 < d)
    (D : ℕ) (hD : 1 ≤ D) (P : B → SamplePoly d m)
    (hP : ∀ b, P b ∈ chaosSubmodule d D) :
    expectation d m (hilbertEnergyPolynomial (columnOccupancyField P)^16) ≤
      (columnOccupancyMomentConstant D)^16 * expectation d m (hilbertEnergyPolynomial P^16) := by
  let S : ℝ := 512*(D+1 : ℝ)^2
  let E := expectation d m (hilbertEnergyPolynomial P^16)
  let N := blockNumberField Prod.snd P
  let NN := selectedBlockNumberField Prod.snd Prod.fst N
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hE : 0 ≤ E := hs_sixteen_nonneg P
  have hN : expectation d m (hilbertEnergyPolynomial N^16) ≤ S^16*E := by
    simpa only [S, E, N, Nat.cast_ofNat, show (32 : ℝ)*16=512 by norm_num] using
      blockNumberField_moment_le hd Prod.snd D P hP 16
  have hNN : expectation d m (hilbertEnergyPolynomial NN^16) ≤ (S^2)^16*E := by
    have hh := selectedBlockNumberField_moment_le hd Prod.snd Prod.fst D N
      (blockNumberField_mem Prod.snd D hD P hP) 16
    simp only [Nat.cast_ofNat, show (32 : ℝ)*16=512 by norm_num] at hh
    change expectation d m (hilbertEnergyPolynomial NN^16) ≤ S^16*
      expectation d m (hilbertEnergyPolynomial N^16) at hh
    apply (hh.trans (mul_le_mul_of_nonneg_left hN (pow_nonneg hS 16))).trans_eq
    rw [pow_two, mul_pow]
    ring
  have hdef : columnOccupancyField P = fun cb => (3/2 : ℝ) • N cb+(-1/2 : ℝ) • NN cb :=
    funext (columnOccupancyField_eq P)
  rw [hdef]
  have hh := hs_add_sixteen_le (fun cb => (3/2 : ℝ) • N cb)
    (fun cb => (-1/2 : ℝ) • NN cb)
  rw [expectation_hs_smul, expectation_hs_smul] at hh
  have hn := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ ((3/2 : ℝ)^2)^16)
  have hnn := mul_le_mul_of_nonneg_left hNN (by positivity : 0 ≤ ((-1/2 : ℝ)^2)^16)
  apply (hh.trans (mul_le_mul_of_nonneg_left (add_le_add hn hnn)
    (by positivity : 0 ≤ (2 : ℝ)^31))).trans
  have hS1 : S ≤ (S+1)^2 := by nlinarith [sq_nonneg S]
  have hS2 : S^2 ≤ (S+1)^2 := by nlinarith
  have hc1 : (3/2 : ℝ)^2*S ≤ 9*(S+1)^2 := by nlinarith
  have hc2 : (-1/2 : ℝ)^2*S^2 ≤ 9*(S+1)^2 := by nlinarith [sq_nonneg S]
  have hp1 := pow_le_pow_left₀ (by positivity) hc1 16
  have hp2 := pow_le_pow_left₀ (by positivity) hc2 16
  rw [mul_pow] at hp1 hp2
  calc
    _ ≤ (2 : ℝ)^31*((9*(S+1)^2)^16*E+(9*(S+1)^2)^16*E) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hp1 hE)
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hp2 hE)
    _ = (36*(S+1)^2)^16*E := by rw [mul_pow]; ring
    _ = _ := rfl

/-- Both actual occupancy masks are controlled jointly before any creation
contraction. The moment constant still has no physical dimension factor. -/
theorem doubleColumnOccupancyField_moment_sixteen_le (hd : 0 < d)
    (D : ℕ) (hD : 1 ≤ D) (P : B → SamplePoly d m)
    (hP : ∀ b, P b ∈ chaosSubmodule d D) :
    expectation d m (hilbertEnergyPolynomial
      (columnOccupancyField (columnOccupancyField P))^16) ≤
      (columnOccupancyMomentConstant D)^32 * expectation d m (hilbertEnergyPolynomial P^16) := by
  have h1 := columnOccupancyField_moment_sixteen_le hd D hD P hP
  have h2 := columnOccupancyField_moment_sixteen_le hd D hD (columnOccupancyField P)
    (columnOccupancyField_mem D hD P hP)
  apply (h2.trans (mul_le_mul_of_nonneg_left h1 (by
    dsimp [columnOccupancyMomentConstant]; positivity))).trans_eq
  rw [← mul_assoc, ← pow_add]

end EllipsoidFitting.Graph.DoubleHitMoments

end

/-! ## `long_double_coefficient_moment` -/

section

open Polynomial MeasureTheory Matrix
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.DoubleHitMoments
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
open UsedBoundaryMoments

variable {d m : ℕ} {B : Type*} [Fintype B]

noncomputable def freshRowField (pick : B → Fin m) (P : B → SamplePoly d m) :
    B → SamplePoly d m := fun b => P b-rowOccupancyLinear (pick b) (P b)

omit [Fintype B] in
theorem freshRowField_eq (pick : B → Fin m) (P : B → SamplePoly d m) (b : B) :
    freshRowField pick P b = P b+(-1/4 : ℝ) • selectedBlockNumberField Prod.fst pick P b := by
  simp only [freshRowField, selectedBlockNumberField, blockNumberField_row,
    rowOccupancyLinear, LinearMap.smul_apply, rowNumberLinear,
    LinearMap.coe_mk, AddHom.coe_mk]
  module

omit [Fintype B] in
theorem freshRowField_mem (pick : B → Fin m) (D : ℕ) (hD : 1 ≤ D)
    (P : B → SamplePoly d m) (hP : ∀ b, P b ∈ chaosSubmodule d D) (b : B) :
    freshRowField pick P b ∈ chaosSubmodule d D := by
  rw [freshRowField_eq]
  apply Submodule.add_mem _ (hP b)
  exact Submodule.smul_mem _ _ (blockNumberField_mem Prod.fst D hD P hP (pick b,b))

noncomputable def freshRowMomentConstant (D : ℕ) : ℝ :=
  4*(512*(D+1 : ℝ)^2+1)

/-- The selected original-row exclusion is applied to the whole masked
source. It has polynomial degree cost, without summing another row index. -/
theorem freshRowField_moment_sixteen_le (hd : 0 < d)
    (pick : B → Fin m) (D : ℕ) (P : B → SamplePoly d m)
    (hP : ∀ b, P b ∈ chaosSubmodule d D) :
    expectation d m (hilbertEnergyPolynomial (freshRowField pick P)^16) ≤
      (freshRowMomentConstant D)^16 * expectation d m (hilbertEnergyPolynomial P^16) := by
  let S : ℝ := 512*(D+1 : ℝ)^2
  let E := expectation d m (hilbertEnergyPolynomial P^16)
  let R := selectedBlockNumberField Prod.fst pick P
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hE : 0 ≤ E := hs_sixteen_nonneg P
  have hR : expectation d m (hilbertEnergyPolynomial R^16) ≤ S^16*E := by
    simpa only [S, E, R, Nat.cast_ofNat, show (32 : ℝ)*16=512 by norm_num] using
      selectedBlockNumberField_moment_le hd Prod.fst pick D P hP 16
  have hdef : freshRowField pick P = fun b => P b+(-1/4 : ℝ) • R b :=
    funext (freshRowField_eq pick P)
  rw [hdef]
  have hh := hs_add_sixteen_le P (fun b => (-1/4 : ℝ) • R b)
  rw [expectation_hs_smul] at hh
  have hscaled := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ ((-1/4 : ℝ)^2)^16)
  apply (hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hscaled)
    (by positivity : 0 ≤ (2 : ℝ)^31))).trans
  have hc : (-1/4 : ℝ)^2*S ≤ S+1 := by linarith
  have hpow := pow_le_pow_left₀ (by positivity) hc 16
  rw [mul_pow] at hpow
  have hOne : (1 : ℝ) ≤ (S+1)^16 := one_le_pow₀ (by linarith only [hS] : (1 : ℝ) ≤ S+1)
  have h1 := mul_le_mul_of_nonneg_right hOne hE
  have h2 := mul_le_mul_of_nonneg_right hpow hE
  calc
    _ ≤ (2 : ℝ)^31*((S+1)^16*E+(S+1)^16*E) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (by simpa only [one_mul] using h1)
        (by simpa only [mul_assoc] using h2)
    _ = (4*(S+1))^16*E := by rw [mul_pow]; ring
    _ = _ := rfl

theorem hs_repeat_rows (P : B → SamplePoly d m) :
    hilbertEnergyPolynomial (fun rb : Fin m × B => P rb.2) =
      (m : ℝ) • hilbertEnergyPolynomial P := by
  simp only [hilbertEnergyPolynomial, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

/-- The actual coefficient tensor for the double-hit Wick branches:
first both source column masks, then the fresh-row projection. -/
noncomputable def doubleHitCoefficientField (P : B → SamplePoly d m) :
    Fin m × (Fin d × (Fin d × B)) → SamplePoly d m :=
  freshRowField Prod.fst (fun rb => columnOccupancyField (columnOccupancyField P) rb.2)

omit [Fintype B] in
theorem doubleHitCoefficientField_apply (P : B → SamplePoly d m)
    (r : Fin m) (i j : Fin d) (b : B) :
    doubleHitCoefficientField P (r,(i,(j,b))) =
      ((LinearMap.id-rowOccupancyLinear r : SamplePoly d m →ₗ[ℝ] SamplePoly d m))
        (columnOccupancyLinear i (columnOccupancyLinear j (P b))) := rfl

omit [Fintype B] in
theorem doubleHitCoefficientField_mem (D : ℕ) (hD : 1 ≤ D)
    (P : B → SamplePoly d m) (hP : ∀ b, P b ∈ chaosSubmodule d D)
    (b : Fin m × (Fin d × (Fin d × B))) :
    doubleHitCoefficientField P b ∈ chaosSubmodule d D :=
  freshRowField_mem Prod.fst D hD _ (fun rb =>
    columnOccupancyField_mem D hD _ (columnOccupancyField_mem D hD P hP) rb.2) b

/-- A single factor m funds all fresh row labels. Both output occupancy
indices are summed with polynomial degree cost, with no d² loss. -/
theorem doubleHitCoefficientField_moment_sixteen_le (hd : 0 < d)
    (D : ℕ) (hD : 1 ≤ D) (P : B → SamplePoly d m)
    (hP : ∀ b, P b ∈ chaosSubmodule d D) :
    expectation d m (hilbertEnergyPolynomial (doubleHitCoefficientField P)^16) ≤
      ((m : ℝ)*freshRowMomentConstant D*(columnOccupancyMomentConstant D)^2)^16 *
        expectation d m (hilbertEnergyPolynomial P^16) := by
  let Q := columnOccupancyField (columnOccupancyField P)
  have hQ : ∀ b, Q b ∈ chaosSubmodule d D :=
    columnOccupancyField_mem D hD _ (columnOccupancyField_mem D hD P hP)
  have hF := freshRowField_moment_sixteen_le hd Prod.fst D
    (fun rb : Fin m × (Fin d × (Fin d × B)) => Q rb.2) (fun rb => hQ rb.2)
  change expectation d m (hilbertEnergyPolynomial (doubleHitCoefficientField P)^16) ≤ _ at hF
  rw [hs_repeat_rows, _root_.smul_pow, map_smul] at hF
  simp only [smul_eq_mul] at hF
  have hQm := doubleColumnOccupancyField_moment_sixteen_le hd D hD P hP
  have hh := mul_le_mul_of_nonneg_left hQm (by
    dsimp [freshRowMomentConstant]; positivity :
    0 ≤ (freshRowMomentConstant D)^16*(m : ℝ)^16)
  apply (hF.trans (by simpa only [Q, mul_assoc] using hh)).trans_eq
  simp only [mul_pow]
  ring

end EllipsoidFitting.Graph.DoubleHitMoments

end

/-! ## `long_double_constants` -/

section

open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.DoubleHitMoments

/-- A fixed polynomial envelope for the actual creation/occupancy
numerator on homogeneous source and stem slices. -/
theorem doubleHit_source_constant_le {D : ℕ} {W : ℝ}
    (hW : 1≤ W) (hD : (D+4 : ℝ)≤4*W) :
    4*((2 : ℝ)^40*(D+4 : ℝ)^4*freshRowMomentConstant D*
      (columnOccupancyMomentConstant D)^2+1)≤(2 : ℝ)^144*W^14 := by
  let base : ℝ := 512*(D+1 : ℝ)^2+1
  have hD1 : (D+1 : ℝ)≤4*W := by linarith only [hD]
  have hbase : base≤(2 : ℝ)^14*W^2 := by
    dsimp [base]
    calc
      _ ≤ 512*(4*W)^2+W^2 := add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hD1 2) (by norm_num))
        (one_le_pow₀ hW)
      _ ≤ _ := by nlinarith only [sq_nonneg W]
  have hbase0 : 0≤ base := by dsimp [base]; positivity
  have hnum : (2 : ℝ)^40*(D+4 : ℝ)^4*freshRowMomentConstant D*
      (columnOccupancyMomentConstant D)^2≤(2 : ℝ)^140*W^14 := by
    dsimp only [freshRowMomentConstant,columnOccupancyMomentConstant]
    change (2 : ℝ)^40*(D+4 : ℝ)^4*(4*base)*(36*base^2)^2≤_
    calc
      _ ≤ (2 : ℝ)^40*(4*W)^4*(4*((2 : ℝ)^14*W^2))*
          (36*((2 : ℝ)^14*W^2)^2)^2 := by gcongr
      _ ≤ _ := by
        have hw : 0≤ W^14 := pow_nonneg (by linarith only [hW]) 14
        ring_nf
        nlinarith only [hw]
  have hwp : 1≤ W^14 := one_le_pow₀ hW
  calc
    _ ≤ 4*((2 : ℝ)^140*W^14+W^14) :=
      mul_le_mul_of_nonneg_left (add_le_add hnum hwp) (by norm_num)
    _ ≤ _ := by
      have hw : 0≤ W^14 := pow_nonneg (by linarith only [hW]) 14
      nlinarith only [hw]

end EllipsoidFitting.Graph.DoubleHitMoments

end

/-! ## `long_single_coefficient_moment` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.SingleHitMoments
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
  DoubleHitMoments UsedBoundaryMoments

variable {d m : ℕ} {B : Type*} [Fintype B]

/-- One occupied output coordinate, one literal free output coordinate,
and the original fresh-row projection, all on the same signed source. -/
noncomputable def singleHitCoefficientField (P : B → SamplePoly d m) :
    Fin m × (Fin d × (Fin d × B)) → SamplePoly d m :=
  freshRowField Prod.fst (fun rb => columnOccupancyLinear rb.2.1 (P rb.2.2.2))

omit [Fintype B] in
theorem singleHitCoefficientField_apply (P : B → SamplePoly d m)
    (r : Fin m) (i j : Fin d) (b : B) :
    singleHitCoefficientField P (r,(i,(j,b))) =
      (LinearMap.id-rowOccupancyLinear r : SamplePoly d m →ₗ[ℝ] SamplePoly d m)
        (columnOccupancyLinear i (P b)) := rfl

omit [Fintype B] in
theorem singleHitCoefficientField_mem (D : ℕ) (hD : 1 ≤ D)
    (P : B → SamplePoly d m) (hP : ∀b, P b ∈ chaosSubmodule d D)
    (b : Fin m × (Fin d × (Fin d × B))) :
    singleHitCoefficientField P b ∈ chaosSubmodule d D := by
  let Q : Fin m × (Fin d × (Fin d × B)) → SamplePoly d m :=
    fun rb => columnOccupancyLinear rb.2.1 (P rb.2.2.2)
  have hQ : ∀rb, Q rb ∈ chaosSubmodule d D := by
    intro rb
    exact columnOccupancyField_mem D hD P hP (rb.2.1,rb.2.2.2)
  exact freshRowField_mem (B:=Fin m × (Fin d × (Fin d × B))) Prod.fst D hD Q hQ b

theorem hs_single_column_free_output (P : B → SamplePoly d m) :
    hilbertEnergyPolynomial
      (fun ijb : Fin d × (Fin d × B) => columnOccupancyLinear ijb.1 (P ijb.2.2)) =
        (d : ℝ) • hilbertEnergyPolynomial (columnOccupancyField P) := by
  simp only [hilbertEnergyPolynomial, columnOccupancyField, Fintype.sum_prod_type,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_smul_eq_nsmul, Finset.smul_sum]

/-- A single column mask leaves exactly one d repetition. No second
external-coordinate factor, source-label count or extra row loss occurs. -/
theorem singleHitCoefficientField_moment_sixteen_le (hd : 0 < d)
    (D : ℕ) (hD : 1 ≤ D) (P : B → SamplePoly d m)
    (hP : ∀b, P b ∈ chaosSubmodule d D) :
    expectation d m (hilbertEnergyPolynomial (singleHitCoefficientField P)^16) ≤
      ((m : ℝ)*(d : ℝ)*freshRowMomentConstant D*columnOccupancyMomentConstant D)^16 *
        expectation d m (hilbertEnergyPolynomial P^16) := by
  let Q : Fin d × (Fin d × B) → SamplePoly d m :=
    fun ijb => columnOccupancyLinear ijb.1 (P ijb.2.2)
  have hQ : ∀b, Q b ∈ chaosSubmodule d D :=
    fun b => columnOccupancyField_mem D hD P hP (b.1,b.2.2)
  have hF := freshRowField_moment_sixteen_le hd Prod.fst D
    (fun rb : Fin m × (Fin d × (Fin d × B)) => Q rb.2) (fun rb => hQ rb.2)
  change expectation d m (hilbertEnergyPolynomial (singleHitCoefficientField P)^16) ≤ _ at hF
  rw [hs_repeat_rows, show hilbertEnergyPolynomial Q =
    (d : ℝ) • hilbertEnergyPolynomial (columnOccupancyField P)
      from hs_single_column_free_output P,
    smul_smul, _root_.smul_pow, map_smul] at hF
  simp only [smul_eq_mul] at hF
  have hCm := columnOccupancyField_moment_sixteen_le hd D hD P hP
  have hscaled := mul_le_mul_of_nonneg_left hCm (by
    dsimp [freshRowMomentConstant]; positivity :
      0 ≤ (freshRowMomentConstant D)^16*((m : ℝ)*(d : ℝ))^16)
  apply (hF.trans (by simpa only [mul_assoc] using hscaled)).trans_eq
  simp only [mul_pow]
  ring

end EllipsoidFitting.Graph.SingleHitMoments

end
