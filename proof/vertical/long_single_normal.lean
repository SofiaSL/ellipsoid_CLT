import proof.vertical.long_single_defect_response
import graph.vertical.source.column_boundary_charge
import graph.vertical.universal_wrap_differential
import proof.vertical.long_single_occupied_branch_moments
import graph.vertical.actual.fresh_primitive
import proof.vertical.long
import proof.vertical.long_double_source_transport
import graph.vertical.initial.joint.receiver_ward
import graph.vertical.constraint_collision_bridge

/-!
# Long single normal

This module collects the following parts, each in its own section:

- `long_single_constraint_number`
- `long_single_constraint_ward`
- `long_single_created_moment`
- `long_single_fresh_initial`
- `long_single_normal`
-/

/-! ## `long_single_constraint_number` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
variable {d m : ℕ}

/-- A fresh row closes the two actual source boundary labels. -/
noncomputable def freshConstraintPolynomial (τ : FramedShape) (r : Fin m) : SamplePoly d m :=
  ∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
    if r ∉ Set.range s then
      MvPolynomial.X (r,c 0)*MvPolynomial.X (r,c 1)*sourceLabelPolynomial τ s c else 0

/-- Closing the two degree-one source boundaries turns every occupied
column into degree two. Freshness eliminates all product cross derivatives. -/
theorem columnNumber_fresh_closed_sourceLabel (τ : FramedShape) (hcol : τ.RegularColumns)
    (r : Fin m) (k : Fin d) (s : Fin τ.squares ↪ Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) (hr : r ∉ Set.range s) :
    (1/2 : ℝ) • columnNumberOperator k
      (MvPolynomial.X (r,c 0)*MvPolynomial.X (r,c 1)*sourceLabelPolynomial τ s c) =
      MvPolynomial.X (r,c 0)*MvPolynomial.X (r,c 1)*
        columnOccupancyLinear k (sourceLabelPolynomial τ s c) := by
  have hc : c 0 ≠ c 1 := c.injective.ne (by norm_num)
  have hcross : ¬ (c 0=k ∧ c 1=k) := fun h => hc (h.1.trans h.2.symm)
  rw [columnNumberOperator_coordinate_product_mul,
    sourceLabelPolynomial_pderiv_fresh τ s c r k hr,
    columnOccupancy_sourceLabel_boundary_charge τ hcol s c k]
  simp only [ite_eq_right hcross,zero_mul,smul_zero,sub_zero,mul_zero,ite_self,add_zero]
  by_cases h0 : c 0=k <;> by_cases h1 : c 1=k <;>
    simp only [h0,h1,ite_true,ite_false,add_zero,MvPolynomial.smul_eq_C_mul] <;> ring

/-- The actual selected single-hit source is a column-number derivative
of the closed fresh source. The selector and both outer factors stay literal. -/
theorem selectedRootRow_eq_half_columnNumber (τ : FramedShape)
    (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns)
    (r : Fin m) (i j k : Fin d) :
    selectedRootRow r i j k (τ.toShape.matrixPolynomial d m) =
      MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*
        ((1/2 : ℝ) • columnNumberOperator k (freshConstraintPolynomial τ r)) := by
  rw [selectedRootRow_source τ hrow hcol]
  simp only [freshConstraintPolynomial,columnNumberOperator_sum,Finset.smul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  by_cases hr : r ∉ Set.range s
  · rw [ite_eq_left hr,columnNumber_fresh_closed_sourceLabel τ hcol r k s c hr,
      columnOccupancy_sourceLabel τ hcol s c k]
    by_cases hk : k ∈ Set.range c <;> simp [hr,hk,mul_assoc]
  · rw [ite_eq_right hr,ite_eq_right (fun h => hr h.1)]
    simp only [columnNumberOperator,map_zero,mul_zero,smul_zero,sub_zero,Finset.sum_const_zero]

/-- The original signed source stays inside the closed fresh constraint. -/
noncomputable def freshConstraintStemPolynomial (H : FramedCombination) (n : ℕ)
    (r : Fin m) : SamplePoly d m :=
  ∑τ∈H.support,H τ • freshConstraintPolynomial (FramedShape.stem n τ) r

/-- Exact single-hit principal source formula at every actual stem depth. -/
theorem selectedRootRow_stem_eq_half_columnNumber (H : FramedCombination)
    (hrow : ∀τ∈H.support,τ.DegreeFourRows) (hcol : ∀τ∈H.support,τ.RegularColumns)
    (n : ℕ) (r : Fin m) (i j k : Fin d) :
    selectedRootRow r i j k (stemSourcePolynomial H n) =
      MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*
        ((1/2 : ℝ) • columnNumberOperator k (freshConstraintStemPolynomial H n r)) := by
  simp only [stemSourcePolynomial,freshConstraintStemPolynomial,map_sum,map_smul,
    columnNumberOperator_sum,columnNumberOperator_smul,Finset.smul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [selectedRootRow_eq_half_columnNumber _
    (FramedShape.stem_degreeFourRows n (hrow τ hτ))
    (FramedShape.stem_regularColumns n (hcol τ hτ))]
  simp only [smul_smul,mul_smul_comm]
  rw [mul_comm (H τ) (1/2 : ℝ)]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_constraint_ward` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
  MPForcedRecurrence HorizontalMPEvolution
variable {d m : ℕ}

/-- The whole two-endpoint number adjoint. Its input is the complete
receiver/test product, so its derivatives include both factors. -/
noncomputable def singleConstraintFullTest (r : Fin m) (i j : Fin d)
    (Q : SamplePoly d m) : SamplePoly d m :=
  MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*Q+
    (1/2 : ℝ) • (MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*
      (columnNumberOperator i Q+columnNumberOperator j Q))-
    (d : ℝ)⁻¹ • (MvPolynomial.X (r,j)*MvPolynomial.pderiv (r,i) Q+
      MvPolynomial.X (r,i)*MvPolynomial.pderiv (r,j) Q)

/-- Both original selected root sums, on the same signed proper stem,
match the number adjoint with its exact single constant mode. -/
theorem expectation_selectedRootRow_stem_pair_full_test
    (H : FramedCombination) (hrow : ∀τ∈H.support,τ.DegreeFourRows)
    (hcol : ∀τ∈H.support,τ.RegularColumns) (n : ℕ)
    (r : Fin m) (i j : Fin d) (hij : i≠j) (Q : SamplePoly d m) :
    expectation d m ((selectedRootRow r i j i (stemSourcePolynomial H n)+
      selectedRootRow r i j j (stemSourcePolynomial H n))*Q)=
      expectation d m (freshConstraintStemPolynomial H n r*singleConstraintFullTest r i j Q) := by
  rw [selectedRootRow_stem_eq_half_columnNumber H hrow hcol n r i j i,
    selectedRootRow_stem_eq_half_columnNumber H hrow hcol n r i j j,
    ←mul_add,←smul_add]
  exact expectation_half_pair_source_number_lifted_test r i j hij _ Q

/-- The original input offdiagonal guard is retained before summing rows. -/
theorem expectation_selectedCollision_stem_pair_full_test
    (H : FramedCombination) (hrow : ∀τ∈H.support,τ.DegreeFourRows)
    (hcol : ∀τ∈H.support,τ.RegularColumns) (n : ℕ)
    (i j : Fin d) (Q : SamplePoly d m) :
    expectation d m ((selectedCollisionPolynomial Prod.fst (stemSourcePolynomial H n) i j+
      selectedCollisionPolynomial Prod.snd (stemSourcePolynomial H n) i j)*Q)=
      if i=j then 0 else ∑r : Fin m,expectation d m
        (freshConstraintStemPolynomial H n r*singleConstraintFullTest r i j Q) := by
  change expectation d m (((if i=j then 0 else ∑r : Fin m,
      selectedRootRow r i j i (stemSourcePolynomial H n))+
    (if i=j then 0 else ∑r : Fin m,selectedRootRow r i j j (stemSourcePolynomial H n)))*Q)=_
  by_cases hij : i=j
  · simp only [ite_eq_left hij,zero_add,zero_mul,map_zero]
  · rw [ite_eq_right hij,ite_eq_right hij,ite_eq_right hij,←Finset.sum_add_distrib]
    simp only [Finset.sum_mul,map_sum,
      expectation_selectedRootRow_stem_pair_full_test H hrow hcol n _ i j hij]

/-- A literal actual receiver applied to the principal signed stem. The
receiver, its constant mode and every derivative of the full moment test
remain inside the exact adjoint. -/
noncomputable def principalSingleStemReceiverWard (H : FramedCombination)
    (n : ℕ) (p : ℝ[X]) (ij : Fin d×Fin d) (Q : SamplePoly d m) : ℝ :=
  ∑ab : Fin d×Fin d,if ab.1=ab.2 then 0 else ∑r : Fin m,expectation d m
    (freshConstraintStemPolynomial H n r*singleConstraintFullTest r ab.1 ab.2
      (actualConstraintReceiverPolynomial p ij ab*Q))

theorem expectation_actual_principal_stem_receiver_pair
    (H : FramedCombination) (hrow : ∀τ∈H.support,τ.DegreeFourRows)
    (hcol : ∀τ∈H.support,τ.RegularColumns) (n : ℕ)
    (p : ℝ[X]) (ij : Fin d×Fin d) (Q : SamplePoly d m) :
    expectation d m (aeval offdiagConstraintPoly p
      (selectedCollisionPolynomial Prod.fst (stemSourcePolynomial H n)+
        selectedCollisionPolynomial Prod.snd (stemSourcePolynomial H n)) ij.1 ij.2*Q)=
      principalSingleStemReceiverWard H n p ij Q := by
  rw [offdiagConstraintPoly_aeval_eq_receivers]
  simp only [Finset.sum_mul,map_sum,principalSingleStemReceiverWard,Matrix.add_apply]
  apply Finset.sum_congr rfl
  intro ab _
  have he : (actualConstraintReceiverPolynomial p ij ab*
      (selectedCollisionPolynomial Prod.fst (stemSourcePolynomial H n) ab.1 ab.2+
        selectedCollisionPolynomial Prod.snd (stemSourcePolynomial H n) ab.1 ab.2))*Q=
      (selectedCollisionPolynomial Prod.fst (stemSourcePolynomial H n) ab.1 ab.2+
        selectedCollisionPolynomial Prod.snd (stemSourcePolynomial H n) ab.1 ab.2)*
          (actualConstraintReceiverPolynomial p ij ab*Q) := by ring
  rw [he,expectation_selectedCollision_stem_pair_full_test H hrow hcol]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_created_moment` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.SingleHitMoments
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
open UsedBoundaryMoments DoubleHitMoments RemainingScaffold.VerticalLong.SingleHitDefect
variable {d m : ℕ}

noncomputable def nativeSingleCoefficient (K : PolyMat (Fin m × Fin d) d)
    (r : Fin m) (a b u v : Fin d) : SamplePoly d m :=
  singleHitCoefficientField (fun ij : Fin d × Fin d => K ij.1 ij.2) (r,(a,(b,(u,v))))

theorem nativeSingleCoefficient_apply (K : PolyMat (Fin m × Fin d) d)
    (r : Fin m) (a b u v : Fin d) :
    nativeSingleCoefficient K r a b u v = singleMaskLinear r a (K u v) := by
  rw [nativeSingleCoefficient, singleHitCoefficientField_apply]
  rfl

theorem nativeSingleCoefficient_mem (D : ℕ) (hD : 1 ≤ D)
    (K : PolyMat (Fin m × Fin d) d) (hK : ∀a b, K a b ∈ chaosSubmodule d D)
    (r : Fin m) (a b u v : Fin d) : nativeSingleCoefficient K r a b u v ∈ chaosSubmodule d D := by
  change singleHitCoefficientField (fun ij : Fin d × Fin d => K ij.1 ij.2)
    (r,(a,(b,(u,v)))) ∈ chaosSubmodule d D
  exact singleHitCoefficientField_mem (d := d) (m := m) (B := Fin d × Fin d)
    D hD (fun ij : Fin d × Fin d => K ij.1 ij.2)
    (fun ij => hK ij.1 ij.2) (r,(a,(b,(u,v))))

theorem nativeSingleCoefficient_energy (K : PolyMat (Fin m × Fin d) d) :
    (∑r : Fin m, ∑a : Fin d, ∑b : Fin d, ∑u : Fin d, ∑v : Fin d,
      nativeSingleCoefficient K r a b u v^2) =
      hilbertEnergyPolynomial (singleHitCoefficientField (fun ij : Fin d × Fin d => K ij.1 ij.2)) := by
  simp only [hilbertEnergyPolynomial, Fintype.sum_prod_type, nativeSingleCoefficient]

noncomputable def singleFourthPolynomial (K : PolyMat (Fin m × Fin d) d) :
    PolyMat (Fin m × Fin d) d := fun a b => if a=b then 0 else
      divergencePolynomial d (sameRowFourthLastField (nativeSingleCoefficient K)) (a,b)

theorem singleFourthPolynomial_eq_masked (K : PolyMat (Fin m × Fin d) d) (a b : Fin d) :
    singleFourthPolynomial K a b = if a=b then 0 else
      divergencePolynomial d (sameRowFourthLastField (nativeSingleCoefficient K)) (a,b) := rfl

noncomputable def contactBranch (K : PolyMat (Fin m × Fin d) d) (k : Fin 4) :
    Fin d × Fin d → SamplePoly d m :=
  match k with
  | 0 => divergencePolynomial d (sameRowSecondLastField
      (fun r a b v => nativeSingleCoefficient K r a b a v) Prod.snd)
  | 1 => divergencePolynomial d (sameRowSecondLastField
      (fun r a b u => nativeSingleCoefficient K r a b u a) Prod.snd)
  | 2 => divergencePolynomial d (sameRowSecondLastField
      (fun r a b v => nativeSingleCoefficient K r a b b v) Prod.fst)
  | _ => divergencePolynomial d (sameRowSecondLastField
      (fun r a b u => nativeSingleCoefficient K r a b u b) Prod.fst)

noncomputable def singleSecondPolynomial (K : PolyMat (Fin m × Fin d) d) :
    PolyMat (Fin m × Fin d) d := fun a b => if a=b then 0 else
      (d : ℝ)⁻¹ • (∑k : Fin 4, contactBranch K k (a,b))

noncomputable def singleCreatedPolynomial (K : PolyMat (Fin m × Fin d) d) :
    PolyMat (Fin m × Fin d) d := singleFourthPolynomial K + singleSecondPolynomial K

theorem singleSecondPolynomial_eq_branches (K : PolyMat (Fin m × Fin d) d) (a b : Fin d) :
    singleSecondPolynomial K a b = if a=b then 0 else
      (d : ℝ)⁻¹ • (∑k : Fin 4, contactBranch K k (a,b)) := rfl

theorem contactBranch_moment_le (D : ℕ) (hD : 1 ≤ D)
    (K : PolyMat (Fin m × Fin d) d) (hK : ∀a b, K a b ∈ chaosSubmodule d D)
    (q : ℕ) (k : Fin 4) :
    expectation d m (hilbertEnergyPolynomial (contactBranch K k)^q) ≤
      (64*(q : ℝ)^2*(D+2 : ℝ)^2/(d : ℝ)^2)^q *
        expectation d m ((∑r : Fin m, ∑a : Fin d, ∑b : Fin d,
          ∑u : Fin d, ∑v : Fin d, nativeSingleCoefficient K r a b u v^2)^q) := by
  have hF := nativeSingleCoefficient_mem D hD K hK
  fin_cases k
  · exact sameRowContactFirstCreation_moment_le D (nativeSingleCoefficient K) hF Prod.fst Prod.snd q
  · exact sameRowContactSecondCreation_moment_le D (nativeSingleCoefficient K) hF Prod.fst Prod.snd q
  · exact sameRowContactFirstCreation_moment_le D (nativeSingleCoefficient K) hF Prod.snd Prod.fst q
  · exact sameRowContactSecondCreation_moment_le D (nativeSingleCoefficient K) hF Prod.snd Prod.fst q

noncomputable def singleHitMomentNumerator (D : ℕ) : ℝ :=
  (2 : ℝ)^40*(D+4 : ℝ)^4*freshRowMomentConstant D*columnOccupancyMomentConstant D

theorem contactSum_moment_sixteen_le (D : ℕ) (hD : 1 ≤ D)
    (K : PolyMat (Fin m × Fin d) d) (hK : ∀a b, K a b ∈ chaosSubmodule d D) :
    expectation d m (hilbertEnergyPolynomial (fun ij => ∑k : Fin 4, contactBranch K k ij)^16) ≤
      (16*(64*(16 : ℝ)^2*(D+2 : ℝ)^2/(d : ℝ)^2))^16 *
        expectation d m ((∑r : Fin m, ∑a : Fin d, ∑b : Fin d,
          ∑u : Fin d, ∑v : Fin d, nativeSingleCoefficient K r a b u v^2)^16) := by
  have hp : expectation d m
      (hilbertEnergyPolynomial (fun ij => ∑k : Fin 4, contactBranch K k ij)^16) ≤
      expectation d m ((4^31 : ℝ) •
        ∑k : Fin 4, hilbertEnergyPolynomial (contactBranch K k)^16) := by
    apply integral_mono (integrable_eval _) (integrable_eval _)
    intro v
    simpa only [hilbertEnergyPolynomial, map_pow, map_sum, MvPolynomial.smul_eval,
      Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using
      finite_hilbert_sum_sixteen_le (Finset.univ : Finset (Fin 4))
        (fun k ij => MvPolynomial.eval (fun rc => v rc.1 rc.2) (contactBranch K k ij))
  simp only [map_smul, map_sum, smul_eq_mul] at hp
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
    (fun k _ => contactBranch_moment_le D hD K hK 16 k)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hs
  apply (hp.trans (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (4 : ℝ)^31))).trans_eq
  rw [mul_pow]
  ring

/-- The actual one-Pi tensor has the same d^-4 creation-energy gain,
before paying its m*d fresh-row/free-output coefficient repetition. -/
theorem singleCreatedPolynomial_moment_sixteen_le (hd : 0 < d)
    (D : ℕ) (hD : 1 ≤ D) (K : PolyMat (Fin m × Fin d) d)
    (hK : ∀a b, K a b ∈ chaosSubmodule d D) :
    expectation d m (hilbertEnergyPolynomial
      (fun ij : Fin d × Fin d => singleCreatedPolynomial K ij.1 ij.2)^16) ≤
      ((m : ℝ)*(d : ℝ)*singleHitMomentNumerator D/(d : ℝ)^4)^16 *
        expectation d m (hilbertEnergyPolynomial (fun ij : Fin d × Fin d => K ij.1 ij.2)^16) := by
  let E := expectation d m ((∑r : Fin m, ∑a : Fin d, ∑b : Fin d,
    ∑u : Fin d, ∑v : Fin d, nativeSingleCoefficient K r a b u v^2)^16)
  let C : ℝ := (2 : ℝ)^38*(D+4 : ℝ)^4/(d : ℝ)^4
  have hE : 0 ≤ E := by
    apply expectation_nonneg
    intro v
    simp only [map_pow, map_sum]
    positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hF := nativeSingleCoefficient_mem D hD K hK
  have h4raw := sameRowFourthCreation_moment_le D (nativeSingleCoefficient K) hF 16
  have hc4 : 4096*(16 : ℝ)^4*(D+4 : ℝ)^4/(d : ℝ)^4 ≤ C := by
    dsimp [C]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    norm_num
  have h4 : expectation d m (hilbertEnergyPolynomial
      (fun ij : Fin d × Fin d => singleFourthPolynomial K ij.1 ij.2)^16) ≤ C^16*E := by
    have heq : (fun ij : Fin d × Fin d => singleFourthPolynomial K ij.1 ij.2) =
        fun ij => if ij.1=ij.2 then 0 else
          divergencePolynomial d (sameRowFourthLastField (nativeSingleCoefficient K)) ij :=
      funext (fun ij => singleFourthPolynomial_eq_masked K ij.1 ij.2)
    rw [heq]
    apply (hs_offdiag_moment_le _ 16).trans
    apply h4raw.trans
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc4 16) hE
  have h2raw := contactSum_moment_sixteen_le D hD K hK
  have hDc : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hDp : (D+2 : ℝ)^2 ≤ (D+4 : ℝ)^4 := by
    have hb : (D+2 : ℝ) ≤ (D+4 : ℝ)^2 := by nlinarith [sq_nonneg (D : ℝ)]
    have hh := pow_le_pow_left₀ (by positivity) hb 2
    simpa only [← pow_mul, show (2 : ℕ)*2=4 by omega] using hh
  have hc2 : ((d : ℝ)⁻¹)^2*(16*(64*(16 : ℝ)^2*(D+2 : ℝ)^2/(d : ℝ)^2)) ≤ C := by
    have hp : (262144 : ℝ)*(D+2 : ℝ)^2 ≤ (2 : ℝ)^38*(D+4 : ℝ)^4 := by
      calc
        _ ≤ (262144 : ℝ)*(D+4 : ℝ)^4 := mul_le_mul_of_nonneg_left hDp (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    calc
      _ = (262144 : ℝ)*(D+2 : ℝ)^2/(d : ℝ)^4 := by ring
      _ ≤ C := div_le_div_of_nonneg_right hp (by positivity)
  have h2 : expectation d m (hilbertEnergyPolynomial
      (fun ij : Fin d × Fin d => singleSecondPolynomial K ij.1 ij.2)^16) ≤ C^16*E := by
    have heq : (fun ij : Fin d × Fin d => singleSecondPolynomial K ij.1 ij.2) =
        fun ij => if ij.1=ij.2 then 0 else
          (d : ℝ)⁻¹ • (∑k : Fin 4, contactBranch K k ij) :=
      funext (fun ij => singleSecondPolynomial_eq_branches K ij.1 ij.2)
    rw [heq]
    apply (hs_offdiag_moment_le _ 16).trans
    rw [expectation_hs_smul]
    have hh := mul_le_mul_of_nonneg_left h2raw (by positivity : 0 ≤ (((d : ℝ)⁻¹)^2)^16)
    apply hh.trans
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc2 16) hE
  have hsum := hs_add_sixteen_le
    (fun ij : Fin d × Fin d => singleFourthPolynomial K ij.1 ij.2)
    (fun ij : Fin d × Fin d => singleSecondPolynomial K ij.1 ij.2)
  change expectation d m (hilbertEnergyPolynomial
    (fun ij : Fin d × Fin d => singleCreatedPolynomial K ij.1 ij.2)^16) ≤ _ at hsum
  have hsum' : expectation d m (hilbertEnergyPolynomial
      (fun ij : Fin d × Fin d => singleCreatedPolynomial K ij.1 ij.2)^16) ≤ (4*C)^16*E := by
    apply (hsum.trans (mul_le_mul_of_nonneg_left (add_le_add h4 h2)
      (by positivity : 0 ≤ (2 : ℝ)^31))).trans_eq
    rw [mul_pow]
    ring
  have hcoeff := singleHitCoefficientField_moment_sixteen_le hd D hD
    (fun ij : Fin d × Fin d => K ij.1 ij.2) (fun ij => hK ij.1 ij.2)
  rw [← nativeSingleCoefficient_energy] at hcoeff
  apply (hsum'.trans (mul_le_mul_of_nonneg_left hcoeff (pow_nonneg (by positivity) 16))).trans_eq
  rw [← mul_assoc, ← mul_pow]
  congr 2
  dsimp [C, singleHitMomentNumerator]
  ring

end EllipsoidFitting.Graph.SingleHitMoments

end

/-! ## `long_single_fresh_initial` -/

section

open Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
  VerticalLongNormalOccupied
variable {d m : ℕ}

noncomputable def freshClosedRow (r : Fin m)
    (K : PolyMat (Fin m×Fin d) d) : SamplePoly d m :=
  sourceConstraintRow r (K-(1/4 : ℝ) • rowNumberPolyMatrix r K)

/-- Row freshness is resolved before taking any moments. The source
trace and its entire derivative contraction are retained. -/
theorem freshClosedRow_eq_radial_and_source_derivative (r : Fin m)
    (K : PolyMat (Fin m×Fin d) d) :
    freshClosedRow r K=(3/2 : ℝ) • sourceConstraintRow r K-
      (1/4 : ℝ) • rowNumberOperator r (sourceConstraintRow r K)-
      ((d : ℝ)⁻¹/2) • K.trace-
      ((d : ℝ)⁻¹/2) • sourceSingleDerivativeRow r K := by
  have h:=rowNumberOperator_sourceConstraintRow_self r K
  unfold freshClosedRow
  rw [map_sub,map_smul]
  linear_combination (norm:=module) (1/4 : ℝ) • h

theorem freshClosedRow_source (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (r : Fin m) : freshClosedRow r (τ.toShape.matrixPolynomial d m)=freshConstraintPolynomial τ r := by
  have hsource :=source_matrixPolynomial_eq_label_singles (d:=d) (m:=m) τ
  unfold freshClosedRow
  rw [hsource,map_sum]
  simp only [map_sum,Finset.smul_sum,←Finset.sum_sub_distrib,map_sub,
    rowNumberPolyMatrix_single,map_smul]
  simp only [freshConstraintPolynomial]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  rw [rowNumberOperator_sourceLabel_degreeFour r τ hrow s c]
  by_cases hr : r ∈ Set.range s
  · rw [ite_eq_left hr]
    rw [ite_eq_right (not_not.mpr hr)]
    simp only [sourceConstraintRow_single,mul_smul_comm,smul_mul_assoc]
    module
  · simp only [ite_eq_right hr,zero_smul,Matrix.single_zero,map_zero,smul_zero,sub_zero,ite_eq_left hr]
    simp only [sourceConstraintRow_single]
    ring

noncomputable def freshUnrestrictedPolynomial (K : PolyMat (Fin m×Fin d) d) :
    PolyMat (Fin m×Fin d) d := fun i j=>if i=j then 0 else
      ∑r : Fin m,MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*freshClosedRow r K

noncomputable def radialConstraintLiftPolynomial (K : PolyMat (Fin m×Fin d) d) :
    PolyMat (Fin m×Fin d) d := fun i j=>if i=j then 0 else
      ∑r : Fin m,MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*
        rowNumberOperator r (sourceConstraintRow r K)

/-- The actual common derivative initial appears with coefficient one
half when fresh rows are removed from the unrestricted source constraint.
The full radial-number term is explicit. -/
theorem freshUnrestrictedPolynomial_framed_eq_initial_and_radial
    (H : FramedCombination) (hH : H∈horizontalSpace) :
    freshUnrestrictedPolynomial (framedPolynomial d m H)=
      (3/2 : ℝ) • offdiagConstraintPoly (framedPolynomial d m H)-
      (1/4 : ℝ) • radialConstraintLiftPolynomial (framedPolynomial d m H)+
      (1/2 : ℝ) • initialDerivativeMatrixPolynomial H := by
  have htrace : (framedPolynomial d m H).trace=0 := by
    simp only [framedPolynomial,Finsupp.linearCombination_apply,Finsupp.sum,Matrix.trace_sum,Matrix.trace_smul]
    apply Finset.sum_eq_zero
    intro τ _
    have hz : (τ.toShape.matrixPolynomial d m).trace=0 := by
      rw [source_matrixPolynomial_eq_label_singles]
      simp only [Matrix.trace_sum]
      apply Finset.sum_eq_zero
      intro s _
      apply Finset.sum_eq_zero
      intro c _
      exact Matrix.trace_single_eq_of_ne (c 0) (c 1) (sourceLabelPolynomial τ s c)
        (c.injective.ne (by norm_num))
    rw [hz,smul_zero]
  apply Matrix.ext
  intro i j
  change (if i=j then 0 else ∑r : Fin m,
      MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*freshClosedRow r (framedPolynomial d m H))=
    (3/2 : ℝ) • (if i=j then 0 else ∑r : Fin m,
      MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*sourceConstraintRow r (framedPolynomial d m H))-
    (1/4 : ℝ) • (if i=j then 0 else ∑r : Fin m,
      MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*rowNumberOperator r (sourceConstraintRow r (framedPolynomial d m H)))+
    (1/2 : ℝ) • (if i=j then 0 else -∑r : Fin m,
      MvPolynomial.X (r,i)*MvPolynomial.X (r,j)*initialDerivativeBranchPolynomial H r)
  by_cases hij : i=j
  · simp only [ite_eq_left hij,smul_zero,sub_zero,add_zero]
  · simp only [ite_eq_right hij,Finset.smul_sum,smul_neg,←Finset.sum_neg_distrib,
      ←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [freshClosedRow_eq_radial_and_source_derivative,htrace,smul_zero,sub_zero]
    have hz:=horizontalSource_mixed_boundary_hessian_zero H hH (d:=d) (m:=m) r
    simp only [initialDerivativeBranchPolynomial,hz,smul_zero,sub_zero,
      mul_sub,mul_smul_comm,smul_smul]
    module

/-- Evaluation retains the exact actual sourceDerivativeInitial field.
Only the row-fresh source has been rewritten; the radial term is present. -/
theorem freshUnrestrictedPolynomial_eval_framed_eq_initial_and_radial
    (H : FramedCombination) (hH : H∈horizontalSpace) (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc=>v rc.1 rc.2) (freshUnrestrictedPolynomial (framedPolynomial d m H))=
      (3/2 : ℝ) • WrapTelescope.offdiagLiftConstraint v (evaluateFramed v H)-
      (1/4 : ℝ) • evalPolyMatrix (fun rc=>v rc.1 rc.2)
        (radialConstraintLiftPolynomial (framedPolynomial d m H))+
      (1/2 : ℝ) • sourceDerivativeInitial H v := by
  have he : evalPolyMatrix (fun rc=>v rc.1 rc.2) (framedPolynomial d m H)=evaluateFramed v H := by
    apply Matrix.ext
    intro i j
    exact framedPolynomial_eval H v i j
  rw [freshUnrestrictedPolynomial_framed_eq_initial_and_radial H hH]
  simp only [map_add,map_sub,map_smul,offdiagConstraintPoly_eval,he,
    initialDerivativeMatrixPolynomial_eval H hH]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end

/-! ## `long_single_normal` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy MPInsertion.GaussianIBP
  GaussianMehler GaussianCreationMoment DoubleHit SingleHitMoments
variable {d m : ℕ}

/-- Whole-source four-creation row contraction. -/
noncomputable def oneFourthRow (r : Fin m) (i j : Fin d) :
    PolyMat (Fin m×Fin d) d →ₗ[ℝ] SamplePoly d m where
  toFun K := ∑u : Fin d, ∑v : Fin d,
    creationOperator d (r,i) (creationOperator d (r,j)
      (creationOperator d (r,u) (creationOperator d (r,v) (singleMaskLinear r i (K u v)))))
  map_add' K L := by
    simp only [Matrix.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' a K := by
    simp only [Matrix.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

/-- The four cross-contact contractions of that same whole-source tensor. -/
noncomputable def oneSecondRow (r : Fin m) (i j : Fin d) :
    PolyMat (Fin m×Fin d) d →ₗ[ℝ] SamplePoly d m where
  toFun K :=
    (∑v : Fin d, creationOperator d (r,j) (creationOperator d (r,v) (singleMaskLinear r i (K i v))))+
    (∑u : Fin d, creationOperator d (r,j) (creationOperator d (r,u) (singleMaskLinear r i (K u i))))+
    (∑v : Fin d, creationOperator d (r,i) (creationOperator d (r,v) (singleMaskLinear r i (K j v))))+
    (∑u : Fin d, creationOperator d (r,i) (creationOperator d (r,u) (singleMaskLinear r i (K u j))))
  map_add' K L := by
    simp only [Matrix.add_apply, map_add, Finset.sum_add_distrib]
    abel
  map_smul' a K := by
    simp only [Matrix.smul_apply, map_smul, smul_add, Finset.smul_sum, RingHom.id_apply]

theorem oneFourthRow_single (r : Fin m) (i j a b : Fin d) (P : SamplePoly d m) :
    oneFourthRow r i j (Matrix.single a b P) =
      creationOperator d (r,i) (creationOperator d (r,j)
        (creationOperator d (r,a) (creationOperator d (r,b) (singleMaskLinear r i P)))) := by
  simp only [oneFourthRow, LinearMap.coe_mk, AddHom.coe_mk, Matrix.single_apply,
    apply_ite, map_zero, ite_and]
  simp

private theorem oneSecondRow_single_rowSum (r : Fin m) (i k a b x : Fin d) (P : SamplePoly d m) :
    (∑v : Fin d, creationOperator d (r,k) (creationOperator d (r,v)
      (singleMaskLinear r i (if a = x ∧ b = v then P else 0)))) =
      if x = a then creationOperator d (r,k) (creationOperator d (r,b) (singleMaskLinear r i P))
      else 0 := by
  rw [Finset.sum_eq_single b (fun v _ hv => by rw [ite_eq_right (fun h => hv h.2.symm)]; simp)
    (by simp)]
  by_cases h : x = a
  · subst h
    simp
  · rw [ite_eq_right (fun h' => h h'.1.symm), ite_eq_right h]
    simp

private theorem oneSecondRow_single_colSum (r : Fin m) (i k a b x : Fin d) (P : SamplePoly d m) :
    (∑u : Fin d, creationOperator d (r,k) (creationOperator d (r,u)
      (singleMaskLinear r i (if a = u ∧ b = x then P else 0)))) =
      if x = b then creationOperator d (r,k) (creationOperator d (r,a) (singleMaskLinear r i P))
      else 0 := by
  rw [Finset.sum_eq_single a (fun u _ hu => by rw [ite_eq_right (fun h => hu h.1.symm)]; simp)
    (by simp)]
  by_cases h : x = b
  · subst h
    simp
  · rw [ite_eq_right (fun h' => h h'.2.symm), ite_eq_right h]
    simp

theorem oneSecondRow_single (r : Fin m) (i j a b : Fin d) (P : SamplePoly d m) :
    oneSecondRow r i j (Matrix.single a b P) =
      (if i = a then creationOperator d (r,j) (creationOperator d (r,b) (singleMaskLinear r i P)) else 0)+
      (if i = b then creationOperator d (r,j) (creationOperator d (r,a) (singleMaskLinear r i P)) else 0)+
      (if j = a then creationOperator d (r,i) (creationOperator d (r,b) (singleMaskLinear r i P)) else 0)+
      (if j = b then creationOperator d (r,i) (creationOperator d (r,a) (singleMaskLinear r i P)) else 0) := by
  simp only [oneSecondRow, LinearMap.coe_mk, AddHom.coe_mk, Matrix.single_apply]
  rw [oneSecondRow_single_rowSum, oneSecondRow_single_colSum, oneSecondRow_single_rowSum,
    oneSecondRow_single_colSum]

theorem oneFourthRow_source (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (r : Fin m) (i j : Fin d) :
    oneFourthRow r i j (τ.toShape.matrixPolynomial d m) =
      ∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
        if r ∉ Set.range s ∧ i ∈ Set.range c then
          fourthCreationLabel τ r s c i j else 0 := by
  rw [source_matrixPolynomial_eq_label_singles, map_sum]
  simp only [map_sum, oneFourthRow_single]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  rw [singleMaskLinear_sourceLabel τ hrow hcol]
  by_cases hg : r ∉ Set.range s ∧ i ∈ Set.range c
  · simp only [ite_eq_left hg]
    rfl
  · simp only [ite_eq_right hg, map_zero]

theorem oneSecondRow_source (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (r : Fin m) (i j : Fin d) :
    oneSecondRow r i j (τ.toShape.matrixPolynomial d m) =
      ∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
        if r ∉ Set.range s ∧ i ∈ Set.range c then
          secondCreationLabel τ r s c i j else 0 := by
  rw [source_matrixPolynomial_eq_label_singles, map_sum]
  simp only [map_sum, oneSecondRow_single]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  rw [singleMaskLinear_sourceLabel τ hrow hcol]
  by_cases hg : r ∉ Set.range s ∧ i ∈ Set.range c
  · simp only [ite_eq_left hg]
    rfl
  · simp only [ite_eq_right hg, map_zero, ite_self, add_zero]


theorem singleFourthPolynomial_eq_rows (K : PolyMat (Fin m×Fin d) d) (i j : Fin d) :
    singleFourthPolynomial K i j = if i=j then 0 else ∑r : Fin m, oneFourthRow r i j K := by
  simp only [singleFourthPolynomial, sameRowFourth_divergence, oneFourthRow,
    LinearMap.coe_mk, AddHom.coe_mk, nativeSingleCoefficient_apply, map_sum]

theorem singleSecondPolynomial_eq_rows (K : PolyMat (Fin m×Fin d) d) (i j : Fin d) :
    singleSecondPolynomial K i j = if i=j then 0 else
      (d : ℝ)⁻¹ • (∑r : Fin m, oneSecondRow r i j K) := by
  simp only [singleSecondPolynomial, Fin.sum_univ_four, SingleHitMoments.contactBranch,
    sameRowSecond_divergence, oneSecondRow, LinearMap.coe_mk, AddHom.coe_mk,
    nativeSingleCoefficient_apply, map_sum, Finset.sum_add_distrib]

noncomputable def oneCreatedFull (i j : Fin d) :
    PolyMat (Fin m×Fin d) d →ₗ[ℝ] SamplePoly d m :=
  (if i=j then 0 else ∑r : Fin m, oneFourthRow r i j)+
    (d : ℝ)⁻¹ • (if i=j then 0 else ∑r : Fin m, oneSecondRow r i j)

theorem singleCreatedPolynomial_eq_full (K : PolyMat (Fin m×Fin d) d) (i j : Fin d) :
    singleCreatedPolynomial K i j = oneCreatedFull i j K := by
  simp only [singleCreatedPolynomial, Matrix.add_apply, singleFourthPolynomial_eq_rows,
    singleSecondPolynomial_eq_rows, oneCreatedFull, LinearMap.add_apply, LinearMap.smul_apply]
  by_cases hij : i=j <;>
    simp only [hij, ite_true, ite_false, LinearMap.zero_apply, LinearMap.sum_apply, smul_zero]

theorem singleCreatedPolynomial_source_expand (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (i j : Fin d) :
    singleCreatedPolynomial (τ.toShape.matrixPolynomial d m) i j = if i=j then 0 else
      ∑r : Fin m, ∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
        if r ∉ Set.range s ∧ i ∈ Set.range c then
          fourthCreationLabel τ r s c i j+(d : ℝ)⁻¹ • secondCreationLabel τ r s c i j else 0 := by
  simp only [singleCreatedPolynomial, Matrix.add_apply, singleFourthPolynomial_eq_rows,
    singleSecondPolynomial_eq_rows]
  by_cases hij : i=j
  · simp only [ite_eq_left hij, add_zero]
  · simp only [ite_eq_right hij, oneFourthRow_source τ hrow hcol,
      oneSecondRow_source τ hrow hcol, Finset.smul_sum, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    split_ifs <;> module

noncomputable def oneZeroSource (τ : FramedShape) (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i=j then 0 else
    ∑r : Fin m, ∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
      if r ∉ Set.range s ∧ i ∈ Set.range c then
        ((d : ℝ)⁻¹)^2*zeroWickContacts i j (c τ.toShape.left) (c τ.toShape.right)*
          τ.toShape.labelingWeight v s c else 0

/-- A zero-creation matching forces both original boundary columns, so
the second output occupancy mask is redundant in the one-hit zero branch. -/
theorem oneZeroSource_eq_doubleZeroSource (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    oneZeroSource τ v = zeroSource τ v := by
  apply Matrix.ext
  intro i j
  by_cases hij : i=j
  · simp only [oneZeroSource, zeroSource, ite_eq_left hij]
  · simp only [oneZeroSource, zeroSource, ite_eq_right hij]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    rw [zeroWickContacts_eq_match τ c i j hij]
    by_cases hc : FreshBoundaryPairContractions.boundaryPairMatch τ c i j
    · obtain ⟨hi,hj⟩ := CompressedLiftGram.CompensatedHeadPath.CollisionHead.boundaryPairMatch_has_coordinates τ c i j hc
      by_cases hr : r ∉ Set.range s
      · have h₁ : r ∉ Set.range s ∧ i ∈ Set.range c := ⟨hr,hi⟩
        have h₂ : r ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c := ⟨hr,hi,hj⟩
        rw [ite_eq_left h₁, ite_eq_left h₂]
      · rw [ite_eq_right (fun hg => hr hg.1), ite_eq_right (fun hg => hr hg.1)]
    · simp only [ite_eq_right hc, mul_zero, zero_mul, ite_self]

theorem oneZeroSource_eq_boundaryPairLeadingMatrix (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    oneZeroSource τ v = boundaryPairLeadingMatrix τ v :=
  (oneZeroSource_eq_doubleZeroSource τ v).trans (zeroSource_eq_boundaryPairLeadingMatrix τ v)

/-- The actual native one-hit source is its genuine two/four creation
field plus exactly the same finite zero-creation boundary counterterm. -/
theorem singleCreatedPolynomial_source_eval (τ : FramedShape) (hrow : τ.DegreeFourRows)
    (hcol : τ.RegularColumns) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    MvPolynomial.eval (fun rc => v rc.1 rc.2)
      (singleCreatedPolynomial (τ.toShape.matrixPolynomial d m) i j) =
        (freshSingleACollision τ v-boundaryPairLeadingMatrix τ v) i j := by
  rw [←oneZeroSource_eq_boundaryPairLeadingMatrix]
  rw [singleCreatedPolynomial_source_expand τ hrow hcol]
  by_cases hij : i=j
  · simp only [freshSingleACollision, oneZeroSource, Matrix.sub_apply, ite_eq_left hij, map_zero, sub_zero]
  · simp only [ite_eq_right hij, map_sum, freshSingleACollision, oneZeroSource,
      Matrix.sub_apply, ←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    by_cases hg : r ∉ Set.range s ∧ i ∈ Set.range c
    · rw [ite_eq_left hg, ite_eq_left hg, ite_eq_left hg]
      rw [map_add, MvPolynomial.smul_eval, fourthCreationLabel_eval τ r s c i j hg.1 v,
        secondCreationLabel_eval τ r s c i j hg.1 v]
      simp only [WrapProductBridge.interaction]
      rw [quartic_eq_fourth_second_zero ((d : ℝ)⁻¹) (v r) i j
        (c τ.toShape.left) (c τ.toShape.right) hij (CompressedLiftGram.CompensatedHeadPath.CollisionHead.boundary_coordinates_ne τ c)]
      ring
    · simp only [ite_eq_right hg, map_zero, sub_zero]

/-- Whole original signed source recombination occurs before moments. -/
theorem singleCreatedPolynomial_framed_eval (H : FramedCombination)
    (hrow : ∀τ∈H.support, τ.DegreeFourRows) (hcol : ∀τ∈H.support, τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) :
    evalPolyMatrix (fun rc => v rc.1 rc.2) (singleCreatedPolynomial (framedPolynomial d m H)) =
      ∑τ∈H.support, H τ • (freshSingleACollision τ v-boundaryPairLeadingMatrix τ v) := by
  apply Matrix.ext
  intro i j
  simp only [evalPolyMatrix_apply, singleCreatedPolynomial_eq_full]
  have he : oneCreatedFull i j (framedPolynomial d m H) =
      ∑τ∈H.support, H τ • oneCreatedFull i j (τ.toShape.matrixPolynomial d m) := by
    simp only [framedPolynomial, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  rw [he]
  simp only [map_sum, MvPolynomial.smul_eval, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [←singleCreatedPolynomial_eq_full, singleCreatedPolynomial_source_eval τ (hrow τ hτ) (hcol τ hτ)]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.SingleHitDefect

end
