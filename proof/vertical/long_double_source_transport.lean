import proof.vertical.long
import proof.vertical.long_double
import proof.vertical.long_double_decomposition
import graph.vertical.used.boundary_words
import graph.vertical.signed_normal_occupied_high_moment
import graph.vertical.used.boundary_source_transport

/-!
# Long double source transport

This module collects the following parts, each in its own section:

- `long_double_centered_moment`
- `long_double_response`
- `long_double_slice_influence`
- `long_double_source_transport`
-/

/-! ## `long_double_centered_moment` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.DoubleHitMoments
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment MPInsertion.GaussianIBP
open UsedBoundaryMoments RemainingScaffold.VerticalLong.DoubleHit
variable {d m : ℕ}

noncomputable def nativeDoubleCoefficient (K : PolyMat (Fin m × Fin d) d)
    (r : Fin m) (a b u v : Fin d) : SamplePoly d m :=
  doubleHitCoefficientField (fun ij : Fin d × Fin d => K ij.1 ij.2) (r,(a,(b,(u,v))))

theorem nativeDoubleCoefficient_apply (K : PolyMat (Fin m × Fin d) d)
    (r : Fin m) (a b u v : Fin d) :
    nativeDoubleCoefficient K r a b u v = doubleMaskLinear r a b (K u v) := by
  rw [nativeDoubleCoefficient, doubleHitCoefficientField_apply]
  rfl

theorem nativeDoubleCoefficient_mem (D : ℕ) (hD : 1 ≤ D)
    (K : PolyMat (Fin m × Fin d) d) (hK : ∀a b, K a b ∈ chaosSubmodule d D)
    (r : Fin m) (a b u v : Fin d) : nativeDoubleCoefficient K r a b u v ∈ chaosSubmodule d D := by
  change doubleHitCoefficientField (fun ij : Fin d × Fin d => K ij.1 ij.2)
    (r,(a,(b,(u,v)))) ∈ chaosSubmodule d D
  exact doubleHitCoefficientField_mem (d := d) (m := m) (B := Fin d × Fin d)
    D hD (fun ij : Fin d × Fin d => K ij.1 ij.2)
    (fun ij => hK ij.1 ij.2) (r,(a,(b,(u,v))))

theorem nativeDoubleCoefficient_energy (K : PolyMat (Fin m × Fin d) d) :
    (∑r : Fin m, ∑a : Fin d, ∑b : Fin d, ∑u : Fin d, ∑v : Fin d,
      nativeDoubleCoefficient K r a b u v^2) =
      hilbertEnergyPolynomial (doubleHitCoefficientField (fun ij : Fin d × Fin d => K ij.1 ij.2)) := by
  simp only [hilbertEnergyPolynomial, Fintype.sum_prod_type, nativeDoubleCoefficient]

theorem hs_offdiag_moment_le (P : Fin d × Fin d → SamplePoly d m) (q : ℕ) :
    expectation d m (hilbertEnergyPolynomial (fun ij => if ij.1=ij.2 then 0 else P ij)^q) ≤
      expectation d m (hilbertEnergyPolynomial P^q) := by
  apply integral_mono (integrable_eval _) (integrable_eval _)
  intro v
  simp only [map_pow, hilbertEnergyPolynomial, map_sum]
  apply pow_le_pow_left₀ (by positivity)
  apply Finset.sum_le_sum
  intro ij _
  by_cases hij : ij.1=ij.2
  · simp only [ite_eq_left hij, map_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _
  · simp only [ite_eq_right hij, le_refl]

theorem fourthFieldPolynomial_eq_masked (K : PolyMat (Fin m × Fin d) d) (a b : Fin d) :
    fourthFieldPolynomial K a b = if a=b then 0 else
      divergencePolynomial d (sameRowFourthLastField (nativeDoubleCoefficient K)) (a,b) := by
  by_cases hab : a=b
  · simp only [fourthFieldPolynomial, fourthFull, ite_eq_left hab, LinearMap.zero_apply]
  · simp only [fourthFieldPolynomial, fourthFull, ite_eq_right hab, LinearMap.sum_apply,
      sameRowFourth_divergence, fourthRow, LinearMap.coe_mk, AddHom.coe_mk,
      nativeDoubleCoefficient_apply, map_sum]

noncomputable def contactBranch (K : PolyMat (Fin m × Fin d) d) (k : Fin 4) :
    Fin d × Fin d → SamplePoly d m :=
  match k with
  | 0 => divergencePolynomial d (sameRowSecondLastField
      (fun r a b v => nativeDoubleCoefficient K r a b a v) Prod.snd)
  | 1 => divergencePolynomial d (sameRowSecondLastField
      (fun r a b u => nativeDoubleCoefficient K r a b u a) Prod.snd)
  | 2 => divergencePolynomial d (sameRowSecondLastField
      (fun r a b v => nativeDoubleCoefficient K r a b b v) Prod.fst)
  | _ => divergencePolynomial d (sameRowSecondLastField
      (fun r a b u => nativeDoubleCoefficient K r a b u b) Prod.fst)

theorem secondFieldPolynomial_eq_branches (K : PolyMat (Fin m × Fin d) d) (a b : Fin d) :
    secondFieldPolynomial K a b = if a=b then 0 else
      (d : ℝ)⁻¹ • (∑k : Fin 4, contactBranch K k (a,b)) := by
  by_cases hab : a=b
  · simp only [secondFieldPolynomial, secondFull, ite_eq_left hab,
      LinearMap.zero_apply, smul_zero]
  · simp only [secondFieldPolynomial, secondFull, ite_eq_right hab,
      LinearMap.smul_apply, LinearMap.sum_apply, Fin.sum_univ_four,
      contactBranch, sameRowSecond_divergence, secondRow, LinearMap.coe_mk,
      AddHom.coe_mk, nativeDoubleCoefficient_apply, map_sum, Finset.sum_add_distrib]

theorem contactBranch_moment_le (D : ℕ) (hD : 1 ≤ D)
    (K : PolyMat (Fin m × Fin d) d) (hK : ∀a b, K a b ∈ chaosSubmodule d D)
    (q : ℕ) (k : Fin 4) :
    expectation d m (hilbertEnergyPolynomial (contactBranch K k)^q) ≤
      (64*(q : ℝ)^2*(D+2 : ℝ)^2/(d : ℝ)^2)^q *
        expectation d m ((∑r : Fin m, ∑a : Fin d, ∑b : Fin d,
          ∑u : Fin d, ∑v : Fin d, nativeDoubleCoefficient K r a b u v^2)^q) := by
  have hF := nativeDoubleCoefficient_mem D hD K hK
  fin_cases k
  · exact sameRowContactFirstCreation_moment_le D (nativeDoubleCoefficient K) hF Prod.fst Prod.snd q
  · exact sameRowContactSecondCreation_moment_le D (nativeDoubleCoefficient K) hF Prod.fst Prod.snd q
  · exact sameRowContactFirstCreation_moment_le D (nativeDoubleCoefficient K) hF Prod.snd Prod.fst q
  · exact sameRowContactSecondCreation_moment_le D (nativeDoubleCoefficient K) hF Prod.snd Prod.fst q

noncomputable def doubleHitMomentNumerator (D : ℕ) : ℝ :=
  (2 : ℝ)^40*(D+4 : ℝ)^4*freshRowMomentConstant D*(columnOccupancyMomentConstant D)^2

theorem contactSum_moment_sixteen_le (D : ℕ) (hD : 1 ≤ D)
    (K : PolyMat (Fin m × Fin d) d) (hK : ∀a b, K a b ∈ chaosSubmodule d D) :
    expectation d m (hilbertEnergyPolynomial (fun ij => ∑k : Fin 4, contactBranch K k ij)^16) ≤
      (16*(64*(16 : ℝ)^2*(D+2 : ℝ)^2/(d : ℝ)^2))^16 *
        expectation d m ((∑r : Fin m, ∑a : Fin d, ∑b : Fin d,
          ∑u : Fin d, ∑v : Fin d, nativeDoubleCoefficient K r a b u v^2)^16) := by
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

/-- Both genuine Wick sectors of the whole signed source have a d^-4
creation-energy gain before the single fresh-row factor is paid. -/
theorem centeredFieldPolynomial_moment_sixteen_le (hd : 0 < d)
    (D : ℕ) (hD : 1 ≤ D) (K : PolyMat (Fin m × Fin d) d)
    (hK : ∀a b, K a b ∈ chaosSubmodule d D) :
    expectation d m (hilbertEnergyPolynomial
      (fun ij : Fin d × Fin d => centeredFieldPolynomial K ij.1 ij.2)^16) ≤
      ((m : ℝ)*doubleHitMomentNumerator D/(d : ℝ)^4)^16 *
        expectation d m (hilbertEnergyPolynomial (fun ij : Fin d × Fin d => K ij.1 ij.2)^16) := by
  let E := expectation d m ((∑r : Fin m, ∑a : Fin d, ∑b : Fin d,
    ∑u : Fin d, ∑v : Fin d, nativeDoubleCoefficient K r a b u v^2)^16)
  let C : ℝ := (2 : ℝ)^38*(D+4 : ℝ)^4/(d : ℝ)^4
  have hE : 0 ≤ E := by
    apply expectation_nonneg
    intro v
    simp only [map_pow, map_sum]
    positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hF := nativeDoubleCoefficient_mem D hD K hK
  have h4raw := sameRowFourthCreation_moment_le D (nativeDoubleCoefficient K) hF 16
  have hc4 : 4096*(16 : ℝ)^4*(D+4 : ℝ)^4/(d : ℝ)^4 ≤ C := by
    dsimp [C]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    norm_num
  have h4 : expectation d m (hilbertEnergyPolynomial
      (fun ij : Fin d × Fin d => fourthFieldPolynomial K ij.1 ij.2)^16) ≤ C^16*E := by
    have heq : (fun ij : Fin d × Fin d => fourthFieldPolynomial K ij.1 ij.2) =
        fun ij => if ij.1=ij.2 then 0 else
          divergencePolynomial d (sameRowFourthLastField (nativeDoubleCoefficient K)) ij :=
      funext (fun ij => fourthFieldPolynomial_eq_masked K ij.1 ij.2)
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
      (fun ij : Fin d × Fin d => secondFieldPolynomial K ij.1 ij.2)^16) ≤ C^16*E := by
    have heq : (fun ij : Fin d × Fin d => secondFieldPolynomial K ij.1 ij.2) =
        fun ij => if ij.1=ij.2 then 0 else
          (d : ℝ)⁻¹ • (∑k : Fin 4, contactBranch K k ij) :=
      funext (fun ij => secondFieldPolynomial_eq_branches K ij.1 ij.2)
    rw [heq]
    apply (hs_offdiag_moment_le _ 16).trans
    rw [expectation_hs_smul]
    have hh := mul_le_mul_of_nonneg_left h2raw (by positivity : 0 ≤ (((d : ℝ)⁻¹)^2)^16)
    apply hh.trans
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc2 16) hE
  have hsum := hs_add_sixteen_le
    (fun ij : Fin d × Fin d => fourthFieldPolynomial K ij.1 ij.2)
    (fun ij : Fin d × Fin d => secondFieldPolynomial K ij.1 ij.2)
  change expectation d m (hilbertEnergyPolynomial
    (fun ij : Fin d × Fin d => centeredFieldPolynomial K ij.1 ij.2)^16) ≤ _ at hsum
  have hsum' : expectation d m (hilbertEnergyPolynomial
      (fun ij : Fin d × Fin d => centeredFieldPolynomial K ij.1 ij.2)^16) ≤ (4*C)^16*E := by
    apply (hsum.trans (mul_le_mul_of_nonneg_left (add_le_add h4 h2)
      (by positivity : 0 ≤ (2 : ℝ)^31))).trans_eq
    rw [mul_pow]
    ring
  have hcoeff := doubleHitCoefficientField_moment_sixteen_le hd D hD
    (fun ij : Fin d × Fin d => K ij.1 ij.2) (fun ij => hK ij.1 ij.2)
  rw [← nativeDoubleCoefficient_energy] at hcoeff
  apply (hsum'.trans (mul_le_mul_of_nonneg_left hcoeff (pow_nonneg (by positivity) 16))).trans_eq
  rw [← mul_assoc, ← mul_pow]
  congr 2
  dsimp [C, doubleHitMomentNumerator]
  ring

end EllipsoidFitting.Graph.DoubleHitMoments

end

/-! ## `long_double_response` -/

section

open Polynomial Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit
open ProperRecursion OriginalEstimatesProof WrapProductBridge FreshBoundaryCovariance
  MPInsertion.GaussianIBP VerticalLongFiniteCoefficients HorizontalMPEvolution
  CompressedLiftGram MPForcedRecurrence
variable {d m : ℕ}

noncomputable def nativeCenteredSource (τ : FramedShape) (v : Fin m → Fin d → ℝ) : Mat d :=
  freshDoubleCollision τ v - boundaryPairLeadingMatrix τ v

theorem freshDoubleCollision_isSymm (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    (freshDoubleCollision τ v).IsSymm := by
  apply Matrix.ext
  intro i j
  change freshDoubleCollision τ v j i = freshDoubleCollision τ v i j
  by_cases hij : i=j
  · subst j; rfl
  have hg (a : Fin m) (s : Fin τ.squares ↪ Fin m)
      (c : Fin (τ.interior+2) ↪ Fin d) :
      (a ∉ Set.range s ∧ j ∈ Set.range c ∧ i ∈ Set.range c) ↔
        (a ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c) := by tauto
  simp only [freshDoubleCollision, hij, Ne.symm hij, ite_false, hg]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  split_ifs
  · unfold interaction
    ring
  · rfl

theorem nativeCenteredSource_isSymm (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    (nativeCenteredSource τ v).IsSymm := by
  apply (freshDoubleCollision_isSymm τ v).sub
  change ((((m-τ.squares : ℕ) : ℝ)/(d : ℝ)^2) •
    (τ.toShape.matrix v+(τ.toShape.matrix v)ᵀ)).IsSymm
  apply Matrix.IsSymm.smul
  simp only [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

theorem nativeCenteredSource_diag (τ : FramedShape) (v : Fin m → Fin d → ℝ) (i : Fin d) :
    nativeCenteredSource τ v i i=0 := by
  simp only [nativeCenteredSource, Matrix.sub_apply, freshDoubleCollision, ite_true,
    boundaryPairLeadingMatrix, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    FramedShape.matrix_diag_eq_zero, add_zero, smul_zero, sub_zero]

theorem freshDoubleCollision_isPolyFn (τ : FramedShape) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => freshDoubleCollision τ v i j) := by
  unfold freshDoubleCollision
  split_ifs
  · exact IsPolyFn.const 0
  · apply IsPolyFn.sum
    intro a _
    apply IsPolyFn.sum
    intro s _
    apply IsPolyFn.sum
    intro c _
    split_ifs
    · exact ((((IsPolyFn.coord a i).mul (IsPolyFn.coord a j)).mul
        (IsPolyFn.coord a (c τ.toShape.left))).mul
          (IsPolyFn.coord a (c τ.toShape.right))).mul (τ.toShape.labelingWeight_isPolyFn s c)
    · exact IsPolyFn.const 0

theorem nativeCenteredSource_isPolyFn (τ : FramedShape) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => nativeCenteredSource τ v i j) := by
  have hp := freshDoubleCollision_isPolyFn (m:=m) τ i j
  have hq := ((τ.toShape.matrix_isPolyFn (m:=m) i j).add
    (τ.toShape.matrix_isPolyFn (m:=m) j i)).smul
      (((m-τ.squares : ℕ) : ℝ)/(d : ℝ)^2)
  convert hp.add (hq.smul (-1)) using 1
  funext v
  simp only [nativeCenteredSource, Matrix.sub_apply, boundaryPairLeadingMatrix,
    Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

noncomputable def centeredInitial (H : FramedCombination) (v : Fin m → Fin d → ℝ) : Mat d :=
  boundaryInitialOf H (fun τ => nativeCenteredSource τ v)

noncomputable def centeredForcing (H : FramedCombination) (v : Fin m → Fin d → ℝ) : ℕ → Mat d :=
  boundaryForcingOf H (fun τ => nativeCenteredSource τ v)

theorem nativeFreshResponse_zero_field (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    nativeFreshResponse H v γ T (fun _ => 0)=0 := by
  have hi : boundaryInitialOf H (fun _ => (0 : Mat d))=0 := by
    simp only [boundaryInitialOf, smul_zero, Finset.sum_const_zero, neg_zero]
  have he : boundaryForcingOf H (fun _ => (0 : Mat d))=fun _ => 0 := by
    funext r
    cases r <;> simp only [boundaryForcingOf, smul_zero, add_zero,
      Finset.sum_const_zero, neg_zero]
  have hp (r : ℕ) : forcingPrimitive (0 : Mat d) (fun _ => 0) r=0 := by
    induction r with
    | zero => rfl
    | succ r ih => simp only [forcingPrimitive_succ, ih, sub_zero]
  simp only [nativeFreshResponse, hi, he, rawPrimitiveConvolution, hp,
    map_zero, smul_zero, Finset.sum_const_zero]

theorem doubleCounterterm_eq_centered_response (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    doubleCounterterm H v γ T =
      rawPrimitiveConvolution v γ (forcingPrimitive (centeredInitial H v) (centeredForcing H v)) T := by
  have hh := nativeFreshResponse_add_sub H v γ T (fun τ => freshDoubleCollision τ v)
    (fun _ => 0) (fun τ => boundaryPairLeadingMatrix τ v)
  simp only [nativeFreshResponse_zero_field, add_zero] at hh
  exact hh.symm

private theorem weighted_sum_isSymm (H : FramedCombination)
    (F : FramedShape → Mat d) (hF : ∀τ, (F τ).IsSymm) :
    (∑τ∈H.support, H τ • F τ).IsSymm := by
  change (∑τ∈H.support, H τ • F τ)ᵀ=_
  simp only [Matrix.transpose_sum, Matrix.transpose_smul]
  apply Finset.sum_congr rfl
  intro τ _
  rw [hF τ]

theorem doubleCounterterm_isSymm (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    (doubleCounterterm H v γ T).IsSymm := by
  rw [doubleCounterterm_eq_centered_response]
  apply rawPrimitiveConvolution_isSymm
  intro j _
  apply forcingPrimitive_isSymm
  · apply Matrix.IsSymm.neg
    exact weighted_sum_isSymm H _ (fun τ => nativeCenteredSource_isSymm τ v)
  · intro r _
    cases r <;> apply Matrix.IsSymm.neg <;>
      exact weighted_sum_isSymm H _ (fun τ =>
        ((nativeCenteredSource_isSymm _ v).smul _).add (nativeCenteredSource_isSymm _ v))

theorem centeredInitial_isPolyFn (H : FramedCombination) (a b : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => centeredInitial H v a b) := by
  simp only [centeredInitial, boundaryInitialOf, Matrix.neg_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simpa only [neg_one_mul] using (IsPolyFn.sum H.support (fun τ _ =>
    (nativeCenteredSource_isPolyFn (m:=m) τ a b).smul (H τ))).smul (-1)

theorem centeredForcing_isPolyFn (H : FramedCombination) (r : ℕ) (a b : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => centeredForcing H v r a b) := by
  cases r <;> simp only [centeredForcing, boundaryForcingOf, Matrix.neg_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] <;>
    simpa only [neg_one_mul] using (IsPolyFn.sum H.support (fun τ _ =>
      (((nativeCenteredSource_isPolyFn (m:=m) _ a b).smul _).add
        (nativeCenteredSource_isPolyFn (m:=m) _ a b)).smul (H τ))).smul (-1)

noncomputable def centeredComponent (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (T : ℕ) (j : Fin (T+1)) : Mat d :=
  if j.val=0 then centeredInitial H v else centeredForcing H v (j.val-1)

noncomputable def centeredMomentSum (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (T : ℕ) : ℝ :=
  ∑j : Fin (T+1), frobInner (centeredComponent H v T j) (centeredComponent H v T j)^16

theorem centeredComponent_isPolyFn (H : FramedCombination) (T : ℕ) (j : Fin (T+1))
    (a b : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ => centeredComponent H v T j a b) := by
  unfold centeredComponent
  split_ifs
  · exact centeredInitial_isPolyFn H a b
  · exact centeredForcing_isPolyFn H _ a b

theorem centeredMomentSum_integrable (H : FramedCombination) (T : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ => centeredMomentSum H v T) (gaussianSample d m) :=
  integrable_finsetSum _ (fun j _ => frob_pow_integrable _ (centeredComponent_isPolyFn H T j) 16)

theorem centeredMomentSum_nonneg (H : FramedCombination) (v : Fin m → Fin d → ℝ) (T : ℕ) :
    0≤ centeredMomentSum H v T := Finset.sum_nonneg (fun _ _ => by positivity)

theorem integral_centeredMomentSum_le (H : FramedCombination) (T : ℕ) (B : ℝ)
    (hi : (∫v : Fin m → Fin d → ℝ, frobInner (centeredInitial H v)
      (centeredInitial H v)^16 ∂gaussianSample d m)≤ B)
    (he : ∀r< T, (∫v : Fin m → Fin d → ℝ, frobInner (centeredForcing H v r)
      (centeredForcing H v r)^16 ∂gaussianSample d m)≤ B) :
    (∫v : Fin m → Fin d → ℝ, centeredMomentSum H v T ∂gaussianSample d m)≤(T+1 : ℝ)*B := by
  rw [show (fun v : Fin m → Fin d → ℝ => centeredMomentSum H v T)=
    fun v => ∑j : Fin (T+1), frobInner (centeredComponent H v T j) (centeredComponent H v T j)^16 from rfl]
  rw [integral_finsetSum _ (fun j _ => frob_pow_integrable _ (centeredComponent_isPolyFn H T j) 16)]
  calc
    _ ≤ ∑_j : Fin (T+1), B := by
      apply Finset.sum_le_sum
      intro j _
      unfold centeredComponent
      by_cases hj : j.val=0
      · simpa only [hj, ite_true] using hi
      · simp only [hj, ite_false]
        exact he (j.val-1) (by have hh := j.isLt; omega)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- Squared Frobenius control by the actual initial and recurrent components. -/
theorem doubleCounterterm_frob_le_components
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (T : ℕ) :
    frobInner (doubleCounterterm H v γ T) (doubleCounterterm H v γ T) ≤
      primitiveFrobConstant^2*(T+1 : ℝ)^4*
        ∑ j : Fin (T+1), frobInner (centeredComponent H v T j) (centeredComponent H v T j) := by
  let B : ℝ := ∑j : Fin (T+1), frobInner (centeredComponent H v T j) (centeredComponent H v T j)
  have hB : 0≤ B := Finset.sum_nonneg (fun _ _ => frobInner_self_nonneg _)
  have hi : frobInner (centeredInitial H v) (centeredInitial H v)≤ B := by
    simpa only [B, centeredComponent, Fin.val_zero, ite_true] using
      (Finset.single_le_sum (s:=Finset.univ) (f:=fun j : Fin (T+1) =>
        frobInner (centeredComponent H v T j) (centeredComponent H v T j))
        (fun _ _ => frobInner_self_nonneg _) (Finset.mem_univ (0 : Fin (T+1))))
  have he (r : ℕ) (hr : r< T) :
      frobInner (centeredForcing H v r) (centeredForcing H v r)≤ B := by
    let j : Fin (T+1) := ⟨r+1, by omega⟩
    have hh := Finset.single_le_sum (s:=Finset.univ) (f:=fun j : Fin (T+1) =>
      frobInner (centeredComponent H v T j) (centeredComponent H v T j))
      (fun _ _ => frobInner_self_nonneg _) (Finset.mem_univ j)
    simpa only [B, centeredComponent, j, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] using hh
  have hio : offdiagProjection d (centeredInitial H v)=centeredInitial H v := by
    apply offdiagProjection_eq_self_of_diag_zero
    intro i
    simp only [centeredInitial, boundaryInitialOf, Matrix.neg_apply,
      Matrix.sum_apply, Matrix.smul_apply, nativeCenteredSource_diag, smul_eq_mul,
      mul_zero, Finset.sum_const_zero, neg_zero]
  have heo (r : ℕ) : offdiagProjection d (centeredForcing H v r)=centeredForcing H v r := by
    apply offdiagProjection_eq_self_of_diag_zero
    intro i
    cases r <;> simp only [centeredForcing, boundaryForcingOf, Matrix.neg_apply,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, nativeCenteredSource_diag,
      smul_eq_mul, mul_zero, add_zero, Finset.sum_const_zero, neg_zero]
  have hh := finite_forcing_response_frob_le v hγ hγ1 hG _ _ T hB hio (fun r _ => heo r) hi he
  rw [←doubleCounterterm_eq_centered_response] at hh
  exact hh

/-- The literal double-hit response has only polynomial cutoff loss after
its finite boundary-leading term has been subtracted exactly. -/
theorem doubleCounterterm_frob_sixteen_le_on_gate
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (T : ℕ) :
    frobInner (doubleCounterterm H v γ T) (doubleCounterterm H v γ T)^16 ≤
      primitiveFrobConstant^32*(T+1 : ℝ)^79*centeredMomentSum H v T := by
  have hh := doubleCounterterm_frob_le_components H v hγ hγ1 hG T
  have hp := pow_le_pow_left₀ (frobInner_self_nonneg _) hh 16
  have hj := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s:=(Finset.univ : Finset (Fin (T+1)))) (p:=(16 : ℝ)) (by norm_num)
    (fun j _ => frobInner_self_nonneg (centeredComponent H v T j))
  norm_num only [show (16 : ℝ)-1=15 by norm_num, Real.rpow_ofNat,
    Finset.card_univ, Fintype.card_fin] at hj
  simp only [Nat.cast_add, Nat.cast_one] at hj
  have hm := mul_le_mul_of_nonneg_left hj
    (show 0≤(primitiveFrobConstant^2*(T+1 : ℝ)^4)^16 by positivity)
  apply hp.trans
  generalize (T+1 : ℝ)=t at hm ⊢
  convert hm using 1 <;> simp only [mul_pow, ←pow_mul, centeredMomentSum]
  ring

/-- Fixed-sixteen-moment transfer for the actual centered double-hit
response. Its hypothesis is the literal initial/later moment sum, and
the spectral gate is used only in the deterministic primitive estimate. -/
theorem doubleCounterterm_coarse_failure_le_of_moments
    {Dv T : ℕ} (hd : 0 < d) (H : FramedCombination) {A C γ : ℝ} (hApos : 0< A)
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hMean : (∫v : Fin m → Fin d → ℝ, centeredMomentSum H v T ∂gaussianSample d m) ≤
      (T+1 : ℝ)*(d : ℝ)^17*(C*(A*4^Dv)/d)^32)
    (hnumeric : primitiveFrobConstant^32*(T+1 : ℝ)^80*C^32 ≤ (d : ℝ)/128) :
    gaussianSample d m {v | QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
      ¬QFBound (doubleCounterterm H v γ T)
        (A*4^Dv*(d : ℝ)^(-3/8 : ℝ))} ≤ ENNReal.ofReal (1/(128*(d : ℝ)^2)) := by
  have hdR : (0 : ℝ)< d := by exact_mod_cast hd
  let F : ℝ := A*4^Dv
  let R : ℝ := F*(d : ℝ)^(-3/8 : ℝ)
  let K : ℝ := primitiveFrobConstant^32*(T+1 : ℝ)^79
  have hF : 0< F := by dsimp [F]; positivity
  have hR : 0< R := mul_pos hF (Real.rpow_pos_of_pos hdR _)
  have hK : 0≤ K := by dsimp [K]; positivity
  have hi := ((centeredMomentSum_integrable (d:=d) (m:=m) H T).const_mul K).div_const (R^32)
  have hsub (v : Fin m → Fin d → ℝ) (hv :
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
      ¬QFBound (doubleCounterterm H v γ T) R) :
      1≤ K*centeredMomentSum H v T/R^32 := by
    have hbad : R^2< frobInner (doubleCounterterm H v γ T) (doubleCounterterm H v γ T) := by
      apply lt_of_not_ge
      intro hh
      exact hv.2 (QFBound_of_frobInner_self_le (doubleCounterterm_isSymm H v γ T) hR.le hh)
    have hp := pow_le_pow_left₀ (sq_nonneg R) hbad.le 16
    have hresp := doubleCounterterm_frob_sixteen_le_on_gate H v hγ hγ1 hv.1 T
    apply (le_div_iff₀ (pow_pos hR _)).mpr
    simpa only [one_mul, ←pow_mul] using hp.trans hresp
  have hmeasure : gaussianSample d m {v |
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
      ¬QFBound (doubleCounterterm H v γ T) R} ≤
      ENNReal.ofReal (∫v : Fin m → Fin d → ℝ,
        K*centeredMomentSum H v T/R^32 ∂gaussianSample d m) :=
    hi.measure_le_integral (Filter.Eventually.of_forall (fun v => div_nonneg
      (mul_nonneg hK (centeredMomentSum_nonneg H v T)) (pow_nonneg hR.le 32))) hsub
  apply hmeasure.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div, integral_const_mul]
  have hupper := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMean hK)
    (pow_nonneg hR.le 32)
  apply hupper.trans
  calc
    _ = primitiveFrobConstant^32*(T+1 : ℝ)^80*
        ((d : ℝ)^17*(C*F/d)^32/(F*(d : ℝ)^(-3/8 : ℝ))^32) := by
      dsimp only [K, R, F]
      rw [show (T+1 : ℝ)^80=(T+1 : ℝ)^79*(T+1 : ℝ) from pow_succ _ _]
      simp only [div_eq_mul_inv, mul_assoc]
    _ = (primitiveFrobConstant^32*(T+1 : ℝ)^80*C^32)*(d : ℝ)^(-3 : ℝ) := by
      rw [finite_forcing_moment_quotient hdR hF]
      simp only [mul_assoc]
    _ ≤ ((d : ℝ)/128)*(d : ℝ)^(-3 : ℝ) :=
      mul_le_mul_of_nonneg_right hnumeric (Real.rpow_nonneg hdR.le _)
    _ = 1/(128*(d : ℝ)^2) := by
      rw [show (-3 : ℝ)=-(3 : ℝ) by norm_num, Real.rpow_neg hdR.le, Real.rpow_ofNat]
      field_simp [hdR.ne']

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit

end

/-! ## `long_double_slice_influence` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong
open ProperRecursion OriginalEstimatesProof GaussianPolynomialEnergy
  MPInsertion.GaussianIBP HomogeneousSourceSlices
variable {d m : ℕ}

/-- Actual regular sources of row degree four have a determined number
of used columns. Thus a square-homogeneous signed source is also
column-homogeneous; no extra hypothesis is needed for that count. -/
theorem source_column_count_eq_twice_squares_add_one (τ : FramedShape)
    (hrow : τ.DegreeFourRows) (hcol : τ.RegularColumns) :
    τ.interior+2=2*τ.squares+1 := by
  have hr (q : Fin τ.squares) :
      (∑c : Fin (τ.interior+2),(τ.edge q c : ℝ))=4 := by
    exact_mod_cast hrow q q.isLt
  have htotal : (∑q : Fin τ.squares,∑c : Fin (τ.interior+2),(τ.edge q c : ℝ))=
      4*(τ.squares : ℝ) := by
    simp only [hr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [Finset.sum_comm] at htotal
  simp_rw [source_columnDegree_one_or_two τ hcol] at htotal
  have hcount : (∑c : Fin (τ.interior+2),if c.val<2 then (1 : ℝ) else 2)=
      2*(τ.interior : ℝ)+2 := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    have hz (c : Fin τ.interior) : ¬c.val+1+1<2 := by omega
    simp only [Fin.val_zero,Fin.val_succ,hz,ite_false,
      show 0<2 by norm_num,show 0+1<2 by norm_num,ite_true,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [hcount] at htotal
  have hh : (τ.interior : ℝ)+2=2*(τ.squares : ℝ)+1 := by linarith only [htotal]
  exact_mod_cast hh

/-- Exact native double-mask L2 gain on every actual signed square
slice, including all coefficient cross terms within that slice. -/
theorem doubleSourceGate_squareSlice_energy_sum (H : FramedCombination)
    (hrow : ∀τ∈H.support,τ.DegreeFourRows) (hcol : ∀τ∈H.support,τ.RegularColumns)
    (n : ℕ) (u v : Fin d) :
    (∑r : Fin m,∑a : Fin d,∑b : Fin d,
      if a=b then 0 else expectation d m
        ((doubleSourceGateLinear r a b (framedPolynomial d m (framedSquareSlice H n) u v))^2))=
      (((m-n)*((2*n+1)*(2*n)) : ℕ) : ℝ)*
        expectation d m ((framedPolynomial d m (framedSquareSlice H n) u v)^2) := by
  have hs (τ : FramedShape) (hτ : τ∈(framedSquareSlice H n).support) : τ.squares=n := by
    exact (Finset.mem_filter.mp hτ).2
  have hr (τ : FramedShape) (hτ : τ∈(framedSquareSlice H n).support) : τ.DegreeFourRows :=
    hrow τ (framedSquareSlice_support_subset H n hτ)
  have hc (τ : FramedShape) (hτ : τ∈(framedSquareSlice H n).support) : τ.RegularColumns :=
    hcol τ (framedSquareSlice_support_subset H n hτ)
  have hcolumns (τ : FramedShape) (hτ : τ∈(framedSquareSlice H n).support) : τ.interior+2=2*n+1 := by
    rw [source_column_count_eq_twice_squares_add_one τ (hr τ hτ) (hc τ hτ),hs τ hτ]
  have hh := doubleSourceGate_framedSource_energy_sum
    (d:=d) (m:=m) (framedSquareSlice H n) hr hc n (2*n+1) hs hcolumns u v
  simpa only [Nat.add_sub_cancel] using hh

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong

end

/-! ## `long_double_source_transport` -/

section

open Matrix Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit
open ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport HomogeneousSourceSlices
  VerticalLongNormalOccupied FreshBoundaryCovariance HorizontalSourceMoments
  GaussianPolynomialEnergy GaussianMehler MPInsertion.GaussianIBP VerticalLongFiniteCoefficients
  InitialRootedWick VerticalRepeatedRowSplit
variable {d m : ℕ}

noncomputable def centeredSourceLinear (v : Fin m → Fin d → ℝ) (depth : Option ℕ) :
    FramedCombination →ₗ[ℝ] Mat d :=
  Finsupp.linearCombination ℝ (fun τ => nativeCenteredSource (sourceShape depth τ) v)

theorem centeredSourceLinear_map (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (depth : Option ℕ) :
    centeredSourceLinear v depth H=
      ∑σ∈(sourceMap H depth).support,(sourceMap H depth) σ • nativeCenteredSource σ v := by
  change _=Finsupp.linearCombination ℝ (fun σ => nativeCenteredSource σ v) (sourceMap H depth)
  rw [sourceMap,Finsupp.linearCombination_mapDomain]
  rfl

theorem sourceMap_regularColumns (H : FramedCombination)
    (hH : ∀τ∈H.support,ProperHorizontalShape τ) (depth : Option ℕ) :
    ∀σ∈(sourceMap H depth).support,σ.RegularColumns := by
  intro σ hσ
  obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hσ)
  have hc := horizontal_source_regularColumns (hH τ hτ)
  cases depth with
  | none => exact hc
  | some r => exact FramedShape.stem_regularColumns r (FramedShape.wrap_regularColumns hc)

theorem centeredSourceLinear_eq_eval (H : FramedCombination) (depth : Option ℕ)
    (hrow : ∀σ∈(sourceMap H depth).support,σ.DegreeFourRows)
    (hcol : ∀σ∈(sourceMap H depth).support,σ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    centeredSourceLinear v depth H i j=
      MvPolynomial.eval (fun rc => v rc.1 rc.2)
        (centeredFieldPolynomial (framedPolynomial d m (sourceMap H depth)) i j) := by
  rw [centeredSourceLinear_map]
  exact (congrArg (fun M : Mat d => M i j)
    (centeredFieldPolynomial_framed_eval_actual (sourceMap H depth) hrow hcol v)).symm

theorem centeredSourceLinear_entry_isPolyFn (H : FramedCombination) (depth : Option ℕ)
    (i j : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ => centeredSourceLinear v depth H i j) := by
  change IsPolyFn (fun v : Fin m → Fin d → ℝ =>
    (∑τ∈H.support,H τ • nativeCenteredSource (sourceShape depth τ) v) i j)
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum H.support (fun τ _ => (nativeCenteredSource_isPolyFn _ i j).smul _)

theorem centeredSourceLinear_integrable (H : FramedCombination) (depth : Option ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ => frobInner (centeredSourceLinear v depth H)
      (centeredSourceLinear v depth H)^16) (gaussianSample d m) :=
  frob_pow_integrable _ (centeredSourceLinear_entry_isPolyFn H depth) 16

theorem centeredSourceLinear_sum_slices (H : FramedCombination) (S : ℕ)
    (hS : ∀τ∈H.support,τ.squares≤ S) (v : Fin m → Fin d → ℝ) (depth : Option ℕ) :
    centeredSourceLinear v depth H=
      ∑n∈Finset.range (S+1),centeredSourceLinear v depth (framedSquareSlice H n) := by
  rw [←map_sum,sum_framedSquareSlice H S hS]

theorem framedSquareSlice_zero_of_horizontal_support (H : FramedCombination)
    (hH : ∀τ∈H.support,ProperHorizontalShape τ) : framedSquareSlice H 0=0 := by
  apply Finsupp.ext
  intro τ
  by_contra hn
  have hτ : τ∈(framedSquareSlice H 0).support := Finsupp.mem_support_iff.mpr hn
  have hp := (hH τ (framedSquareSlice_support_subset H 0 hτ)).squares_pos
  have hz := (Finset.mem_filter.mp hτ).2
  omega

theorem centeredSourceLinear_rootWeighted (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (depth : Option ℕ) :
    centeredSourceLinear v depth (rootBoundaryWeightedSource H d depth)=
      ∑τ∈H.support,H τ • (rootPairCoefficient (sourceShape depth τ) d •
        nativeCenteredSource (sourceShape depth τ) v) := by
  unfold centeredSourceLinear
  simp only [rootBoundaryWeightedSource,weightedSourceCombination,map_sum,
    Finsupp.linearCombination_single,smul_smul]
  apply Finset.sum_congr rfl
  intro τ _
  rw [rootBoundaryWeight,mul_comm]

theorem centeredInitial_eq (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    centeredInitial H v = -centeredSourceLinear v none H := rfl

theorem centeredForcing_eq (H : FramedCombination) (v : Fin m → Fin d → ℝ) (n : ℕ) :
    centeredForcing H v n=
      -(centeredSourceLinear v (boundarySourceDepth n)
          (rootBoundaryWeightedSource H d (boundarySourceDepth n))+
        centeredSourceLinear v (some n) H) := by
  rw [centeredSourceLinear_rootWeighted]
  change _ = -((∑τ∈H.support,H τ •
      (rootPairCoefficient (sourceShape (boundarySourceDepth n) τ) d •
        nativeCenteredSource (sourceShape (boundarySourceDepth n) τ) v))+
    ∑τ∈H.support,H τ • nativeCenteredSource (sourceShape (some n) τ) v)
  simp only [←Finset.sum_add_distrib,←smul_add]
  cases n <;> rfl

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit

end
