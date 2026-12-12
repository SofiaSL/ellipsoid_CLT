import proof.vertical.long_single_occupied_branch_moments
import graph.vertical.used.boundary_words
import graph.vertical.full.fresh
import graph.offdiag.schur.collision.head
import graph.vertical.gaussian.gradient_moment

/-!
# Long double decomposition

This module collects the following parts, each in its own section:

- `long_single_occupied_moment`
- `long_single_source_geometric`
- `long_split`: Exact fresh-coordinate inclusion-exclusion
- `long_double_boundary_split`
- `long_double_decomposition`: The actual double-hit source has four-creation, two-creation and zero-creation parts. The zero-creation part is exactly the finite boundary-leading field. All numerical coordinate coincidences and ori
-/

/-! ## `long_single_occupied_moment` -/

section

open Polynomial Matrix MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy GaussianMehler GaussianCreationMoment UsedBoundaryMoments
open ProperRecursion OriginalEstimatesProof

variable {d m : ℕ}

noncomputable def normalizedOccupiedQuadratic
    (P : RowBoundary (d:=d) (m:=m)→ SamplePoly d m) (ij : Fin d×Fin d) : SamplePoly d m :=
  (d : ℝ)⁻¹ • ∑r : Fin m, ∑a : Fin d,
    MvPolynomial.X (r,ij.1)*MvPolynomial.X (r,a)*P (r,(a,ij.2))

theorem normalizedOccupiedQuadratic_moment_sixteen_le (hd : 0< d) (D : ℕ) (hD : 2≤ D)
    (P : RowBoundary (d:=d) (m:=m)→ SamplePoly d m)
    (hP : ∀b, P b∈chaosSubmodule d D)
    (hrow : ∀r ij, rowNumberOperator r (P (r,ij))=(4 : ℝ) • P (r,ij)) :
    expectation d m (hilbertEnergyPolynomial (normalizedOccupiedQuadratic P)^16)≤
      (2^33*(D+3 : ℝ)^4/(d : ℝ)^2)^16*
        expectation d m (hilbertEnergyPolynomial P^16) := by
  let Q : Fin 4→(Fin d×Fin d)→ SamplePoly d m :=
    fun c ij=>∑r : Fin m, occupiedQuadraticBranch P c (r,ij)
  have he : normalizedOccupiedQuadratic P=
      fun ij=>(d : ℝ)⁻¹ • ∑c : Fin 4, Q c ij := by
    funext ij
    unfold normalizedOccupiedQuadratic
    congr 1
    conv_rhs =>
      dsimp only [Q]
      rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    exact (occupiedQuadraticBranch_sum P r ij).symm
  have hp : expectation d m (hilbertEnergyPolynomial (fun ij=>∑c : Fin 4, Q c ij)^16)≤
      expectation d m ((4 : ℝ)^31 • ∑c : Fin 4, hilbertEnergyPolynomial (Q c)^16) := by
    apply integral_mono (integrable_eval _) (integrable_eval _)
    intro v
    simpa only [hilbertEnergyPolynomial, map_pow, map_sum, MvPolynomial.smul_eval,
      Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using
      finite_hilbert_sum_sixteen_le (Finset.univ : Finset (Fin 4))
        (fun c ij=>MvPolynomial.eval (fun rc=>v rc.1 rc.2) (Q c ij))
  simp only [map_smul, map_sum, smul_eq_mul] at hp
  have hs : (∑c : Fin 4, expectation d m (hilbertEnergyPolynomial (Q c)^16))≤
      4*((2^29*(D+3 : ℝ)^4)^16*expectation d m (hilbertEnergyPolynomial P^16)) := by
    have h := Finset.sum_le_sum (s:=Finset.univ)
      (fun (c : Fin 4) _=>occupiedQuadraticBranch_row_sum_moment_sixteen_le hd D hD P hP hrow c)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, Q] using h
  have hb := hp.trans (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ)≤4^31))
  rw [he, expectation_hs_smul]
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0≤(((d : ℝ)⁻¹)^2)^16)).trans_eq
  simp only [div_eq_mul_inv, mul_pow, inv_pow]
  ring

noncomputable def signedOccupiedQuadratic (H : FramedCombination) : Fin d×Fin d→ SamplePoly d m :=
  normalizedOccupiedQuadratic (fun b=>signedOccupiedSourceMatrix H b.1 b.2.1 b.2.2)

/-- Quantitative estimate on the literal occupied quadratic contraction of
the actual signed homogeneous graph source. All source coefficients remain
inside the source Hilbert moment. -/
theorem signedOccupiedQuadratic_moment_sixteen_le (hd : 0< d) (D : ℕ) (hD : 2≤ D)
    (H : FramedCombination) (hH : ∀τ∈H.support, τ.DegreeFourRows)
    (hK : ∀ij : Fin d×Fin d, framedPolynomial d m H ij.1 ij.2∈chaosSubmodule d D) :
    expectation d m (hilbertEnergyPolynomial (signedOccupiedQuadratic H)^16)≤
      (2^40*(D+3 : ℝ)^6/(d : ℝ)^2)^16*
        expectation d m (hilbertEnergyPolynomial (fun ij : Fin d×Fin d=>framedPolynomial d m H ij.1 ij.2)^16) := by
  let K : Fin d×Fin d→ SamplePoly d m := fun ij=>framedPolynomial d m H ij.1 ij.2
  let P : RowBoundary (d:=d) (m:=m)→ SamplePoly d m :=
    fun b=>signedOccupiedSourceMatrix H b.1 b.2.1 b.2.2
  have he : P=fun b=>(1/4 : ℝ) • rowNumberField K b := by
    funext b
    dsimp only [P]
    rw [signedOccupiedSourceMatrix_eq_quarter_rowNumber H hH b.1]
    rcases b with ⟨r,ij⟩
    simp only [Matrix.smul_apply, rowNumberPolyMatrix_apply, rowNumberField_apply, K]
  have hP : ∀b, P b∈chaosSubmodule d D := by
    intro b
    rw [he]
    exact (chaosSubmodule d D).smul_mem _ (rowNumberField_mem_all D K hK b)
  have hr : ∀r ij, rowNumberOperator r (P (r,ij))=(4 : ℝ) • P (r,ij) := by
    intro r ij
    exact signedOccupiedSourceMatrix_row_degree H hH r ij.1 ij.2
  have hp := normalizedOccupiedQuadratic_moment_sixteen_le hd D hD P hP hr
  have hn := rowNumberField_moment_le hd D K hK 16
  have hPm : expectation d m (hilbertEnergyPolynomial P^16)≤
      (32*(D+1 : ℝ)^2)^16*expectation d m (hilbertEnergyPolynomial K^16) := by
    rw [he, expectation_hs_smul]
    apply (mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ)≤((1/4)^2)^16)).trans_eq
    rw [←mul_assoc, ←mul_pow]
    congr 2
    ring
  have hb := hp.trans (mul_le_mul_of_nonneg_left hPm (by positivity))
  rw [←mul_assoc, ←mul_pow] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (UsedBoundaryMoments.hs_nonneg K 16)
  apply pow_le_pow_left₀ (by positivity)
  have hD0 : (0 : ℝ)≤ D := Nat.cast_nonneg D
  have hs : (D+1 : ℝ)^2≤(D+3 : ℝ)^2 := by nlinarith
  calc
    _ = (2^38*(D+3 : ℝ)^4*(D+1 : ℝ)^2)/(d : ℝ)^2 := by ring
    _ ≤ (2^38*(D+3 : ℝ)^4*(D+3 : ℝ)^2)/(d : ℝ)^2 := by gcongr
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg (d : ℝ))
      have hh : (0 : ℝ)≤(D+3 : ℝ)^6 := by positivity
      nlinarith [show (D+3 : ℝ)^4*(D+3 : ℝ)^2=(D+3 : ℝ)^6 by ring]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end

/-! ## `long_single_source_geometric` -/

section

open Matrix Polynomial MeasureTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.UsedBoundaryMoments
open Quantitative ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  HorizontalSpaceSupport HorizontalStemExpansion HorizontalSourceMoments
  VerticalLongNormalOccupied VerticalLongFiniteCoefficients CompressedLiftGram
  GramRankOne MiddleMomentTools HorizontalMPEvolution

variable {d m Dv T : ℕ}

/-- Every actual stem carries its full backbone cost. -/
theorem horizontalStemExpansion_support_cost_lower (H : FramedCombination) (r : ℕ) :
    ∀t ∈ (horizontalStemExpansion H r).support, r+1 ≤ t.cost := by
  intro t ht
  obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  unfold horizontalStemTree
  split <;> simp only [DerivationTree.cost_node] <;> omega

/-- The proper-word geometric factor is retained at the literal source depth.
The coefficient pushforward still costs only the original source L1 mass. -/
theorem horizontalStemExpansion_geometric_mass_le (H : FramedCombination) (r : ℕ)
    {A : ℝ} (hL1 : finiteCoefficientL1 H ≤ A) :
    (∑t ∈ (horizontalStemExpansion H r).support,
      |horizontalStemExpansion H r t| *(7/8 : ℝ)^t.cost) ≤ A*(7/8 : ℝ)^(r+1) := by
  calc
    _ ≤ ∑t ∈ (horizontalStemExpansion H r).support,
        |horizontalStemExpansion H r t| *(7/8 : ℝ)^(r+1) := by
      apply Finset.sum_le_sum
      intro t ht
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (horizontalStemExpansion_support_cost_lower H r t ht)) (abs_nonneg _)
    _ = finiteCoefficientL1 (horizontalStemExpansion H r)*(7/8 : ℝ)^(r+1) := by
      simp only [finiteCoefficientL1, Finsupp.sum, Finset.sum_mul]
    _ ≤ A*(7/8 : ℝ)^(r+1) := mul_le_mul_of_nonneg_right
      ((horizontalStemExpansion_l1_le H r).trans hL1) (by positivity)

/-- The true proper stem has geometrically decreasing operator moments, uniformly
in its depth. No polynomial approximation to the stem is used. -/
theorem integral_actualStem_norm32_geometric_le (hd : 0 < d)
    (H : FramedCombination)
    (hgrammar : ∀τ ∈ H.support, ProperHorizontalShape τ)
    (hsize : ∀τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (_hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (r : ℕ)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+r+1)) : ℝ))/d ≤ 1/2) :
    (∫v : Fin m → Fin d → ℝ, ‖evaluateFramed v (sourceMap H (some r))‖^32
      ∂gaussianSample d m) ≤ (d : ℝ)*(4*A*(7/8 : ℝ)^(r+1))^32 := by
  let f := horizontalStemExpansion H r
  have hcost : ∀t ∈ f.support, t.cost ≤ Dv+r+1 := by
    intro t ht
    have hv := horizontalStemExpansion_support_vertexCount_of_support H hgrammar Dv r hsize t ht
    rw [Cactus.encode_vertexCount] at hv
    omega
  have hmass := horizontalStemExpansion_geometric_mass_le H r hL1
  have htrace := geometric_proper_trace_moment (by decide : 0 < 32) hd f
    (horizontalStemExpansion_support_proper H r) hcost hcal hγ hγ1 hsmall
  have hnorm : (∫v : Fin m → Fin d → ℝ, ‖evaluate v f‖^32 ∂gaussianSample d m) ≤
      (d : ℝ)*(4*A*(7/8 : ℝ)^(r+1))^32 := by
    apply le_trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun _ => pow_nonneg (norm_nonneg _) 32))
      (evaluate_trace_pow_integrable f 32) (Filter.Eventually.of_forall (fun v =>
        (by have h := norm_even_le_symmetric_trace (q := 16) (evaluate_isSymm f v) (by norm_num); rwa [show 2 * 16 = 32 by norm_num] at h))))
    apply (le_abs_self _).trans (htrace.trans _)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    apply pow_le_pow_left₀ (by positivity)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmass (by norm_num : (0:ℝ) ≤ 4)
  have he (v : Fin m → Fin d → ℝ) :
      evaluateFramed v (sourceMap H (some r)) = evaluate v f := by
    rw [evaluate_sourceMap_some]
    exact (evaluate_horizontalStemExpansion_of_support H hgrammar v r).symm
  simpa only [he] using hnorm

/-- The same depth decay for the exact Frobenius energy, with its explicit
dimension factor. -/
theorem integral_actualStem_frob16_geometric_le (hd : 0 < d)
    (H : FramedCombination)
    (hgrammar : ∀τ ∈ H.support, ProperHorizontalShape τ)
    (hsize : ∀τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (r : ℕ)
    (hsmall : (2*(fixedWordCoreBase (32*(Dv+r+1)) : ℝ))/d ≤ 1/2) :
    (∫v : Fin m → Fin d → ℝ,
      frobInner (evaluateFramed v (sourceMap H (some r)))
        (evaluateFramed v (sourceMap H (some r)))^16 ∂gaussianSample d m) ≤
      (d : ℝ)^17*(4*A*(7/8 : ℝ)^(r+1))^32 := by
  have hpoint (v : Fin m → Fin d → ℝ) :
      frobInner (evaluateFramed v (sourceMap H (some r)))
          (evaluateFramed v (sourceMap H (some r)))^16 ≤
        (d : ℝ)^16*‖evaluateFramed v (sourceMap H (some r))‖^32 := by
    have hh := pow_le_pow_left₀ (frobInner_self_nonneg _)
      (frobInner_self_le_dim_mul_opNorm_sq (evaluateFramed v (sourceMap H (some r)))) 16
    simpa only [mul_pow, ←pow_mul] using hh
  have hint := (integrable_polynomial_matrix_norm_pow
    (fun v : Fin m → Fin d → ℝ => evaluateFramed v (sourceMap H (some r)))
    (evaluateFramed_isPolyFn _) 32).const_mul ((d : ℝ)^16)
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => by positivity))
    hint (Filter.Eventually.of_forall hpoint)).trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left
    (integral_actualStem_norm32_geometric_le hd H hgrammar hsize hA hL1 hγ hγ1 hcal r hsmall)
    (by positivity : 0 ≤ (d : ℝ)^16)).trans_eq
  ring

end EllipsoidFitting.Graph.UsedBoundaryMoments

end

/-! ## `long_split` -/

section

/-!
# Exact fresh-coordinate inclusion-exclusion

The two single-hit sums overlap on the double-hit sum. Their whole signed
primitive responses use the actual original initial, stem and wrap profiles.
The last identity only defines two concrete remaining comparison fields;
it does not assert a probability estimate or a branch expectation identity.
-/

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong

open ProperRecursion OriginalEstimatesProof SeedFirstWrapContractions WrapProductBridge
  FreshBoundaryCovariance HorizontalMPEvolution MPForcedRecurrence
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied
  MPInsertion.GaussianIBP CompressedLiftGram MPInverse WrapTelescope

variable {d m : ℕ}

/-- A fresh row whose first external coordinate is already in the source. -/
noncomputable def freshSingleACollision (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
      ∑ c : Fin (τ.interior + 2) ↪ Fin d,
        if a ∉ Set.range s ∧ i ∈ Set.range c then
          interaction τ v a s c i j else 0

/-- A fresh row whose second external coordinate is already in the source. -/
noncomputable def freshSingleBCollision (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
      ∑ c : Fin (τ.interior + 2) ↪ Fin d,
        if a ∉ Set.range s ∧ j ∈ Set.range c then
          interaction τ v a s c i j else 0

/-- The literal overlap of the two single-coordinate fresh-row sums. -/
noncomputable def freshDoubleCollision (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
      ∑ c : Fin (τ.interior + 2) ↪ Fin d,
        if a ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c then
          interaction τ v a s c i j else 0

/-- Inclusion-exclusion retains every row and coordinate coincidence. -/
theorem freshSampleCoordinateCollision_eq_single_add_single_sub_double
    (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    freshSampleCoordinateCollision τ v =
      freshSingleACollision τ v + freshSingleBCollision τ v - freshDoubleCollision τ v := by
  ext i j
  by_cases hij : i = j
  · simp only [freshSampleCoordinateCollision, freshSingleACollision,
      freshSingleBCollision, freshDoubleCollision, Matrix.add_apply,
      Matrix.sub_apply, ite_eq_left hij, add_zero, sub_zero]
  · simp only [freshSampleCoordinateCollision, freshSingleACollision,
      freshSingleBCollision, freshDoubleCollision, Matrix.add_apply,
      Matrix.sub_apply, ite_eq_right hij,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    by_cases ha : a ∉ Set.range s <;>
      by_cases hi : i ∈ Set.range c <;>
      by_cases hj : j ∈ Set.range c <;> simp [ha, hi, hj]

/-- The unchanged actual initial/later primitive response of a source field. -/
noncomputable def nativeFreshResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ)
    (B : FramedShape → Mat d) : Mat d :=
  rawPrimitiveConvolution v γ
    (forcingPrimitive (boundaryInitialOf H B) (boundaryForcingOf H B)) T

theorem nativeBoundaryInitialOf_add_sub (H : FramedCombination)
    (A B C : FramedShape → Mat d) :
    boundaryInitialOf H (fun τ => A τ + B τ - C τ) =
      boundaryInitialOf H A + boundaryInitialOf H B - boundaryInitialOf H C := by
  simp only [boundaryInitialOf, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

theorem nativeBoundaryForcingOf_add_sub (H : FramedCombination)
    (A B C : FramedShape → Mat d) (n : ℕ) :
    boundaryForcingOf H (fun τ => A τ + B τ - C τ) n =
      boundaryForcingOf H A n + boundaryForcingOf H B n - boundaryForcingOf H C n := by
  cases n <;> simp only [boundaryForcingOf, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib] <;> abel

theorem nativeForcingPrimitive_add_sub (i j k : Mat d)
    (E F G : ℕ → Mat d) (n : ℕ) :
    forcingPrimitive (i + j - k) (fun r => E r + F r - G r) n =
      forcingPrimitive i E n + forcingPrimitive j F n - forcingPrimitive k G n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [forcingPrimitive_succ, ih, forcingPrimitive_succ,
      forcingPrimitive_succ, forcingPrimitive_succ]
    abel

theorem nativeFreshResponse_add_sub (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ)
    (A B C : FramedShape → Mat d) :
    nativeFreshResponse H v γ T (fun τ => A τ + B τ - C τ) =
      nativeFreshResponse H v γ T A + nativeFreshResponse H v γ T B -
        nativeFreshResponse H v γ T C := by
  have hf : boundaryForcingOf H (fun τ => A τ + B τ - C τ) =
      fun n => boundaryForcingOf H A n + boundaryForcingOf H B n - boundaryForcingOf H C n :=
    funext (nativeBoundaryForcingOf_add_sub H A B C)
  simp only [nativeFreshResponse, nativeBoundaryInitialOf_add_sub, hf,
    rawPrimitiveConvolution, nativeForcingPrimitive_add_sub,
    map_add, map_sub, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

noncomputable def singleARaw (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  nativeFreshResponse H v γ T (fun τ => freshSingleACollision τ v)

noncomputable def singleBRaw (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  nativeFreshResponse H v γ T (fun τ => freshSingleBCollision τ v)

noncomputable def doubleRaw (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  nativeFreshResponse H v γ T (fun τ => freshDoubleCollision τ v)

/-- The actual full signed convolution splits at its literal cutoff. -/
theorem actualFreshCoordinateRawResponse_eq_single_add_single_sub_double
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    actualFreshCoordinateRawResponse H v γ T =
      singleARaw H v γ T + singleBRaw H v γ T - doubleRaw H v γ T := by
  have he : (fun τ => freshSampleCoordinateCollision τ v) =
      fun τ => freshSingleACollision τ v + freshSingleBCollision τ v - freshDoubleCollision τ v :=
    funext (fun τ => freshSampleCoordinateCollision_eq_single_add_single_sub_double τ v)
  change nativeFreshResponse H v γ T (fun τ => freshSampleCoordinateCollision τ v) = _
  rw [he, nativeFreshResponse_add_sub]
  rfl

/-- A concrete double-hit counterterm. No centering or expectation
identity is asserted by this definition. -/
noncomputable def doubleCounterterm (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  doubleRaw H v γ T - boundaryPairLeadingRawResponse H v γ T

/-- The concrete initial/single-hit/insertion comparison, with two copies
of the literal finite boundary-leading response and the original prefix. -/
noncomputable def singleInsertionJoin (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) : Mat d :=
  aeval (offdiagLiftConstraint v) (rawPrimitivePrefixPolynomial γ (L + 1))
      (sourceDerivativeInitial H v + rootSingleCombinedInitial H v) +
    singleARaw H v γ (L + 2) + singleBRaw H v γ (L + 2) -
    (2 : ℝ) • boundaryPairLeadingRawResponse H v γ (L + 2) -
    MPInsertion.actualFeatureInsertionLift v γ L (evaluateFramed v H)

/-- Exact two-field scaffold. Probability estimates for both fields are
still required; this is solely an algebraic identity. -/
theorem fullFreshCore_eq_singleInsertionJoin_sub_doubleCounterterm
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) :
    fullFreshCore H v γ L =
      singleInsertionJoin H v γ L - doubleCounterterm H v γ (L + 2) := by
  unfold fullFreshCore singleInsertionJoin doubleCounterterm
  rw [actualFreshCoordinateRawResponse_eq_single_add_single_sub_double]
  module

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong

end

/-! ## `long_double_boundary_split` -/

section

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong

open ProperRecursion OriginalEstimatesProof SeedFirstWrapContractions WrapProductBridge
  FreshBoundaryCovariance FreshBoundaryPairContractions HorizontalMPEvolution
  MPForcedRecurrence VerticalLongFiniteCoefficients VerticalLongNormalOccupied
  MPInsertion.GaussianIBP CompressedLiftGram MPInverse WrapTelescope

variable {d m : ℕ}

/-- Both output columns occur in the native source, but they do not
match its two boundary columns. This is genuinely additional support
beyond the already estimated boundary-pair response. -/
noncomputable def otherDoubleCollision (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑ a : Fin m, ∑ s : Fin τ.squares ↪ Fin m,
      ∑ c : Fin (τ.interior + 2) ↪ Fin d,
        if a ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c ∧
            ¬boundaryPairMatch τ c i j then interaction τ v a s c i j else 0

/-- A boundary/interior pair passes both occupancy guards and fails the
boundary-pair matching guard. Thus double support cannot in general be
identified with the two boundary-pair records. -/
theorem boundary_interior_is_otherDouble_support (τ : FramedShape)
    (c : Fin (τ.interior + 2) ↪ Fin d) (k : Fin (τ.interior + 2))
    (hkleft : k ≠ τ.toShape.left) (hkright : k ≠ τ.toShape.right) :
    c τ.toShape.left ∈ Set.range c ∧ c k ∈ Set.range c ∧
      c τ.toShape.left ≠ c k ∧
      ¬boundaryPairMatch τ c (c τ.toShape.left) (c k) := by
  refine ⟨⟨τ.toShape.left, rfl⟩, ⟨k, rfl⟩, ?_, ?_⟩
  · exact fun h => hkleft (c.injective h).symm
  · intro h
    rcases h with h | h
    · exact hkright (c.injective h.2).symm
    · exact hkleft (c.injective h.1).symm

/-- The double-hit source contains the boundary-pair source and an
additional disjoint both-occupied source. No regularity is needed. -/
theorem freshDoubleCollision_eq_boundaryPair_add_otherDouble
    (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    freshDoubleCollision τ v = boundaryPairCollision τ v + otherDoubleCollision τ v := by
  ext i j
  by_cases hij : i = j
  · simp only [freshDoubleCollision, boundaryPairCollision, otherDoubleCollision,
      Matrix.add_apply, ite_eq_left hij, add_zero]
  · simp only [freshDoubleCollision, boundaryPairCollision, otherDoubleCollision,
      Matrix.add_apply, ite_eq_right hij, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    by_cases hb : boundaryPairMatch τ c i j
    · obtain ⟨hi,hj⟩ := CompressedLiftGram.CompensatedHeadPath.CollisionHead.boundaryPairMatch_has_coordinates τ c i j hb
      by_cases ha : a ∉ Set.range s <;> simp [ha,hb,hi,hj]
    · by_cases ha : a ∉ Set.range s <;>
        by_cases hi : i ∈ Set.range c <;>
        by_cases hj : j ∈ Set.range c <;> simp [ha,hb,hi,hj]

/-- At the source level, the counterterm subtracts exactly the existing
finite leading pair coefficient; only the other-double support is new. -/
theorem freshDoubleCollision_sub_leading_eq_boundaryRemainder_add_otherDouble
    (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    freshDoubleCollision τ v - boundaryPairLeadingMatrix τ v =
      boundaryPairRemainder τ v + otherDoubleCollision τ v := by
  rw [freshDoubleCollision_eq_boundaryPair_add_otherDouble, boundaryPairCollision_eq]
  unfold boundaryPairLeadingMatrix
  abel

noncomputable def otherDoubleRaw (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  nativeFreshResponse H v γ T (fun τ => otherDoubleCollision τ v)

/-- The same exact split persists through every signed initial/stem/wrap
term and the entire actual finite primitive response. -/
theorem doubleCounterterm_eq_boundaryPairRaw_add_otherDoubleRaw
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    doubleCounterterm H v γ T =
      boundaryPairRawResponse H v γ T + otherDoubleRaw H v γ T := by
  have he : (fun τ => freshDoubleCollision τ v) =
      fun τ => boundaryPairLeadingMatrix τ v + boundaryPairRemainder τ v -
        (-otherDoubleCollision τ v) := by
    funext τ
    have hh := freshDoubleCollision_sub_leading_eq_boundaryRemainder_add_otherDouble τ v
    rw [(sub_eq_iff_eq_add).mp hh]
    abel
  have hneg : nativeFreshResponse H v γ T (fun τ => -otherDoubleCollision τ v) =
      -otherDoubleRaw H v γ T := by
    have hh := nativeFreshResponse_add_sub H v γ T
      (fun _ => (0 : Mat d)) (fun _ => (0 : Mat d))
      (fun τ => otherDoubleCollision τ v)
    have hz : nativeFreshResponse H v γ T (fun _ => (0 : Mat d)) = 0 := by
      have hf : boundaryForcingOf H (fun _ => (0 : Mat d)) = fun _ => 0 := by
        funext n
        cases n <;> simp only [boundaryForcingOf, smul_zero, zero_add,
          Finset.sum_const_zero, neg_zero]
      rw [nativeFreshResponse, hf]
      simp only [boundaryInitialOf, smul_zero, Finset.sum_const_zero, neg_zero]
      have hp : forcingPrimitive (0 : Mat d) (fun _ => (0 : Mat d)) = fun _ => 0 := by
        funext n
        induction n with
        | zero => rfl
        | succ n ih => simp only [forcingPrimitive_succ, ih, sub_self]
      rw [hp]
      simp only [rawPrimitiveConvolution, map_zero, smul_zero, Finset.sum_const_zero]
    simpa only [zero_add, zero_sub, hz, otherDoubleRaw] using hh
  unfold doubleCounterterm doubleRaw
  rw [he, nativeFreshResponse_add_sub, hneg]
  change boundaryPairLeadingRawResponse H v γ T +
      boundaryPairRawResponse H v γ T - (-otherDoubleRaw H v γ T) -
      boundaryPairLeadingRawResponse H v γ T = _
  abel

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong

end

/-! ## `long_double_decomposition` -/

section

/-!
The actual double-hit source has four-creation, two-creation and zero-creation
parts. The zero-creation part is exactly the finite boundary-leading field.
All numerical coordinate coincidences and original source embeddings remain.
-/

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit

open ProperRecursion OriginalEstimatesProof WrapProductBridge SeedFirstWrapContractions
  FreshBoundaryPairContractions MPInsertion.GaussianIBP GaussianMehler
  GaussianPolynomialEnergy FreshBoundaryCovariance HorizontalMPEvolution
  MPForcedRecurrence VerticalLongFiniteCoefficients

variable {d m : ℕ}

/-- The four cross-contractions, with a second Wick factor on the two
uncontracted coordinates. Repeated numerical equalities are all retained. -/
noncomputable def secondWickContacts (ν : ℝ) (x : Fin d → ℝ) (i j u v : Fin d) : ℝ :=
  (if i = u then x j*x v-ν*(if j = v then 1 else 0) else 0) +
  (if i = v then x j*x u-ν*(if j = u then 1 else 0) else 0) +
  (if j = u then x i*x v-ν*(if i = v then 1 else 0) else 0) +
  (if j = v then x i*x u-ν*(if i = u then 1 else 0) else 0)

noncomputable def zeroWickContacts (i j u v : Fin d) : ℝ :=
  (if i = u ∧ j = v then 1 else 0) + (if i = v ∧ j = u then 1 else 0)

/-- Offdiagonal output and distinct original source boundaries eliminate
only the two within-pair contractions; every cross-contraction survives. -/
theorem quartic_eq_fourth_second_zero (ν : ℝ) (x : Fin d → ℝ)
    (i j u v : Fin d) (hij : i ≠ j) (huv : u ≠ v) :
    x i*x j*x u*x v = fourthWickExpression ν x i j u v +
      ν*secondWickContacts ν x i j u v + ν^2*zeroWickContacts i j u v := by
  unfold fourthWickExpression secondWickContacts zeroWickContacts
  simp only [ite_eq_right hij, ite_eq_right huv, zero_mul, zero_add]
  by_cases hiu : i = u <;> by_cases hiv : i = v <;>
    by_cases hju : j = u <;> by_cases hjv : j = v <;>
    simp_all [eq_comm] <;> ring

/-- Native double-hit fourth Wick field, with the full original source
weight, fresh-row gate, and both original-coordinate occupancy masks. -/
noncomputable def fourthSource (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑a : Fin m, ∑s : Fin τ.squares ↪ Fin m,
      ∑c : Fin (τ.interior+2) ↪ Fin d,
        if a ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c then
          fourthWickExpression ((d : ℝ)⁻¹) (v a) i j
            (c τ.toShape.left) (c τ.toShape.right)*τ.toShape.labelingWeight v s c else 0

/-- Native double-hit two-creation field, including its exact factor ν. -/
noncomputable def secondSource (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑a : Fin m, ∑s : Fin τ.squares ↪ Fin m,
      ∑c : Fin (τ.interior+2) ↪ Fin d,
        if a ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c then
          (d : ℝ)⁻¹*secondWickContacts ((d : ℝ)⁻¹) (v a) i j
            (c τ.toShape.left) (c τ.toShape.right)*τ.toShape.labelingWeight v s c else 0

/-- Native zero-creation field, before evaluating its finite fresh-row sum. -/
noncomputable def zeroSource (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i = j then 0 else
    ∑a : Fin m, ∑s : Fin τ.squares ↪ Fin m,
      ∑c : Fin (τ.interior+2) ↪ Fin d,
        if a ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c then
          ((d : ℝ)⁻¹)^2*zeroWickContacts i j
            (c τ.toShape.left) (c τ.toShape.right)*τ.toShape.labelingWeight v s c else 0

/-- The full native double-hit source opens before any norm estimate. -/
theorem freshDoubleCollision_eq_fourth_second_zero (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    freshDoubleCollision τ v = fourthSource τ v + secondSource τ v + zeroSource τ v := by
  ext i j
  by_cases hij : i = j
  · simp only [freshDoubleCollision, fourthSource, secondSource, zeroSource,
      Matrix.add_apply, ite_eq_left hij, add_zero]
  · simp only [freshDoubleCollision, fourthSource, secondSource, zeroSource,
      Matrix.add_apply, ite_eq_right hij, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    by_cases hg : a ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c
    · simp only [ite_eq_left hg, interaction]
      rw [quartic_eq_fourth_second_zero ((d : ℝ)⁻¹) (v a) i j
        (c τ.toShape.left) (c τ.toShape.right) hij (CompressedLiftGram.CompensatedHeadPath.CollisionHead.boundary_coordinates_ne τ c)]
      ring
    · simp only [ite_eq_right hg, add_zero]

theorem zeroWickContacts_eq_match (τ : FramedShape)
    (c : Fin (τ.interior+2) ↪ Fin d) (i j : Fin d) (hij : i ≠ j) :
    zeroWickContacts i j (c τ.toShape.left) (c τ.toShape.right) =
      if boundaryPairMatch τ c i j then 1 else 0 := by
  unfold zeroWickContacts boundaryPairMatch
  have hflip₁ : (i = c τ.toShape.left ∧ j = c τ.toShape.right) =
      (c τ.toShape.left = i ∧ c τ.toShape.right = j) := by
    apply propext
    exact and_congr eq_comm eq_comm
  have hflip₂ : (i = c τ.toShape.right ∧ j = c τ.toShape.left) =
      (c τ.toShape.left = j ∧ c τ.toShape.right = i) := by
    apply propext
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₂.symm, h₁.symm⟩
  simp only [hflip₁, hflip₂]
  by_cases h₁ : c τ.toShape.left = i ∧ c τ.toShape.right = j
  · have h₂ : ¬(c τ.toShape.left = j ∧ c τ.toShape.right = i) :=
      fun h => hij (h₁.1.symm.trans h.1)
    rw [ite_eq_left h₁, ite_eq_right h₂, ite_eq_left (Or.inl h₁), add_zero]
  · rw [ite_eq_right h₁]
    simp only [h₁, false_or, zero_add]

theorem sum_fresh_constant (τ : FramedShape) (s : Fin τ.squares ↪ Fin m) (z : ℝ) :
    (∑a : Fin m, if a ∉ Set.range s then z else 0) = ((m-τ.squares : ℕ) : ℝ)*z := by
  have hf : Finset.univ.filter (fun a : Fin m => a ∉ Set.range s) = (Finset.univ.map s)ᶜ := by
    ext a
    simp [Set.mem_range]
  rw [←Finset.sum_filter, hf, Finset.sum_const, available_sample_card]
  simp only [nsmul_eq_mul]

theorem matching_weight_sum (τ : FramedShape) (v : Fin m → Fin d → ℝ)
    (i j : Fin d) (hij : i ≠ j) :
    (∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
      if boundaryPairMatch τ c i j then τ.toShape.labelingWeight v s c else 0) =
      τ.toShape.matrix v i j + τ.toShape.matrix v j i := by
  change _ =
    (∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
      if c τ.toShape.left = i ∧ c τ.toShape.right = j then τ.toShape.labelingWeight v s c else 0) +
    (∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
      if c τ.toShape.left = j ∧ c τ.toShape.right = i then τ.toShape.labelingWeight v s c else 0)
  simp only [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  unfold boundaryPairMatch
  by_cases h₁ : c τ.toShape.left = i ∧ c τ.toShape.right = j
  · have h₂ : ¬(c τ.toShape.left = j ∧ c τ.toShape.right = i) :=
      fun h => hij (h₁.1.symm.trans h.1)
    rw [ite_eq_left (Or.inl h₁), ite_eq_left h₁, ite_eq_right h₂, add_zero]
  · simp only [h₁, false_or, ite_false, zero_add]

/-- The two zero-creation cross-pairings give exactly the finite boundary
counterterm, with no calibration, source-size or dimension assumption. -/
theorem zeroSource_eq_boundaryPairLeadingMatrix (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : zeroSource τ v = boundaryPairLeadingMatrix τ v := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [zeroSource, boundaryPairLeadingMatrix, Matrix.smul_apply,
      Matrix.add_apply, Matrix.transpose_apply, FramedShape.matrix_diag_eq_zero,
      ite_true, add_zero, smul_zero]
  · simp only [zeroSource, boundaryPairLeadingMatrix, ite_eq_right hij,
      Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    have hlocal (a : Fin m) (s : Fin τ.squares ↪ Fin m)
        (c : Fin (τ.interior+2) ↪ Fin d) :
        (if a ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c then
          ((d : ℝ)⁻¹)^2*zeroWickContacts i j
            (c τ.toShape.left) (c τ.toShape.right)*τ.toShape.labelingWeight v s c else 0) =
        if a ∉ Set.range s then ((d : ℝ)⁻¹)^2*
          (if boundaryPairMatch τ c i j then τ.toShape.labelingWeight v s c else 0) else 0 := by
      rw [zeroWickContacts_eq_match τ c i j hij]
      by_cases ha : a ∉ Set.range s
      · by_cases hc : boundaryPairMatch τ c i j
        · obtain ⟨hi, hj⟩ := CompressedLiftGram.CompensatedHeadPath.CollisionHead.boundaryPairMatch_has_coordinates τ c i j hc
          have hg : a ∉ Set.range s ∧ i ∈ Set.range c ∧ j ∈ Set.range c := ⟨ha, hi, hj⟩
          simp only [ite_eq_left hg, ite_eq_left ha, ite_eq_left hc, mul_one]
        · simp only [ite_eq_right hc, mul_zero, zero_mul, ite_self]
      · rw [ite_eq_right (fun hg => ha hg.1), ite_eq_right ha]
    simp_rw [hlocal]
    let F := fun (a : Fin m) (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) =>
      if a ∉ Set.range s then ((d : ℝ)⁻¹)^2*
        (if boundaryPairMatch τ c i j then τ.toShape.labelingWeight v s c else 0) else 0
    change (∑a : Fin m, ∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d, F a s c) = _
    calc
      _ = ∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d, ∑a : Fin m, F a s c := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.sum_comm]
      _ = (((m-τ.squares : ℕ) : ℝ)*((d : ℝ)⁻¹)^2)*
          (∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
            if boundaryPairMatch τ c i j then τ.toShape.labelingWeight v s c else 0) := by
        dsimp only [F]
        simp_rw [sum_fresh_constant]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ = _ := by
        rw [matching_weight_sum τ v i j hij]
        simp only [div_eq_mul_inv, inv_pow]

/-- Centering removes precisely the complete zero-creation branch. -/
theorem freshDoubleCollision_sub_leading_eq_fourth_add_second
    (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    freshDoubleCollision τ v - boundaryPairLeadingMatrix τ v = fourthSource τ v + secondSource τ v := by
  rw [freshDoubleCollision_eq_fourth_second_zero, zeroSource_eq_boundaryPairLeadingMatrix]
  abel

/-- The literal source remaining inside the actual double-hit response. -/
noncomputable def centeredSource (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d := fourthSource τ v + secondSource τ v

/-- The same initial/later signed primitive is retained after the exact
zero-creation cancellation, including every finite root coefficient. -/
theorem doubleCounterterm_eq_native_centeredSource (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    doubleCounterterm H v γ T = nativeFreshResponse H v γ T (fun τ => centeredSource τ v) := by
  have hz : nativeFreshResponse H v γ T (fun _ => 0) = 0 := by
    have hi : boundaryInitialOf H (fun _ => (0 : Mat d)) = 0 := by
      simp only [boundaryInitialOf, smul_zero, Finset.sum_const_zero, neg_zero]
    have hf : boundaryForcingOf H (fun _ => (0 : Mat d)) = fun _ => 0 := by
      funext n
      cases n <;> simp only [boundaryForcingOf, smul_zero, add_zero,
        Finset.sum_const_zero, neg_zero]
    have hp : ∀n, MPForcedRecurrence.forcingPrimitive (0 : Mat d) (fun _ => 0) n = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [MPForcedRecurrence.forcingPrimitive_succ, ih, sub_zero]
    simp only [nativeFreshResponse, hi, hf, rawPrimitiveConvolution, hp,
      map_zero, smul_zero, Finset.sum_const_zero]
  have he := nativeFreshResponse_add_sub H v γ T
    (fun τ => freshDoubleCollision τ v) (fun _ => 0) (fun τ => boundaryPairLeadingMatrix τ v)
  simp only [add_zero, hz] at he
  have hs : (fun τ => freshDoubleCollision τ v - boundaryPairLeadingMatrix τ v) =
      fun τ => centeredSource τ v :=
    funext (fun τ => freshDoubleCollision_sub_leading_eq_fourth_add_second τ v)
  change nativeFreshResponse H v γ T (fun τ => freshDoubleCollision τ v) -
    nativeFreshResponse H v γ T (fun τ => boundaryPairLeadingMatrix τ v) = _
  rw [←he, hs]

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit

end
