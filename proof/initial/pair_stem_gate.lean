import proof.initial.pair_lambda
import proof.initial.pair_created_receiver_algebra
import proof.vertical.long_single_created
import proof.initial.pair_lambda_coordinates

/-!
# Pair stem gate

This module collects the following parts, each in its own section:

- `pair_lambda_remainder_mass`: Full weighted mass of the actual old-output lambda remainder. The only source-size exponential is 16^Dv; all traversal costs are fixed constants.
- `pair_rooted_geometry`: Concrete rooted data for the beta and positive-depth lambda families. Every premise here is geometric. The future rooted probability theorem may consume these roots and the existing source-weighted ma
- `pair_stem_gate`: A Frobenius gate for the literal signed source at an arbitrary depth, retaining geometric decay and allowing bounded transpose-invariant weights.
-/

/-! ## `pair_lambda_remainder_mass` -/

section

/-! Full weighted mass of the actual old-output lambda remainder. The only
source-size exponential is 16^Dv; all traversal costs are fixed constants. -/

open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted
  HorizontalSpaceSupport ProperRecursion OriginalEstimatesProof

variable {d m : ℕ}

noncomputable def initialLambdaRemainderTermConstant : ℝ :=
  (8 : ℝ)^4 * (Nat.factorial 6 : ℝ)^2

noncomputable def initialLambdaRemainderMassConstant : ℝ :=
  16 * initialLambdaRemainderTermConstant * (initialLambdaBranchConstant : ℝ)

theorem initialLambdaRemainderMassConstant_nonneg : 0 ≤ initialLambdaRemainderMassConstant := by
  unfold initialLambdaRemainderMassConstant initialLambdaRemainderTermConstant
  positivity

theorem initialLambdaRest_weighted_mass_le {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    {Dv : ℕ} (hsize : τ.toShape.vertexCount ≤ Dv) (j : ℕ) {γ : ℝ}
    (hd : 2 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ)^2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (p : LambdaRestTerm (FramedShape.stem j τ).toShape) :
    (|lambdaRestCoefficient (FramedShape.stem j τ).toShape d m p| *
      shapeWeight d γ (lambdaRestShape (FramedShape.stem j τ).toShape p)) *
        (12 : ℝ)^τ.toShape.vertexCount ≤
      2 * initialLambdaRemainderTermConstant * 16^Dv * (d : ℝ)⁻¹ := by
  have hI : ∀ u w, (FramedShape.stem j τ).toShape.index u w ≤ 2 :=
    fun u w => FramedShape.stem_boundedIndex j hτ.boundedIndex u.val w.val
  have ht := lambdaRestCoefficient_mass_le (FramedShape.stem j τ).toShape
    (FramedShape.admissible_stem j hτ.admissible) (FramedShape.boundary_distinct _) hI
    hd hm hγ0 hγ1 p
  change _ ≤ initialLambdaRemainderTermConstant * Real.sqrt 2 * γ^(1 / 2 : ℝ) *
    shapeWeight d γ (FramedShape.stem j τ).toShape * (d : ℝ)⁻¹ at ht
  have hγ : γ^(1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hγ0.le hγ1 (by norm_num)
  have hj : γ^((j : ℝ) / 2) ≤ 1 := Real.rpow_le_one hγ0.le hγ1 (by positivity)
  have hsq : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsource := horizontal_shapeWeight_mul_twelve_le (d := d) hτ hsize hγ0.le hγ1
  have hw := shapeWeight_nonneg d hγ0.le τ.toShape
  have hC : 0 ≤ initialLambdaRemainderTermConstant := by
    unfold initialLambdaRemainderTermConstant; positivity
  calc
    _ ≤ (initialLambdaRemainderTermConstant * Real.sqrt 2 * γ^(1 / 2 : ℝ) *
        shapeWeight d γ (FramedShape.stem j τ).toShape * (d : ℝ)⁻¹) *
          (12 : ℝ)^τ.toShape.vertexCount := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = initialLambdaRemainderTermConstant * Real.sqrt 2 * γ^(1 / 2 : ℝ) *
        γ^((j : ℝ) / 2) *
          (shapeWeight d γ τ.toShape * (12 : ℝ)^τ.toShape.vertexCount) * (d : ℝ)⁻¹ := by
      rw [FramedShape.shapeWeight_stem d j hγ0 τ]
      ring
    _ ≤ initialLambdaRemainderTermConstant * 2 * 1 * 1 * 16^Dv * (d : ℝ)⁻¹ := by
      gcongr
    _ = _ := by ring

/-- The cardinal and cap losses are polynomial of degree three. -/
theorem initialLambdaRemainder_mass_le (H : FramedCombination) (Dv T : ℕ) (A : ℝ)
    (hH : HorizontalBudget H Dv A) (_hA : 0 ≤ A) {γ : ℝ}
    (hd : 2 ≤ (d : ℝ)) (hm : (m : ℝ) = γ / 2 * (d : ℝ)^2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let hp := horizontalSpace_support hH.1
    (∑ p : InitialLambdaRemainderIndex H T, |initialLambdaRemainderCoefficient H T d m p| *
      geometricMass d γ (initialLambdaRemainderShape H T p)
        (initialLambdaRemainderTraversal H hp T p) (initialLambdaRemainderWeights H hp T p)) ≤
      initialLambdaRemainderMassConstant * (A * 16^Dv) *
        (Dv + 3*T + 6 : ℝ)^3 * (d : ℝ)^(-(1 : ℝ)) := by
  intro hp
  let V : ℕ := Dv + 3*T + 6
  let C := initialLambdaRemainderTermConstant
  let B : ℝ := initialLambdaBranchConstant
  let Q : ℝ := 16 * C * B * 16^Dv * (V : ℝ)^2 * (d : ℝ)⁻¹
  have hC : 0 ≤ C := by dsimp [C, initialLambdaRemainderTermConstant]; positivity
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hd0 : 0 < (d : ℝ) := by linarith
  have hper (p : InitialLambdaRemainderIndex H T) :
      |initialLambdaRemainderCoefficient H T d m p| *
        geometricMass d γ (initialLambdaRemainderShape H T p)
          (initialLambdaRemainderTraversal H hp T p) (initialLambdaRemainderWeights H hp T p) ≤
        4 * C * B * |H p.1.2.val| * 16^Dv * (d : ℝ)⁻¹ := by
    have hτ := hp p.1.2.val p.1.2.property
    have hf : ((initialLambdaRemainderWeights H hp T p).factor : ℝ) ≤
        B * (12 : ℝ)^p.1.2.val.toShape.vertexCount := by
      dsimp only [B]
      exact_mod_cast initialLambdaRemainderWeights_factor_le H hp T p
    have ht := initialLambdaRest_weighted_mass_le hτ
      (hH.2.1 p.1.2.val p.1.2.property) p.1.1.val hd hm hγ0 hγ1 p.2
    have hc := initialLambdaFamilyCoefficient_abs_le H T hd0 p.1
    have hw := shapeWeight_nonneg d hγ0.le (initialLambdaRemainderShape H T p)
    rw [initialLambdaRemainderCoefficient, abs_mul, geometricMass_eq_shapeWeight_mul_factor]
    calc
      _ = |initialLambdaFamilyCoefficient H T d p.1| *
          ((|lambdaRestCoefficient (FramedShape.stem p.1.1.val p.1.2.val).toShape d m p.2| *
            shapeWeight d γ (initialLambdaRemainderShape H T p)) *
              (initialLambdaRemainderWeights H hp T p).factor) := by ring
      _ ≤ (2 * |H p.1.2.val|) *
          ((|lambdaRestCoefficient (FramedShape.stem p.1.1.val p.1.2.val).toShape d m p.2| *
            shapeWeight d γ (initialLambdaRemainderShape H T p)) *
              (B * (12 : ℝ)^p.1.2.val.toShape.vertexCount)) := by
        gcongr
      _ = (2 * |H p.1.2.val|) * B *
          ((|lambdaRestCoefficient (FramedShape.stem p.1.1.val p.1.2.val).toShape d m p.2| *
            shapeWeight d γ (initialLambdaRemainderShape H T p)) *
              (12 : ℝ)^p.1.2.val.toShape.vertexCount) := by ring
      _ ≤ (2 * |H p.1.2.val|) * B * (2 * C * 16^Dv * (d : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring
  have hcard (p : InitialLambdaIndex H T) :
      (Fintype.card (LambdaRestTerm (FramedShape.stem p.1.val p.2.val).toShape) : ℝ) ≤
        4 * (V : ℝ)^2 := by
    have hz := initialZLeadStem_vertexCount p.2.val p.1.val
    have hs := hH.2.1 p.2.val p.2.property
    have hj := p.1.isLt
    have hn : (zLead (FramedShape.stem p.1.val p.2.val).toShape).circles + 1 ≤ V := by
      calc
        _ ≤ (zLead (FramedShape.stem p.1.val p.2.val).toShape).vertexCount + 1 :=
          Nat.add_le_add_right (Nat.le_add_left _ _) 1
        _ ≤ V := by
          rw [hz]
          dsimp [V]
          omega
    have hr : (((zLead (FramedShape.stem p.1.val p.2.val).toShape).circles + 1 : ℕ) : ℝ) ≤ V :=
      by exact_mod_cast hn
    calc
      _ ≤ 4 * ((((zLead (FramedShape.stem p.1.val p.2.val).toShape).circles + 1 : ℕ) : ℝ))^2 :=
        by exact_mod_cast card_lambdaRestTerm_le (FramedShape.stem p.1.val p.2.val).toShape
      _ ≤ _ := by gcongr
  have hlocal (p : InitialLambdaIndex H T) :
      (∑ t : LambdaRestTerm (FramedShape.stem p.1.val p.2.val).toShape,
        |initialLambdaRemainderCoefficient H T d m ⟨p, t⟩| *
          geometricMass d γ (initialLambdaRemainderShape H T ⟨p, t⟩)
            (initialLambdaRemainderTraversal H hp T ⟨p, t⟩)
            (initialLambdaRemainderWeights H hp T ⟨p, t⟩)) ≤ |H p.2.val| * Q := by
    calc
      _ ≤ ∑ _t : LambdaRestTerm (FramedShape.stem p.1.val p.2.val).toShape,
          4 * C * B * |H p.2.val| * 16^Dv * (d : ℝ)⁻¹ :=
        Finset.sum_le_sum (fun t _ => hper ⟨p, t⟩)
      _ = (Fintype.card (LambdaRestTerm (FramedShape.stem p.1.val p.2.val).toShape) : ℝ) *
          (4 * C * B * |H p.2.val| * 16^Dv * (d : ℝ)⁻¹) := by simp
      _ ≤ (4 * (V : ℝ)^2) * (4 * C * B * |H p.2.val| * 16^Dv * (d : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right (hcard p) (by positivity)
      _ = _ := by dsimp [Q]; ring
  have hL : (∑ τ : {τ // τ ∈ H.support}, |H τ.val|) ≤ A := by
    rw [← Finset.sum_subtype H.support (fun _ => Iff.rfl) (fun τ => |H τ|)]
    exact hH.2.2
  have hTV : (T : ℝ) ≤ V := by exact_mod_cast (show T ≤ V by dsimp [V]; omega)
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ p : InitialLambdaIndex H T, |H p.2.val| * Q := Finset.sum_le_sum fun p _ => hlocal p
    _ = (T : ℝ) * ((∑ τ : {τ // τ ∈ H.support}, |H τ.val|) * Q) := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    _ ≤ (V : ℝ) * (A * Q) :=
      mul_le_mul hTV (mul_le_mul_of_nonneg_right hL hQ) (by positivity) (by positivity)
    _ = _ := by
      rw [Real.rpow_neg_one]
      dsimp [Q, C, B, V, initialLambdaRemainderMassConstant]
      push_cast
      ring

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_rooted_geometry` -/

section

/-! Concrete rooted data for the beta and positive-depth lambda families.
Every premise here is geometric. The future rooted probability theorem may
consume these roots and the existing source-weighted masses directly. -/

open scoped Classical BigOperators
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted
  HorizontalSpaceSupport ProperRecursion OriginalEstimatesProof JacobiKernel

noncomputable def initialLambdaFrameRoot (τ : FramedShape) (j : ℕ) :
    Fin (initialLambdaFrame τ j).toShape.squares :=
  (initialLambdaFrameIso τ j).square.symm 0

theorem initialLambdaFrame_root_row_sum (τ : FramedShape) (j : ℕ) :
    (∑ w, (initialLambdaFrame τ j).toShape.index (initialLambdaFrameRoot τ j) w) = 6 := by
  calc
    _ = ∑ w, (initialLambdaStem τ j).index 0 w := by
      apply Fintype.sum_equiv (initialLambdaFrameIso τ j).circle
      intro w
      simpa only [initialLambdaFrameRoot, Equiv.apply_symm_apply] using
        ((initialLambdaFrameIso τ j).edge (initialLambdaFrameRoot τ j) w).symm
    _ = 6 := lambdaLead_row_sum_zero _

theorem initialLambdaFrame_root_data (τ : FramedShape) (j : ℕ) :
    (initialLambdaFrame τ j).toShape.index (initialLambdaFrameRoot τ j)
      (initialLambdaFrame τ j).toShape.left = 1 ∧
    (initialLambdaFrame τ j).toShape.index (initialLambdaFrameRoot τ j)
      (initialLambdaFrame τ j).toShape.right = 1 ∧
    (∀ u, u ≠ initialLambdaFrameRoot τ j →
      (initialLambdaFrame τ j).toShape.index u (initialLambdaFrame τ j).toShape.left = 0 ∧
      (initialLambdaFrame τ j).toShape.index u (initialLambdaFrame τ j).toShape.right = 0) ∧
    ((∑ w, (initialLambdaFrame τ j).toShape.index (initialLambdaFrameRoot τ j) w) ≠ 4 ∨
      ∃ w, 1 < (initialLambdaFrame τ j).toShape.index (initialLambdaFrameRoot τ j) w) := by
  apply rooted_data_of_iso (initialLambdaFrameIso τ j) 0
  · simp []
  · change (if (0 : Fin ((FramedShape.stem j τ).toShape.squares + 1)) = 0 then 1 else 0 : ℕ) = 1
    simp
  · intro u hu
    constructor
    · change (if u = 0 then 1 else 0 : ℕ) = 0
      simp [hu]
    · change (if u = 0 then 1 else 0 : ℕ) = 0
      simp [hu]
  · left
    rw [lambdaLead_row_sum_zero]
    norm_num

noncomputable def initialLambdaFamilyRoot (H : FramedCombination) (T : ℕ)
    (p : InitialLambdaIndex H T) : Fin (initialLambdaFamilyFrame H T p).toShape.squares :=
  initialLambdaFrameRoot p.2.val p.1.val

/-- All rooted-mass geometry for each member of the signed lambda family. -/
theorem initialLambdaFamily_root_data (H : FramedCombination) (T : ℕ) (p : InitialLambdaIndex H T) :
    (initialLambdaFamilyFrame H T p).toShape.index (initialLambdaFamilyRoot H T p)
      (initialLambdaFamilyFrame H T p).toShape.left = 1 ∧
    (initialLambdaFamilyFrame H T p).toShape.index (initialLambdaFamilyRoot H T p)
      (initialLambdaFamilyFrame H T p).toShape.right = 1 ∧
    (∀ u, u ≠ initialLambdaFamilyRoot H T p →
      (initialLambdaFamilyFrame H T p).toShape.index u (initialLambdaFamilyFrame H T p).toShape.left = 0 ∧
      (initialLambdaFamilyFrame H T p).toShape.index u (initialLambdaFamilyFrame H T p).toShape.right = 0) ∧
    ((∑ w, (initialLambdaFamilyFrame H T p).toShape.index (initialLambdaFamilyRoot H T p) w) ≠ 4 ∨
      ∃ w, 1 < (initialLambdaFamilyFrame H T p).toShape.index (initialLambdaFamilyRoot H T p) w) :=
  initialLambdaFrame_root_data p.2.val p.1.val

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_stem_gate` -/

section

/-! A Frobenius gate for the literal signed source at an arbitrary depth,
retaining geometric decay and allowing bounded transpose-invariant weights. -/

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  VerticalLongFiniteCoefficients CompressedLiftGram FreshBoundaryCovariance HorizontalSpaceSupport

variable {d m Dv : ℕ}

theorem integral_initialStemField_frob64_le (hd : 0 < d) (H : FramedCombination)
    (hgrammar : ∀ τ ∈ H.support, ProperHorizontalShape τ)
    (hsymm : ∀ v : Fin m → Fin d → ℝ, (evaluateFramed v H).IsSymm)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hcal : (m : ℝ) / (d : ℝ)^2 = γ / 2) (j : ℕ)
    (hsmall : (2 * (fixedWordCoreBase (128 * (Dv + j + 2)) : ℝ)) / d ≤ 1 / 2) :
    (∫ v : Fin m → Fin d → ℝ, frobInner (initialStemField H v j)
      (initialStemField H v j)^64 ∂gaussianSample d m) ≤
      (d : ℝ)^65 * (4 * (A * 4^Dv) * (7 / 8 : ℝ)^j)^128 := by
  have hp (v : Fin m → Fin d → ℝ) : frobInner (initialStemField H v j)
      (initialStemField H v j)^64 ≤ (d : ℝ)^64 * ‖initialStemField H v j‖^128 := by
    have hh := pow_le_pow_left₀ (frobInner_self_nonneg _)
      (frobInner_self_le_dim_mul_opNorm_sq (initialStemField H v j)) 64
    simpa only [mul_pow, ← pow_mul] using hh
  have hi := (integrable_polynomial_matrix_norm_pow
    (fun v : Fin m → Fin d → ℝ => evaluateFramed v (initialFreshStemSource H j))
    (evaluateFramed_isPolyFn _) 128).const_mul ((d : ℝ)^64)
  simp only [evaluate_initialFreshStemSource] at hi
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => by positivity))
    hi (Filter.Eventually.of_forall hp)).trans
  rw [integral_const_mul]
  have hm := integral_initialFreshStemSource_norm128_le hd H hgrammar hsymm hsize
    hA hL1 hγ hγ1 hcal j hsmall
  simp only [evaluate_initialFreshStemSource] at hm
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (d : ℝ)^64)).trans_eq (by ring)

theorem initialStemField_frob_gate_failure_le (hd : 0 < d) (H : FramedCombination)
    (hgrammar : ∀ τ ∈ H.support, ProperHorizontalShape τ)
    (hsymm : ∀ v : Fin m → Fin d → ℝ, (evaluateFramed v H).IsSymm)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hcal : (m : ℝ) / (d : ℝ)^2 = γ / 2) (j : ℕ)
    (hsmall : (2 * (fixedWordCoreBase (128 * (Dv + j + 2)) : ℝ)) / d ≤ 1 / 2) :
    gaussianSample d m {v |
      (4 * (A * 4^Dv) * (7 / 8 : ℝ)^j)^2 * (d : ℝ)^(35 / 32 : ℝ) <
        frobInner (initialStemField H v j) (initialStemField H v j)} ≤
      ENNReal.ofReal (1 / (d : ℝ)^5) := by
  by_cases hAz : A = 0
  · have hHz : H = 0 := eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hL1)
    simp [hHz, hAz, initialStemField, frobInner_eq_sum]
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let F : ℝ := 4 * (A * 4^Dv) * (7 / 8 : ℝ)^j
  let R : ℝ := F^2 * (d : ℝ)^(35 / 32 : ℝ)
  have hF : 0 < F := by dsimp [F]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hi := (frob_pow_integrable
    (fun v : Fin m → Fin d → ℝ => evaluateFramed v (initialFreshStemSource H j))
    (evaluateFramed_isPolyFn _) 64).div_const (R^64)
  simp only [evaluate_initialFreshStemSource] at hi
  have hp (v : Fin m → Fin d → ℝ)
      (hv : R < frobInner (initialStemField H v j) (initialStemField H v j)) :
      1 ≤ frobInner (initialStemField H v j) (initialStemField H v j)^64 / R^64 := by
    apply (le_div_iff₀ (pow_pos hR _)).mpr
    simpa only [one_mul] using pow_le_pow_left₀ hR.le hv.le 64
  have hmeasure := hi.measure_le_integral (s := {v |
      R < frobInner (initialStemField H v j) (initialStemField H v j)})
    (Filter.Eventually.of_forall (fun v => div_nonneg (by positivity) (pow_nonneg hR.le 64))) hp
  apply hmeasure.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div]
  apply (div_le_div_of_nonneg_right
    (integral_initialStemField_frob64_le hd H hgrammar hsymm hsize hA hL1 hγ hγ1 hcal j hsmall)
    (pow_nonneg hR.le 64)).trans_eq
  have hp : ((d : ℝ)^(35 / 32 : ℝ))^64 = (d : ℝ)^70 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdR.le]
    norm_num
  have hR64 : R^64 = F^128 * (d : ℝ)^70 := by
    dsimp only [R]
    rw [mul_pow, hp, ← pow_mul]
  change (d : ℝ)^65 * F^128 / R^64 = 1 / (d : ℝ)^5
  rw [hR64]
  field_simp [hF.ne', hdR.ne']

theorem initialStemField_offDiag (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (j : ℕ) :
    offdiagProjection d (initialStemField H v j) = initialStemField H v j := by
  apply offdiagProjection_eq_self_of_diag_zero
  intro a
  simp only [initialStemField, Matrix.sum_apply, Matrix.smul_apply,
    FramedShape.matrix_diag_eq_zero, smul_zero, Finset.sum_const_zero]

end EllipsoidFitting.Graph.BetaInsertion

end
