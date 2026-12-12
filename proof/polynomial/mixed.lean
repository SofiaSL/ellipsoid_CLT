import graph.polynomial.horizontal.switches
import graph.polynomial.horizontal.unpaired
import proof.polynomial.vertical
import graph.polynomial.horizontal.direct_replacement
import graph.polynomial.random_collision_mean
import model.invariance
import proof.polynomial.dual.objective
import graph.very_long_seed_tail

/-!
# Mixed

This module collects the following parts, each in its own section:

- `horizontal`: Horizontal collision bounds at both calibrated Gaussian sample sizes
- `horizontal_short_collision`: Logarithmic tree restriction for the horizontal graph estimate
- `mixed`: Mixed dual objective from the centered proper-seed graph pairing
-/

/-! ## `horizontal` -/

section

/-! # Horizontal collision bounds at both calibrated Gaussian sample sizes -/

open Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof HorizontalJoin VerticalTailVariance

local notation "K" => polynomialDegree
local notation "J" => polynomialEscapeLength polynomialDegree

/-- Joint short-tree failure probability at all horizontal levels. -/
noncomputable def shortCollisionFailure (m : ℕ → ℕ) (f : ℕ → DerivationTree →₀ ℝ) (d : ℕ) : ENNReal :=
  gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (J d),
    1/(K d:ℝ)^6 < ‖randomCollisionPart (horizontalShortTrees d (f d)) s v‖}

private theorem horizontal_calibration {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) :
    ∀ᶠ d in atTop, (m d:ℝ)/(d:ℝ)^2 = aspect d (m d)/2 ∧ 1/4 ≤ aspect d (m d) ∧ aspect d (m d) ≤ 3/4 :=
  ha.aspect_range.mono fun _ h => ⟨by unfold aspect; ring, h⟩

private theorem horizontal_ordered {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ) (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
    ∀ᶠ d in atTop, orderedMass (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1 := by
  filter_upwards [hc,hv] with d hc hv
  rwa [retained_leadingVariance_eq _ _ _ _ hc] at hv

/-- Both calibrated witnesses have a negligible short-tree collision at radius K⁻⁶. -/
theorem short_collision_at_calibrated_samples :
    Tendsto (shortCollisionFailure polynomialWitness.sampleMinus polynomialWitness.primalExpansion) atTop (𝓝 0) ∧
    Tendsto (shortCollisionFailure polynomialWitness.samplePlus polynomialWitness.dualExpansion) atTop (𝓝 0) := by
  have h (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ)
      (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
      (hc : ∀ᶠ d in atTop, c d 1=0)
      (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
        (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :
      Tendsto (shortCollisionFailure m (fun d =>
        retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))) atTop (𝓝 0) :=
    horizontal_short_collision_probability m _ (horizontal_calibration ha)
      (hc.mono fun d hd => retained_support_proper (c d) (K d) _ _ hd) (horizontal_ordered c hc hv)
  exact ⟨h _ _ polynomialWitness.endpointPrimalAdmissible
    (polynomialWitness.eventually_primal_coefficients.mono fun _ hh => hh.1) (retained_variance.mono fun _ hh => hh.1.2),
    h _ _ polynomialWitness.endpointDualAdmissible
    (polynomialWitness.eventually_dual_coefficients.mono fun _ hh => hh.1) (retained_variance.mono fun _ hh => hh.2.2)⟩

/-- At either calibrated sample, the remaining large-tree estimate supplies the
horizontal field of the polynomial threshold. -/
theorem calibrated_collision_of_large_trees {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1)
    (hl : Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (J d),
      polynomialCollisionRadius K d/2 - 1/(K d:ℝ)^6 < ‖largeTreeCollision
        (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) s v‖}) atTop (𝓝 0)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (J d),
      polynomialCollisionRadius K d/2 < ‖randomCollisionPart
        (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) s v‖}) atTop (𝓝 0) :=
  horizontal_collision_of_large_tree_remainder m _ (horizontal_calibration ha)
    (hc.mono fun d h => retained_support_proper (c d) (K d) _ _ h) (horizontal_ordered c hc hv) hl

/-- At the two calibrated Gaussian samples, removing all dimension-paid diagrams
and all diagrams with short unpaired cost changes the scaled moment by little-o of one. -/
theorem fourth_error_at_calibrated_samples :
    let err := fun (m : ℕ → ℕ) (f : ℕ → DerivationTree →₀ ℝ) d =>
      (K d:ℝ)^20 * (randomCollisionFourthMoment d (m d) (J d) (f d) -
        largeUnpairedFourthMoment d (m d) (J d) (f d))
    Tendsto (err polynomialWitness.sampleMinus polynomialWitness.primalExpansion) atTop (𝓝 0) ∧
    Tendsto (err polynomialWitness.samplePlus polynomialWitness.dualExpansion) atTop (𝓝 0) := by
  have h (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ)
      (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
      (hc : ∀ᶠ d in atTop, c d 1=0 ∧ ∀ i, |c d i| ≤ 5)
      (hv : ∀ᶠ d in atTop, leadingVariance (aspect d (m d))
        (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) ≤ 1) :=
    largeUnpaired_fourth_error m c (horizontal_calibration ha) hc
      (horizontal_ordered c (hc.mono fun _ h => h.1) hv)
  exact ⟨h _ _ polynomialWitness.endpointPrimalAdmissible polynomialWitness.eventually_primal_coefficients
    (retained_variance.mono fun _ hh => hh.1.2),
    h _ _ polynomialWitness.endpointDualAdmissible polynomialWitness.eventually_dual_coefficients
    (retained_variance.mono fun _ hh => hh.2.2)⟩

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `horizontal_short_collision` -/

section

/-! # Logarithmic tree restriction for the horizontal graph estimate

At either calibrated sample, a uniform collision bound for restricted words
implies the random collision estimate in the polynomial threshold theorem. -/

open Filter Topology MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph Graph.ProperRecursion Graph.OriginalEstimatesProof Graph.HorizontalJoin
open Graph.HorizontalJoin.ShortTrees

local notation "K" => polynomialDegree
local notation "J" => polynomialEscapeLength polynomialDegree
local notation "R" => polynomialCollisionRadius polynomialDegree
local notation "P" => fun d => Graph.BoundedTree.InShortFamily (12*K d+2) (logarithmicTreeCap d) (logarithmicTreeCap d)

def ShortCollisionBound (m : ℕ → ℕ) (f : ℕ → DerivationTree →₀ ℝ) : Prop :=
  Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (J d),
    R d/8 < ‖shortCollision (f d) (P d) s v‖}) atTop (𝓝 0)

def RandomCollisionBound (m : ℕ → ℕ) (f : ℕ → DerivationTree →₀ ℝ) : Prop :=
  Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (J d),
    R d/2 < ‖randomCollisionPart (f d) s v‖}) atTop (𝓝 0)

private theorem replacement_radius : ∀ᶠ d : ℕ in atTop, 5/(d:ℝ)^2 ≤ R d/8 := by
  have hdim := (polynomialDegree.pow_div_dimension 5 (t:=1) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  simp only [Real.rpow_one] at hdim
  filter_upwards [hdim.eventually_le_const (by norm_num : (0:ℝ) < 1/40),
    eventually_ge_atTop (1:ℕ), polynomialDegree.tendsto_degree.eventually_ge_atTop 1] with d h hd hk
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0< d by omega)
  have hk' : 0 < (K d:ℝ) := by exact_mod_cast (show 0 < K d by omega)
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hh := (div_le_iff₀ hp).mp h
  rw [polynomialCollisionRadius,Real.rpow_neg hk'.le,Real.rpow_ofNat,←one_div,div_div]
  apply (div_le_div_iff₀ (sq_pos_of_pos hp) (by positivity)).mpr
  nlinarith only [hh,mul_le_mul_of_nonneg_right h₁ hp.le]

private theorem random_of_short (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (hc : ∀ᶠ d in atTop, c d 1=0) :
    let f := fun d => retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)
    (∀ᶠ d : ℕ in atTop, 1-1/(d:ℝ) ≤ leadingVariance (aspect d (m d)) (f d) ∧ leadingVariance (aspect d (m d)) (f d) ≤ 1) →
    (∀ᶠ d in atTop, gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (J d),
      5/(d:ℝ)^2 < ‖semicircleCollision (f d) s v - shortCollision (f d) (P d) s v‖} ≤ ENNReal.ofReal (22/(d:ℝ))) →
    ShortCollisionBound m f → RandomCollisionBound m f := by
  intro f hv hrepl hshort
  have hm : ∀ᶠ d in atTop, d ≤ m d := by
    filter_upwards [ha.aspect_range, eventually_ge_atTop (8:ℕ)] with d hg hd
    have hd8 : (8:ℝ) ≤ d := by exact_mod_cast hd
    have hp : (0:ℝ) < d := by linarith
    have h := (le_div_iff₀ (sq_pos_of_pos hp)).mp hg.1
    exact_mod_cast (show (d:ℝ) ≤ m d by nlinarith only [h,mul_le_mul_of_nonneg_right hd8 hp.le])
  have hnorm := backtrack_correction_failure m c hm hc hv
  let A (d : ℕ) := {v : Fin (m d) → Fin d → ℝ | ∃ s ∈ Finset.Ico 1 (J d),
      5/(d:ℝ)^2 < ‖semicircleCollision (f d) s v - shortCollision (f d) (P d) s v‖}
  let B (d : ℕ) := {v : Fin (m d) → Fin d → ℝ | ∃ s ∈ Finset.Ico 1 (J d),
      R d/8 < ‖shortCollision (f d) (P d) s v‖}
  let C (d : ℕ) := {v : Fin (m d) → Fin d → ℝ | ∃ s ∈ Finset.Ico 1 (J d),
      R d/4 < ‖backtrackNormCorrection (f d) s v‖}
  have ht : Tendsto (fun d : ℕ => 22/(d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hA : Tendsto (fun d => gaussianSample d (m d) (A d)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht) (.of_forall fun _ => zero_le) hrepl
  change Tendsto (fun d => gaussianSample d (m d) (B d)) atTop (𝓝 0) at hshort
  change Tendsto (fun d => gaussianSample d (m d) (C d)) atTop (𝓝 0) at hnorm
  apply failure_tendsto_zero_of_le_add (by simpa only [add_zero] using hA.add hshort) hnorm
  filter_upwards [replacement_radius] with d hrad
  have hh : {v : Fin (m d) → Fin d → ℝ | ∃ s ∈ Finset.Ico 1 (J d),
      R d/2 < ‖randomCollisionPart (f d) s v‖} ⊆ (A d ∪ B d) ∪ C d := by
    rintro v ⟨s,hs,he⟩
    by_contra hunion
    have hsa : ‖semicircleCollision (f d) s v-shortCollision (f d) (P d) s v‖ ≤ 5/(d:ℝ)^2 :=
      le_of_not_gt fun h => hunion (Or.inl (Or.inl ⟨s,hs,h⟩))
    have hsb : ‖shortCollision (f d) (P d) s v‖ ≤ R d/8 :=
      le_of_not_gt fun h => hunion (Or.inl (Or.inr ⟨s,hs,h⟩))
    have hsc : ‖backtrackNormCorrection (f d) s v‖ ≤ R d/4 :=
      le_of_not_gt fun h => hunion (Or.inr ⟨s,hs,h⟩)
    have heq := semicircleCollision_eq_three_sectors (f d) (Finset.mem_Ico.mp hs).1 v
    change semicircleCollision (f d) s v = randomCollisionPart (f d) s v + backtrackNormCorrection (f d) s v at heq
    have hrw : randomCollisionPart (f d) s v =
        ((semicircleCollision (f d) s v-shortCollision (f d) (P d) s v) + shortCollision (f d) (P d) s v) -
        backtrackNormCorrection (f d) s v := by rw [sub_add_cancel,heq,add_sub_cancel_right]
    rw [hrw] at he
    have hh := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hsa hsb)) hsc)
    linarith only [hh,he,hrad]
  exact (measure_mono hh).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))

/-- Each implication is independent of the other sample. Its conclusion
is the collisions field of the corresponding polynomial graph comparison. -/
theorem random_collision_of_logarithmic_trees :
    (ShortCollisionBound polynomialWitness.sampleMinus polynomialWitness.primalExpansion →
      RandomCollisionBound polynomialWitness.sampleMinus polynomialWitness.primalExpansion) ∧
    (ShortCollisionBound polynomialWitness.samplePlus polynomialWitness.dualExpansion →
      RandomCollisionBound polynomialWitness.samplePlus polynomialWitness.dualExpansion) :=
  ⟨random_of_short _ _ polynomialWitness.endpointPrimalAdmissible
    (polynomialWitness.eventually_primal_coefficients.mono fun _ h => h.1)
    (retained_variance.mono fun _ h => h.1) (polynomial_witness_short_collision.mono fun _ h => h.1),
   random_of_short _ _ polynomialWitness.endpointDualAdmissible
    (polynomialWitness.eventually_dual_coefficients.mono fun _ h => h.1)
    (retained_variance.mono fun _ h => h.2) (polynomial_witness_short_collision.mono fun _ h => h.2)⟩

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `mixed` -/

section

/-! # Mixed dual objective from the centered proper-seed graph pairing -/

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.RemainingScaffold
open Quantitative ProperRecursion OriginalEstimatesProof VerticalRawEvaluation MPInverse

/-- Keep the full centered step and test it against leaf paths only through level L. -/
noncomputable def stepSeedPairAt {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (c : ℕ → ℝ) (K D S L : ℕ) : ℝ :=
  frobInner (evaluate v (step c K D S) - c 0 • verticalSeed v K) (verticalSeed v L)

/-- The signed graph statistic paired with the full proper leaf-path seed. -/
noncomputable def stepSeedPair {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (c : ℕ → ℝ) (K D S : ℕ) : ℝ := stepSeedPairAt v c K D S K

/-- The test seed can stop at logarithmic degree. -/
noncomputable def polynomialMixedTestDegree (d : ℕ) : ℕ :=
  min (polynomialDegree d) ⌈48 * Real.log (d : ℝ)⌉₊

private theorem seedMultiplier_zero {K l : ℕ} (hl : l ≤ K) :
    rawPathCutMultiplier 0 K l = 1 := by
  rw [rawPathCutMultiplier, sum_kind]
  simp [Kind.deleted, multiplier, hl]

private theorem raw_seed_zero_aspect {d m : ℕ} (v : Fin m → Fin d → ℝ) (K : ℕ) :
    rawSeedLeading v 0 K = verticalSeed v K := by
  rw [rawSeedLeading, verticalSeed_eq_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [seedMultiplier_zero (by have := Finset.mem_range.mp hl; omega), one_smul]

private theorem rough_dual_energy : GaussianSampleGood (fun d (v : Fin (polynomialWitness.samplePlus d) → Fin d → ℝ) =>
    IsUnit (gramMatrix v).det ∧ frobInner (calR v) (calR v) ≤ 200*(d : ℝ)) := by
  let P := polynomialWitness
  apply polynomialWitness.tendsto_zero_of_inverse_dimension
  filter_upwards [seed_window_good_failure P.endpointDualAdmissible, scaffold_eta_energy_failure_le,
    P.eventually_scalar_parameters, eventually_ge_atTop (2 : ℕ)] with d hseed hη hs hd
  let γ := P.aspectPlus d
  let m := P.samplePlus d
  have hγ : 1/4 ≤ γ := by linarith only [hs.2.2.1.1]
  have hγ1 : γ ≤ 3/4 := hs.2.2.1.2
  have hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ := by change _=2*(m : ℝ)/(d : ℝ)^2; ring
  have hdp : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hη' := hη m γ hcal (by linarith) hγ1
  have hsub : {v : Fin m → Fin d → ℝ | ¬(IsUnit (gramMatrix v).det ∧
        frobInner (calR v) (calR v) ≤ 200*(d : ℝ))} ⊆
      {v | ¬SeedWindowGood γ v} ∪ {v | 2*(d : ℝ) < eta v ⬝ᵥ eta v} := by
    intro v hbad
    by_cases hG : SeedWindowGood γ v
    · apply Or.inr
      change 2*(d : ℝ) < _
      by_contra! hn
      apply hbad
      exact ⟨isUnit_det_of_LoewnerLB (ridge_fullGram_loewnerLB_of_traceFree_window (by omega) v hγ hγ1 hG.1) (by norm_num),
        seed_calR_energy_le (by omega) v hγ hγ1 hG.1 hn⟩
    · exact Or.inl hG
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hseed hη').trans ?_))
  have hfrac : (1/4 : ENNReal)*smallFailure d ≤ smallFailure d := by
    exact mul_le_of_le_one_left zero_le (by norm_num)
  apply (add_le_add hfrac (le_refl _)).trans
  rw [smallFailure, ←ENNReal.ofReal_add (Real.rpow_nonneg hdp.le _) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg hdp.le, Real.rpow_ofNat]
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  field_simp
  nlinarith only [hd2]

section Cutoff

local notation "K" => polynomialDegree
local notation "δ" => inverseDegreeCube polynomialDegree

private theorem rough_evaluation (f : ℕ → DerivationTree →₀ ℝ)
    (hf : ∀ᶠ d : ℕ in atTop, leadingVariance (polynomialWitness.aspectPlus d) (f d) ≤ 1) :
    GaussianSampleGood (fun d (v : Fin (polynomialWitness.samplePlus d) → Fin d → ℝ) => QFBound (evaluate v (f d)) (d : ℝ)) := by
  apply polynomialWitness.tendsto_zero_of_inverse_dimension
  filter_upwards [hf, eventually_gt_atTop (0 : ℕ)] with d hf hd
  have hdp : 0 < (d : ℝ) := by exact_mod_cast hd
  have he := evaluate_failure_le_second_moment (m := polynomialWitness.samplePlus d) (f d) hd (γ := polynomialWitness.aspectPlus d)
    (by change _ ≤ (2*(polynomialWitness.samplePlus d : ℝ)/(d : ℝ)^2)/2; exact le_of_eq (by ring))
    hdp
  apply he.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ (d : ℝ)*1/(d : ℝ)^2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hf hdp.le) (sq_nonneg _)
    _ = 1/(d : ℝ) := by field_simp

private theorem sample_ratio_le {d : ℕ} (h : polynomialWitness.aspectPlus d ≤ 3/4) :
    (polynomialWitness.samplePlus d : ℝ)/(d : ℝ)^2 ≤ 3/8 := by
  change 2*(polynomialWitness.samplePlus d : ℝ)/(d : ℝ)^2 ≤ 3/4 at h
  linarith only [h, show 2*(polynomialWitness.samplePlus d : ℝ)/(d : ℝ)^2 =
      2*((polynomialWitness.samplePlus d : ℝ)/(d : ℝ)^2) by ring]

private theorem rough_proper_seed : GaussianSampleGood (fun d (v : Fin (polynomialWitness.samplePlus d) → Fin d → ℝ) =>
    QFBound (verticalSeed v (K d)) (128*(d : ℝ))) := by
  apply polynomialWitness.tendsto_zero_of_inverse_dimension
  filter_upwards [polynomialWitness.eventually_scalar_parameters, eventually_gt_atTop (0 : ℕ)] with d hs hd
  have hdp : 0 < (d : ℝ) := by exact_mod_cast hd
  have h := VeryLongSeedTail.path_failure (L := 0) (M := K d) hd
    (sample_ratio_le hs.2.2.1.2) (fun _ => 1) (fun _ _ => by norm_num)
    (128*(d : ℝ)) (by positivity)
  simp only [one_smul, Nat.Ico_zero_eq_range, pow_zero, mul_one, ← verticalSeed_eq_sum] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (by field_simp; ring_nf; rfl))

private theorem short_test_tail : GaussianSampleGood (fun d (v : Fin (polynomialWitness.samplePlus d) → Fin d → ℝ) =>
    QFBound (verticalSeed v (K d) - verticalSeed v (polynomialMixedTestDegree d)) ((d : ℝ)⁻¹^2)) := by
  apply polynomialWitness.tendsto_zero_of_inverse_dimension
  filter_upwards [polynomialWitness.eventually_scalar_parameters, eventually_ge_atTop (8 : ℕ)] with d hs hd
  let L := ⌈48 * Real.log (d : ℝ)⌉₊
  by_cases hK : K d ≤ L
  · have hk : polynomialMixedTestDegree d = K d := min_eq_left hK
    have hz : QFBound (0 : Mat d) ((d : ℝ)⁻¹^2) := QFBound.zero (sq_nonneg _)
    simp only [hk, sub_self, hz, not_true_eq_false, Set.ofPred_false, measure_empty, zero_le]
  · have hL : L ≤ K d := (Nat.lt_of_not_ge hK).le
    have he (v : Fin (polynomialWitness.samplePlus d) → Fin d → ℝ) : verticalSeed v (K d) -
        verticalSeed v (polynomialMixedTestDegree d) =
        ∑ l ∈ Finset.Ico (L+1) (K d+1), seedLevel v l := by
      rw [polynomialMixedTestDegree, min_eq_right hL, verticalSeed_eq_sum, verticalSeed_eq_sum]
      exact (Finset.sum_Ico_eq_sub (seedLevel v) (by omega : L+1 ≤ K d+1)).symm
    have h := VeryLongSeedTail.seed_path_failure_long (L := L+1) (M := K d) hd
      (sample_ratio_le hs.2.2.1.2) (fun _ => 1) (fun _ _ => by norm_num) (by
        have hh : 48 * Real.log (d : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
        push_cast; linarith)
    simp_rw [he]
    simp only [one_smul] at h
    apply h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    rw [one_div, inv_pow]
    exact inv_anti₀ (by positivity) (by nlinarith [hd1])

private theorem abs_frob_two_bounds {d : ℕ} {A B : Mat d} {r s : ℝ}
    (hA : QFBound A r) (hB : QFBound B s) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |frobInner A B| ≤ (d : ℝ)*r*s := by
  have hc := CompressedLiftGram.frobInner_sq_le_self_mul_self A B
  have h := mul_le_mul (MiddleTailSourceVariance.frob_le_dim_of_qfBound hA hr) (MiddleTailSourceVariance.frob_le_dim_of_qfBound hB hs)
    (frobInner_self_nonneg B) (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg r))
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  exact hc.trans (h.trans_eq (by ring))

/-- Removing the long test paths costs o(d times the activation slack) in probability,
without any concentration hypothesis on the construction. -/
theorem polynomial_mixed_test_cutoff_error (a : ℝ) (ha : 0 < a) :
    Tendsto (fun d => gaussianSample d (polynomialWitness.samplePlus d) {v |
      a*δ d*(d : ℝ) < |stepSeedPair v (polynomialWitness.dualCoefficients d) (K d) (polynomialWitness.arity d) (polynomialWitness.size d) -
        stepSeedPairAt v (polynomialWitness.dualCoefficients d) (K d) (polynomialWitness.arity d) (polynomialWitness.size d) (polynomialMixedTestDegree d)|})
      atTop (𝓝 0) := by
  let residualAt := fun d => ProperRecursion.residual (polynomialWitness.dualCoefficients d) (K d) (polynomialWitness.arity d) (polynomialWitness.size d)
  have hres : ∀ᶠ d : ℕ in atTop, leadingVariance (polynomialWitness.aspectPlus d) (residualAt d) ≤ 1 := by
    filter_upwards [polynomialWitness.dual_certificate_of_truncation polynomial_truncation, polynomialDegree.tendsto_degree.eventually_ge_atTop 1]
      with d hv hk
    exact hv.trans (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk) (by norm_num))
  have hsmall : (fun d : ℕ => 642/(d : ℝ)) =o[atTop] δ := by
    simpa only [pow_zero, Real.rpow_one, mul_one_div] using
      (polynomialDegree.pow_div_dimension 0 (t := 1) (by norm_num)).const_mul_left (642:ℝ)
  have hh := (rough_evaluation polynomialWitness.dualExpansion (polynomialWitness.eventually_dual_variance.mono fun _ h => h.2)).and
    ((rough_evaluation residualAt hres).and (rough_proper_seed.and short_test_tail))
  simp only [← not_le]
  apply hh.mono
  filter_upwards [hsmall.def ha, polynomialWitness.slack_pos, polynomialWitness.eventually_scalar_parameters,
      eventually_gt_atTop (0 : ℕ)] with d h hdδ hs hd v hv
  obtain ⟨hRet,hRes,hSeed,hTail⟩ := hv
  have hdp : 0 < (d : ℝ) := by exact_mod_cast hd
  change ‖642/(d : ℝ)‖ ≤ a*‖δ d‖ at h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hdδ.le] at h
  have hsum := (hRet.add hRes).sub (hSeed.smul (polynomialWitness.dualCoefficients d 0))
  have he : evaluate v (polynomialWitness.dualExpansion d) + evaluate v (residualAt d) =
      evaluate v (step (polynomialWitness.dualCoefficients d) (K d) (polynomialWitness.arity d) (polynomialWitness.size d)) := by
    change evaluate v (retained _ (K d) _ _) + evaluate v (ProperRecursion.residual _ _ _ _) = _
    rw [ProperRecursion.residual, map_sub]; abel
  rw [he] at hsum
  have hb := hsum.mono (show (d:ℝ)+d+|polynomialWitness.dualCoefficients d 0| * (128*d) ≤ 642*d by
    linarith only [mul_le_mul_of_nonneg_right (hs.2.2.2.2.2.2.2.1 0) (by positivity : 0 ≤ 128*(d:ℝ))])
  simp only [stepSeedPair, stepSeedPairAt, ←frobInner_sub_right]
  apply (abs_frob_two_bounds hb hTail (by positivity) (sq_nonneg _)).trans
  calc
    _ = 642/(d : ℝ)*(d : ℝ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h hdp.le

end Cutoff

/-- The remaining dual scalar concentration bound at the tolerance used by the certificate. -/
def PolynomialMixedPairControl : Prop :=
  Tendsto (fun d => gaussianSample d (polynomialWitness.samplePlus d)
    {v | (1/10^15 : ℝ) * inverseDegreeCube polynomialDegree d * (d : ℝ) <
      |stepSeedPairAt v (polynomialWitness.dualCoefficients d) (polynomialDegree d)
        (polynomialWitness.arity d) (polynomialWitness.size d) (polynomialMixedTestDegree d)|}) atTop (𝓝 0)

end EllipsoidFitting.Graph.RemainingScaffold

end
