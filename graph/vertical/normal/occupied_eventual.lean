import graph.vertical.normal.vector_moment_tools
import graph.vertical.normal.occupied
import graph.vertical.tail_variance

/-!
# Occupied eventual

This module collects the following parts, each in its own section:

- `component_moment`
- `occupied_probability`
- `occupied_eventual`
-/

/-! ## `component_moment` -/

section

open Polynomial Matrix MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open OriginalEstimatesProof.CorePhysical
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  HorizontalSpaceSupport HorizontalStemExpansion HomogeneousSourceSlices
  MPInsertion.GaussianIBP GaussianGraphChaos GaussianMehler

variable {d m Dv T : ℕ}

theorem integral_normalSource_squareSlice_sixteen_le
    (hd : 0 < d) (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hsmall : (2 * (fixedWordCoreBase (32 * (Dv + T + 2)) : ℝ)) / d ≤ 1 / 2)
    (n : ℕ) (hn : n ≤ Dv) (depth : Option ℕ) (hdepth : ∀ r, depth = some r → r ≤ T) :
    (∫ v : Fin m → Fin d → ℝ,
      (normalSourceLinear v depth (framedSquareSlice H n) ⬝ᵥ
        normalSourceLinear v depth (framedSquareSlice H n)) ^ 16 ∂gaussianSample d m) ≤
      (d : ℝ) ^ 17 * (65536 * (Dv + T + 2 : ℝ) ^ 2 * (A * 4 ^ Dv) / d) ^ 32 := by
  let W : ℝ := Dv + T + 2
  let F : ℝ := A * 4 ^ Dv
  let u : ℝ := 4 * (n + sourceDepthCost depth : ℕ) + 3
  have hcost : sourceDepthCost depth ≤ T + 1 := by
    cases depth with
    | none => simp only [sourceDepthCost]; omega
    | some r => have hr := hdepth r rfl; simp only [sourceDepthCost]; omega
  have hu : u ≤ 4 * W := by
    dsimp [u, W]
    exact_mod_cast (show 4 * (n + sourceDepthCost depth) + 3 ≤ 4 * (Dv + T + 2) by omega)
  have hcoeff := normal_constant_le_square (u := u) (W := W) (by dsimp [u]; positivity)
    (by dsimp [W]; positivity) hu
  have hnormal := sourceMap_normal_moment_le (m := m) H (horizontalSpace_support hH) n depth hd 16
  have hsource := integral_sourceMap_squareSlice_frob16_le hd H hH hsize hA hL1
    hγ hγ1 hcal hsmall n depth hdepth
  have hh := normal_moment_prefactor_absorb (d := (d : ℝ)) (B := 16384 * W ^ 2) (F := F)
    (Nat.cast_nonneg d) (by dsimp [u]; positivity) hcoeff hnormal hsource
  have hr : 4 * (16384 * W ^ 2) * F / d = 65536 * W ^ 2 * F / d := by ring
  simpa only [hr] using hh

theorem integral_normalSource_sixteen_le
    (hd : 0 < d) (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hsmall : (2 * (fixedWordCoreBase (32 * (Dv + T + 2)) : ℝ)) / d ≤ 1 / 2)
    (depth : Option ℕ) (hdepth : ∀ r, depth = some r → r ≤ T) :
    (∫ v : Fin m → Fin d → ℝ,
      (normalSourceLinear v depth H ⬝ᵥ normalSourceLinear v depth H) ^ 16 ∂gaussianSample d m) ≤
      (d : ℝ) ^ 17 * (65536 * (Dv + T + 2 : ℝ) ^ 3 * (A * 4 ^ Dv) / d) ^ 32 := by
  let W : ℝ := Dv + T + 2
  let F : ℝ := A * 4 ^ Dv
  let R : ℝ := 65536 * W ^ 2 * F / d
  have hS : ∀ τ ∈ H.support, τ.squares ≤ Dv := by
    intro τ hτ
    have hv := hsize τ hτ
    change τ.squares + (τ.interior + 2) ≤ Dv at hv
    omega
  have he (v : Fin m → Fin d → ℝ) := normalSourceLinear_sum_slices H Dv hS v depth
  simp_rw [he]
  have hi (n : ℕ) (_hn : n ∈ Finset.range (Dv + 1)) :
      Integrable (fun v : Fin m → Fin d → ℝ =>
        (normalSourceLinear v depth (framedSquareSlice H n) ⬝ᵥ
          normalSourceLinear v depth (framedSquareSlice H n)) ^ 16) (gaussianSample d m) := by
    simpa only [normalSourceLinear_map] using
      integrable_signedNormalOccupied_energy_pow (d := d) (m := m)
        (sourceMap (framedSquareSlice H n) depth) 16
  have hm (n : ℕ) (hn : n ∈ Finset.range (Dv + 1)) :
      (∫ v : Fin m → Fin d → ℝ,
        (normalSourceLinear v depth (framedSquareSlice H n) ⬝ᵥ
          normalSourceLinear v depth (framedSquareSlice H n)) ^ 16 ∂gaussianSample d m) ≤
        (d : ℝ) ^ 17 * R ^ 32 :=
    integral_normalSource_squareSlice_sixteen_le hd H hH hsize hA hL1 hγ hγ1 hcal hsmall n
      (by have hh := Finset.mem_range.mp hn; omega) depth hdepth
  have hh := integral_vector_sum_energy_sixteen_le (gaussianSample d m) (Finset.range (Dv + 1))
    (fun n v => normalSourceLinear v depth (framedSquareSlice H n)) ((d : ℝ) ^ 17) R hi hm
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg d) 17)
  apply pow_le_pow_left₀ (by dsimp [R, W, F]; positivity)
  have hcard : ((Finset.range (Dv + 1)).card : ℝ) ≤ W := by
    simp only [Finset.card_range, Nat.cast_add, Nat.cast_one]
    dsimp [W]
    nlinarith [Nat.cast_nonneg T (α := ℝ)]
  have hR : 0 ≤ R := by dsimp [R, W, F]; positivity
  calc
    _ ≤ W * R := mul_le_mul_of_nonneg_right hcard hR
    _ = _ := by dsimp [R]; ring

theorem integral_normalComponent_energy_sixteen_le
    (hd : 0 < d) (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hsmall : (2 * (fixedWordCoreBase (32 * (Dv + T + 2)) : ℝ)) / d ≤ 1 / 2)
    (j : Fin (T + 1)) :
    (∫ v : Fin m → Fin d → ℝ,
      (normalComponent H v T j ⬝ᵥ normalComponent H v T j) ^ 16 ∂gaussianSample d m) ≤
      (d : ℝ) ^ 17 * (65536 * (Dv + T + 2 : ℝ) ^ 3 * (A * 4 ^ Dv) / d) ^ 32 := by
  by_cases hj : j.val = 0
  · simpa only [normalComponent, hj, ite_true, normalSourceLinear_none] using
      integral_normalSource_sixteen_le hd H hH hsize hA hL1 hγ hγ1 hcal hsmall none
        (by intro r hr; cases hr)
  · simpa only [normalComponent, hj, ite_false, normalSourceLinear_some] using
      integral_normalSource_sixteen_le hd H hH hsize hA hL1 hγ hγ1 hcal hsmall (some (j.val - 1))
        (by intro r hr; cases hr; omega)

theorem integral_normalMomentSum_le
    (hd : 0 < d) (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hsmall : (2 * (fixedWordCoreBase (32 * (Dv + T + 2)) : ℝ)) / d ≤ 1 / 2) :
    (∫ v : Fin m → Fin d → ℝ, normalMomentSum H v T ∂gaussianSample d m) ≤
      (T + 1 : ℝ) * (d : ℝ) ^ 17 *
        (65536 * (Dv + T + 2 : ℝ) ^ 3 * (A * 4 ^ Dv) / d) ^ 32 := by
  rw [show (fun v : Fin m → Fin d → ℝ => normalMomentSum H v T) =
      fun v => ∑ j : Fin (T + 1), (normalComponent H v T j ⬝ᵥ normalComponent H v T j) ^ 16 by rfl,
    integral_finsetSum _ (fun j _ => normalComponent_energy_pow_integrable H T j 16)]
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (T + 1)))) (fun j _ =>
    integral_normalComponent_energy_sixteen_le hd H hH hsize hA hL1 hγ hγ1 hcal hsmall j)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, mul_assoc] using hh

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `occupied_probability` -/

section

open Polynomial Matrix MeasureTheory Filter
open scoped BigOperators Classical
set_option maxHeartbeats 800000

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open OriginalEstimatesProof.CorePhysical
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  VerticalLongFiniteCoefficients MPForcedRecurrence CompressedLiftGram

variable {d m Dv T : ℕ}

theorem normalOccupiedRawResponse_zero (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    normalOccupiedRawResponse 0 v γ T = 0 := by
  have hi : normalInitial (0 : FramedCombination) v = 0 := by
    rw [normalInitial, signedNormalWeight_eq_sum]
    simp only [Finsupp.support_zero, Finset.sum_empty, map_zero, neg_zero]
  have he : normalForcing (0 : FramedCombination) v = fun _ => (0 : Mat d) := by
    funext r
    simp [normalForcing, normalStemSampleWeight]
  have hp (r : ℕ) : forcingPrimitive (normalInitial (0 : FramedCombination) v)
      (normalForcing (0 : FramedCombination) v) r = 0 := by
    rw [hi, he]
    induction r with
    | zero => rfl
    | succ r ih => simp only [forcingPrimitive_succ, ih, sub_zero]
  simp only [normalOccupiedRawResponse, rawPrimitiveConvolution, hp, map_zero,
    smul_zero, Finset.sum_const_zero]

/-- Complete actual initial/later occupied-normal forcing, under its actual
MP spectral gate, with the full primitive convolution already applied. -/
theorem normalOccupiedRawResponse_coarse_failure_le
    (hd : 0 < d) (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hsmall : (2 * (fixedWordCoreBase (32 * (Dv + T + 2)) : ℝ)) / d ≤ 1 / 2)
    (hnumeric : (4 : ℝ) ^ 16 * primitiveFrobConstant ^ 32 * (T + 1 : ℝ) ^ 80 *
      (65536 * (Dv + T + 2 : ℝ) ^ 3) ^ 32 ≤ (d : ℝ) / 64) :
    gaussianSample d m {v | QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
        (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
      ¬QFBound (normalOccupiedRawResponse H v γ T)
        (A * 4 ^ Dv * (d : ℝ) ^ (-3 / 8 : ℝ))} ≤
      ENNReal.ofReal (1 / (64 * (d : ℝ) ^ 2)) := by
  by_cases hAz : A = 0
  · have hHz : H = 0 := eq_zero_of_finiteCoefficientL1_le_zero H (by simpa only [hAz] using hL1)
    have he : {v : Fin m → Fin d → ℝ | QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ¬QFBound (normalOccupiedRawResponse H v γ T)
          (A * 4 ^ Dv * (d : ℝ) ^ (-3 / 8 : ℝ))} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      apply hv.2
      simp only [hHz, normalOccupiedRawResponse_zero, hAz, zero_mul]
      exact QFBound.zero le_rfl
    rw [he, measure_empty]
    exact bot_le
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let F : ℝ := A * 4 ^ Dv
  let C : ℝ := 65536 * (Dv + T + 2 : ℝ) ^ 3
  let R : ℝ := F * (d : ℝ) ^ (-3 / 8 : ℝ)
  let K : ℝ := (4 : ℝ) ^ 16 * primitiveFrobConstant ^ 32 * (T + 1 : ℝ) ^ 79
  have hF : 0 < F := by dsimp [F]; positivity
  have hR : 0 < R := mul_pos hF (Real.rpow_pos_of_pos hdR _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hi := ((normalMomentSum_integrable (d := d) (m := m) H T).const_mul K).div_const (R ^ 32)
  have hMean := integral_normalMomentSum_le hd H hH hsize hA hL1
    (by linarith : 0 ≤ γ) hγ1 hcal hsmall
  have hsub (v : Fin m → Fin d → ℝ) (hv :
      QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
        (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
      ¬QFBound (normalOccupiedRawResponse H v γ T) R) :
      1 ≤ K * normalMomentSum H v T / R ^ 32 := by
    have hbad : R ^ 2 < frobInner (normalOccupiedRawResponse H v γ T)
        (normalOccupiedRawResponse H v γ T) := by
      apply lt_of_not_ge
      intro hh
      exact hv.2 (QFBound_of_frobInner_self_le
        (normalOccupiedRawResponse_isSymm H v γ T) hR.le hh)
    have hp := pow_le_pow_left₀ (sq_nonneg R) hbad.le 16
    have hresp := normalOccupiedRawResponse_frob_sixteen_le_on_gate H v hγ hγ1 hv.1 T
    apply (le_div_iff₀ (pow_pos hR _)).mpr
    simpa only [one_mul, ← pow_mul] using hp.trans hresp
  have hmeasure : gaussianSample d m {v |
      QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
        (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
      ¬QFBound (normalOccupiedRawResponse H v γ T) R} ≤
      ENNReal.ofReal (∫ v : Fin m → Fin d → ℝ,
        K * normalMomentSum H v T / R ^ 32 ∂gaussianSample d m) :=
    hi.measure_le_integral
      (Filter.Eventually.of_forall (fun v => div_nonneg
        (mul_nonneg hK (normalMomentSum_nonneg H v T)) (pow_nonneg hR.le 32))) hsub
  apply hmeasure.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div, integral_const_mul]
  have hMean' : (∫ v : Fin m → Fin d → ℝ, normalMomentSum H v T ∂gaussianSample d m) ≤
      (T + 1 : ℝ) * (d : ℝ) ^ 17 * (C * F / d) ^ 32 := hMean
  have hupper := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMean' hK)
    (pow_nonneg hR.le 32)
  apply hupper.trans
  calc
    _ = (4 : ℝ) ^ 16 * primitiveFrobConstant ^ 32 * (T + 1 : ℝ) ^ 80 *
        ((d : ℝ) ^ 17 * (C * F / d) ^ 32 / (F * (d : ℝ) ^ (-3 / 8 : ℝ)) ^ 32) := by
      dsimp only [K, R]
      rw [show (T + 1 : ℝ) ^ 80 = (T + 1 : ℝ) ^ 79 * (T + 1 : ℝ) from pow_succ _ _]
      simp only [div_eq_mul_inv, mul_assoc]
    _ = ((4 : ℝ) ^ 16 * primitiveFrobConstant ^ 32 * (T + 1 : ℝ) ^ 80 * C ^ 32) *
        (d : ℝ) ^ (-3 : ℝ) := by
      rw [finite_forcing_moment_quotient hdR hF]
      simp only [mul_assoc]
    _ ≤ ((d : ℝ) / 64) * (d : ℝ) ^ (-3 : ℝ) :=
      mul_le_mul_of_nonneg_right hnumeric (Real.rpow_nonneg hdR.le _)
    _ = 1 / (64 * (d : ℝ) ^ 2) := by
      rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num,
        Real.rpow_neg hdR.le, Real.rpow_ofNat]
      field_simp [hdR.ne']

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `occupied_eventual` -/

section

open Matrix MeasureTheory Filter Asymptotics
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open OriginalEstimatesProof.CorePhysical
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution MPInverse
  VerticalLongFiniteCoefficients VerticalCoarseEnvelope CompressedLiftGram

/-- Complete actual normal-occupied forcing, including its initial source,
all actual later stems and full primitive convolution, at the original
noise plus the geometric 1/16 tail. -/
theorem eventually_normalOccupiedRawResponse_failure_le (κ : ℝ) (hκ : 0 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv q : ℕ) (A γ : ℝ),
      H ∈ horizontalSpace → (∀ τ ∈ H.support, τ.toShape.vertexCount ≤ Dv) →
      0 ≤ A → finiteCoefficientL1 H ≤ A → 1 ≤ q →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀ m : ℕ, (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      gaussianSample d m {v | QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ¬QFBound (normalOccupiedRawResponse H v γ (mpLongInverseCap κ d N))
          (rawGraphNoise d q N Dv A + tailEnvelope (1 / 16 : ℝ) N)} ≤
        ENNReal.ofReal (1 / (64 * (d : ℝ) ^ 2)) := by
  filter_upwards [eventually_normalOccupied_metadata κ hκ] with d hd H N Dv q A γ
    hH hsize hA hL1 hq hbudget m hcal hγ hγ1
  obtain ⟨hdpos, hsmall, hnumeric⟩ := hd N Dv hbudget
  have hradius : A * 4 ^ Dv * (d : ℝ) ^ (-3 / 8 : ℝ) ≤
      rawGraphNoise d q N Dv A + tailEnvelope (1 / 16 : ℝ) N := by
    apply le_trans _ (coarse_radius_le_original_noise_add_tail hA hq)
    gcongr
    norm_num
  refine (measure_mono ?_).trans
    (normalOccupiedRawResponse_coarse_failure_le hdpos H hH hsize hA hL1 hγ hγ1 hcal hsmall hnumeric)
  intro v hv
  exact ⟨hv.1, fun hh => hv.2 (hh.mono hradius)⟩

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
