import proof.seed.middle
import graph.polynomial.random_collision_mean
import proof.progress.vertical

/-!
# Seed

This module collects the following parts, each in its own section:

- `seed_diagonal`: Diagonal of the actual affine seed at polynomial accuracy
- `seed`: The affine seed at polynomial witness degree
-/

/-! ## `seed_diagonal` -/

section

/-! # Diagonal of the actual affine seed at polynomial accuracy -/

open Filter Topology Asymptotics MeasureTheory
namespace EllipsoidFitting.Graph.RemainingScaffold
open Quantitative OriginalEstimatesProof

/-- The Gaussian rotation bound for the full coordinate diagonal of the seed
has radius `O(q/√d)` at polylogarithmic trace order `q`. -/
theorem polynomial_seed_diagonal {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : AdmissibleFamily ε a m γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ ¬QFBound
        (diagPart (calR v)) (C*(d : ℝ)^(-1/60 : ℝ))} ≤ smallFailure d := by
  refine ⟨17*10^6, by norm_num, ?_⟩
  have hlog : (fun d : ℕ => (Real.log (d : ℝ))^3) =o[atTop]
      (fun d : ℕ => (d : ℝ)^(1/4 : ℝ)) := by
    simpa only [Function.comp_def, Real.rpow_ofNat] using
      (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ)<1/4)).comp_tendsto
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [seed_diagonal_at_rotation_radius h,
    ((sharpenedTraceOrder_isLittleO_log_cube ε).trans hlog).bound zero_lt_one,
    eventually_ge_atTop (1 : ℕ)] with d hp hq hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hr : 1 ≤ (d : ℝ)^(1/4 : ℝ) := Real.one_le_rpow hd1 (by norm_num)
  have hq' : (sharpenedTraceOrder ε d : ℝ) ≤ (d : ℝ)^(1/4 : ℝ) := by
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg
      (Real.rpow_nonneg hd0.le _), one_mul] using hq
  have hsmall : (16*(sharpenedTraceOrder ε d : ℝ)+1) * Real.sqrt ((10^12:ℝ)*d)/(d : ℝ)
      ≤ 17*10^6 * (d : ℝ)^(-1/60 : ℝ) := by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt (10^12 : ℝ) = 10^6 by norm_num,
      Real.sqrt_eq_rpow]
    calc
      _ ≤ (17*(d : ℝ)^(1/4 : ℝ))*(10^6*(d : ℝ)^(1/2 : ℝ))/(d : ℝ) := by gcongr; linarith
      _ = 17*10^6*(d : ℝ)^(-1/4 : ℝ) := by
        rw [show -1/4 = ((1/4 : ℝ)+1/2)-1 by norm_num, Real.rpow_sub hd0,
          Real.rpow_one, Real.rpow_add hd0]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num))
        (by norm_num)
  apply (measure_mono ?_).trans (hp.trans ?_)
  · intro v hv
    exact ⟨hv.1, fun hg => hv.2 (hg.mono hsmall)⟩
  · exact (mul_le_mul_of_nonneg_right (by norm_num : (1/4 : ENNReal) ≤ 1) zero_le).trans_eq (one_mul _)

end EllipsoidFitting.Graph.RemainingScaffold

end

/-! ## `seed` -/

section

/-! # The affine seed at polynomial witness degree

The long raw Marchenko–Pastur polynomial has radius `O(d^(-1/60))` after
including the collision response, the projected diagonal, and the coordinate
diagonal of the affine seed. The exact Gaussian second moment controls all
remaining proper paths between the logarithmic and polynomial caps.
-/

open MeasureTheory Filter Matrix
open scoped BigOperators ENNReal Classical
namespace EllipsoidFitting.Graph.RemainingScaffold
open Quantitative ProperRecursion VerticalRawEvaluation OriginalEstimatesProof
open CompressedLiftGram

private theorem seedError_long_identity {d s : ℕ} (v : Fin s → Fin d → ℝ)
    (z : ℝ) (K T : ℕ) (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det) :
    seedError v K = (verticalSeed v K - rawSeedLeading v z T) +
      seedCollisionResponse v z T +
      offdiagLift v ((Polynomial.aeval (offdiagGram v) (seedRawInversePolynomial z T) -
        (offdiagGram v)⁻¹) *ᵥ eta v) + offdiagInverseProjection v (diagonalPart (calR v)) -
      diagPart (calR v) := by
  have hOD := offDiagPart_calR_eq v hG hM
  have he : offdiagLift v ((offdiagGram v)⁻¹ *ᵥ eta v) =
      (calR v - diagPart (calR v)) + offdiagInverseProjection v (diagonalPart (calR v)) := by
    rw [← sub_add_cancel (offdiagLift v ((offdiagGram v)⁻¹ *ᵥ eta v))
      (offdiagInverseProjection v (diagonalPart (calR v))), ← hOD]
    rfl
  rw [seedError, seedCollisionResponse, Matrix.sub_mulVec, map_sub, he]
  abel

private theorem seed_projected_diagonal {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : AdmissibleFamily ε a m γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | SeedWindowGood (γ d) v ∧ OffdiagWindowGood (γ d) v ∧
        ¬QFBound (offdiagInverseProjection v (diagonalPart (calR v))) (C*(d:ℝ)^(-1/60:ℝ))} ≤
          smallFailure d := by
  have he : -(1/60 : ℝ) = -1/60 := by norm_num
  obtain ⟨C, hC, hc⟩ := diagonal_correction_of_estimates_at_rate (t := (1/60:ℝ))
    (by norm_num) (1/32) (1/32) (1/32) (eventually_trace_calR_bound h)
    (seed_identity_lift_bound h) (by simpa only [he] using seed_tracefree_lift_bound_polynomial h)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc] with d hd
  rw [he] at hd
  exact hd.trans (mul_le_of_le_one_left zero_le (by
    rw [← ENNReal.add_div, ← ENNReal.add_div]
    apply (ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr
    norm_num))

/-- The affine seed error at the polynomial degree and the actual Gaussian
sample law of any admissible family. -/
theorem polynomial_seed_error {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : AdmissibleFamily ε a m γ) :
    ∃ C : ℝ, 0< C ∧ ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | ¬QFBound (seedError v (polynomialDegree d))
        (C*(d:ℝ)^(-1/60:ℝ))} ≤ 8*smallFailure d := by
  obtain ⟨B, hB, hproj⟩ := seed_projected_diagonal h
  obtain ⟨E, hE, hdiag⟩ := polynomial_seed_diagonal h
  obtain ⟨A, hA, hcoll⟩ := seed_collision_response_log_cap_rate h 1280 le_rfl (η:=29/60) (by norm_num)
  rw [show -(1/2-(29/60:ℝ)) = -1/60 by norm_num] at hcoll
  obtain ⟨F, hF, hinv⟩ := eventually_seed_polynomial_error_le h 1280 le_rfl
  refine ⟨1+A+F+B+E, by positivity, ?_⟩
  filter_upwards [PolynomialPathTail.polynomial_seed_cap_failure (κ := 1280) (by norm_num),
    hproj, hdiag, hcoll, hinv, seed_window_good_failure h, eventually_offdiagWindow_failure_le h,
    h.aspect_range, h.calibrated, eventually_ge_atTop (1 : ℕ)]
    with d htail hp hdg hc hi hs ho hasp hcal hd
  let μ := gaussianSample d (m d)
  let z := γ d
  let T := ⌈1280*Real.log (d:ℝ)⌉₊
  let r := (d:ℝ)^(-1/60 : ℝ)
  let u := (d:ℝ)^(-2 : ℝ)
  let S := {v : Fin (m d) → Fin d → ℝ | ¬ SeedWindowGood z v}
  let O := {v : Fin (m d) → Fin d → ℝ | ¬ OffdiagWindowGood z v}
  let D := {v : Fin (m d) → Fin d → ℝ | SeedWindowGood z v ∧ ¬ QFBound (diagPart (calR v)) (E*r)}
  let P := {v : Fin (m d) → Fin d → ℝ | SeedWindowGood z v ∧ OffdiagWindowGood z v ∧
    ¬ QFBound (offdiagInverseProjection v (diagonalPart (calR v))) (B*r)}
  let V := {v : Fin (m d) → Fin d → ℝ | SeedWindowGood z v ∧ OffdiagWindowGood z v ∧
    ¬ QFBound (seedCollisionResponse v z T) (A*r)}
  let U := {v : Fin (m d) → Fin d → ℝ | ¬ QFBound
    (verticalSeed v (polynomialDegree d) - rawSeedLeading v z T) u}
  have hu : u ≤ r := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num)
  have hz : 0 ≤ z := by dsimp [z]; linarith [hasp.1]
  have hratio : (m d : ℝ)/(d:ℝ)^2 ≤ 3/8 := by
    rw [hcal, aspect] at hasp
    linarith only [hasp.2, show 2*(m d:ℝ)/(d:ℝ)^2 = 2*((m d:ℝ)/(d:ℝ)^2) by ring]
  have hU : μ U ≤ smallFailure d := htail hratio hz hasp.2
  have hbad : {v : Fin (m d) → Fin d → ℝ | ¬ QFBound (seedError v (polynomialDegree d))
      ((1+A+F+B+E)*r)} ⊆ S ∪ (O ∪ (D ∪ (P ∪ (V ∪ U)))) := by
    intro v hv
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    obtain ⟨hS,hO,hD,hP,hV,hU⟩ := hn
    have hsw : SeedWindowGood z v := by simpa [S] using hS
    have how : OffdiagWindowGood z v := by simpa [O] using hO
    have hb := not_not.mp (fun hx => hP ⟨hsw, how, hx⟩)
    have ha := not_not.mp (fun hx => hV ⟨hsw, how, hx⟩)
    have he := not_not.mp (fun hx => hD ⟨hsw, hx⟩)
    have ht := not_not.mp hU
    have hfi := hi 0 v hsw how
    rw [MPInverse.mpLongInverseCap, max_eq_right (Nat.zero_le _)] at hfi
    apply hv
    rw [seedError_long_identity v z _ T
      (MPInverse.isUnit_det_of_mp_window hasp.1 hasp.2 how)
      (GramRankOne.gramMatrix_inverse_of_offdiag_window v hasp.1 hasp.2 how).1]
    apply ((((ht.mono hu).add ha).add (hfi.mono (mul_le_mul_of_nonneg_left hu hF.le))).add hb).sub he |>.mono
    ring_nf
    exact le_rfl
  have hs' : μ S ≤ smallFailure d := hs.trans (mul_le_of_le_one_left zero_le (by norm_num))
  have ho' : μ O ≤ smallFailure d := ho.trans (mul_le_of_le_one_left zero_le (by norm_num))
  have hv' : μ V ≤ smallFailure d := hc.trans (mul_le_of_le_one_left zero_le (by
    apply (ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr
    norm_num))
  calc
    _ ≤ μ (S ∪ (O ∪ (D ∪ (P ∪ (V ∪ U))))) := measure_mono hbad
    _ ≤ μ S + (μ O + (μ D + (μ P + (μ V + μ U)))) :=
      (measure_union_le _ _).trans (add_le_add_right ((measure_union_le _ _).trans (add_le_add_right
        ((measure_union_le _ _).trans (add_le_add_right ((measure_union_le _ _).trans
          (add_le_add_right (measure_union_le _ _) _)) _)) _)) _)
    _ ≤ _ := (add_le_add hs' (add_le_add ho' (add_le_add hdg
      (add_le_add hp (add_le_add hv' hU))))).trans (by
        have hh : (6:ENNReal) ≤ 8 := by norm_num
        convert mul_le_mul_of_nonneg_right hh (show (0:ENNReal) ≤ smallFailure d from zero_le) using 1
        ring)

end EllipsoidFitting.Graph.RemainingScaffold

end
