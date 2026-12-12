import proof.vertical.long_single_initial_angular_adapter
import graph.offdiag.lift
import graph.vertical.tail_variance
import proof.vertical.long_single_created_family_mass
import proof.common
import proof.seed.middle
import proof.dual

/-!
# Assembly

This module collects the following parts, each in its own section:

- `inverse_lift_coordinate_moment_tail`
- `vertical`: Vertical long-cap assembly from the remaining single-hit obligation
- `assembly`: End-to-end assembly from two analytic inputs
-/

/-! ## `inverse_lift_coordinate_moment_tail` -/

section

open Matrix MeasureTheory Filter Asymptotics
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion
open CompressedLiftGram MPInverse ProperRecursion OriginalEstimatesProof Quantitative
variable {d m : ℕ}

/-- A decaying coordinate energy moment survives transport by the genuine
inverse on the original MP event. No independence of coordinates and inverse
is needed, and the moment is taken under the original Gaussian measure. -/
theorem inverseLift_failure_le_of_coordinate_moment
    (hd : 0 < d) (c : (Fin m → Fin d → ℝ) → Fin m → ℝ)
    {γ C F : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) (hF : 0 < F)
    (hi : Integrable (fun v => (c v ⬝ᵥ c v)^16) (gaussianSample d m))
    (hmoment : (∫ v, (c v ⬝ᵥ c v)^16 ∂gaussianSample d m) ≤
      (C*F)^32/(d : ℝ)^15) :
    gaussianSample d m {v |
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
      ¬QFBound (offdiagLift v ((offdiagGram v)⁻¹*ᵥc v))
        (F*(d : ℝ)^(-3/8 : ℝ))} ≤
      ENNReal.ofReal ((200*C)^32/(d : ℝ)^3) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let R : ℝ := F*(d : ℝ)^(-3/8 : ℝ)/200
  have hR : 0 < R := by dsimp only [R]; positivity
  have hsub (v : Fin m → Fin d → ℝ)
      (hv : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (offdiagLift v ((offdiagGram v)⁻¹*ᵥc v))
          (F*(d : ℝ)^(-3/8 : ℝ))) :
      1 ≤ (c v ⬝ᵥ c v)^16/R^32 := by
    have hlarge : R^2 < c v ⬝ᵥ c v := by
      by_contra hn
      have hb := offdiagLift_mulVec_qfBound_of_mp_window v hγ hγ1 hv.1
        (offdiagGram v)⁻¹ (c v) (C := 100) (r := R)
        (by norm_num) hR.le (norm_inverse_le_of_mp_window hγ hγ1 hv.1)
        (le_of_not_gt hn)
      apply hv.2
      convert hb using 1
      dsimp only [R]
      ring
    apply (le_div_iff₀ (pow_pos hR _)).mpr
    simpa only [one_mul, ←pow_mul] using
      pow_le_pow_left₀ (sq_nonneg R) hlarge.le 16
  have htail := (hi.div_const (R^32)).measure_le_integral (s := {v |
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
      ¬QFBound (offdiagLift v ((offdiagGram v)⁻¹*ᵥc v)) (F*(d : ℝ)^(-3/8 : ℝ))})
    (Filter.Eventually.of_forall (fun _ => div_nonneg (by positivity)
      (pow_nonneg hR.le 32))) hsub
  apply htail.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div]
  apply (div_le_div_of_nonneg_right hmoment (pow_nonneg hR.le 32)).trans_eq
  have hp : ((d : ℝ)^(-3/8 : ℝ))^32 = ((d : ℝ)^12)⁻¹ := by
    rw [←Real.rpow_natCast, ←Real.rpow_mul hdR.le]
    norm_num only [show (-3/8 : ℝ)*(32 : ℕ) = -(12 : ℕ) by norm_num]
    simp only [Real.rpow_neg hdR.le, Real.rpow_ofNat]
  dsimp only [R]
  simp only [div_pow, mul_pow, hp]
  field_simp [hF.ne', hdR.ne']

/-- Any fixed polynomial degree cost is absorbed by one dimension power
under the original vertex budget. The constants are uniform in both budgets. -/
theorem eventually_source_degree_cost_le_dimension (C : ℝ) (k : ℕ) (hC : 0 ≤ C) :
    ∀ᶠ d : ℕ in atTop, ∀ N Dv : ℕ,
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      C*(Dv+2 : ℝ)^k ≤ (d : ℝ) := by
  have hs := (((Real.isLittleO_pow_log_id_atTop (n := k)).const_mul_left (C*3^k)).comp_tendsto
    tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hs, hl, eventually_ge_atTop (1 : ℕ)] with d hs hl hd N Dv hb
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hDv : (Dv : ℝ) ≤ Real.log (d : ℝ) := by
    unfold rawVertexBudget at hb
    push_cast at hb
    linarith only [hb, Nat.cast_nonneg N (α := ℝ)]
  have hDv2 : (Dv+2 : ℝ) ≤ 3*Real.log (d : ℝ) := by linarith
  calc
    _ ≤ C*(3*Real.log (d : ℝ))^k := by gcongr
    _ = (C*3^k)*Real.log (d : ℝ)^k := by rw [mul_pow]; ring
    _ ≤ (d : ℝ) := (le_abs_self _).trans (by
      simpa only [Function.comp_def, id_eq, Real.norm_eq_abs, abs_of_nonneg hdR.le] using hs)

/-- A polynomial source-degree cost in the decaying coordinate moment gives
any fixed inverse-square failure allocation at the paper-compatible radius. -/
theorem eventually_inverseLift_failure_le_of_coordinate_moment
    (K b : ℝ) (p : ℕ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (m N Dv : ℕ)
      (c : (Fin m → Fin d → ℝ) → Fin m → ℝ) (γ F : ℝ),
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      1/4 ≤ γ → γ ≤ 3/4 → 0 < F →
      Integrable (fun v => (c v ⬝ᵥ c v)^16) (gaussianSample d m) →
      (∫v, (c v ⬝ᵥ c v)^16 ∂gaussianSample d m) ≤
        (K*(Dv+2 : ℝ)^p*F)^32/(d : ℝ)^15 →
      gaussianSample d m {v |
        QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ)) ∧
        ¬QFBound (offdiagLift v ((offdiagGram v)⁻¹*ᵥc v))
          (F*(d : ℝ)^(-3/8 : ℝ))} ≤
        ENNReal.ofReal (1/(b*(d : ℝ)^2)) := by
  filter_upwards [eventually_source_degree_cost_le_dimension
    (b*(200*K)^32) (32*p) (by positivity), eventually_ge_atTop (1 : ℕ)]
    with d hn hd m N Dv c γ F hbudget hγ hγ1 hF hi hm
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hdpos
  apply (inverseLift_failure_le_of_coordinate_moment hdpos c hγ hγ1 hF hi hm).trans
  apply ENNReal.ofReal_le_ofReal
  have hnum : b*(200*(K*(Dv+2 : ℝ)^p))^32 ≤ (d : ℝ) := by
    convert hn N Dv hbudget using 1
    rw [show 200*(K*(Dv+2 : ℝ)^p) = (200*K)*(Dv+2 : ℝ)^p by ring,
      mul_pow, ←pow_mul, show p*32 = 32*p by omega]
    ring
  apply (div_le_div_iff₀ (pow_pos hdR 3) (mul_pos hb (sq_pos_of_pos hdR))).mpr
  have hh := mul_le_mul_of_nonneg_right hnum (sq_nonneg (d : ℝ))
  convert hh using 1 <;> ring

end EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion

end

/-! ## `vertical` -/

section

/-!
# Vertical long-cap assembly from the remaining single-hit obligation

The double-hit estimate and every earlier sector are proved. The only
unprovided input to this route is the actual common-prefix/single-hit/insertion
comparison, with its original 6/128 failure reserve. The exact original goal
follows conditionally from that input. No coarse nonroot comparison or
additional admitted theorem is retained.
-/

namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof

end EllipsoidFitting.Graph.RemainingScaffold

end

/-! ## `assembly` -/

section

/-!
# End-to-end assembly from two analytic inputs

`RemainingProofInputs` bundles the two analytic estimates the threshold proofs consume (the
single-hit insertion estimate and the seed graph defect). Every constructor below takes them as
arguments; `proof.progress` supplies them from the five numbered proof steps, which gives the
unconditional theorems of `main.lean`. The vertical route supplies the proved double-hit
estimate itself. The complete signed middle comparison and all negative-side estimates are
proved.

The estimate family and its rate record are chosen as one dependent pair.
The final threshold adapters expose inputs for their actual primal or dual
calibrated family.
-/
open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.RemainingScaffold
open OriginalEstimatesProof ProperRecursion Quantitative VerticalRawEvaluation
variable {ε : ℝ} {a : ℕ} {m : ℕ→ℕ} {γ : ℕ→ℝ}

/-- The two analytic inputs of the assembly, proved from the five numbered steps in
`proof.progress`. Double-hit control, middle tails, and the negative-side estimates are
proved separately and are not requested again as inputs. -/
structure RemainingProofInputs (ε : ℝ) (m : ℕ → ℕ) (γ : ℕ → ℝ) : Prop where
  singleHitInsertion : VerticalLong.SingleHitInsertionObligation ε m γ
  seedGraphDefect : SeedGraphDefectObligation ε m γ






end EllipsoidFitting.Graph.RemainingScaffold

end
