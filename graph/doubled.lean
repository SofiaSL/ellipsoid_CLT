import graph.fixed.deficit
import graph.norm.fixed_word
import graph.coefficient_bounds

/-!
# Doubled

This module collects the following parts, each in its own section:

- `trace_metadata`: The same metadata certificates cover doubled trace order
- `fixed_word_high_tail`: The actual high-deficit tail at twice the prescribed trace order
- `norm_correction_eventual`: The actual norm correction at the doubled Holder trace order
- `norm_graph_noise`: The actual fourth-order norm correction fits the requested graph noise
-/

/-! ## `trace_metadata` -/

section

/-! # The same metadata certificates cover doubled trace order -/

open Filter Topology
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative

set_option exponentiation.threshold 600 in
/-- Doubling the actual original cost at most squares its fixed metadata
base. This keeps all polynomial certificates at the same dimension. -/
theorem fixedWordCoreBase_double_le_square (R : ℕ) :
    fixedWordCoreBase (2*R) ≤ (fixedWordCoreBase R)^2 := by
  have hscale : 500*(2*R+1) ≤ 2*(500*(R+1)) := by omega
  have hpow : 2^300 ≤ (500*(R+1))^300 := Nat.pow_le_pow_left (by omega) _
  have hbase : 2^300 ≤ fixedWordCoreBase R := by unfold fixedWordCoreBase; omega
  calc
    _ ≤ 2*(2*(500*(R+1)))^300 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hscale _)
    _ = 2^300*fixedWordCoreBase R := by
      unfold fixedWordCoreBase
      rw [mul_pow]
      exact Nat.mul_left_comm _ _ _
    _ ≤ fixedWordCoreBase R*fixedWordCoreBase R := Nat.mul_le_mul_right _ hbase
    _ = _ := (pow_two _).symm

theorem fixedWordCoreBase_two_le (R : ℕ) : 2 ≤ fixedWordCoreBase R := by
  have hp : 1 ≤ (500*(R+1))^300 := one_le_pow₀ (by omega)
  unfold fixedWordCoreBase
  omega

/-- Every fixed power remains subdimension when the actual trace order
is doubled for the Holder CC* fourth moment. -/
theorem eventually_fixedWordCoreBase_doubled_cost_power_le_at_window
    (ε : ℝ) (W : SemicircleWindow) (L : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ j D : ℕ, j ≤ W.cap d →
      (D : ℝ) ≤ Real.log (d : ℝ) →
      (fixedWordCoreBase ((j*(4*sharpenedTraceOrder ε d))*D) : ℝ)^L ≤ d := by
  filter_upwards [eventually_fixedWordCoreBase_cost_power_le_at_window ε W (2*L)] with d hc j D hj hD
  have hidx : (j*(4*sharpenedTraceOrder ε d))*D =
      2*((j*(2*sharpenedTraceOrder ε d))*D) := by ring
  have hb : (fixedWordCoreBase ((j*(4*sharpenedTraceOrder ε d))*D) : ℝ) ≤
      (fixedWordCoreBase ((j*(2*sharpenedTraceOrder ε d))*D) : ℝ)^2 := by
    rw [hidx]
    exact_mod_cast fixedWordCoreBase_double_le_square ((j*(2*sharpenedTraceOrder ε d))*D)
  calc
    _ ≤ ((fixedWordCoreBase ((j*(2*sharpenedTraceOrder ε d))*D) : ℝ)^2)^L :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hb L
    _ = (fixedWordCoreBase ((j*(2*sharpenedTraceOrder ε d))*D) : ℝ)^(2*L) := by rw [←pow_mul]
    _ ≤ _ := hc j D hj hD

/-- A square certificate gives the exact geometric ratio1/2 for the
doubled arity; the actual fixed-word base is always at least2. -/
theorem eventually_fixedWordCoreBase_doubled_norm_cost_small_at_window
    (ε : ℝ) (W : SemicircleWindow) :
    ∀ᶠ d : ℕ in atTop, ∀ j D : ℕ, j ≤ W.cap d →
      (D : ℝ) ≤ Real.log (d : ℝ) →
      (fixedWordCoreBase ((j*(4*sharpenedTraceOrder ε d))*D) : ℝ)/d ≤ 1/2 := by
  filter_upwards [eventually_fixedWordCoreBase_doubled_cost_power_le_at_window ε W 2,
    eventually_gt_atTop (0 : ℕ)] with d hc hd j D hj hD
  have hb : (2 : ℝ) ≤ fixedWordCoreBase ((j*(4*sharpenedTraceOrder ε d))*D) := by
    exact_mod_cast fixedWordCoreBase_two_le ((j*(4*sharpenedTraceOrder ε d))*D)
  have hp := hc j D hj hD
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  apply (div_le_iff₀ hdR).mpr
  nlinarith

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `fixed_word_high_tail` -/

section

/-! # The actual high-deficit tail at twice the prescribed trace order -/

open Filter Topology Asymptotics
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion NonnegativeMoments CorePhysical

/-- The high-deficit coefficient tail used after Holder CC* has no new
arity or metadata premise: the original allowed j-window suffices. -/
theorem eventually_actual_fixed_word_high_deficit_tail_doubled_at_window
    (ε : ℝ) (W : SemicircleWindow) :
    ∀ᶠ d : ℕ in atTop, ∀ (m K j D r N : ℕ) (γ A : ℝ)
      (f : DerivationTree →₀ ℝ),
      0 < K → K ≤ j*(4*sharpenedTraceOrder ε d) →
      j ≤ W.cap d → (D : ℝ) ≤ Real.log (d : ℝ) →
      1001*(2*sharpenedTraceOrder ε d) ≤ 1000*r →
      (m : ℝ)/(d : ℝ)^2 = γ/2 → 1/4 ≤ γ → γ ≤ 1 →
      Separated f → leadingVariance γ f = 1 →
      (∀ t ∈ f.support, Cactus.Proper t) →
      (∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D) →
      finiteCoefficientL1 f ≤ A →
      (∑ δ ∈ Finset.Ico r N, actualDeficitCoefficientSum f d m K δ) ≤
        2*(d : ℝ)*((max 1 A)^(3*D))^(4*sharpenedTraceOrder ε d)*
          (1/(d : ℝ))^(2*sharpenedTraceOrder ε d) := by
  filter_upwards [eventually_fixedWordCoreBase_doubled_cost_power_le_at_window ε W 4000,
    eventually_fixedWordCoreBase_doubled_norm_cost_small_at_window ε W,
    W.exp_square_le_sqrt (C := 720000) (by norm_num) (by norm_num),eventually_sharpenedTraceOrder ε]
    with d hmeta hsmall hdegree horder m K j D r N γ A f hK hKj hj hD
      hexcess hcal hγ hγ1 hf hvar hproper hsize hA
  have hb : (fixedWordCoreBase (K*D) : ℝ) ≤
      fixedWordCoreBase ((j*(4*sharpenedTraceOrder ε d))*D) := by
    exact_mod_cast fixedWordCoreBase_mono (Nat.mul_le_mul_right D hKj)
  have hKj' : K ≤ j*(2*(2*sharpenedTraceOrder ε d)) := by nlinarith [hKj]
  have hqpos : 0 < 2*sharpenedTraceOrder ε d := Nat.mul_pos (by decide) horder.2.1
  have hh := actual_fixed_word_high_deficit_tail_scale (N := N) horder.1 hK hqpos hKj' hexcess f
    hf hproper hsize hcal hγ hγ1 hvar hA
    ((div_le_div_of_nonneg_right hb (Nat.cast_nonneg d)).trans (hsmall j D hj hD))
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) hb 4000).trans (hmeta j D hj hD))
    (hdegree j hj)
  simpa only [show 2*(2*sharpenedTraceOrder ε d)=4*sharpenedTraceOrder ε d by ring] using hh

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `norm_correction_eventual` -/

section

/-! # The actual norm correction at the doubled Holder trace order -/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalJoin
open Quantitative ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical

/-- The signed norm correction has its actual fourth-q moment at the
same uniform dimension-spent radius, throughout the original arity window. -/
theorem eventually_normBacktrackCorrection_trace_moment_le_uniform_radius_doubled_at_window
    (ε : ℝ) (W : SemicircleWindow) :
    ∀ᶠ d : ℕ in atTop, ∀ (m D s : ℕ) (γ A : ℝ),
      s ≤ W.cap d → (D : ℝ) ≤ Real.log (d : ℝ) →
      (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4 ≤ γ → γ ≤ 1 →
      ∀ f : DerivationTree →₀ ℝ, leadingVariance γ f=1 →
      (∀ t ∈ f.support, Cactus.Proper t) →
      (∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D) →
      finiteCoefficientL1 f ≤ A →
      |∫ v : Fin m → Fin d → ℝ,
        (backtrackNormCorrection f (s+1) v^(4*sharpenedTraceOrder ε d)).trace
          ∂gaussianSample d m| ≤
        (d : ℝ)*((2 : ℝ)^s*(D : ℝ)^2/Real.sqrt d*(max 1 A)^(3*D))^
          (4*sharpenedTraceOrder ε d) := by
  filter_upwards [eventually_normBacktrackCorrection_trace_moment_le_dimension_spent_at_window W,
    eventually_fixedWordCoreBase_doubled_norm_cost_small_at_window ε W,
    eventually_sharpenedTraceOrder ε,eventually_ge_atTop (8 : ℕ)]
    with d hmoment hsmall horder hd8
  intro m D s γ A hs hD hcal hγ hγ1 f hvar hproper hsize hA
  have hdR : (0 : ℝ) < d := by exact_mod_cast horder.1
  have hdR8 : (8 : ℝ) ≤ d := by exact_mod_cast hd8
  have hcal' : (m : ℝ)=γ/2*(d : ℝ)^2 :=
    (div_eq_iff (pow_ne_zero 2 hdR.ne')).mp hcal
  have hγmul := mul_le_mul_of_nonneg_right hγ (sq_nonneg (d : ℝ))
  have hdprod : (0 : ℝ) ≤ (d : ℝ)*((d : ℝ)-8) :=
    mul_nonneg hdR.le (by linarith)
  have hmR : (d : ℝ) ≤ m := by nlinarith
  have hm : d ≤ m := by exact_mod_cast hmR
  have hq : 0 < 2*sharpenedTraceOrder ε d := Nat.mul_pos (by decide) horder.2.1
  have htwice : 2*(2*sharpenedTraceOrder ε d)=4*sharpenedTraceOrder ε d := by ring
  have hc : (fixedWordCoreBase ((s*(2*(2*sharpenedTraceOrder ε d)))*D) : ℝ)/d ≤ 1/2 := by
    simpa only [htwice] using hsmall s D hs hD
  have hh := hmoment m D s (2*sharpenedTraceOrder ε d) γ A hm hq hs
    hcal hγ hγ1 f hvar hproper hsize hA hc
  simpa only [htwice] using hh

end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `norm_graph_noise` -/

section

/-! # The actual fourth-order norm correction fits the requested graph noise -/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalJoin
open Quantitative ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical

/-- Both the deterministic vertex square and the full coefficient budget
fit the prescribed coefficient moment factor at every positive trace order. -/
theorem vertex_square_mul_budget_le_coefficientMomentFactor {q D : ℕ}
    (hq : 1 ≤ q) (A : ℝ) :
    (D : ℝ)^2*(max 1 A)^(3*D) ≤ coefficientMomentFactor (max 1 A) q D := by
  have hA0 : 0 ≤ max (1 : ℝ) A := zero_le_one.trans (le_max_left _ _)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hqd : (D : ℝ) ≤ (q : ℝ)*D := le_mul_of_one_le_left hD0 hqR
  have hsq : (D : ℝ)^2 ≤ ((q : ℝ)*D)^2 := pow_le_pow_left₀ hD0 hqd 2
  have hp : (max 1 A)^(3*D) ≤ (3*max 1 A)^(3*D) :=
    pow_le_pow_left₀ hA0 (by nlinarith) _
  unfold coefficientMomentFactor
  exact (mul_le_mul hsq hp (pow_nonneg hA0 _) (sq_nonneg _)).trans_eq (mul_comm _ _)

/-- The dimension-spent radius already contains every power of the vertex
budget required by the signed norm correction. -/
theorem normBacktrackCorrection_radius_le_graph_noise {d q D s : ℕ}
    (hq : 1 ≤ q) (A : ℝ) :
    (2 : ℝ)^s*(D : ℝ)^2/Real.sqrt d*(max 1 A)^(3*D) ≤
      (2 : ℝ)^s*((d : ℝ)^(-1/2 : ℝ)*coefficientMomentFactor (max 1 A) q D) := by
  have hscale : (d : ℝ)^(-1/2 : ℝ)=1/Real.sqrt d := by
    rw [Real.sqrt_eq_rpow,show (-1/2 : ℝ)=-(1/2) by ring,
      Real.rpow_neg (Nat.cast_nonneg d)]
    simp only [one_div]
  rw [hscale]
  calc
    _ = ((2 : ℝ)^s*(1/Real.sqrt d))*((D : ℝ)^2*(max 1 A)^(3*D)) := by ring
    _ ≤ ((2 : ℝ)^s*(1/Real.sqrt d))*coefficientMomentFactor (max 1 A) q D :=
      mul_le_mul_of_nonneg_left (vertex_square_mul_budget_le_coefficientMomentFactor hq A)
        (mul_nonneg (by positivity) (by positivity))
    _ = _ := by ring

/-- The genuine fourth-q trace moment of the norm correction fits the exact
graph-noise radius, uniformly throughout the prescribed arity window. -/
theorem eventually_normBacktrackCorrection_trace_moment_le_graph_noise_doubled_at_window
    (ε : ℝ) (W : SemicircleWindow) :
    ∀ᶠ d : ℕ in atTop, ∀ (m D s : ℕ) (γ A : ℝ),
      s ≤ W.cap d → (D : ℝ) ≤ Real.log (d : ℝ) →
      (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4 ≤ γ → γ ≤ 1 →
      ∀ f : DerivationTree →₀ ℝ, leadingVariance γ f=1 →
      (∀ t ∈ f.support, Cactus.Proper t) →
      (∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D) →
      finiteCoefficientL1 f ≤ A →
      |∫ v : Fin m → Fin d → ℝ,
        (backtrackNormCorrection f (s+1) v^(4*sharpenedTraceOrder ε d)).trace
          ∂gaussianSample d m| ≤
        ((d : ℝ)+1)*((2 : ℝ)^s*((d : ℝ)^(-1/2 : ℝ)*
          coefficientMomentFactor (max 1 A) (sharpenedTraceOrder ε d) D))^
          (4*sharpenedTraceOrder ε d) := by
  filter_upwards [eventually_normBacktrackCorrection_trace_moment_le_uniform_radius_doubled_at_window ε W,
    eventually_sharpenedTraceOrder ε] with d hmoment ho
  intro m D s γ A hs hD hcal hγ hγ1 f hvar hproper hsize hA
  have hr := normBacktrackCorrection_radius_le_graph_noise (d := d) (D := D) (s := s) ho.2.1 A
  have hB0 : 0 ≤ max (1 : ℝ) A := zero_le_one.trans (le_max_left _ _)
  have hrad0 : 0 ≤ (2 : ℝ)^s*(D : ℝ)^2/Real.sqrt d*(max 1 A)^(3*D) :=
    mul_nonneg (div_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (Real.sqrt_nonneg _)) (pow_nonneg hB0 _)
  have htarget0 := hrad0.trans hr
  calc
    _ ≤ (d : ℝ)*((2 : ℝ)^s*(D : ℝ)^2/Real.sqrt d*(max 1 A)^(3*D))^
        (4*sharpenedTraceOrder ε d) := hmoment m D s γ A hs hD hcal hγ hγ1 f hvar hproper hsize hA
    _ ≤ (d : ℝ)*((2 : ℝ)^s*((d : ℝ)^(-1/2 : ℝ)*
        coefficientMomentFactor (max 1 A) (sharpenedTraceOrder ε d) D))^
        (4*sharpenedTraceOrder ε d) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrad0 hr _) (Nat.cast_nonneg d)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : (d : ℝ) ≤ (d : ℝ)+1)
      (pow_nonneg htarget0 _)

end EllipsoidFitting.Graph.HorizontalJoin

end
