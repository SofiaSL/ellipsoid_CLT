import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import linalg.operators

/-!
# Scalars

This module collects the following parts, each in its own section:

- `hereditary`: Decorated derivation trees and hereditary size truncation
- `rates`: Explicit parameters for the quantitative sharpening
- `scalars`: Scalar algebra: thresholds and the refutation coefficient
-/

/-! ## `hereditary` -/

section

/-!
# Decorated derivation trees and hereditary size truncation

The deterministic tree part of §6 of the quantitative sharpening note. A vertex carries
the length of its Marchenko–Pastur attachment; its cost is one plus that length plus its
children's costs. This file defines `DerivationTree`, its additive `cost`, the `Retained` /
`FirstExit` predicates for a total-cost cutoff, and the outer bound `outer_cost_le`. The
identification with graph shapes and the first-exit cancellation are proved in
`graph/tree_mass.lean` and `graph/first_exit.lean`.
-/

namespace EllipsoidFitting.Quantitative

/-- A horizontal concatenation vertex with a vertical MP path and its child derivations. -/
inductive DerivationTree where
  | node (pathLength : ℕ) (children : List DerivationTree)

namespace DerivationTree

/-- Total decorated size: branching vertices plus vertical path lengths. -/
def cost : DerivationTree → ℕ
  | node l ts => 1 + l + (ts.map cost).sum

@[simp] theorem cost_node (l : ℕ) (ts : List DerivationTree) :
    (node l ts).cost = 1 + l + (ts.map cost).sum := by rw [cost]

theorem cost_pos (t : DerivationTree) : 0 < t.cost := by
  cases t
  simp only [cost_node]
  omega

theorem cost_lt_parent {t : DerivationTree} {ts : List DerivationTree} (l : ℕ)
    (ht : t ∈ ts) : t.cost < (node l ts).cost := by
  have h : t.cost ≤ (ts.map cost).sum := List.single_le_sum (by simp) _
    (List.mem_map.mpr ⟨t, ht, rfl⟩)
  simp only [cost_node]
  omega

/-- Keep exactly the derivations within the total decorated-size budget. -/
def Retained (S : ℕ) (t : DerivationTree) : Prop := t.cost ≤ S

/-- An excluded derivation whose immediate subderivations all satisfy the cutoff. -/
def FirstExit (S : ℕ) : DerivationTree → Prop
  | node l ts => S < (node l ts).cost ∧ ∀ t ∈ ts, Retained S t

/-- A final polynomial of arity at most `degree` concatenates retained inner trees.
Its total cost is at most `1 + pathLength + degree * S`. -/
theorem outer_cost_le {S degree l : ℕ} {ts : List DerivationTree}
    (hlen : ts.length ≤ degree) (hkeep : ∀ t ∈ ts, Retained S t) :
    (node l ts).cost ≤ 1 + l + degree * S := by
  have hs : (ts.map cost).sum ≤ ts.length * S := by
    calc
      (ts.map cost).sum ≤ (ts.map (fun _ => S)).sum := by
        induction ts with
        | nil => simp
        | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hkeep t (by simp))
            (ih (by simp only [List.length_cons] at hlen; omega)
              (by intro u hu; exact hkeep u (by simp [hu])))
      _ = ts.length * S := by simp
  have hm := Nat.mul_le_mul_right S hlen
  simp only [cost_node]
  omega

end DerivationTree
end EllipsoidFitting.Quantitative

end

/-! ## `rates` -/

section

/-!
# Explicit parameters for the quantitative sharpening

This file collects analytic facts about the auxiliary margin `sharpenedSlack`, the degree
scale `degreeScale` and its integer rounding `activationDegree`, and the nonideal graph
envelope `nonidealEnvelope` (following §8 of the quantitative sharpening note). The proof of
the main theorems uses them only inside its trace-moment and envelope estimates; the window of
the main theorems is `d^(2 − 1/67)`, fixed in `quantitative/polynomial.lean`.
-/

open Filter Topology Asymptotics

namespace EllipsoidFitting.Quantitative

/-- The explicit slack from §8, for a fixed positive `η`.

Paper: Quantitative-sharpening note §8: parameters. -/
noncomputable def sharpenedSlack (η : ℝ) (d : ℕ) : ℝ :=
  Real.log (Real.log (d : ℝ)) ^ η / Real.log (d : ℝ) ^ (3 / 4 : ℝ)


/-- A real activation-degree scale. Integer degrees may be rounded up.

Paper: Quantitative-sharpening note §8: parameters. -/
noncomputable def degreeScale (η : ℝ) (d : ℕ) : ℝ :=
  Real.log (d : ℝ) ^ (1 / 4 : ℝ) /
    Real.log (Real.log (d : ℝ)) ^ (η / 3)

/-- `log d → ∞` along the natural numbers. -/
theorem tendsto_log_dimension :
    Tendsto (fun d : ℕ => Real.log (d : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- `log log d → ∞` along the natural numbers. -/
theorem tendsto_loglog_dimension :
    Tendsto (fun d : ℕ => Real.log (Real.log (d : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_dimension

/-- The proposed explicit slack does vanish (for every real `η`).

Paper: Quantitative-sharpening note §8: parameters. -/
theorem tendsto_sharpenedSlack (η : ℝ) :
    Tendsto (sharpenedSlack η) atTop (𝓝 0) := by
  exact (isLittleO_log_rpow_rpow_atTop η (by norm_num : (0 : ℝ) < 3 / 4)).tendsto_div_nhds_zero.comp tendsto_log_dimension

theorem eventually_sharpenedSlack_pos (η : ℝ) :
    ∀ᶠ d in atTop, 0 < sharpenedSlack η d := by
  filter_upwards [tendsto_log_dimension.eventually_gt_atTop 0,
    tendsto_loglog_dimension.eventually_gt_atTop 0] with d hd hdd
  exact div_pos (Real.rpow_pos_of_pos hdd _) (Real.rpow_pos_of_pos hd _)



/-- The activation degree tends to infinity. -/
theorem tendsto_degreeScale (η : ℝ) :
    Tendsto (degreeScale η) atTop atTop := by
  have hz : Tendsto (fun d : ℕ =>
      Real.log (Real.log (d : ℝ)) ^ (η / 3) / Real.log (d : ℝ) ^ (1 / 4 : ℝ))
      atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (η / 3) (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.comp
      tendsto_log_dimension
  have hpos : ∀ᶠ d : ℕ in atTop,
      0 < Real.log (Real.log (d : ℝ)) ^ (η / 3) / Real.log (d : ℝ) ^ (1 / 4 : ℝ) := by
    filter_upwards [tendsto_log_dimension.eventually_gt_atTop 0,
      tendsto_loglog_dimension.eventually_gt_atTop 0] with d hd hdd
    exact div_pos (Real.rpow_pos_of_pos hdd _) (Real.rpow_pos_of_pos hd _)
  have hgt := (tendsto_nhdsWithin_iff (s := Set.Ioi (0 : ℝ))).mpr ⟨hz, hpos⟩
  change Tendsto (fun d : ℕ => Real.log (d : ℝ) ^ (1 / 4 : ℝ) /
    Real.log (Real.log (d : ℝ)) ^ (η / 3)) atTop atTop
  simpa only [inv_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hgt

/-- The actual integer activation degree obtained by rounding up.

Paper: Quantitative-sharpening note §8: parameters. -/
noncomputable def activationDegree (η : ℝ) (d : ℕ) : ℕ := ⌈degreeScale η d⌉₊

/-- Integer rounding changes the degree by a factor tending to one. -/
theorem tendsto_activationDegree_div_degreeScale (η : ℝ) :
    Tendsto (fun d => (activationDegree η d : ℝ) / degreeScale η d) atTop (𝓝 1) :=
  tendsto_nat_ceil_div_atTop.comp (tendsto_degreeScale η)


/-- The graph-matrix estimate after inserting the maximal shape size `O(n²)`.
The factor `(log d)^q` includes any fixed polynomial loss in polylogarithmic parameters. -/
noncomputable def nonidealEnvelope (C q : ℝ) (n : ℕ → ℝ) (d : ℕ) : ℝ :=
  Real.exp (-Real.log (d : ℝ) / 2 + C * n d ^ 4) * Real.log (d : ℝ) ^ q

/-- The exponential form of the envelope is the usual `d^(-1/2)` graph bound
at every positive dimension. -/
theorem nonidealEnvelope_eq (C q : ℝ) (n : ℕ → ℝ) {d : ℕ} (hd : 0 < d) :
    nonidealEnvelope C q n d =
      (d : ℝ) ^ (-1 / 2 : ℝ) * Real.exp (C * n d ^ 4) * Real.log (d : ℝ) ^ q := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold nonidealEnvelope
  rw [Real.exp_add, Real.rpow_def_of_pos hd']
  congr 2
  congr 1
  ring

end EllipsoidFitting.Quantitative

end

/-! ## `scalars` -/

section

/-!
# Scalar algebra: thresholds and the refutation coefficient

Elementary real-number facts explaining where the threshold `γ = 1/2` (i.e. `m = d²/4`) comes
from (refutation_overview.tex 357–376).

* `cR ρ C A = √(ρ (1 − ρ (A − C²)) / C²)`: the coefficient of `𝓡` in the dual witness, where
  `A = C² + ∑_{j≥2} b_j²` is the Chebyshev mass of the outer function. For `F = 2x₊` one has
  `A = 1`, giving `c_R = √(ρ (1 − ρ (1 − C_F²)) / C_F²)` (refutation_overview.tex:372–376).
* `cR_sq_sub_sq`: `c_R² − ρ² = ρ (1 − ρ A) / C²`, so `c_R > ρ` iff `ρ A < 1` (for `ρ > 0`).
  At `γ = 1/2` (`ρ = 1`, `A = 1`) one gets `c_R = ρ = 1`: **there is no margin at `γ = 1/2`**.
* `dualRatio_pos`, `dualRatio_lt_one_iff`: `0 < ρ` on `(0, 1)` and `ρ < 1 ↔ 1/2 < γ`.
-/

open Filter Topology

namespace EllipsoidFitting

/-- The refutation coefficient `c_R = √(ρ (1 − ρ (A − C²)) / C²)` (refutation_overview.tex:372).

Paper: c_R computation; claim c_R > ρ (refutation:357–392). -/
noncomputable def cR (ρ C A : ℝ) : ℝ := Real.sqrt (ρ * (1 - ρ * (A - C ^ 2)) / C ^ 2)

/-! ### The refutation coefficient -/

theorem cR_nonneg (ρ C A : ℝ) : 0 ≤ cR ρ C A := Real.sqrt_nonneg _

theorem cR_sq {ρ C A : ℝ} (hρ : 0 ≤ ρ) (hA : ρ * A ≤ 1) :
    cR ρ C A ^ 2 = ρ * (1 - ρ * (A - C ^ 2)) / C ^ 2 := by
  unfold cR
  apply Real.sq_sqrt
  apply div_nonneg _ (sq_nonneg C)
  apply mul_nonneg hρ
  nlinarith [mul_nonneg hρ (sq_nonneg C)]

/-- `c_R² − ρ² = ρ (1 − ρ A) / C²`.

Paper: c_R computation; claim c_R > ρ (refutation:357–392). -/
theorem cR_sq_sub_sq {ρ C A : ℝ} (hρ : 0 ≤ ρ) (hA : ρ * A ≤ 1) (hC : C ≠ 0) :
    cR ρ C A ^ 2 - ρ ^ 2 = ρ * (1 - ρ * A) / C ^ 2 := by
  rw [cR_sq hρ hA]
  field_simp
  ring

/-! ### The threshold `γ = 1/2` -/

theorem dualRatio_pos {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) : 0 < dualRatio γ :=
  div_pos (by linarith) h0

/-- Paper: c_R computation; claim c_R > ρ (refutation:357–392). -/
theorem dualRatio_lt_one_iff {γ : ℝ} (hγ : 0 < γ) : dualRatio γ < 1 ↔ 1 / 2 < γ := by
  unfold dualRatio
  rw [div_lt_one hγ]
  constructor <;> intro h <;> linarith

end EllipsoidFitting

end
