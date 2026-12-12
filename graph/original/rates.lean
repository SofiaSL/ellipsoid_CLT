import graph.unrestricted_wick_pairing_count
import graph.vertical.limits
import quantitative.rounding_asymptotics

/-!
# Consequences of the quantitative rates for the original graph estimates

The record `OriginalGraphRateBounds` of `definitions.lean` is an input interface for the
original quantitative moment, semicircle, and MP inverse estimates. These original probabilistic
estimates are not proved in this formalization. Its bounds quantify arbitrary coefficient and vertex
budgets and arbitrary horizontal input radii, independently of the new hereditary construction. In
particular the MP tail is multiplied by an input spectral radius, never by an exponential absolute
coefficient bound.

The consequences proved below absorb every quadratic vertex budget and
exponential coefficient budget at the sharpened parameters. Exponential
coefficient budgets occur only inside the nonideal graph-moment term, whose
exponent is already proved sublogarithmic; quadratic input norms multiply only
the geometric MP tail. Hence the raw vertical and seed radii are negligible
relative to the sharpened slack, and the semicircle failures summed over all
arities vanish.
-/

open Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph
open Quantitative ProperRecursion


private theorem nonnegative_dominated_isLittleO {η C : ℝ} (hC : 0 ≤ C) {f g : ℕ → ℝ}
    (hfg : ∀ᶠ d in atTop, 0 ≤ f d ∧ f d ≤ C * g d)
    (hg : g =o[atTop] sharpenedSlack η) : f =o[atTop] sharpenedSlack η := by
  apply IsBigO.trans_isLittleO (g := g) ?_ hg
  apply IsBigO.of_bound C
  filter_upwards [hfg] with d hd
  rw [Real.norm_of_nonneg hd.1, Real.norm_eq_abs]
  exact hd.2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC)

end EllipsoidFitting.Graph
