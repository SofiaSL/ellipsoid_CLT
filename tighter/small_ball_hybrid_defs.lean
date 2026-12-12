import Mathlib
import tighter.stretch_conditional
import tighter.stretch_gauss_law
import tighter.small_ball_assembly
import tighter.gordon_escape_tis
import tighter.chi_square_norm
import tighter.features_gaussian

/-!
# Hybrid small ball: shared definitions (worker A10)

Seed representation of the hybrid laws of `tighter/stretch_conditional.lean`.
A row seed is `X : Seed d = Fin d × Fin d → ℝ` with i.i.d. `N(0,1)` coordinates (`seedLaw d`).
* actual row (`true`):  `quadFeature (fun k => X (k, k))` (the diagonal is a standard Gaussian
  vector);
* reference row (`false`): `gaussMat d X = √(2/d) ((X + Xᵀ)/2)`.

All definitions only; no hypotheses.
-/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow.Hybrid

open EllipsoidFitting EllipsoidFitting.TighterWindow

/-- A row seed: `d × d` real coordinates. -/
abbrev Seed (d : ℕ) := Fin d × Fin d → ℝ

/-- The seed law: i.i.d. standard Gaussian coordinates. -/
noncomputable def seedLaw (d : ℕ) : Measure (Seed d) := Measure.pi fun _ => gaussianReal 0 1

instance (d : ℕ) : IsProbabilityMeasure (seedLaw d) := by unfold seedLaw; infer_instance

/-- The seed as a matrix. -/
def seedMat {d : ℕ} (X : Seed d) : SqMat d := Matrix.of fun k l => X (k, l)

/-- The diagonal of a seed (a standard Gaussian vector under `seedLaw`). -/
def diagSeed {d : ℕ} (X : Seed d) : Fin d → ℝ := fun k => X (k, k)

/-- The Gaussian reference row `√(2/d) (X + Xᵀ)/2`. -/
noncomputable def gaussMat (d : ℕ) (X : Seed d) : SqMat d :=
  Real.sqrt (2 / (d : ℝ)) • ((1 / 2 : ℝ) • (seedMat X + (seedMat X)ᵀ))

/-- The row map of a hybrid pattern entry. -/
noncomputable def rowMap (d : ℕ) (b : Bool) (X : Seed d) : SqMat d :=
  if b then quadFeature (diagSeed X) else gaussMat d X

/-- `|c − ⟨Z_b(X), R⟩|`. -/
noncomputable def rowFun (d : ℕ) (b : Bool) (R : SqMat d) (c : ℝ) (X : Seed d) : ℝ :=
  |c - frobPair (rowMap d b X) R|

/-- The population `L¹` value of a row of type `b`. -/
noncomputable def popRow (d : ℕ) (b : Bool) (R : SqMat d) (c : ℝ) : ℝ :=
  ∫ X, rowFun d b R c X ∂seedLaw d

/-- The leave-one-out empirical deviation (normalization `1/n`, rows `j ≠ i`). -/
noncomputable def devH {d n : ℕ} (p : Fin n → Bool) (i : Fin n) (R : SqMat d) (c : ℝ)
    (x : Fin n → Seed d) : ℝ :=
  (1 / (n : ℝ)) * ∑ j ∈ Finset.univ.erase i, (popRow d (p j) R c - rowFun d (p j) R c (x j))

/-- The finite family with an extra zero member `none`. -/
noncomputable def devFam {d n N : ℕ} (p : Fin n → Bool) (i : Fin n) (R : Fin N → SqMat d)
    (b : Fin N → ℝ) (κ : Option (Fin N)) (x : Fin n → Seed d) : ℝ :=
  Option.elim κ 0 fun k => devH p i (R k) (b k) x

/-- The expected-supremum rate. -/
noncomputable def hybRate (n d : ℕ) (τ : ℝ) : ℝ :=
  (2 / (n : ℝ)) * (Real.sqrt n +
    τ * (200 * (Real.sqrt ((n : ℝ) * d) + d) / Real.sqrt d + 400 * Real.sqrt n))

/-- The diagonal energy `∑ⱼ ∑ₖ xⱼ(k,k)²` of the actual-row seeds. -/
def diagEnergy {d n : ℕ} (x : Fin n → Seed d) : ℝ := ∑ j, ∑ k, x j (k, k) ^ 2

/-- Flattening of `n` seeds into one standard Gaussian vector. -/
def flatSeed (d n : ℕ) (y : Fin (n * (d * d)) → ℝ) : Fin n → Seed d :=
  fun j q => y (finProdFinEquiv (j, finProdFinEquiv q))

end EllipsoidFitting.TighterWindow.Hybrid
