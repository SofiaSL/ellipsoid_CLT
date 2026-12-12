import Ellipsoid.CLT.offset_gibbs_bounds

/-! # Smoothed two-player values and their growth -/

noncomputable section
open Real
namespace EllipsoidFitting.CriticalCLT.Separator.Soft
open Offset

variable {J I R : Type*} [Fintype J] [Fintype I] [Fintype R]
variable [Nonempty I] [Nonempty J]

def minmax (β : ℝ) (u : I → J → ℝ) :=
  smooth β fun i => smooth (-β) (u i)

omit [Nonempty I] in
lemma neg_beta (β : ℝ) (u : I → ℝ) :
    smooth (-β) u = -smooth β (fun i => -u i) := by
  simp [smooth,neg_div,div_neg]

theorem minmax_abs {β : ℝ} (hβ : 0 < β) {u : I → J → ℝ} {M : ℝ}
    (h : ∀ i j, |u i j| ≤ M) :
    |minmax β u| ≤ M + log (Fintype.card J) / β + log (Fintype.card I) / β := by
  refine smooth_abs hβ fun i => ?_
  rw [neg_beta,abs_neg]
  exact smooth_abs hβ fun j => by simpa using h i j

def score (z : I → R → ℝ) (b : R → J → ℝ) (i : I) (j : J) := ∑ r, z i r * b r j

variable {m : ℕ}

def full (z : I → Fin m → ℝ) (β : ℝ) (b : Fin m → J → ℝ) := minmax β (score z b)

end EllipsoidFitting.CriticalCLT.Separator.Soft
