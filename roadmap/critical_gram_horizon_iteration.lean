import roadmap.critical_gram_level_transfer

/-! # Iteration of the weighted Gram bound on nested recurrence intervals -/

open Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.CriticalGram
open Graph Quantitative Graph.ProperRecursion Graph.OriginalEstimatesProof

/-- If the squared length of the largest interval times the working radius
is at most `q ≤ 1/2`, the contribution of the original level bound contracts
by `q` on every halving. All integrals keep the same sample-dependent weight. -/
theorem weighted_levels_at_short_horizon {d m : ℕ} (f : DerivationTree →₀ ℝ)
    {ν : Measure (Fin m → Fin d → ℝ)} [IsFiniteMeasure ν] (hν : ν≤ gaussianSample d m)
    {r q t U : ℝ} (hr : 0< r) (hq : 0≤ q) (hq' : q≤1/2) (ht : 0≤ t) (hU : 0≤ U)
    (idBound : (d:ℝ)*ν.real Set.univ ≤ t) (k L : ℕ)
    (price : (((2^k*L:ℕ):ℝ))^2*r ≤ q)
    (base : ∀j, 1≤ j → j≤2^k*L → (∫v, frobInner (horizontalRecurrenceLevel f j v) (horizontalRecurrenceLevel f j v) ∂ν) ≤ U)
    (mom : ∀j, 1≤ j → j≤2^k*L → (∫v, frobInner (semicircleCollision f j v) (semicircleCollision f j v) ∂ν) ≤ r^2*t) :
    ∀j, 1≤ j → j≤ L → (∫v, frobInner (horizontalRecurrenceLevel f j v) (horizontalRecurrenceLevel f j v) ∂ν) ≤
      3*t+q^k*U := by
  induction k generalizing L with
  | zero =>
    intro j hj hL
    exact (base j hj (by simpa only [pow_zero,one_mul] using hL)).trans (by simp; linarith only [ht])
  | succ k ih =>
    have eqn : 2^(k+1)*L=2^k*(2*L) := by ring
    rw [eqn] at base price mom
    let A := 3*t+q^k*U
    have hA : t≤ A := by dsimp only [A]; linarith only [ht,mul_nonneg (pow_nonneg hq k) hU]
    have hL := ih (2*L) price base mom
    have hwide : 2*L≤2^k*(2*L) := le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow k 2 (by decide))
    have high := gram_bound_on_half_horizon f (L:=2*L) hν (U:=A) (E:=r^2*t) (F:=r*(A+t)) hr
      (mul_nonneg hr.le (add_nonneg (ht.trans hA) ht)) (le_of_eq (by ring)) (idBound.trans hA) hL
      (fun j hj hl => mom j hj (hl.trans hwide))
    intro j hj hsmall
    have js : (j:ℝ)^2*r ≤ q := by
      have bound : (j:ℝ)≤((2^k*(2*L):ℕ):ℝ) := by exact_mod_cast ((show j≤2*L by omega).trans hwide)
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) bound 2) hr.le).trans price
    apply (high.1 j hj (by omega)).trans
    calc
      _ ≤ t+q*(A+t) := add_le_add idBound (by
        rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right js (add_nonneg (ht.trans hA) ht))
      _ ≤ 3*t+q^(k+1)*U := by
        dsimp only [A]
        rw [pow_succ]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hq') ht]

/-- Four or more fixed halvings may be chosen before taking the dimension
limit. Once the terminal bound has been absorbed into the trace of the
weighted identity, the same recurrence gives the full signed Gram test. -/
theorem weighted_quadratic_after_halving {d m K : ℕ} (f : DerivationTree →₀ ℝ)
    {ν : Measure (Fin m → Fin d → ℝ)} [IsFiniteMeasure ν] (hν : ν≤ gaussianSample d m)
    {r q t U : ℝ} (hr : 0< r) (hq : 0≤ q) (hq' : q≤1/2) (ht : 0≤ t) (hU : 0≤ U)
    (idBound : (d:ℝ)*ν.real Set.univ ≤ t) (k : ℕ) (absorbed : q^k*U≤ t)
    (price : (((2^k*(2*(12*K+2)):ℕ):ℝ))^2*r ≤ q)
    (base : ∀j, 1≤ j → j≤2^k*(2*(12*K+2)) → (∫v, frobInner (horizontalRecurrenceLevel f j v) (horizontalRecurrenceLevel f j v) ∂ν) ≤ U)
    (mom : ∀j, 1≤ j → j≤2^k*(2*(12*K+2)) → (∫v, frobInner (semicircleCollision f j v) (semicircleCollision f j v) ∂ν) ≤ r^2*t) :
    (∫v, |quadraticDefect f v K| ∂ν) ≤ (weightBound K)^2*(5*r*t) := by
  let L := 2*(12*K+2)
  have small := weighted_levels_at_short_horizon f hν hr hq hq' ht hU idBound k L price base mom
  have wide : L≤2^k*L := le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow k 2 (by decide))
  have mid (j) (hj : 1≤ j) (hl : j≤ L) := (small j hj hl).trans (show 3*t+q^k*U≤4*t by linarith only [absorbed])
  exact (gram_bound_on_half_horizon f (L:=L) hν (U:=4*t) (E:=r^2*t) (F:=5*r*t) hr
    (by positivity) (le_of_eq (by ring)) (idBound.trans (by linarith only [ht])) mid
    (fun j hj hh => mom j hj (hh.trans wide))).2 K (le_refl _)

end EllipsoidFitting.Roadmap.CriticalGram
