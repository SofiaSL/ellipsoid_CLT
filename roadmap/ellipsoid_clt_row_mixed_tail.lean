import roadmap.ellipsoid_clt_row_logdet

/-!
# Uniform estimate on the mixed terms of the trace-log expansion

Subtract the pure perturbation and the first variation before estimating
the remainder in operator norm. This removes two powers of the ratio
between the length of the line search and the Fourier parameter.
-/

noncomputable section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT
namespace RowVariation

variable {d : ℕ}

/-! ## First variation of a noncommuting matrix power -/

private def variation (X Y : CMat d) : ℕ → CMat d
  | 0 => 0
  | n+1 => variation X Y n * X + X^n * Y

private theorem trace_variation_pow (X Y : CMat d) (n k : ℕ) :
    (variation X Y (n+1) * X^k).trace = ((n:ℂ)+1) * (Y * X^(n+k)).trace := by
  induction n generalizing k with
  | zero => simp [variation]
  | succ n ih =>
    rw [variation,Matrix.add_mul,trace_add, Matrix.mul_assoc,← pow_succ',ih,
      Matrix.mul_assoc, trace_mul_comm (X^(n+1)), Matrix.mul_assoc, ← pow_add]
    rw [show n + (k+1) = n+1+k by omega, show k+(n+1) = n+1+k by omega]
    push_cast
    ring

private theorem trace_variation (X Y : CMat d) (n : ℕ) :
    (variation X Y (n+1)).trace = ((n:ℂ)+1) * (Y * X^n).trace := by
  simpa using trace_variation_pow X Y n 0

private theorem power_difference {X Y : CMat d} {r : ℝ}
    (hx : ‖X‖ ≤ r) (hz : ‖X+Y‖ ≤ r) (n : ℕ) :
    ‖(X+Y)^(n+1) - X^(n+1)‖ ≤ ((n:ℝ)+1)*r^n*‖Y‖ := by
  have hr := (norm_nonneg _).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (X+Y)^(n+1+1) - X^(n+1+1) =
        ((X+Y)^(n+1) - X^(n+1))*X + (X+Y)^(n+1)*Y := by
      rw [pow_succ _ (n+1),pow_succ X (n+1),Matrix.mul_add,Matrix.sub_mul]
      abel
    rw [h]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul ih hx (norm_nonneg _) (by positivity)))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_pow_le' _ (Nat.succ_pos n)).trans
          (pow_le_pow_left₀ (norm_nonneg _) hz (n+1))) (norm_nonneg _)))).trans_eq ?_)
    push_cast
    ring

private theorem variation_error {X Y : CMat d} {r : ℝ}
    (hx : ‖X‖ ≤ r) (hz : ‖X+Y‖ ≤ r) (n : ℕ) :
    ‖(X+Y)^(n+2) - X^(n+2) - variation X Y (n+2)‖ ≤
      ((n:ℝ)+2)*((n:ℝ)+1)*r^n*‖Y‖^2 := by
  have hr := (norm_nonneg _).trans hx
  have rec_eq (m : ℕ) : (X+Y)^(m+1) - X^(m+1) - variation X Y (m+1) =
      ((X+Y)^m - X^m - variation X Y m) * X + ((X+Y)^m - X^m)*Y := by
    rw [variation,pow_succ,pow_succ,Matrix.mul_add,Matrix.sub_mul, Matrix.sub_mul,
      Matrix.sub_mul]
    abel
  induction n with
  | zero =>
    rw [rec_eq 1]
    simp only [variation,pow_zero,pow_one,Matrix.zero_mul,Matrix.one_mul,zero_add,
      add_sub_cancel_left,sub_self,Nat.cast_zero]
    nlinarith [norm_mul_le Y Y,sq_nonneg ‖Y‖]
  | succ n ih =>
    rw [rec_eq (n+2)]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul ih hx (norm_nonneg _) (by positivity)))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (power_difference hx hz (n+1)) (norm_nonneg _)))).trans ?_)
    push_cast
    ring_nf
    gcongr
    all_goals nlinarith [show 0 ≤ ‖Y‖^2*r^(n+1) by positivity]

theorem traceTerm_mixed {X Y : CMat d} {r : ℝ}
    (hx : ‖X‖ ≤ r) (hz : ‖X+Y‖ ≤ r) (n : ℕ) :
    ‖traceTerm (X+Y) (n+1) - traceTerm X (n+1) - (Y*X^(n+1)).trace‖ ≤
      (d:ℝ)*((n:ℝ)+1)*r^n*‖Y‖^2 := by
  have hn : (↑(n+1:ℕ):ℂ) + 1 ≠ 0 := by exact_mod_cast (show n+1+1 ≠ 0 by omega)
  have he : traceTerm (X+Y) (n+1) - traceTerm X (n+1) - (Y*X^(n+1)).trace =
      ((X+Y)^(n+2) - X^(n+2) - variation X Y (n+2)).trace / (↑(n+1:ℕ)+1:ℂ) := by
    rw [trace_sub,trace_sub,trace_variation _ _ (n+1),traceTerm,traceTerm,← sub_div,
      sub_div,sub_div,mul_div_cancel_left₀ _ hn,sub_div]
  rw [he,norm_div,← Nat.cast_add_one,Complex.norm_natCast]
  push_cast
  rw [div_le_iff₀ (by positivity)]
  refine (norm_trace_le _).trans ((mul_le_mul_of_nonneg_left (variation_error hx hz n)
    (by positivity : (0:ℝ) ≤ d)).trans_eq ?_)
  ring

/-! ## Summing all mixed terms from degree five onward -/

/-- The complete first variation of the tail, retaining the resolvent.
Paper: Successive sections, Section 3, term linear in z in the log remainder. -/
def linearTail (X Y : CMat d) := (Y * X^4 * (∑' n : ℕ, X^n)).trace

theorem linearTail_hasSum {X : CMat d} (hx : ‖X‖ < 1) (Y : CMat d) :
    HasSum (fun n : ℕ => (Y*X^(n+4)).trace) (linearTail X Y) := by
  have h := ((summable_geometric_of_norm_lt_one hx).hasSum.mul_left (Y*X^4)).matrix_trace
  simpa only [linearTail,Matrix.mul_assoc,← pow_add, Nat.add_comm 4] using h

private theorem majorant_sum (C : ℝ) :
    HasSum (fun n : ℕ => C*((n:ℝ)+4)*(1/2:ℝ)^n) (10*C) := by
  have h := ((hasSum_coe_mul_geometric_of_norm_lt_one
    (by norm_num : ‖(1/2:ℝ)‖ < 1)).add
      ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1)).mul_left 4)).mul_left C
  convert h using 1
  · ext n
    ring
  · ring

/-- The tail after removing the pure term and the complete linear term
is quadratic in the smaller perturbation and cubic in the common radius.
No commutation or spectral assumptions on the two matrices are used.
Paper: Successive sections, Section 3, mixed terms in the log remainder. -/
theorem traceTail_mixed {X Y : CMat d} {r : ℝ}
    (hx : ‖X‖ ≤ r) (hz : ‖X+Y‖ ≤ r) (hr : r ≤ 1/2) :
    ‖traceTail (X+Y) 4 - traceTail X 4 - linearTail X Y‖ ≤
      10 * ((d:ℝ)*r^3*‖Y‖^2) := by
  have hr' : 0 ≤ r := (norm_nonneg _).trans hx
  have hx' : ‖X‖ < 1 := by linarith
  have hz' : ‖X+Y‖ < 1 := by linarith
  have h := ((traceTail_hasSum hz' 4).sub (traceTail_hasSum hx' 4)).sub (linearTail_hasSum hx' Y)
  refine h.norm_le_of_bounded (majorant_sum _) fun n => ?_
  refine (traceTerm_mixed hx hz (n+3)).trans ?_
  rw [pow_add]
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr' hr n) (by positivity))
  exact le_of_eq (by ring)

/-- Complete error budget after a separate estimate of the pure trace
and of the resolvent paired with the incoming direction. -/
theorem traceTail_control {X Y : CMat d} {r a b : ℝ}
    (hx : ‖X‖ ≤ r) (hz : ‖X+Y‖ ≤ r) (hr : r ≤ 1/2)
    (hp : ‖traceTail X 4‖ ≤ a) (hl : ‖linearTail X Y‖ ≤ b) :
    ‖traceTail (X+Y) 4‖ ≤ a+b+10*((d:ℝ)*r^3*‖Y‖^2) := by
  have hm := traceTail_mixed hx hz hr
  have h := norm_add_le (traceTail X 4 + linearTail X Y)
    (traceTail (X+Y) 4 - traceTail X 4 - linearTail X Y)
  rw [show traceTail X 4 + linearTail X Y +
    (traceTail (X+Y) 4 - traceTail X 4 - linearTail X Y) = traceTail (X+Y) 4 by abel] at h
  exact h.trans (add_le_add ((norm_add_le _ _).trans (add_le_add hp hl)) hm)

end RowVariation
end EllipsoidFitting.CriticalCLT
