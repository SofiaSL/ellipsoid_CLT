import roadmap.ellipsoid_clt_goe_moments

/-!
# Exponential envelopes for the finite-dimensional GOE recursion

The convolution of two envelopes gains a constant factor. Joining
traces costs only a polynomial in the total degree. These two facts
allow the recursion for products of empirical moments to be used
uniformly at logarithmically growing degrees.
-/

noncomputable section
open Finset Real
namespace EllipsoidFitting.CriticalCLT.GOE
open Graph.OriginalEstimatesProof

def envelope (n : ℕ) := (32:ℝ)^n / ((n:ℝ)+1)^2

theorem envelope_pos (n : ℕ) : 0 < envelope n := by unfold envelope; positivity

@[simp] theorem envelope_zero : envelope 0 = 1 := by norm_num [envelope]

theorem envelope_upper (n : ℕ) : envelope n ≤ 32^n :=
  div_le_self (by positivity) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))

theorem envelope_succ (n : ℕ) : 8*envelope n ≤ envelope (n+1) := by
  unfold envelope
  rw [pow_succ,Nat.cast_succ]
  field_simp
  rw [pow_succ (32:ℝ) n]
  have h : 8*((n:ℝ)+1+1)^2 ≤ 32*((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (32:ℝ)^n)]

theorem envelope_mono : Monotone envelope := monotone_nat_of_le_succ fun n =>
  (le_mul_of_one_le_left (envelope_pos n).le (by norm_num : (1:ℝ) ≤ 8)).trans (envelope_succ n)

/-! ## The convolution estimate -/

private def kernel (n : ℕ) : ℝ := 1/((n:ℝ)+1) - 1/((n:ℝ)+2)

private theorem sum_kernel (n : ℕ) : ∑ i ∈ range n, kernel i ≤ 1 := by
  have h : ∑ i ∈ range n, kernel i = 1-1/((n:ℝ)+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,kernel,Nat.cast_succ,show (n:ℝ)+1+1 = n+2 by ring]
      ring
  rw [h]
  exact sub_le_self _ (by positivity)

private theorem kernel_lower (n : ℕ) : 1/((n:ℝ)+1)^2 ≤ 2*kernel n := by
  unfold kernel
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem split_arithmetic (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y+2+1)^2 / ((x+1)^2*(y+1)^2) ≤
      8 * (1/(x+1)^2 + 1/(y+1)^2) := by
  field_simp
  nlinarith [sq_nonneg (x-y)]

private theorem envelope_split (k m : ℕ) :
    envelope k * envelope m ≤ (kernel k + kernel m)*(envelope (k+m+2)/64) := by
  have h := (split_arithmetic k m (by positivity) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (kernel_lower k) (kernel_lower m))
      (by norm_num : (0:ℝ) ≤ 8))
  have h1 := mul_le_mul_of_nonneg_right h (show 0 ≤ (32:ℝ)^(k+m) / ((k:ℝ)+m+2+1)^2
    by positivity)
  unfold envelope
  push_cast
  rw [pow_add _ _ 2,pow_add]
  rw [pow_add] at h1
  convert h1 using 1 <;> field_simp ; ring

theorem envelope_convolution (n : ℕ) :
    ∑ k ∈ range n, envelope k * envelope (n-1-k) ≤ envelope (n+1)/16 := by
  have h (k : ℕ) (hk : k ∈ range n) :
      envelope k * envelope (n-1-k) ≤ (kernel k + kernel (n-1-k)) * (envelope (n+1)/64) := by
    have := mem_range.mp hk
    simpa only [show k + (n-1-k) + 2 = n+1 by omega] using envelope_split k (n-1-k)
  refine (sum_le_sum h).trans ?_
  rw [← sum_mul,sum_add_distrib]
  have he : ∑ k ∈ range n, kernel (n-1-k) = ∑ k ∈ range n, kernel k := by
    exact sum_range_reflect kernel n
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right (sum_kernel n) (envelope_pos (n+1)).le,
    envelope_pos (n+1)]

/-! ## The joining estimate -/

theorem envelope_join {N n b : ℕ} (hn : n+2 ≤ N) (hb : b+1 ≤ N) :
    envelope (n+(b-1)) ≤ (N:ℝ)^4/32 * envelope (n+1) * envelope b := by
  have h1 : (n:ℝ)+1+1 ≤ N := by exact_mod_cast hn
  have h2 : (b:ℝ)+1 ≤ N := by exact_mod_cast hb
  have h3 : ((n:ℝ)+1+1)^2*((b:ℝ)+1)^2 ≤ (N:ℝ)^4 := by
    rw [show (N:ℝ)^4 = N^2*N^2 by ring]
    gcongr
  refine (envelope_upper _).trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 32)
    (show n+(b-1) ≤ n+b by omega)).trans ?_)
  rw [pow_add,envelope,envelope,pow_succ,Nat.cast_succ]
  field_simp
  rw [pow_succ (32:ℝ) n]
  linarith only [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (32:ℝ)^n)]

def productBound (L : List ℕ) := (L.map envelope).prod

@[simp] theorem productBound_cons (n : ℕ) (L : List ℕ) :
    productBound (n :: L) = envelope n * productBound L := by simp [productBound]

theorem productBound_append (L K : List ℕ) :
    productBound (L++K) = productBound L * productBound K := by simp [productBound]

theorem productBound_pos (L : List ℕ) : 0 < productBound L := by
  induction L with
  | nil => simp [productBound]
  | cons n L ih => rw [productBound_cons]; exact mul_pos (envelope_pos n) ih

theorem reference_bound (L : List ℕ) : |reference L| ≤ productBound L := by
  have h (n : ℕ) : |unitSemicircleMoment n| ≤ envelope n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        have h0 : unitSemicircleMoment 0 = 1 := by
          simpa only [Nat.mul_zero,catalan_zero,Nat.cast_one] using unitSemicircleMoment_even 0
        simp [h0]
      | succ n =>
        rw [semicircle_recursion]
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
          ((envelope_convolution n).trans (div_le_self (envelope_pos _).le (by norm_num))))
        intro k hk
        have := mem_range.mp hk
        rw [abs_mul]
        exact mul_le_mul (ih k (by omega)) (ih _ (by omega)) (abs_nonneg _) (envelope_pos _).le
  induction L with
  | nil => simp [reference,productBound]
  | cons n L ih =>
    rw [productBound_cons,show reference (n :: L) = unitSemicircleMoment n * reference L
      by simp [reference],abs_mul]
    exact mul_le_mul (h n) ih (abs_nonneg _) (envelope_pos _).le

end EllipsoidFitting.CriticalCLT.GOE
