import roadmap.ellipsoid_clt_goe_resolvent_stein

/-!
# Finite sums of resolvents approximating the absolute value

A monotone Riemann sum approximates the integral of x²/(x²+t²).
The global error bound grows quadratically, so only fourth moments
are needed when the approximation is multiplied by x².
-/

noncomputable section
open Real Set Filter
namespace EllipsoidFitting.CriticalCLT.GOE.Resolvent

def kernel (t x : ℝ) := x^2 / (t^2+x^2)
private def primitive (x t : ℝ) := |x| *arctan (t/|x|)

theorem kernel_nonneg (x t : ℝ) : 0 ≤ kernel t x := by unfold kernel; positivity

theorem kernel_le (x t : ℝ) : kernel t x ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

theorem kernel_eq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    kernel t x = 1 - t*u t x := by
  rw [kernel,u]
  field_simp
  ring

private theorem decreasing {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {x : ℝ} (hx : x ≠ 0) :
    kernel b x ≤ kernel a x :=
  div_le_div_of_nonneg_left (by positivity) (by positivity)
    (add_le_add (pow_le_pow_left₀ ha hab _) le_rfl)

private theorem primitive_deriv {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    HasDerivAt (primitive x) (kernel t x) t := by
  have h := ((Real.hasDerivAt_arctan _).comp t ((hasDerivAt_id' t).div_const |x|)).const_mul |x|
  convert h using 1
  · rfl
  unfold kernel
  field_simp
  rw [sq_abs]
  ring

private theorem primitive_sandwich {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (b-a)*kernel b x ≤ primitive x b - primitive x a ∧
      primitive x b - primitive x a ≤ (b-a)*kernel a x := by
  by_cases hx : x = 0
  · simp [hx,primitive,kernel]
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (primitive x) (fun t => kernel t x)
    hab (by unfold primitive; fun_prop) (fun t _ => primitive_deriv hx t)
  rw [← div_le_iff₀' (sub_pos.mpr hab),← le_div_iff₀' (sub_pos.mpr hab)] at *
  rw [← he]
  exact ⟨decreasing (ha.trans hc.1.le) hc.2.le hx,decreasing ha hc.1.le hx⟩

private theorem tail {a : ℝ} (ha : 0 < a) (x : ℝ) :
    0 ≤ π/2*|x| - primitive x a ∧ π/2*|x| - primitive x a ≤ x^2/a := by
  by_cases hx : x = 0
  · simp [hx,primitive]
  have he : π/2*|x| - primitive x a = |x| *arctan (|x|/a) := by
    rw [primitive,← inv_div a |x|,arctan_inv_of_pos (by positivity : 0 < a/|x|)]
    ring
  rw [he]
  exact ⟨mul_nonneg (abs_nonneg _) (Real.arctan_nonneg.mpr (by positivity)),
    (mul_le_mul_of_nonneg_left (Real.arctan_le_self (by positivity)) (abs_nonneg _)).trans_eq
      (by rw [← mul_div_assoc,← sq,sq_abs])⟩

def nodes (L : ℝ) := ⌈L^2⌉₊
def parameter (L : ℝ) (i : ℕ) := (i:ℝ)/L
def approx (L x : ℝ) :=
  ∑ i ∈ Finset.range (nodes L), kernel (parameter L (i+1)) x / L

private theorem mesh (L : ℝ) (hL : 1 ≤ L) (x : ℝ) :
    0 ≤ primitive x (parameter L (nodes L)) - approx L x ∧
    primitive x (parameter L (nodes L)) - approx L x ≤ 1/L := by
  have hp : 0 < L := by linarith
  let P i := primitive x (parameter L i)
  let Q i := kernel (parameter L i) x / L
  have hs (i : ℕ) : Q (i+1) ≤ P (i+1) - P i ∧ P (i+1) - P i ≤ Q i := by
    have hd : parameter L (i+1) - parameter L i = 1/L := by
      unfold parameter
      push_cast
      ring
    have h := primitive_sandwich (x := x) (a := parameter L i) (by unfold parameter; positivity)
      (show parameter L i < parameter L (i+1) by linarith [show 0 < 1/L by positivity])
    rw [hd] at h
    simpa only [P,Q,div_eq_inv_mul,mul_one] using h
  have h1 := Finset.sum_le_sum (s := Finset.range (nodes L)) (fun i _ => (hs i).1)
  have h2 := Finset.sum_le_sum (s := Finset.range (nodes L)) (fun i _ => (hs i).2)
  have h3 := Finset.sum_range_sub' Q (nodes L)
  rw [Finset.sum_sub_distrib] at h3
  have h0 : P 0 = 0 := by simp [P,primitive,parameter]
  rw [Finset.sum_range_sub,h0,sub_zero] at h1 h2
  have hq : Q 0 ≤ 1/L := div_le_div_of_nonneg_right (kernel_le _ _) hp.le
  have hqn : 0 ≤ Q (nodes L) := div_nonneg (kernel_nonneg _ _) hp.le
  change 0 ≤ P (nodes L) - (∑ i ∈ Finset.range (nodes L), Q (i+1)) ∧
    P (nodes L) - (∑ i ∈ Finset.range (nodes L), Q (i+1)) ≤ 1/L
  constructor <;> linarith

theorem approx_error {L : ℝ} (hL : 1 ≤ L) (x : ℝ) :
    |π/2*|x| - approx L x| ≤ (1+x^2)/L := by
  have hp : 0 < L := by linarith
  have ha : L ≤ parameter L (nodes L) :=
    (le_div_iff₀ hp).mpr (by rw [← sq]; exact Nat.le_ceil _)
  have h1 := mesh L hL x
  have h2 := tail (hp.trans_le ha) x
  have h3 := div_le_div_of_nonneg_left (sq_nonneg x) hp ha
  rw [abs_of_nonneg (by linarith),add_div]
  linarith

end EllipsoidFitting.CriticalCLT.GOE.Resolvent
