import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Scalar

This module collects the following parts, each in its own section:

- `scalar_envelope`: Finite scalar allocation for a sharp cost-two alphabet
- `scalar_certificate`: An integer-power certificate for the cost-two allocation
-/

/-! ## `scalar_envelope` -/

section

/-!
# Finite scalar allocation for a sharp cost-two alphabet

The actual weighted decoder is a separate obligation. This module proves
the finite numerical implication it can use, preserving exact subunit and
zero variance. The certificate treats large error bases separately, so it
does not spend the full dimension loss before absorbing metadata.
-/

namespace EllipsoidFitting.Graph.K2ScalarEnvelope

private theorem term_le_radius {E t : ℝ} (hE : 0 ≤ E) (ht : 0 ≤ t)
    {s k : ℕ} (hsk : s ≤ k) : (E * t) ^ s ≤ (2 + E * t) ^ k := by
  have hEt : 0 ≤ E * t := mul_nonneg hE ht
  have hbase : 1 ≤ 2 + E * t := by linarith
  exact (pow_le_pow_left₀ hEt (by linarith : E * t ≤ 2 + E * t) s).trans
    (pow_le_pow_right₀ hbase hsk)

private theorem min_pow_le_cost {t B : ℝ} (ht : 0 ≤ t) (hB : 1 ≤ B)
    {u δ : ℕ} (hδu : δ ≤ u) :
    min (t ^ u) (B ^ δ) ≤ t ^ δ * B ^ δ := by
  by_cases ht1 : t ≤ 1
  · exact (min_le_left _ _).trans
      ((pow_le_pow_of_le_one ht ht1 hδu).trans
        (le_mul_of_one_le_right (pow_nonneg ht _) (one_le_pow₀ hB)))
  · have ht1' : 1 ≤ t := le_of_lt (lt_of_not_ge ht1)
    exact (min_le_right _ _).trans
      (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hB) _)
        (one_le_pow₀ ht1'))

/-- An explicit finite threshold certificate. In the small-error regime,
`a * B ≤ E` is the loss-versus-cost inequality; in the large-error regime
only `a ≤ 1` is needed. No variance parameter is normalized. -/
theorem min_pow_le_radius {a B E t : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hB : 1 ≤ B) (hE : 0 ≤ E) (ht : 0 ≤ t)
    (hcertificate : 1 ≤ E ∨ (a ≤ E ∧ a * B ≤ E))
    {k u δ : ℕ} (huk : u ≤ k) :
    a ^ δ * min (t ^ u) (B ^ δ) ≤ (2 + E * t) ^ k := by
  rcases hcertificate with hlarge | ⟨haE, haBE⟩
  · have htE : t ≤ E * t := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hlarge ht
    have hbase : 1 ≤ 2 + E * t := by nlinarith
    calc
      _ ≤ min (t ^ u) (B ^ δ) :=
        mul_le_of_le_one_left
          (le_min (pow_nonneg ht _) (pow_nonneg (zero_le_one.trans hB) _))
          (pow_le_one₀ ha0 ha1)
      _ ≤ t ^ u := min_le_left _ _
      _ ≤ (2 + E * t) ^ u := pow_le_pow_left₀ ht (by linarith) u
      _ ≤ _ := pow_le_pow_right₀ hbase huk
  · by_cases hδu : δ ≤ u
    · calc
        _ ≤ a ^ δ * (t ^ δ * B ^ δ) :=
          mul_le_mul_of_nonneg_left (min_pow_le_cost ht hB hδu) (pow_nonneg ha0 _)
        _ = (a * B) ^ δ * t ^ δ := by rw [mul_pow]; ring
        _ ≤ E ^ δ * t ^ δ :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (mul_nonneg ha0 (zero_le_one.trans hB)) haBE δ)
            (pow_nonneg ht _)
        _ = (E * t) ^ δ := (mul_pow E t δ).symm
        _ ≤ _ := term_le_radius hE ht (hδu.trans huk)
    · have huδ : u ≤ δ := by omega
      have hpow : a ^ δ ≤ E ^ u :=
        (pow_le_pow_of_le_one ha0 ha1 huδ).trans (pow_le_pow_left₀ ha0 haE u)
      calc
        _ ≤ a ^ δ * t ^ u :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (pow_nonneg ha0 _)
        _ ≤ E ^ u * t ^ u := mul_le_mul_of_nonneg_right hpow (pow_nonneg ht _)
        _ = (E * t) ^ u := (mul_pow E t u).symm
        _ ≤ _ := term_le_radius hE ht huk

/-- Replace a concrete cost cutoff by its per-deficit alphabet certificate. -/
theorem min_cost_pow_le_radius {a B E t : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hB : 1 ≤ B) (hE : 0 ≤ E) (ht : 0 ≤ t)
    (hcertificate : 1 ≤ E ∨ (a ≤ E ∧ a * B ≤ E))
    {k u δ R : ℕ} (huk : u ≤ k) (hcost : (2 : ℝ) ^ R ≤ B ^ δ) :
    a ^ δ * min (t ^ u) ((2 : ℝ) ^ R) ≤ (2 + E * t) ^ k := by
  exact (mul_le_mul_of_nonneg_left (min_le_min_left _ hcost) (pow_nonneg ha0 _)).trans
    (min_pow_le_radius ha0 ha1 hB hE ht hcertificate huk)

/-- The homogeneous form keeps the exact variance exponents, including
the zero-variance case. Here `x` can be the actual square root of variance.
It is never replaced by one. -/
theorem homogeneous_min_pow_le_radius {a B E A x : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hA : 0 ≤ A) (hx : 0 ≤ x)
    (hcertificate : 1 ≤ E ∨ (a ≤ E ∧ a * B ≤ E))
    {k u δ : ℕ} (huk : u ≤ k) :
    a ^ δ * min (A ^ u * x ^ (k - u)) (B ^ δ * x ^ k) ≤
      (2 * x + E * A) ^ k := by
  by_cases hx0 : x = 0
  · subst x
    by_cases hk : k = 0
    · have hu : u = 0 := by omega
      subst k
      subst u
      simp only [Nat.sub_self, pow_zero, mul_one]
      exact (mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (B ^ δ))
        (pow_nonneg ha0 δ)).trans (by simpa using pow_le_one₀ ha0 ha1 (n := δ))
    · calc
        _ ≤ a ^ δ * (B ^ δ * (0 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (pow_nonneg ha0 _)
        _ = 0 := by simp [hk]
        _ ≤ _ := pow_nonneg (by positivity) _
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hscale : x ^ k * (A / x) ^ u = A ^ u * x ^ (k - u) := by
      have hxpow : x ^ u ≠ 0 := pow_ne_zero _ hx0
      have hfactor : x ^ k = x ^ u * x ^ (k - u) := by
        rw [← pow_add, Nat.add_sub_of_le huk]
      rw [hfactor, div_pow]
      field_simp
    have hmin : x ^ k * min ((A / x) ^ u) (B ^ δ) =
        min (A ^ u * x ^ (k - u)) (B ^ δ * x ^ k) := by
      rw [mul_min_of_nonneg _ _ (pow_nonneg hx k), hscale]
      congr 1
      ring
    calc
      _ = x ^ k * (a ^ δ * min ((A / x) ^ u) (B ^ δ)) := by
        rw [← hmin]
        ring
      _ ≤ x ^ k * (2 + E * (A / x)) ^ k :=
        mul_le_mul_of_nonneg_left
          (min_pow_le_radius ha0 ha1 hB hE (div_nonneg hA hx) hcertificate huk)
          (pow_nonneg hx _)
      _ = _ := by
        rw [← mul_pow]
        congr 1
        field_simp

end EllipsoidFitting.Graph.K2ScalarEnvelope

end

/-! ## `scalar_certificate` -/

section

/-!
# An integer-power certificate for the cost-two allocation

The exact integer inequality `2^1400 ≤ 3^891` leaves a one-percent
dimension margin. All numerical comparisons use natural powers and a
square root; no logarithmic approximation is assumed. Polynomial metadata
can eventually meet `h^100 ≤ d`.
-/

namespace EllipsoidFitting.Graph.K2ScalarEnvelope

private theorem cost_two_integer_gap : (2 : ℝ) ^ 1400 ≤ (3 : ℝ) ^ 891 := by
  have hsmall : (2 : ℝ) ^ 11 ≤ (3 : ℝ) ^ 7 := by norm_num
  have hp : ((2 : ℝ) ^ 11) ^ 127 ≤ ((3 : ℝ) ^ 7) ^ 127 :=
    pow_le_pow_left₀ (by positivity) hsmall 127
  calc
    _ = ((2 : ℝ) ^ 11) ^ 127 * (2 : ℝ) ^ 3 := by rw [← pow_mul, ← pow_add]
    _ ≤ ((3 : ℝ) ^ 7) ^ 127 * (3 : ℝ) ^ 2 :=
      mul_le_mul hp (by norm_num) (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul, ← pow_add]

/-- This is the quantitative strict gap behind the cost-two route. -/
theorem cost_two_power_certificate {T Dv : ℕ} (hT : 3 * T ≤ Dv) :
    ((2 : ℝ) ^ (28 * T)) ^ 50 ≤ ((3 : ℝ) ^ (3 * Dv)) ^ 99 := by
  calc
    _ = ((2 : ℝ) ^ 1400) ^ T := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    _ ≤ ((3 : ℝ) ^ 891) ^ T :=
      pow_le_pow_left₀ (by positivity) cost_two_integer_gap T
    _ = (3 : ℝ) ^ (891 * T) := (pow_mul _ _ _).symm
    _ ≤ (3 : ℝ) ^ (297 * Dv) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    _ = _ := by
      rw [← pow_mul]
      congr 1
      ring

/-- Concrete finite certificates for `a=h/d`. When the noise is below one,
its lower bound `Z/√d` bounds the dimension loss times the cost alphabet.
The metadata support is counted just once in `h`. -/
theorem integer_threshold_certificate {d h B Z E : ℝ}
    (hd : 1 ≤ d) (hh : 1 ≤ h) (hB : 1 ≤ B) (hZ : 1 ≤ Z)
    (hmetadata : h ^ 100 ≤ d) (hcost : B ^ 50 ≤ Z ^ 99)
    (hnoise : Z / Real.sqrt d ≤ E) :
    0 ≤ h / d ∧ h / d ≤ 1 ∧ 0 ≤ E ∧
      (1 ≤ E ∨ (h / d ≤ E ∧ h / d * B ≤ E)) := by
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  have hdpos : 0 < d := zero_lt_one.trans_le hd
  have hh0 : 0 ≤ h := zero_le_one.trans hh
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hZ0 : 0 ≤ Z := zero_le_one.trans hZ
  have hsqrt0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
  have hsqrtpos : 0 < Real.sqrt d := Real.sqrt_pos.2 hdpos
  have hsqrtne : Real.sqrt d ≠ 0 := ne_of_gt hsqrtpos
  have hhbase : h ≤ d := by
    have hp : h ^ 1 ≤ h ^ 100 := pow_le_pow_right₀ hh (by omega)
    have hp' : h ≤ h ^ 100 := by simpa only [pow_one] using hp
    exact hp'.trans hmetadata
  have ha0 : 0 ≤ h / d := div_nonneg hh0 hd0
  have ha1 : h / d ≤ 1 := (div_le_one hdpos).2 hhbase
  have hE0 : 0 ≤ E := (div_nonneg hZ0 hsqrt0).trans hnoise
  refine ⟨ha0, ha1, hE0, ?_⟩
  by_cases hlarge : 1 ≤ E
  · exact Or.inl hlarge
  · have hsmall : E < 1 := lt_of_not_ge hlarge
    have hZsqrt : Z < Real.sqrt d :=
      (div_lt_one hsqrtpos).1 (hnoise.trans_lt hsmall)
    have hZ2 : Z ^ 2 ≤ d := by nlinarith [Real.sq_sqrt hd0]
    have hsqrt100 : (Real.sqrt d) ^ 100 = d ^ 50 := by
      calc
        _ = ((Real.sqrt d) ^ 2) ^ 50 := by rw [← pow_mul]
        _ = _ := by rw [Real.sq_sqrt hd0]
    have hpower : (h * B) ^ 100 ≤ (Z * Real.sqrt d) ^ 100 := by
      calc
        _ = h ^ 100 * (B ^ 50) ^ 2 := by rw [mul_pow, ← pow_mul]
        _ ≤ d * (Z ^ 99) ^ 2 :=
          mul_le_mul hmetadata (pow_le_pow_left₀ (pow_nonneg hB0 _) hcost 2)
            (sq_nonneg _) hd0
        _ = Z ^ 100 * (d * (Z ^ 2) ^ 49) := by ring
        _ ≤ Z ^ 100 * (d * d ^ 49) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hZ0 _)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg Z) hZ2 49) hd0
        _ = _ := by rw [mul_pow, hsqrt100]; ring
    have hprod : h * B ≤ Z * Real.sqrt d :=
      (pow_le_pow_iff_left₀ (mul_nonneg hh0 hB0) (mul_nonneg hZ0 hsqrt0)
        (by norm_num : (100 : ℕ) ≠ 0)).1 hpower
    have hratio : Z * Real.sqrt d / d = Z / Real.sqrt d := by
      have hr : Z * Real.sqrt d / (Real.sqrt d) ^ 2 = Z / Real.sqrt d := by
        field_simp [hsqrtne]
      rwa [Real.sq_sqrt hd0] at hr
    have hprodDiv : h / d * B ≤ E := by
      calc
        _ = (h * B) / d := by ring
        _ ≤ (Z * Real.sqrt d) / d := div_le_div_of_nonneg_right hprod hd0
        _ = Z / Real.sqrt d := hratio
        _ ≤ E := hnoise
    have haE : h / d ≤ E :=
      (le_mul_of_one_le_right ha0 hB).trans hprodDiv
    exact Or.inr ⟨haE, hprodDiv⟩

/-- Finite scalar allocation with the actual `28*T*δ` clean cost budget.
All variance dependence is confined to the free nonnegative parameter t;
there is no assumption that variance is at least one. -/
theorem cost_two_min_bound {d h E t : ℝ}
    (hd : 1 ≤ d) (hh : 1 ≤ h) (hmetadata : h ^ 100 ≤ d)
    {T Dv k u δ R : ℕ} (hT : 3 * T ≤ Dv) (huk : u ≤ k)
    (hR : R ≤ 28 * T * δ) (ht : 0 ≤ t)
    (hnoise : (3 : ℝ) ^ (3 * Dv) / Real.sqrt d ≤ E) :
    (h / d) ^ δ * min (t ^ u) ((2 : ℝ) ^ R) ≤ (2 + E * t) ^ k := by
  have hc := integer_threshold_certificate (B := (2 : ℝ) ^ (28 * T))
    (Z := (3 : ℝ) ^ (3 * Dv)) hd hh
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)) hmetadata
    (cost_two_power_certificate hT) hnoise
  have hcost : (2 : ℝ) ^ R ≤ ((2 : ℝ) ^ (28 * T)) ^ δ := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hR
  exact min_cost_pow_le_radius hc.1 hc.2.1
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hc.2.2.1 ht hc.2.2.2 huk hcost

/-- A separate metadata factor can be bounded before the scalar allocation;
it is not multiplied into the radius once for each possible deficit. -/
theorem metadata_cost_two_min_bound {d h H E t : ℝ}
    (hd : 1 ≤ d) (hh : 1 ≤ h) (hmetadata : h ^ 100 ≤ d)
    {T Dv k u δ R : ℕ} (hT : 3 * T ≤ Dv) (huk : u ≤ k)
    (hR : R ≤ 28 * T * δ) (ht : 0 ≤ t) (hH : H ≤ h ^ δ)
    (hnoise : (3 : ℝ) ^ (3 * Dv) / Real.sqrt d ≤ E) :
    (H / d ^ δ) * min (t ^ u) ((2 : ℝ) ^ R) ≤ (2 + E * t) ^ k := by
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  have hcoef : H / d ^ δ ≤ (h / d) ^ δ := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right hH (pow_nonneg hd0 _)
  exact (mul_le_mul_of_nonneg_right hcoef
    (le_min (pow_nonneg ht _) (by positivity))).trans
      (cost_two_min_bound hd hh hmetadata hT huk hR ht hnoise)

/-- The complete finite numerical bridge for an actual homogeneous weighted
fiber envelope. Zero and subunit x are included in this same statement. -/
theorem homogeneous_cost_two_min_bound {d h H E A x : ℝ}
    (hd : 1 ≤ d) (hh : 1 ≤ h) (hmetadata : h ^ 100 ≤ d)
    {T Dv k u δ R : ℕ} (hT : 3 * T ≤ Dv) (huk : u ≤ k)
    (hR : R ≤ 28 * T * δ) (hA : 0 ≤ A) (hx : 0 ≤ x) (hH : H ≤ h ^ δ)
    (hnoise : (3 : ℝ) ^ (3 * Dv) / Real.sqrt d ≤ E) :
    (H / d ^ δ) * min (A ^ u * x ^ (k - u)) ((2 : ℝ) ^ R * x ^ k) ≤
      (2 * x + E * A) ^ k := by
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  have hc := integer_threshold_certificate (B := (2 : ℝ) ^ (28 * T))
    (Z := (3 : ℝ) ^ (3 * Dv)) hd hh
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)) hmetadata
    (cost_two_power_certificate hT) hnoise
  have hcoef : H / d ^ δ ≤ (h / d) ^ δ := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right hH (pow_nonneg hd0 _)
  have hcost : (2 : ℝ) ^ R ≤ ((2 : ℝ) ^ (28 * T)) ^ δ := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hR
  calc
    _ ≤ (h / d) ^ δ *
        min (A ^ u * x ^ (k - u)) ((2 : ℝ) ^ R * x ^ k) :=
      mul_le_mul_of_nonneg_right hcoef
        (le_min (mul_nonneg (pow_nonneg hA _) (pow_nonneg hx _)) (by positivity))
    _ ≤ (h / d) ^ δ * min (A ^ u * x ^ (k - u))
        ((((2 : ℝ) ^ (28 * T)) ^ δ) * x ^ k) :=
      mul_le_mul_of_nonneg_left
        (min_le_min_left _ (mul_le_mul_of_nonneg_right hcost (pow_nonneg hx _)))
        (pow_nonneg hc.1 _)
    _ ≤ _ := homogeneous_min_pow_le_radius hc.1 hc.2.1
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hc.2.2.1 hA hx hc.2.2.2 huk

end EllipsoidFitting.Graph.K2ScalarEnvelope

end
