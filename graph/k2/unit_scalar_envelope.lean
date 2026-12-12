import graph.k2.scalar
import graph.ideal.two_insertion

/-!
# Unit scalar envelope

This module collects the following parts, each in its own section:

- `deficit_sum`: Summing the finite positive-deficit envelopes
- `unit_scalar_envelope`: Unit-baseline allocation and the full leading factor
-/

/-! ## `deficit_sum` -/

section

/-!
# Summing the finite positive-deficit envelopes

The scalar cost-two estimate leaves a geometric factor by reserving four
times the metadata base. The full positive-deficit sum then costs at most
one third of the target radius. The actual Catalan ideal contribution uses
at most one half of that radius at every positive even moment.

The final finite assembly theorem has explicit per-deficit hypotheses.
It does not assume, construct or assert a weighted overlap decoder.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.K2ScalarEnvelope

/-- A geometric margin is reserved before the scalar allocation. -/
theorem homogeneous_cost_two_min_bound_geometric {d h H E A x : ℝ}
    (hd : 1 ≤ d) (hh : 1 ≤ h) (hmetadata : (4 * h) ^ 100 ≤ d)
    {T Dv k u δ R : ℕ} (hT : 3 * T ≤ Dv) (huk : u ≤ k)
    (hR : R ≤ 28 * T * δ) (hA : 0 ≤ A) (hx : 0 ≤ x) (hH : H ≤ h ^ δ)
    (hnoise : (3 : ℝ) ^ (3 * Dv) / Real.sqrt d ≤ E) :
    (H / d ^ δ) * min (A ^ u * x ^ (k - u)) ((2 : ℝ) ^ R * x ^ k) ≤
      (1 / 4 : ℝ) ^ δ * (2 * x + E * A) ^ k := by
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  have hdpos : 0 < d := zero_lt_one.trans_le hd
  have hh4 : 1 ≤ 4 * h := by linarith
  have hbound := homogeneous_cost_two_min_bound hd hh4 hmetadata hT huk hR hA hx
    (le_rfl : (4 * h) ^ δ ≤ (4 * h) ^ δ) hnoise
  have hcoef : H / d ^ δ ≤
      (1 / 4 : ℝ) ^ δ * ((4 * h) ^ δ / d ^ δ) := by
    calc
      _ ≤ h ^ δ / d ^ δ := div_le_div_of_nonneg_right hH (pow_nonneg hd0 _)
      _ = _ := by
        have heq : (1 / 4 : ℝ) * (4 * h) = h := by ring
        rw [← mul_div_assoc, ← mul_pow, heq]
  calc
    _ ≤ ((1 / 4 : ℝ) ^ δ * ((4 * h) ^ δ / d ^ δ)) *
        min (A ^ u * x ^ (k - u)) ((2 : ℝ) ^ R * x ^ k) :=
      mul_le_mul_of_nonneg_right hcoef
        (le_min (mul_nonneg (pow_nonneg hA _) (pow_nonneg hx _)) (by positivity))
    _ = (1 / 4 : ℝ) ^ δ *
        (((4 * h) ^ δ / d ^ δ) *
          min (A ^ u * x ^ (k - u)) ((2 : ℝ) ^ R * x ^ k)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)

theorem sum_quarter_pow_succ_le (n : ℕ) :
    (∑ j ∈ Finset.range n, (1 / 4 : ℝ) ^ (j + 1)) ≤ 1 / 3 := by
  have hexact (n : ℕ) :
      (∑ j ∈ Finset.range n, (1 / 4 : ℝ) ^ (j + 1)) =
        (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [pow_succ]
      ring
  rw [hexact]
  have hp : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
  nlinarith

/-- This natural-number margin is enough for all positive even moments. -/
theorem twice_catalan_le_four_pow {q : ℕ} (hq : 0 < q) :
    2 * catalan q ≤ 4 ^ q := by
  calc
    _ ≤ (q + 1) * catalan q := Nat.mul_le_mul_right _ (by omega)
    _ = q.centralBinom := succ_mul_catalan_eq_centralBinom q
    _ ≤ _ := Nat.centralBinom_le_four_pow q

/-- The actual ideal overlap contribution leaves at least half of the
full leading-radius budget available for positive deficits. -/
theorem idealTraceContribution_even_le_half {d m : ℕ} (hd : 0 < d)
    (f : Quantitative.DerivationTree →₀ ℝ) (hf : ∀ t, 0 ≤ f t) {γ : ℝ}
    (hγ : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) {q : ℕ} (hq : 0 < q) :
    OriginalEstimatesProof.idealTraceContribution d m f (2 * q) ≤
      (d : ℝ) / 2 *
        (2 * Real.sqrt (ProperRecursion.leadingVariance γ f)) ^ (2 * q) := by
  have hratio : 0 ≤ (m : ℝ) / (d : ℝ) ^ 2 := by positivity
  have hγ0 : 0 ≤ γ := by rw [hγ] at hratio; linarith
  have hV : 0 ≤ ProperRecursion.leadingVariance γ f := ProperRecursion.leadingVariance_nonneg hγ0 f
  have hcat : (2 : ℝ) * (catalan q : ℝ) ≤ (4 : ℝ) ^ q := by
    exact_mod_cast twice_catalan_le_four_pow hq
  have hpow :
      (2 * Real.sqrt (ProperRecursion.leadingVariance γ f)) ^ (2 * q) =
        (4 : ℝ) ^ q * ProperRecursion.leadingVariance γ f ^ q := by
    rw [pow_mul, mul_pow, Real.sq_sqrt hV]
    norm_num [mul_pow]
  calc
    _ ≤ (d : ℝ) * (catalan q : ℝ) * ProperRecursion.leadingVariance γ f ^ q :=
      OriginalEstimatesProof.idealTraceContribution_catalan_le hd f hf hγ q
    _ ≤ (d : ℝ) / 2 * ((4 : ℝ) ^ q * ProperRecursion.leadingVariance γ f ^ q) := by
      have hh := mul_le_mul_of_nonneg_left hcat
        (mul_nonneg (Nat.cast_nonneg d) (pow_nonneg hV q))
      nlinarith
    _ = _ := by rw [hpow]

/-- Finite numerical assembly. Once actual positive-deficit overlap sums
supply the displayed envelopes, all deficits can be summed with no factor
depending on the trace order or maximum deficit outside the target radius. -/
theorem moment_le_of_cost_two_deficit_envelopes
    {d h E A x M ideal : ℝ} (core H : ℕ → ℝ) (u R : ℕ → ℕ)
    (hd : 1 ≤ d) (hh : 1 ≤ h) (hmetadata : (4 * h) ^ 100 ≤ d)
    {T Dv k D : ℕ} (hT : 3 * T ≤ Dv) (hA : 0 ≤ A) (hx : 0 ≤ x)
    (hnoise : (3 : ℝ) ^ (3 * Dv) / Real.sqrt d ≤ E)
    (hdecomp : M ≤ ideal + ∑ j ∈ Finset.range D, core (j + 1))
    (hideal : ideal ≤ d / 2 * (2 * x) ^ k)
    (hcore : ∀ δ : ℕ, 0 < δ → δ ≤ D →
      core δ ≤ d * ((H δ / d ^ δ) *
        min (A ^ u δ * x ^ (k - u δ)) ((2 : ℝ) ^ R δ * x ^ k)))
    (hH : ∀ δ : ℕ, 0 < δ → δ ≤ D → H δ ≤ h ^ δ)
    (hu : ∀ δ : ℕ, 0 < δ → δ ≤ D → u δ ≤ k)
    (hR : ∀ δ : ℕ, 0 < δ → δ ≤ D → R δ ≤ 28 * T * δ) :
    M ≤ d * (2 * x + E * A) ^ k := by
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  have hE0 : 0 ≤ E := (by positivity : 0 ≤ (3 : ℝ) ^ (3 * Dv) / Real.sqrt d).trans hnoise
  have hradius0 : 0 ≤ 2 * x + E * A := by positivity
  have hpower0 : 0 ≤ (2 * x + E * A) ^ k := pow_nonneg hradius0 _
  have hideal' : ideal ≤ d / 2 * (2 * x + E * A) ^ k :=
    hideal.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ 2 * x)
        (le_add_of_nonneg_right (mul_nonneg hE0 hA)) k) (by positivity))
  have hterm (j : ℕ) (hj : j ∈ Finset.range D) :
      core (j + 1) ≤ d * ((1 / 4 : ℝ) ^ (j + 1) * (2 * x + E * A) ^ k) := by
    have hδpos : 0 < j + 1 := by omega
    have hδD : j + 1 ≤ D := by have := Finset.mem_range.mp hj; omega
    exact (hcore _ hδpos hδD).trans (mul_le_mul_of_nonneg_left
      (homogeneous_cost_two_min_bound_geometric hd hh hmetadata hT
        (hu _ hδpos hδD) (hR _ hδpos hδD) hA hx (hH _ hδpos hδD) hnoise) hd0)
  have hsum : (∑ j ∈ Finset.range D, core (j + 1)) ≤
      d / 3 * (2 * x + E * A) ^ k := by
    calc
      _ ≤ ∑ j ∈ Finset.range D,
          d * ((1 / 4 : ℝ) ^ (j + 1) * (2 * x + E * A) ^ k) :=
        Finset.sum_le_sum hterm
      _ = d * ((∑ j ∈ Finset.range D, (1 / 4 : ℝ) ^ (j + 1)) *
          (2 * x + E * A) ^ k) := by
        rw [Finset.sum_mul, Finset.mul_sum]
      _ ≤ d * ((1 / 3 : ℝ) * (2 * x + E * A) ^ k) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (sum_quarter_pow_succ_le D) hpower0) hd0
      _ = _ := by ring
  have hlast : d / 2 * (2 * x + E * A) ^ k + d / 3 * (2 * x + E * A) ^ k ≤
      d * (2 * x + E * A) ^ k := by
    have hp : 0 ≤ d * (2 * x + E * A) ^ k := mul_nonneg hd0 hpower0
    have he : d / 2 * (2 * x + E * A) ^ k + d / 3 * (2 * x + E * A) ^ k =
        (5 / 6 : ℝ) * (d * (2 * x + E * A) ^ k) := by ring
    rw [he]
    linarith
  exact hdecomp.trans ((add_le_add hideal' hsum).trans hlast)

end EllipsoidFitting.Graph.K2ScalarEnvelope

end

/-! ## `unit_scalar_envelope` -/

section

/-!
# Unit-baseline allocation and the full leading factor

The finite allocation works with a baseline of one. This retains the
external two-per-trace-block factor from peak reinsertion: it is multiplied
in exactly, and costs only a factor two in the noise certificate. No
Catalan or reinsertion factor is silently discarded.
-/

namespace EllipsoidFitting.Graph.K2UnitScalarEnvelope

private theorem term_le_radius {E t : ℝ} (hE : 0 ≤ E) (ht : 0 ≤ t)
    {s k : ℕ} (hsk : s ≤ k) : (E * t) ^ s ≤ (1 + E * t) ^ k := by
  have hEt : 0 ≤ E * t := mul_nonneg hE ht
  have hbase : 1 ≤ 1 + E * t := by linarith
  exact (pow_le_pow_left₀ hEt (by linarith : E * t ≤ 1 + E * t) s).trans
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
    a ^ δ * min (t ^ u) (B ^ δ) ≤ (1 + E * t) ^ k := by
  rcases hcertificate with hlarge | ⟨haE, haBE⟩
  · have htE : t ≤ E * t := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hlarge ht
    have hbase : 1 ≤ 1 + E * t := by nlinarith
    calc
      _ ≤ min (t ^ u) (B ^ δ) :=
        mul_le_of_le_one_left
          (le_min (pow_nonneg ht _) (pow_nonneg (zero_le_one.trans hB) _))
          (pow_le_one₀ ha0 ha1)
      _ ≤ t ^ u := min_le_left _ _
      _ ≤ (1 + E * t) ^ u := pow_le_pow_left₀ ht (by linarith) u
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
    a ^ δ * min (t ^ u) ((2 : ℝ) ^ R) ≤ (1 + E * t) ^ k := by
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
      (x + E * A) ^ k := by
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
      _ ≤ x ^ k * (1 + E * (A / x)) ^ k :=
        mul_le_mul_of_nonneg_left
          (min_pow_le_radius ha0 ha1 hB hE (div_nonneg hA hx) hcertificate huk)
          (pow_nonneg hx _)
      _ = _ := by
        rw [← mul_pow]
        congr 1
        field_simp

theorem homogeneous_cost_two_min_bound {d h H E A x : ℝ}
    (hd : 1 ≤ d) (hh : 1 ≤ h) (hmetadata : h ^ 100 ≤ d)
    {T Dv k u δ R : ℕ} (hT : 3 * T ≤ Dv) (huk : u ≤ k)
    (hR : R ≤ 28 * T * δ) (hA : 0 ≤ A) (hx : 0 ≤ x) (hH : H ≤ h ^ δ)
    (hnoise : (3 : ℝ) ^ (3 * Dv) / Real.sqrt d ≤ E) :
    (H / d ^ δ) * min (A ^ u * x ^ (k - u)) ((2 : ℝ) ^ R * x ^ k) ≤
      (x + E * A) ^ k := by
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  have hc := K2ScalarEnvelope.integer_threshold_certificate (B := (2 : ℝ) ^ (28 * T))
    (Z := (3 : ℝ) ^ (3 * Dv)) hd hh
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)) hmetadata
    (K2ScalarEnvelope.cost_two_power_certificate hT) hnoise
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

theorem homogeneous_cost_two_min_bound_geometric {d h H E A x : ℝ}
    (hd : 1 ≤ d) (hh : 1 ≤ h) (hmetadata : (4 * h) ^ 100 ≤ d)
    {T Dv k u δ R : ℕ} (hT : 3 * T ≤ Dv) (huk : u ≤ k)
    (hR : R ≤ 28 * T * δ) (hA : 0 ≤ A) (hx : 0 ≤ x) (hH : H ≤ h ^ δ)
    (hnoise : (3 : ℝ) ^ (3 * Dv) / Real.sqrt d ≤ E) :
    (H / d ^ δ) * min (A ^ u * x ^ (k - u)) ((2 : ℝ) ^ R * x ^ k) ≤
      (1 / 4 : ℝ) ^ δ * (x + E * A) ^ k := by
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  have hdpos : 0 < d := zero_lt_one.trans_le hd
  have hh4 : 1 ≤ 4 * h := by linarith
  have hbound := homogeneous_cost_two_min_bound hd hh4 hmetadata hT huk hR hA hx
    (le_rfl : (4 * h) ^ δ ≤ (4 * h) ^ δ) hnoise
  have hcoef : H / d ^ δ ≤
      (1 / 4 : ℝ) ^ δ * ((4 * h) ^ δ / d ^ δ) := by
    calc
      _ ≤ h ^ δ / d ^ δ := div_le_div_of_nonneg_right hH (pow_nonneg hd0 _)
      _ = _ := by
        have heq : (1 / 4 : ℝ) * (4 * h) = h := by ring
        rw [← mul_div_assoc, ← mul_pow, heq]
  calc
    _ ≤ ((1 / 4 : ℝ) ^ δ * ((4 * h) ^ δ / d ^ δ)) *
        min (A ^ u * x ^ (k - u)) ((2 : ℝ) ^ R * x ^ k) :=
      mul_le_mul_of_nonneg_right hcoef
        (le_min (mul_nonneg (pow_nonneg hA _) (pow_nonneg hx _)) (by positivity))
    _ = (1 / 4 : ℝ) ^ δ *
        (((4 * h) ^ δ / d ^ δ) *
          min (A ^ u * x ^ (k - u)) ((2 : ℝ) ^ R * x ^ k)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)


/-- The complete leading factor is retained on the left. Doubling the
noise certificate incorporates it into the desired leading radius. -/
theorem full_leading_factor_geometric_bound {d h H E A x : ℝ}
    (hd : 1 ≤ d) (hh : 1 ≤ h) (hmetadata : (4*h)^100 ≤ d)
    {T Dv k u δ R : ℕ} (hT : 3*T ≤ Dv) (huk : u ≤ k)
    (hR : R ≤ 28*T*δ) (hA : 0 ≤ A) (hx : 0 ≤ x) (hH : H ≤ h^δ)
    (hnoise : (3 : ℝ)^(3*Dv) / Real.sqrt d ≤ E/2) :
    (2 : ℝ)^k * ((H / d^δ) *
      min (A^u*x^(k-u)) ((2 : ℝ)^R*x^k)) ≤
      (1/4 : ℝ)^δ * (2*x+E*A)^k := by
  have hb := homogeneous_cost_two_min_bound_geometric hd hh hmetadata
    hT huk hR hA hx hH hnoise
  calc
    _ ≤ (2 : ℝ)^k * ((1/4 : ℝ)^δ * (x+(E/2)*A)^k) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
      rw [show 2*x+E*A = 2*(x+(E/2)*A) by ring, mul_pow]
      ring

end EllipsoidFitting.Graph.K2UnitScalarEnvelope

end
