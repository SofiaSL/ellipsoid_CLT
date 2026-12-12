import graph.finite.matching_sparse_count

/-! # Normalization of a finite family of bare stems

At fixed dimension and maximum cost (K), the aspect ratio is (am),
where (a=2/d^2). After normalization the top cost carries all the
limiting variance as the number (m) of rows tends to infinity.
-/

open Filter Topology
open scoped BigOperators Classical

namespace EllipsoidFitting.Roadmap.Backtrack

/-- Extracting the leading power of the sample count from the variance
polynomial makes its nonzero limit explicit. The maximum cost is (k+1). -/
noncomputable def stemPolynomial (a : ℝ) (k m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), a^(k+1-i) * ((m : ℝ)⁻¹)^i

noncomputable def stemScale (a : ℝ) (k m : ℕ) : ℝ :=
  ((Real.sqrt (m : ℝ))^(k+1) * Real.sqrt (stemPolynomial a k m))⁻¹

theorem stemPolynomial_pos {a : ℝ} (ha : 0 < a) (k m : ℕ) : 0 < stemPolynomial a k m := by
  exact Finset.sum_pos' (fun i _ => mul_nonneg (pow_nonneg ha.le _) (by positivity))
    ⟨0, by simp, by simpa using pow_pos ha (k+1)⟩

private theorem inv_nat_tendsto_zero : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) := by
  simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))

theorem stemPolynomial_tendsto (a : ℝ) (k : ℕ) :
    Tendsto (stemPolynomial a k) atTop (𝓝 (a^(k+1))) := by
  have h := tendsto_finsetSum (Finset.range (k+1))
    (fun i _ => (inv_nat_tendsto_zero.pow i).const_mul (a^(k+1-i)))
  change Tendsto (fun m : ℕ => ∑ i ∈ Finset.range (k+1), a^(k+1-i) * ((m : ℝ)⁻¹)^i) atTop _
  simpa [zero_pow_eq,Finset.sum_ite_eq',mul_ite] using h

theorem stem_variance_normalized {a : ℝ} (ha : 0 < a) (k : ℕ) {m : ℕ} (hm : 0 < m) :
    (∑ i ∈ Finset.range (k+1), (a*(m : ℝ))^(k+1-i)) * (stemScale a k m)^2 = 1 := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have he : (∑ i ∈ Finset.range (k+1), (a*(m : ℝ))^(k+1-i)) =
      (m : ℝ)^(k+1) * stemPolynomial a k m := by
    unfold stemPolynomial
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hki : k+1-i+i = k+1 := Nat.sub_add_cancel (Finset.mem_range.mp hi).le
    conv_rhs => lhs; rw [← hki,pow_add]
    rw [mul_pow,inv_pow]
    field_simp
  rw [he,stemScale,inv_pow,mul_pow,← pow_mul, Nat.mul_comm (k+1) 2, pow_mul,
    Real.sq_sqrt hm'.le,Real.sq_sqrt (stemPolynomial_pos ha k m).le]
  exact mul_inv_cancel₀ (mul_pos (pow_pos hm' _) (stemPolynomial_pos ha k m)).ne'

private theorem inv_sqrt_m_tendsto :
    Tendsto (fun m : ℕ => (Real.sqrt (m : ℝ))⁻¹) atTop (𝓝 0) := by
  simpa [Real.sqrt_inv] using inv_nat_tendsto_zero.sqrt

theorem stem_word_scale_limit {a : ℝ} (ha : 0 < a) (k j r : ℕ) (hr : r ≤ (k+1)*j) :
    Tendsto (fun m : ℕ => (stemScale a k m)^j * (Real.sqrt (m : ℝ))^r) atTop
      (𝓝 (if r = (k+1)*j then (Real.sqrt (a^(k+1)))⁻¹^j else 0)) := by
  let q := (k+1)*j-r
  have h := ((stemPolynomial_tendsto a k).sqrt.inv₀ (Real.sqrt_pos.mpr (pow_pos ha _)).ne').pow j
  have hfull := h.mul (inv_sqrt_m_tendsto.pow q)
  have he : (fun m : ℕ => (stemScale a k m)^j * (Real.sqrt (m : ℝ))^r) =ᶠ[atTop]
      fun m : ℕ => (Real.sqrt (stemPolynomial a k m))⁻¹^j * (Real.sqrt (m : ℝ))⁻¹^q := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hm' : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
    have hq : q+r = (k+1)*j := Nat.sub_add_cancel hr
    simp only [stemScale,mul_inv_rev, mul_pow, inv_pow, ← pow_mul]
    rw [← hq, pow_add]
    field_simp
  apply Filter.Tendsto.congr' he.symm
  by_cases heq : r = (k+1)*j
  · simpa [q,heq] using hfull
  · have hq : q ≠ 0 := by dsimp [q]; omega
    simpa [zero_pow hq,heq] using hfull

theorem rowExtension_tendsto_one (a b : ℕ) :
    Tendsto (fun m => Graph.finiteExtensionRatio m a b) atTop (𝓝 1) := by
  have h : Tendsto (fun m : ℕ => 1 - Graph.finiteExtensionRatio m a b) atTop (𝓝 0) :=
    squeeze_zero' ((eventually_gt_atTop (0 : ℕ)).mono fun m hm =>
      (Graph.finiteExtensionRatio_deficit_le hm a b).1)
      ((eventually_gt_atTop (0 : ℕ)).mono fun m hm =>
        (Graph.finiteExtensionRatio_deficit_le hm a b).2)
      (tendsto_const_div_atTop_nhds_zero_nat (((a+b : ℕ) : ℝ)^2))
  simpa using h.const_sub 1


/-- The normalized variance weights converge to a unit mass on the
largest permitted cost, for a fixed positive aspect factor (a). -/
theorem stem_cost_probability_limit {a : ℝ} (ha : 0 < a) (k i : ℕ) (hi : i ≤ k) :
    Tendsto (fun m : ℕ => (a*(m : ℝ))^(1+i) * (stemScale a k m)^2) atTop
      (𝓝 (if i = k then 1 else 0)) := by
  have hh := (stem_word_scale_limit ha k 2 (2*(1+i)) (by omega)).const_mul (a^(1+i))
  have he (m : ℕ) : a^(1+i)*((stemScale a k m)^2 * (Real.sqrt (m : ℝ))^(2*(1+i))) =
      (a*(m : ℝ))^(1+i) * (stemScale a k m)^2 := by
    rw [pow_mul,Real.sq_sqrt (Nat.cast_nonneg _),mul_pow]
    ring
  simp only [he] at hh
  by_cases h : i = k
  · subst i
    rw [ite_eq_left rfl]
    have hpos : 0 < a^(k+1) := pow_pos ha _
    simpa [Nat.mul_comm 2, Nat.add_comm 1,inv_pow,Real.sq_sqrt hpos.le,hpos.ne'] using hh
  · simpa [h,show 2*(1+i) ≠ (k+1)*2 by omega] using hh

/-- At fixed dimension, a word with occupied rows and columns keeps
precisely the column extension fraction for the maximum-cost stem. -/
theorem stem_extension_limit {a : ℝ} (ha : 0 < a) (k d rows cols : ℕ) :
    Tendsto (fun m : ℕ => ∑ i ∈ Finset.range (k+1),
      ((a*(m : ℝ))^(1+i) * (stemScale a k m)^2) *
        (Graph.finiteExtensionRatio m rows (1+i) * Graph.finiteExtensionRatio d cols (2*(1+i))))
      atTop (𝓝 (Graph.finiteExtensionRatio d cols (2*(k+1)))) := by
  have h := tendsto_finsetSum (Finset.range (k+1)) (fun i hi =>
    (stem_cost_probability_limit ha k i (by simpa using Finset.mem_range.mp hi)).mul
      ((rowExtension_tendsto_one rows (1+i)).mul_const (Graph.finiteExtensionRatio d cols (2*(1+i)))))
  simpa [ite_mul, Nat.add_comm 1] using h

end EllipsoidFitting.Roadmap.Backtrack
