import roadmap.ellipsoid_clt_transfer
import roadmap.ellipsoid_clt_radial
import roadmap.ellipsoid_clt_tangent
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bernstein interpolation of the signed replacement sum

The number of genuine rows among independent Bernoulli choices has binomial weights.
Interpolating an indexed profile with these weights differentiates to the average
of its adjacent increments, multiplied by the number of rows. Integrating this rate
over the mixing parameter gives the unweighted sum of the increments. Applied to the
angular and ghost fluxes, this gives a finite identity in every dimension. Poisson
weights give a signed add-one formula for the full count distribution. Deleting
the distinguished row also bounds the probability that its replacement changes
feasibility by the loss from increasing the number of mixed rows. The final section
computes the two radial weights in the angular interpolation formula.
-/

noncomputable section

open Filter MeasureTheory Polynomial Topology
open scoped BigOperators Polynomial

namespace EllipsoidFitting.CriticalCLT

/-- Bernstein polynomial of the profile indexed by the number of genuine rows. -/
def rowMixPolynomial (n : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (a k) * bernsteinPolynomial ℝ n k

/-- At mixing parameter `t` the coefficients are the binomial probabilities for
the number of genuine rows among `n` independent choices. -/
theorem rowMixPolynomial_eval (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    (rowMixPolynomial n a).eval t = ∑ k ∈ Finset.range (n + 1),
      a k * ((n.choose k : ℝ) * t ^ k * (1 - t) ^ (n - k)) := by
  simp [rowMixPolynomial, bernsteinPolynomial, eval_finsetSum]

/-- The same interpolation sums over all labeled choices of genuine rows.
For a mixing parameter in the unit interval, the weight of a subset is its
probability under independent Bernoulli choices. -/
theorem rowMixPolynomial_eval_powerset (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    (rowMixPolynomial n a).eval t =
      ∑ S ∈ (Finset.range n).powerset, a S.card * t ^ S.card * (1 - t) ^ (n - S.card) := by
  rw [rowMixPolynomial_eval, Finset.sum_powerset_apply_card
    (fun k => a k * t ^ k * (1 - t) ^ (n - k))]
  simp only [Finset.card_range, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

@[simp] theorem rowMixPolynomial_eval_zero (n : ℕ) (a : ℕ → ℝ) :
    (rowMixPolynomial n a).eval 0 = a 0 := by
  simp [rowMixPolynomial, eval_finsetSum, bernsteinPolynomial.eval_at_0, mul_ite]

@[simp] theorem rowMixPolynomial_eval_one (n : ℕ) (a : ℕ → ℝ) :
    (rowMixPolynomial n a).eval 1 = a n := by
  simp [rowMixPolynomial, eval_finsetSum, bernsteinPolynomial.eval_at_1, mul_ite]

/-- Differentiating the mixture takes the forward difference of its profile. -/
theorem rowMixPolynomial_derivative (n : ℕ) (a : ℕ → ℝ) :
    (rowMixPolynomial (n + 1) a).derivative =
      (n + 1 : ℝ[X]) * rowMixPolynomial n (fun k => a (k + 1) - a k) := by
  let B := bernsteinPolynomial ℝ n
  have hlast : B (n + 1) = 0 := bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self n)
  have hshift : (∑ k ∈ Finset.range (n + 1), C (a (k + 1)) * B (k + 1)) + C (a 0) * B 0 =
      ∑ k ∈ Finset.range (n + 1), C (a k) * B k := by
    calc
      _ = ∑ k ∈ Finset.range (n + 1 + 1), C (a k) * B k :=
        (Finset.sum_range_succ' (fun k => C (a k) * B k) (n + 1)).symm
      _ = _ := by rw [Finset.sum_range_succ, hlast, mul_zero, add_zero]
  unfold rowMixPolynomial
  rw [derivative_sum, Finset.sum_range_succ']
  simp only [derivative_C_mul, bernsteinPolynomial.derivative_succ_aux,
    bernsteinPolynomial.derivative_zero, Nat.add_one_sub_one, Nat.cast_succ, map_sub]
  change (∑ k ∈ Finset.range (n + 1), C (a (k + 1)) * ((n + 1) * (B k - B (k + 1)))) +
      C (a 0) * (-(n + 1) * B 0) =
    (n + 1) * ∑ k ∈ Finset.range (n + 1), (C (a (k + 1)) - C (a k)) * B k
  simp_rw [sub_mul, mul_left_comm (C _) (n + 1 : ℝ[X]), mul_sub]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linear_combination -(n + 1 : ℝ[X]) * hshift

/-- Real derivative of the binomial interpolation. -/
theorem hasDerivAt_rowMixPolynomial (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => (rowMixPolynomial (n + 1) a).eval s)
      ((n + 1 : ℝ) * (rowMixPolynomial n (fun k => a (k + 1) - a k)).eval t) t := by
  simpa [rowMixPolynomial_derivative] using (rowMixPolynomial (n + 1) a).hasDerivAt t

/-- Integrating the binomial interpolation of arbitrary signed increments assigns
unit total weight to each increment after multiplication by the number of rows. -/
theorem integral_rowMix_increments (n : ℕ) (v : ℕ → ℝ) :
    (∫ t in (0 : ℝ)..1, (n + 1 : ℝ) * (rowMixPolynomial n v).eval t) =
      ∑ k ∈ Finset.range (n + 1), v k := by
  let a (j : ℕ) := ∑ k ∈ Finset.range j, v k
  have ha : (fun k => a (k + 1) - a k) = v := by
    funext k
    simp [a, Finset.sum_range_succ]
  have hd (t : ℝ) := hasDerivAt_rowMixPolynomial n a t
  simp only [ha] at hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((continuous_const.mul (rowMixPolynomial n v).continuous).intervalIntegrable _ _)]
  simp [a]

/-- Signed good-cavity response averaged with the binomial law of the number of
genuine background rows. The prefactor counts the distinguished row. -/
def signedReplacementRate (d m : ℕ) (t : ℝ) : ℝ :=
  m * (rowMixPolynomial (m - 1) (fun k => angularFlux d m k - ghostFlux d m k)).eval t

theorem integral_signedReplacementRate (d m : ℕ) :
    (∫ t in (0 : ℝ)..1, signedReplacementRate d m t) =
      ∑ k ∈ Finset.range m, (angularFlux d m k - ghostFlux d m k) := by
  cases m with
  | zero => simp [signedReplacementRate]
  | succ n =>
    simpa [signedReplacementRate, Nat.cast_succ] using
      integral_rowMix_increments n (fun k => angularFlux d (n + 1) k - ghostFlux d (n + 1) k)

/-- The signed balance goal is precisely the vanishing of a single integrated
replacement rate. The finite identity itself needs no critical-scale assumption. -/
theorem signed_balance_iff_integral_replacementRate (m : ℕ → ℕ) :
    Tendsto (fun d => ∑ k ∈ Finset.range (m d),
      (angularFlux d (m d) k - ghostFlux d (m d) k)) atTop (𝓝 0) ↔
    Tendsto (fun d => ∫ t in (0 : ℝ)..1, signedReplacementRate d (m d) t) atTop (𝓝 0) := by
  simp_rw [integral_signedReplacementRate]

/-! ## Deletion and the absolute pivotal bound -/

/-- Both mixed events pull back to subsets of the same feasible background
event. Its probability equals that of the smaller independent sample. -/
private theorem hybrid_deletion_event (d n k : ℕ) (hk : k ≤ n) :
    ∃ G : Set (Fin (n+1) → RowNoise d), (noiseLaw d (n+1)).real G = hybridProb d n k ∧
      ∀ b, k ≤ b → b ≤ k+1 → {z | commonLevel (hybridRows z b)} ⊆ G := by
  let i : Fin (n+1) := ⟨k, by omega⟩
  let drop (z : Fin (n+1) → RowNoise d) := fun j : Fin n => z (i.succAbove j)
  have hdrop : MeasurePreserving drop (noiseLaw d (n+1)) (noiseLaw d n) :=
    (measurePreserving_snd (μ := rowNoiseLaw d) (ν := noiseLaw d n)).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => rowNoiseLaw d) i)
  let A := {z : Fin n → RowNoise d | commonLevel (hybridRows z k)}
  have hA : MeasurableSet A := measurableSet_hybridCommonLevel d n k
  have ht (j : Fin n) (b : ℕ) (hb : k ≤ b) (hb' : b ≤ k+1) :
      (i.succAbove j).val < b ↔ j.val < k := by
    by_cases h : j.castSucc < i
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]
      change j.val < k at h
      change j.val < b ↔ _
      omega
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
      change ¬j.val < k at h
      change j.val + 1 < b ↔ _
      omega
  refine ⟨drop ⁻¹' A, hdrop.measureReal_preimage hA.nullMeasurableSet, ?_⟩
  rintro b hb hb' z ⟨X, hX, h0, v, hz⟩
  refine ⟨X, hX, h0, v, fun j => ?_⟩
  simpa only [hybridRows, drop, ht j b hb hb'] using hz (i.succAbove j)

/-- Inserting either type of row can only decrease common-level feasibility.
Deleting the distinguished coordinate from either large sample gives exactly the
same product law and the same labels on the `n` background rows. -/
theorem hybridProb_insert_le_background (d n k : ℕ) (hk : k ≤ n) :
    hybridProb d (n+1) k ≤ hybridProb d n k ∧
      hybridProb d (n+1) (k+1) ≤ hybridProb d n k := by
  obtain ⟨G, hG, h⟩ := hybrid_deletion_event d n k hk
  rw [← hG]
  exact ⟨measureReal_mono (h k le_rfl (by omega)), measureReal_mono (h (k+1) (by omega) le_rfl)⟩

/-- Probability that changing the distinguished row changes feasibility on the
same noise sample. -/
def hybridDisagreement (d n k : ℕ) : ℝ :=
  let A := {z : Fin (n+1) → RowNoise d | commonLevel (hybridRows z k)}
  let B := {z : Fin (n+1) → RowNoise d | commonLevel (hybridRows z (k+1))}
  (noiseLaw d (n+1)).real ((A \ B) ∪ (B \ A))

/-- A disagreement lies in one of the two background-feasible insertion failures. -/
theorem hybridDisagreement_le_deletion_losses (d n k : ℕ) (hk : k ≤ n) :
    hybridDisagreement d n k ≤ (hybridProb d n k - hybridProb d (n+1) k) +
      (hybridProb d n k - hybridProb d (n+1) (k+1)) := by
  let μ := noiseLaw d (n+1)
  let A := {z : Fin (n+1) → RowNoise d | commonLevel (hybridRows z k)}
  let B := {z : Fin (n+1) → RowNoise d | commonLevel (hybridRows z (k+1))}
  obtain ⟨G, hG, h⟩ := hybrid_deletion_event d n k hk
  have ha : A ⊆ G := h k le_rfl (by omega)
  have hb : B ⊆ G := h (k+1) (by omega) le_rfl
  calc
    _ ≤ μ.real (G \ A) + μ.real (G \ B) :=
      (measureReal_union_le _ _).trans <| by
        rw [add_comm]
        exact add_le_add (measureReal_mono (Set.sdiff_subset_sdiff_left hb))
          (measureReal_mono (Set.sdiff_subset_sdiff_left ha))
    _ = _ := by
      rw [measureReal_sdiff ha (measurableSet_hybridCommonLevel _ _ _),
        measureReal_sdiff hb (measurableSet_hybridCommonLevel _ _ _)]
      change (noiseLaw d (n+1)).real G - _ + ((noiseLaw d (n+1)).real G - _) = _
      rw [hG]
      rfl

/-- Conditioning the Bernoulli composition on the last label recovers the two
adjacent insertion profiles, including the endpoint mixtures. -/
theorem rowMixPolynomial_eval_succ (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    (rowMixPolynomial (n+1) a).eval t =
      (1-t) * (rowMixPolynomial n a).eval t + t * (rowMixPolynomial n (fun k => a (k+1))).eval t := by
  simp only [rowMixPolynomial_eval_powerset]
  rw [Finset.range_add_one, Finset.sum_powerset_insert Finset.notMem_range_self,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro S hS
    have hc : S.card ≤ n := by simpa using Finset.card_le_card (Finset.mem_powerset.mp hS)
    rw [show n + 1 - S.card = n - S.card + 1 by omega, pow_succ]
    ring
  · apply Finset.sum_congr rfl
    intro S hS
    have hn : n ∉ S := fun h => Finset.notMem_range_self (Finset.mem_powerset.mp hS h)
    rw [Finset.card_insert_of_notMem hn, Nat.add_sub_add_right, pow_succ]
    ring

private theorem hybrid_mixture_deletion_bound (d n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (v : ℕ → ℝ) (hv : ∀ k, k ≤ n → v k ≤ (hybridProb d n k - hybridProb d (n+1) k) +
      (hybridProb d n k - hybridProb d (n+1) (k+1))) :
    min t (1-t) * (rowMixPolynomial n v).eval t ≤
      (rowMixPolynomial n (hybridProb d n)).eval t -
        (rowMixPolynomial (n+1) (hybridProb d (n+1))).eval t := by
  rw [rowMixPolynomial_eval_succ]
  simp only [rowMixPolynomial_eval, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k hk
  let p := hybridProb d n k
  let a := hybridProb d (n+1) k
  let b := hybridProb d (n+1) (k+1)
  let w := (n.choose k : ℝ) * t ^ k * (1-t) ^ (n-k)
  obtain ⟨ha, hb⟩ := hybridProb_insert_le_background d n k (by simpa using hk)
  have ha' : 0 ≤ p-a := sub_nonneg.mpr ha
  have hb' : 0 ≤ p-b := sub_nonneg.mpr hb
  have hm : 0 ≤ min t (1-t) := le_min ht.1 (sub_nonneg.mpr ht.2)
  have hab := hv k (by simpa using hk)
  have h : min t (1-t) * v k ≤ p - ((1-t)*a+t*b) := calc
    _ ≤ min t (1-t) * ((p-a)+(p-b)) := mul_le_mul_of_nonneg_left hab hm
    _ ≤ (1-t)*(p-a)+t*(p-b) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) ha')
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hb')
    _ = _ := by ring
  have hw : 0 ≤ w := by dsimp [w]; positivity [ht.1, sub_nonneg.mpr ht.2]
  change min t (1-t) * (v k * w) ≤ p*w-((1-t)*(a*w)+t*(b*w))
  nlinarith only [mul_le_mul_of_nonneg_right h hw]

/-- The absolute one-row replacement increment, averaged over the binomial
background composition, is bounded by the loss in feasibility from one additional
mixed row divided by the smaller mixing probability. The multiplication form is
valid also at `t = 0` and `t = 1`. -/
theorem hybrid_mixture_absolute_pivotal_bound (d n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    min t (1-t) * (rowMixPolynomial n (fun k =>
      |hybridProb d (n+1) (k+1) - hybridProb d (n+1) k|)).eval t ≤
      (rowMixPolynomial n (hybridProb d n)).eval t -
        (rowMixPolynomial (n+1) (hybridProb d (n+1))).eval t := by
  apply hybrid_mixture_deletion_bound d n ht
  intro k hk
  obtain ⟨ha, hb⟩ := hybridProb_insert_le_background d n k hk
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The same deletion estimate controls the probability of disagreement under the
coupling, even before averaging the signed difference over the row noise. -/
theorem hybrid_mixture_disagreement_bound (d n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    min t (1-t) * (rowMixPolynomial n (hybridDisagreement d n)).eval t ≤
      (rowMixPolynomial n (hybridProb d n)).eval t -
        (rowMixPolynomial (n+1) (hybridProb d (n+1))).eval t :=
  hybrid_mixture_deletion_bound d n ht _ (hybridDisagreement_le_deletion_losses d n)

private theorem sum_mixture_deletion_le_one (d N : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (v : ℕ → ℝ) (hv : ∀ n, v n ≤ (rowMixPolynomial n (hybridProb d n)).eval t -
      (rowMixPolynomial (n+1) (hybridProb d (n+1))).eval t) :
    ∑ n ∈ Finset.range N, v n ≤ 1 := by
  let p (n : ℕ) := (rowMixPolynomial n (hybridProb d n)).eval t
  have h := Finset.sum_le_sum (s := Finset.range N)
    (fun n _ => hv n)
  have htel := Finset.sum_range_sub (fun n => -p n) N
  simp only [neg_sub_neg] at htel
  change _ ≤ ∑ n ∈ Finset.range N, (p n - p (n+1)) at h
  rw [htel] at h
  have h0 : p 0 ≤ 1 := by
    simp only [p, rowMixPolynomial_eval, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_self, mul_one]
    change (noiseLaw d 0).real {z | commonLevel (hybridRows z 0)} ≤ 1
    simp
  have hN : 0 ≤ p N := by
    dsimp only [p]
    rw [rowMixPolynomial_eval]
    apply Finset.sum_nonneg
    intro k _
    have hprob : 0 ≤ hybridProb d N k := ENNReal.toReal_nonneg
    positivity [ht.1, sub_nonneg.mpr ht.2]
  linarith

/-- Across sample sizes the mixed row-deletion losses telescope. At any fixed
interior mixing parameter this gives a total budget independent of dimension and
of the number of lengths included. -/
theorem sum_hybrid_mixture_absolute_pivotal_le_one (d N : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∑ n ∈ Finset.range N, min t (1-t) * (rowMixPolynomial n (fun k =>
      |hybridProb d (n+1) (k+1) - hybridProb d (n+1) k|)).eval t ≤ 1 := by
  exact sum_mixture_deletion_le_one d N ht _ (fun n => hybrid_mixture_absolute_pivotal_bound d n ht)

/-- Total coupled disagreement over all prefix lengths obeys a dimension-independent
bound for each fixed interior mixing parameter. -/
theorem sum_hybrid_mixture_disagreement_le_one (d N : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∑ n ∈ Finset.range N, min t (1-t) * (rowMixPolynomial n (hybridDisagreement d n)).eval t ≤ 1 :=
  sum_mixture_deletion_le_one d N ht _ (fun n => hybrid_mixture_disagreement_bound d n ht)

/-! ## Poisson row counts -/

section Poisson

open ProbabilityTheory
open scoped NNReal

private theorem poisson_size_shift (r : ℝ≥0) (n : ℕ) :
    (poissonMeasure r).real {n+1} * (n+1 : ℝ) = r * (poissonMeasure r).real {n} := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

/-- For Poisson counts up to `N`, differentiating with respect to the fraction
of true rows gives the signed insertion increment for counts below `N`. -/
theorem hasDerivAt_poisson_rowMixture (r : ℝ≥0) (N : ℕ) (a : ℕ → ℕ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => (poissonMeasure r).real {0} * a 0 0 + ∑ n ∈ Finset.range N,
      (poissonMeasure r).real {n+1} * (rowMixPolynomial (n+1) (a (n+1))).eval s)
      ((r : ℝ) * ∑ n ∈ Finset.range N, (poissonMeasure r).real {n} *
        (rowMixPolynomial n (fun k => a (n+1) (k+1) - a (n+1) k)).eval t) t := by
  rw [Finset.mul_sum]
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro n _
  have h := (hasDerivAt_rowMixPolynomial n (a (n+1)) t).const_mul ((poissonMeasure r).real {n+1})
  rwa [← mul_assoc, poisson_size_shift, mul_assoc] at h

/-- A Poisson total count followed by a binomial labeling splits into the
product of two Poisson masses, including zero intensities. -/
theorem poisson_binomial_split (r t u : ℝ≥0) (htu : t+u=1) (a b : ℕ) :
    (poissonMeasure r).real {a+b} * (((a+b).choose a : ℝ) * (t:ℝ)^a * (u:ℝ)^b) =
      (poissonMeasure (r*t)).real {a} * (poissonMeasure (r*u)).real {b} := by
  simp only [poissonMeasure_real_singleton, NNReal.coe_mul, mul_pow, pow_add]
  have hexp : Real.exp (-((r:ℝ)*t)) * Real.exp (-((r:ℝ)*u)) = Real.exp (-(r:ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    have h : (t:ℝ)+(u:ℝ)=1 := by exact_mod_cast htu
    nlinarith [congrArg ((r:ℝ) * ·) h]
  have hfac : (((a+b).choose a : ℝ) * (a.factorial:ℝ) * (b.factorial:ℝ)) = (a+b).factorial := by
    exact_mod_cast (by simpa only [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b))
  field_simp
  rw [← hfac, ← hexp]
  ring

private theorem rowMixPolynomial_abs_le_one (n : ℕ) (a : ℕ → ℝ) (ha : ∀ k, |a k| ≤ 1) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) : |(rowMixPolynomial n a).eval t| ≤ 1 := by
  induction n generalizing a with
  | zero => simpa [rowMixPolynomial_eval] using ha 0
  | succ n ih =>
    rw [rowMixPolynomial_eval_succ]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    have h1 := mul_le_mul_of_nonneg_left (ih a ha) (sub_nonneg.mpr ht.2)
    have h2 := mul_le_mul_of_nonneg_left (ih (fun k => a (k+1)) (fun k => ha (k+1))) ht.1
    linarith

/-- Integrating the signed add-one cost over the mixture parameter gives the
difference of the two pure endpoints at a Poisson number of rows. -/
theorem poisson_integral_hybrid_increment (r : ℝ≥0) (d : ℕ) :
    (∑' n : ℕ, (poissonMeasure r).real {n} * (hybridProb d n n - hybridProb d n 0)) =
      (r : ℝ) * ∫ t in (0:ℝ)..1, ∑' n : ℕ, (poissonMeasure r).real {n} *
        (rowMixPolynomial n (fun k => hybridProb d (n+1) (k+1) - hybridProb d (n+1) k)).eval t := by
  let p (n : ℕ) := (poissonMeasure r).real {n}
  let a (n k : ℕ) := hybridProb d n k
  let D (n : ℕ) := rowMixPolynomial n (fun k => a (n+1) (k+1) - a (n+1) k)
  let F (n : ℕ) (t : ℝ) := p n * (D n).eval t
  have hprob (n k : ℕ) : 0 ≤ a n k ∧ a n k ≤ 1 := by
    change 0 ≤ (noiseLaw d n).real _ ∧ (noiseLaw d n).real _ ≤ 1
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hp : HasSum p 1 := by
    simpa only [p, poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r
  have hp0 (n : ℕ) : 0 ≤ p n := measureReal_nonneg
  have hb (n : ℕ) (t : ℝ) (ht : t ∈ Set.uIoc (0:ℝ) 1) : ‖F n t‖ ≤ p n := by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have h : |(D n).eval t| ≤ 1 := by
      apply rowMixPolynomial_abs_le_one _ _ _ ⟨ht.1.le, ht.2⟩
      intro k
      exact abs_le.mpr ⟨by linarith [(hprob (n+1) k).2, (hprob (n+1) (k+1)).1],
        by linarith [(hprob (n+1) k).1, (hprob (n+1) (k+1)).2]⟩
    simpa [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 n)] using
      mul_le_mul_of_nonneg_left h (hp0 n)
  have hI : HasSum (fun n => ∫ t in (0:ℝ)..1, F n t)
      (∫ t in (0:ℝ)..1, ∑' n, F n t) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => p n)
    · intro n
      exact (continuous_const.mul (D n).continuous).aestronglyMeasurable
    · exact fun n => ae_of_all _ (hb n)
    · exact ae_of_all _ fun _ _ => hp.summable
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun t ht => (hp.summable.of_norm_bounded (fun n => hb n t ht)).hasSum
  have hsum : Summable fun n => p n * (a n n - a n 0) := by
    apply hp.summable.of_norm_bounded
    intro n
    have h : |a n n - a n 0| ≤ 1 := abs_le.mpr
      ⟨by linarith [(hprob n 0).2,(hprob n n).1], by linarith [(hprob n 0).1,(hprob n n).2]⟩
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 n)] using mul_le_mul_of_nonneg_left h (hp0 n)
  change (∑' n, p n * (a n n - a n 0)) = (r:ℝ) * ∫ t in (0:ℝ)..1, ∑' n, F n t
  rw [hsum.tsum_eq_zero_add, sub_self, mul_zero, zero_add, ← hI.tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have h := integral_rowMix_increments n (fun k => a (n+1) (k+1) - a (n+1) k)
  rw [Finset.sum_range_sub] at h
  rw [show (∫ t in (0:ℝ)..1, (n+1:ℝ) * (D n).eval t) =
      (n+1:ℝ) * ∫ t in (0:ℝ)..1, (D n).eval t from intervalIntegral.integral_const_mul ..] at h
  change p (n+1) * (a (n+1) (n+1) - a (n+1) 0) =
    (r:ℝ) * ∫ t in (0:ℝ)..1, p n * (D n).eval t
  rw [intervalIntegral.integral_const_mul, ← h, ← mul_assoc, poisson_size_shift r n, mul_assoc]

/-- Both averages in the add-one identity integrate over a genuine Poisson law. -/
theorem poissonized_hybrid_comparison (r : ℝ≥0) (d : ℕ) :
    (∫ n, (hybridProb d n n - oneLegProb d n) ∂poissonMeasure r) =
      (r : ℝ) * ∫ t in (0:ℝ)..1, ∫ n, (rowMixPolynomial n
        (fun k => hybridProb d (n+1) (k+1) - hybridProb d (n+1) k)).eval t ∂poissonMeasure r := by
  simp_rw [integral_poissonMeasure, smul_eq_mul, ← poissonMeasure_real_singleton,
    ← hybridProb_zero]
  exact poisson_integral_hybrid_increment r d

/-- Replacing the true common-level endpoint by the actual fitting probability
costs at most the probability of sampling fewer than `d` rows. -/
theorem poissonized_actual_comparison_error (r : ℝ≥0) {d : ℕ} (hd : 0 < d) :
    |(∫ n, (actualProb d n - oneLegProb d n) ∂poissonMeasure r) -
      (r : ℝ) * ∫ t in (0:ℝ)..1, ∫ n, (rowMixPolynomial n
        (fun k => hybridProb d (n+1) (k+1) - hybridProb d (n+1) k)).eval t ∂poissonMeasure r| ≤
      (poissonMeasure r).real (Set.Iio d) := by
  let μ := poissonMeasure r
  let A (n : ℕ) := actualProb d n
  let H (n : ℕ) := hybridProb d n n
  let J (n : ℕ) := oneLegProb d n
  have ha (n : ℕ) : A n ∈ Set.Icc (0:ℝ) 1 := by
    rw [show A n = (fitProb d n).toReal from rfl, fitProb_eq_std hd]
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hh (n : ℕ) : H n ∈ Set.Icc (0:ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hj (n : ℕ) : J n ∈ Set.Icc (0:ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hint (f : ℕ → ℝ) (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1) : Integrable f μ :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ (fun n =>
      by simpa only [Real.norm_eq_abs, abs_of_nonneg (hf n).1] using (hf n).2))
  rw [← poissonized_hybrid_comparison]
  change |(∫ n, A n - J n ∂μ) - ∫ n, H n - J n ∂μ| ≤ _
  rw [integral_sub (hint A ha) (hint J hj), integral_sub (hint H hh) (hint J hj),
    sub_sub_sub_cancel_right, ← integral_sub (hint A ha) (hint H hh)]
  apply abs_integral_le_integral_abs.trans
  rw [← integral_indicator_one (MeasurableSet.of_discrete (s := Set.Iio d))]
  apply integral_mono ((hint A ha).sub (hint H hh)).abs
    (integrable_const (1:ℝ) |>.indicator (MeasurableSet.of_discrete (s := Set.Iio d)))
  intro n
  change |A n - H n| ≤ _
  by_cases hn : n < d
  · simp only [Set.indicator_of_mem (Set.mem_Iio.mpr hn)]
    exact abs_le.mpr ⟨by linarith [(ha n).1, (hh n).2], by linarith [(ha n).2, (hh n).1]⟩
  · rw [Set.indicator_of_notMem hn, show H n = A n from hybridProb_all hd (le_of_not_gt hn)]
    simp

end Poisson

/-! ## Radial weights in the angular interpolation -/

/-- Expectation over two independent squared Gaussian radii. -/
def radiusPairMean (p q : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ g, ∫ h, f (radiusSq g) (radiusSq h) ∂standardPointLaw q ∂standardPointLaw p

private theorem radiusPairMean_sizeBias_left {p : ℕ} (hp : 0 < p) (q : ℕ) (f : ℝ → ℝ → ℝ) :
    radiusPairMean p q (fun r s => r * f r s) = p * radiusPairMean (p + 2) q f := by
  unfold radiusPairMean
  simp_rw [integral_const_mul]
  exact standardPoint_sizeBias hp (fun r => ∫ h, f r (radiusSq h) ∂standardPointLaw q)

private theorem radiusPairMean_sizeBias_right (p : ℕ) {q : ℕ} (hq : 0 < q) (f : ℝ → ℝ → ℝ) :
    radiusPairMean p q (fun r s => s * f r s) = q * radiusPairMean p (q + 2) f := by
  unfold radiusPairMean
  simp_rw [standardPoint_sizeBias hq (f _)]
  rw [integral_const_mul]

/-- Radial part of the signed Hessian interpolation. After conditioning on the angular
variables, `P` is the contraction of the Hessian with the tangent projection and `T`
is its trace. The two dimension shifts are exact for every pair of test functions. -/
theorem radial_interpolation_weights {d : ℕ} (hd : 0 < d) (P T : ℝ → ℝ → ℝ) :
    radiusPairMean d d (fun r s => r ^ 2 * P r s) / (2 * d) -
        radiusPairMean d d (fun r s => (r * s) * T r s) / (d : ℝ) ^ 2 =
      ((d : ℝ) + 2) / 2 * radiusPairMean (d + 4) d P -
        radiusPairMean (d + 2) (d + 2) T := by
  simp only [sq, mul_assoc]
  rw [radiusPairMean_sizeBias_left hd d (fun r s => r * P r s),
    radiusPairMean_sizeBias_left (by omega : 0 < d + 2) d P,
    radiusPairMean_sizeBias_left hd d (fun r s => s * T r s),
    radiusPairMean_sizeBias_right (d + 2) hd T]
  push_cast
  have h : (d : ℝ) ≠ 0 := by positivity
  field_simp [h]

private lemma integral_radiusSq_sum (a b : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    (∫ g, ∫ h, f (radiusSq g + radiusSq h) ∂standardPointLaw b ∂standardPointLaw a) =
      ∫ x, f (radiusSq x) ∂standardPointLaw (a + b) := by
  let e := finSumFinEquiv (m := a) (n := b)
  let join := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ)).symm
  let reorder := MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) => ℝ) e
  let F (p : (Fin a → ℝ) × (Fin b → ℝ)) := f (radiusSq p.1 + radiusSq p.2)
  obtain ⟨C, hC⟩ := hb
  have hi : Integrable F ((standardPointLaw a).prod (standardPointLaw b)) := by
    apply Integrable.of_bound (C := C)
    · dsimp [F, radiusSq]
      apply Measurable.aestronglyMeasurable
      apply hf.comp
      fun_prop
    · exact ae_of_all _ (fun p => hC _)
  have hp := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin a ⊕ Fin b => ProbabilityTheory.gaussianReal 0 1)
  have hq := measurePreserving_piCongrLeft (fun _ : Fin (a + b) => ProbabilityTheory.gaussianReal 0 1) e
  have hs (p : (Fin a → ℝ) × (Fin b → ℝ)) :
      radiusSq (reorder (join p)) = radiusSq p.1 + radiusSq p.2 := by
    unfold radiusSq
    rw [← e.sum_comp (fun j => reorder (join p) j ^ 2), Fintype.sum_sum_type]
    simp only [reorder, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  rw [← integral_prod F hi]
  change _ = ∫ x, f (radiusSq x) ∂Measure.pi (fun _ : Fin (a + b) => ProbabilityTheory.gaussianReal 0 1)
  rw [← hq.integral_comp' (fun x => f (radiusSq x)), ← hp.integral_comp']
  exact integral_congr_ae (ae_of_all _ (fun p => congrArg f (hs p).symm))

/-- Moving two Gaussian coordinates from one radius to the other preserves
the expectation of any bounded measurable test of their sum. -/
theorem radiusPairMean_transfer_sum (p q : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    radiusPairMean (p + 2) q (fun r s => f (r + s)) =
      radiusPairMean p (q + 2) (fun r s => f (r + s)) := by
  unfold radiusPairMean
  rw [integral_radiusSq_sum _ _ f hf hb, integral_radiusSq_sum _ _ f hf hb]
  exact congrArg (fun n => ∫ x, f (radiusSq x) ∂standardPointLaw n) (by omega)

/-- The difference between adding two degrees of freedom to the first radius or
to the second is an integral against the difference of their normalized radii.
Both terms now use the same Gaussian product law. -/
theorem radiusPairMean_transfer_eq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (T : ℝ → ℝ → ℝ)
    (hT : MemLp (fun z : (Fin p → ℝ) × (Fin q → ℝ) => T (radiusSq z.1) (radiusSq z.2)) 2
      ((standardPointLaw p).prod (standardPointLaw q))) :
    radiusPairMean (p + 2) q T - radiusPairMean p (q + 2) T =
      ∫ z, (radiusSq z.1 / p - radiusSq z.2 / q) * T (radiusSq z.1) (radiusSq z.2)
        ∂(standardPointLaw p).prod (standardPointLaw q) := by
  let μ := (standardPointLaw p).prod (standardPointLaw q)
  let U (z : (Fin p → ℝ) × (Fin q → ℝ)) := T (radiusSq z.1) (radiusSq z.2)
  have hr {n : ℕ} (hn : 0 < n) : MemLp (@radiusSq n) 2 (standardPointLaw n) :=
    (memLp_two_iff_integrable_sq (by apply Measurable.aestronglyMeasurable; fun_prop [radiusSq])).2 (integrable_standardPoint_radius_sq hn)
  have hL : Integrable (fun z => radiusSq z.1 * U z) μ :=
    ((hr hp).comp_fst (standardPointLaw q)).integrable_mul hT
  have hR : Integrable (fun z => radiusSq z.2 * U z) μ :=
    ((hr hq).comp_snd (standardPointLaw p)).integrable_mul hT
  have eL : (∫ z, radiusSq z.1 * U z ∂μ) = p * radiusPairMean (p + 2) q T :=
    (integral_prod _ hL).trans (radiusPairMean_sizeBias_left hp q T)
  have eR : (∫ z, radiusSq z.2 * U z ∂μ) = q * radiusPairMean p (q + 2) T :=
    (integral_prod _ hR).trans (radiusPairMean_sizeBias_right p hq T)
  have he (z : (Fin p → ℝ) × (Fin q → ℝ)) :
      (radiusSq z.1 / p - radiusSq z.2 / q) * U z =
      (p : ℝ)⁻¹ * (radiusSq z.1 * U z) - (q : ℝ)⁻¹ * (radiusSq z.2 * U z) := by ring
  change _ = ∫ z, _ * U z ∂μ
  simp_rw [he]
  rw [integral_sub (hL.const_mul _) (hR.const_mul _), integral_const_mul, integral_const_mul,
    eL, eR]
  field_simp

/-- The mean square of the difference of two independent normalized squared radii. -/
theorem radial_score_second_moment {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    let μ := (standardPointLaw p).prod (standardPointLaw q)
    let S := fun z : (Fin p → ℝ) × (Fin q → ℝ) => radiusSq z.1 / p - radiusSq z.2 / q
    Integrable (fun z => (S z) ^ 2) μ ∧ (∫ z, (S z) ^ 2 ∂μ) = 2 / p + 2 / q := by
  let f {n : ℕ} (g : Fin n → ℝ) := radiusSq g / n
  have hfi {n : ℕ} (hn : 0 < n) : Integrable (@f n) (standardPointLaw n) := by
    have hi : Integrable (fun g => radiusSq g) (standardPointLaw n) := by
      simpa using integrable_standardPoint_radius_pow hn 1
    exact hi.div_const _
  have hf {n : ℕ} (hn : 0 < n) : (∫ g, f g ∂standardPointLaw n) = 1 := by
    simp only [f, div_eq_mul_inv, integral_mul_const]
    have hm : (∫ g, radiusSq g ∂standardPointLaw n) = (n : ℝ) := by
      simpa using standardPoint_radius_pow hn 1
    rw [hm, mul_inv_cancel₀ (by positivity)]
  have hfi2 {n : ℕ} (hn : 0 < n) : Integrable (fun g => (f g) ^ 2) (standardPointLaw n) := by
    simpa only [f, div_pow] using (integrable_standardPoint_radius_sq hn).div_const ((n : ℝ) ^ 2)
  have hf2 {n : ℕ} (hn : 0 < n) : (∫ g, (f g) ^ 2 ∂standardPointLaw n) = 1 + 2 / n := by
    simp only [f, div_pow]
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, standardPoint_radius_sq hn]
    field_simp [show (n : ℝ) ≠ 0 by positivity]
  let μ := (standardPointLaw p).prod (standardPointLaw q)
  let X (z : (Fin p → ℝ) × (Fin q → ℝ)) := f z.1 ^ 2
  let Y (z : (Fin p → ℝ) × (Fin q → ℝ)) := f z.2 ^ 2
  let XY (z : (Fin p → ℝ) × (Fin q → ℝ)) := f z.1 * f z.2
  have hX : Integrable X μ := (hfi2 hp).comp_fst _
  have hY : Integrable Y μ := (hfi2 hq).comp_snd _
  have hXY : Integrable XY μ := (hfi hp).mul_prod (hfi hq)
  have hXval : (∫ z, X z ∂μ) = 1 + 2 / p := by
    dsimp only [X, μ]
    rw [integral_fun_fst (fun g : Fin p → ℝ => f g ^ 2), probReal_univ, one_smul, hf2 hp]
  have hYval : (∫ z, Y z ∂μ) = 1 + 2 / q := by
    dsimp only [Y, μ]
    rw [integral_fun_snd (fun g : Fin q → ℝ => f g ^ 2), probReal_univ, one_smul, hf2 hq]
  have hXYval : (∫ z, XY z ∂μ) = 1 := by
    dsimp only [XY, μ]
    rw [integral_prod_mul (@f p) (@f q), hf hp, hf hq, one_mul]
  dsimp only
  have sq_diff (a b : ℝ) : (a - b) ^ 2 = (a ^ 2 + b ^ 2) - 2 * (a * b) := by ring
  have hs (z : (Fin p → ℝ) × (Fin q → ℝ)) :
      (radiusSq z.1 / p - radiusSq z.2 / q) ^ 2 = (X z + Y z) - 2 * XY z := sq_diff _ _
  simp_rw [hs]
  refine ⟨(hX.add hY).sub (hXY.const_mul 2), ?_⟩
  have hsum : Integrable (fun z => X z + Y z) μ := hX.add hY
  rw [integral_sub hsum (hXY.const_mul 2), integral_add hX hY, integral_const_mul,
    hXval, hYval, hXYval]
  ring

/-- The transfer of two degrees of freedom has an explicit bound on square-integrable
tests. For the trace term in the interpolation, use `p = d + 2` and `q = d`. -/
theorem radiusPairMean_transfer_bound {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (T : ℝ → ℝ → ℝ)
    (hT : MemLp (fun z : (Fin p → ℝ) × (Fin q → ℝ) => T (radiusSq z.1) (radiusSq z.2)) 2
      ((standardPointLaw p).prod (standardPointLaw q))) :
    |radiusPairMean (p + 2) q T - radiusPairMean p (q + 2) T| ≤
      Real.sqrt (2 / (p : ℝ) + 2 / q) * Real.sqrt (radiusPairMean p q (fun r s => T r s ^ 2)) := by
  let μ := (standardPointLaw p).prod (standardPointLaw q)
  let S (z : (Fin p → ℝ) × (Fin q → ℝ)) := radiusSq z.1 / p - radiusSq z.2 / q
  let U (z : (Fin p → ℝ) × (Fin q → ℝ)) := T (radiusSq z.1) (radiusSq z.2)
  obtain ⟨hSi, hSv⟩ := radial_score_second_moment hp hq
  have hm : Measurable S := by
    dsimp [S]
    fun_prop [radiusSq]
  have hS : MemLp S 2 μ := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hSi
  have hU : MemLp U 2 μ := hT
  rw [radiusPairMean_transfer_eq hp hq T hT]
  change |∫ z, S z * U z ∂μ| ≤ _
  calc
    _ ≤ ∫ z, ‖S z‖ * ‖U z‖ ∂μ := by
      simpa only [← Real.norm_eq_abs, norm_mul] using norm_integral_le_integral_norm
        (μ := μ) (fun z => S z * U z)
    _ ≤ Real.sqrt (∫ z, S z ^ 2 ∂μ) * Real.sqrt (∫ z, U z ^ 2 ∂μ) := by
      have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
        (f := S) (g := U) (by simpa using hS) (by simpa using hU)
      simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Real.sqrt_eq_rpow] using h
    _ = _ := by rw [show (∫ z, S z ^ 2 ∂μ) = _ from hSv, integral_prod _ hU.integrable_sq]; rfl

end EllipsoidFitting.CriticalCLT
