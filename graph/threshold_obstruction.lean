import proof.mixed_seed
import graph.small_coefficient_word_budget
import graph.semicircle.window

/-! # Obstructions in the absolute coefficient estimates

A single proper seed tree attains a quadratic exponential cost in the uniform
absolute-word estimate. The horizon majorant for the calibrated construction
also incurs a quadratic exponential at its prescribed coefficient and vertex
budgets. Both conclusions concern the estimates before graph evaluations and
their Wick weights are summed.
-/

open Filter Topology Asymptotics
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph
open Quantitative ProperRecursion NonnegativeMoments NormalizedCoefficients

/-- At every aspect in the designated interval, a single normalized proper
tree forces an exponential overhead in the square of the word length. Here
the word length is `48n` and the vertex count is `6n+1`. -/
theorem exists_normalized_leaf_word_cost {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 3/4)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : DerivationTree →₀ ℝ, Separated f ∧ leadingVariance γ f = 1 ∧
      (∀ t ∈ f.support, Cactus.Proper t ∧ (Cactus.encode t).toShape.vertexCount = 6*n+1) ∧
      (max 1 (finiteCoefficientL1 f))^(3*(6*n+1)) * (4/3 : ℝ)^(24*n^2) ≤
        ∑ ts : Fin (48*n) → f.support, ∏ i, |f (ts i).val| := by
  let l := 2*n-1
  let t : DerivationTree := .node l []
  let a : ℝ := γ⁻¹^n
  let f : DerivationTree →₀ ℝ := Finsupp.single t a
  have hl : l+1 = 2*n := by dsimp only [l]; omega
  have hi : 4/3 ≤ γ⁻¹ := by rw [le_inv_comm₀ (by norm_num) hγ]; norm_num; exact hγ'
  have ha : 1 ≤ a := one_le_pow₀ (by linarith only [hi] : 1 ≤ γ⁻¹)
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hs : f.support = {t} := Finsupp.support_single _ ha0.ne'
  have hv : leadingVariance γ f = 1 := by
    unfold leadingVariance
    rw [hs]
    simp only [Finset.sum_singleton, f, Finsupp.single_eq_same, t, RemainingScaffold.scaffold_seed_self_covariance, hl, a, inv_pow]
    rw [show 2*n = n+n by omega, pow_add]
    field_simp [hγ.ne']
  have hL : finiteCoefficientL1 f = a := (finiteCoefficientL1_single t a).trans (abs_of_pos ha0)
  refine ⟨f, ?_, hv, ?_, ?_⟩
  · intro s hs' u hu _
    rw [hs, Finset.mem_singleton] at hs' hu
    exact hs'.trans hu.symm
  · intro s hs'
    rw [hs, Finset.mem_singleton] at hs'
    subst s
    refine ⟨.leaf l, ?_⟩
    rw [Cactus.encode_vertexCount]
    simp only [t, DerivationTree.cost_node, List.map_nil, List.sum_nil, add_zero]
    omega
  · rw [sum_word_abs_coefficients_eq_l1_pow, hL, max_eq_right ha]
    have hpow : (4/3 : ℝ)^(24*n^2) ≤ a^(24*n) := by
      rw [show 24*n^2 = n*(24*n) by ring, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hi n) _
    refine (mul_le_mul_of_nonneg_left hpow (pow_nonneg ha0.le _)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ ha (by omega)

/-- A dimension power can absorb the excess absolute word mass only up to
square-root logarithmic arity. The test family fits the actual separation,
variance, coefficient and support conditions of the uniform word estimate. -/
theorem degree_cost_of_uniform_absolute_words {γ p : ℝ} (hγ : 0 < γ)
    (hγ' : γ ≤ 3/4) {d n : ℕ} (hd : 0 < d) (hn : 1 ≤ n)
    (hbudget : ∀ f : DerivationTree →₀ ℝ, Separated f → leadingVariance γ f = 1 →
      (∀ t ∈ f.support, Cactus.Proper t ∧ (Cactus.encode t).toShape.vertexCount ≤ 6*n+1) →
      (∑ ts : Fin (48*n) → f.support, ∏ i, |f (ts i).val|) ≤
        (max 1 (finiteCoefficientL1 f))^(3*(6*n+1)) * (d : ℝ)^p) :
    24 * (n : ℝ)^2 * Real.log (4/3) ≤ p * Real.log d := by
  obtain ⟨f, hsep, hv, hsize, hword⟩ := exists_normalized_leaf_word_cost hγ hγ' n hn
  have hu := hbudget f hsep hv (fun t ht => ⟨(hsize t ht).1, (hsize t ht).2.le⟩)
  have hm : 0 < (max 1 (finiteCoefficientL1 f))^(3*(6*n+1)) := by positivity
  have h := (le_of_mul_le_mul_left (hword.trans hu) hm)
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_rpow (by exact_mod_cast hd : 0 < (d : ℝ))] at hh
  exact_mod_cast hh

/-- The specific coefficient budget passed to the horizon estimate has a
quadratic exponential lower bound at every cutoff size. -/
theorem horizon_coefficientMomentFactor_lower {q : ℝ} (hq : 1 ≤ q) (S : ℕ) :
    Real.exp (765 * (S : ℝ)^2) ≤
      coefficientMomentFactor (2*Real.exp (85*(S+1 : ℝ))) q (3*S+1) := by
  have hbase : Real.exp (85*(S+1 : ℝ)) ≤ 3*(2*Real.exp (85*(S+1 : ℝ))) := by
    linarith only [Real.exp_pos (85*(S+1 : ℝ))]
  have hv : (1 : ℝ) ≤ ((3*S+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3*S+1)
  have hqv : 1 ≤ q*((3*S+1 : ℕ) : ℝ) := one_le_mul_of_one_le_of_one_le hq hv
  calc
    _ ≤ Real.exp ((3*(3*S+1 : ℕ) : ℕ) * (85*(S+1 : ℝ))) := by
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) S]
    _ = Real.exp (85*(S+1 : ℝ))^(3*(3*S+1)) := Real.exp_nat_mul _ _
    _ ≤ (3*(2*Real.exp (85*(S+1 : ℝ))))^(3*(3*S+1)) :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hbase _
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hqv)

/-- Even requiring the unweighted horizon majorant to be at most one puts
a fixed upper bound on `K²/log d` for each fixed positive cutoff prefactor. -/
theorem degree_cost_of_horizon_majorant {d K : ℕ} {C q : ℝ} (hd : 0 < d)
    (hC : 0 ≤ C) (hq : 1 ≤ q)
    (hsmall : (d : ℝ)^(-(1/2 : ℝ)) * coefficientMomentFactor
      (2*Real.exp (85*(localizedSizeCutoff C K+1 : ℝ))) q (3*localizedSizeCutoff C K+1) ≤ 1) :
    1530 * (C * K)^2 ≤ Real.log (d : ℝ) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hl := (localizedSizeCutoff_bounds hC K).1
  have hpow := pow_le_pow_left₀ (mul_nonneg hC (Nat.cast_nonneg K)) hl 2
  have h := (mul_le_mul_of_nonneg_left (horizon_coefficientMomentFactor_lower hq _)
    (Real.rpow_nonneg hd'.le (-(1/2:ℝ)))).trans hsmall
  rw [Real.rpow_def_of_pos hd', ← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp] at h
  rw [Real.exp_zero] at h
  linarith only [hpow, h]

/-- A fixed inverse-cubic degree loss gives an explicit relative slack floor
for every degree schedule certified by the present semicircle window. -/
theorem SemicircleWindow.slack_lower_bound (W : SemicircleWindow) (D : ℕ → ℕ)
    (hD : ∀ᶠ d in atTop, D d ≤ W.cap d) {c : ℝ} (hc : 0 ≤ c) (δ : ℕ → ℝ)
    (hgap : ∀ᶠ d in atTop, c / ((D d : ℝ)+1)^3 ≤ δ d) :
    ∀ᶠ d : ℕ in atTop, c / (Real.log d)^(3/2 : ℝ) ≤ δ d := by
  filter_upwards [W.eventual_cost (by norm_num : (1 : ℝ) ≤ 2000000000), hD, hgap,
    tendsto_log_dimension.eventually_gt_atTop 0] with d hw hd hg hlog
  have hcap : (W.cap d : ℝ)+1 ≤ Real.sqrt (Real.log d) := by
    apply (Real.le_sqrt (by positivity) hlog.le).mpr
    simpa only [one_mul] using hw
  have hden := pow_le_pow_left₀ (by positivity : 0 ≤ (D d : ℝ)+1)
    ((add_le_add_left (Nat.cast_le.mpr hd : (D d : ℝ) ≤ W.cap d) 1).trans hcap) 3
  have hp : (Real.log (d : ℝ))^(3/2 : ℝ) = (Real.sqrt (Real.log d))^3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_ofNat, ← Real.rpow_mul hlog.le]
    norm_num
  rw [hp]
  exact (div_le_div_of_nonneg_left hc (by positivity) hden).trans hg

/-- Under a positive inverse-cubic degree loss the relative slack cannot be
little-o of the three-halves scale. -/
theorem SemicircleWindow.slack_not_isLittleO (W : SemicircleWindow) (D : ℕ → ℕ)
    (hD : ∀ᶠ d in atTop, D d ≤ W.cap d) {c : ℝ} (hc : 0 < c) (δ : ℕ → ℝ)
    (hgap : ∀ᶠ d in atTop, c / ((D d : ℝ)+1)^3 ≤ δ d) :
    ¬ δ =o[atTop] (fun d : ℕ => 1 / (Real.log d)^(3/2 : ℝ)) := by
  intro h
  have contra := (W.slack_lower_bound D hD hc.le δ hgap).and
    ((h.def (half_pos hc)).and (tendsto_log_dimension.eventually_gt_atTop 0))
  obtain ⟨d, hl, hs, hlog⟩ := contra.exists
  have hp : 0 < (Real.log (d : ℝ))^(3/2 : ℝ) := Real.rpow_pos_of_pos hlog _
  have hd0 : 0 ≤ δ d := (div_nonneg hc.le hp.le).trans hl
  simp only [Real.norm_of_nonneg hd0, Real.norm_of_nonneg (div_nonneg zero_le_one hp.le)] at hs
  have ht := hl.trans hs
  rw [← mul_div_assoc, mul_one] at ht
  exact (not_lt_of_ge ((div_le_div_iff_of_pos_right hp).mp ht)) (half_lt_self hc)

end EllipsoidFitting.Graph
