import graph.size_witness
import graph.very_long_seed_tail
import graph.variance.seminorm
import quantitative.polynomial
import graph.actual.local_middle_support
import graph.polynomial.spectral_escape
import graph.horizontal.source_small_failure
import graph.norm.correction
import graph.centered.semicircle_trace_copies

/-!
# Random collision mean

This module collects the following parts, each in its own section:

- `boundary`: Small Gaussian graph evaluations from their exact second moment
- `path_tail`: Truncating signed vertical paths at logarithmic depth
- `random_collision`: A fourth-moment test for the two random collision sectors
- `random_collision_mean`: Exact centering of the random collision sectors
-/

/-! ## `boundary` -/

section

/-! # Small Gaussian graph evaluations from their exact second moment

A sufficiently small leading variance pays for the dimension factor in the
trace of the square. The estimate applies at arbitrary degree and size.
-/

open MeasureTheory Matrix
namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative

/-- Markov's inequality for the actual signed matrix, with its finite Gaussian
second moment bounded by the sum of squared graph-class coefficients. -/
theorem evaluate_failure_le_second_moment {d m : ℕ} (f : DerivationTree →₀ ℝ)
    {γ r : ℝ} (hd : 0 < d) (hratio : (m : ℝ) / (d : ℝ)^2 ≤ γ/2) (hr : 0 < r) :
    gaussianSample d m {v | ¬ QFBound (evaluate v f) r} ≤
      ENNReal.ofReal ((d : ℝ) * leadingVariance γ f / r^2) := by
  let μ := gaussianSample d m
  let E := {v : Fin m → Fin d → ℝ | r^2 ≤ (evaluate v f ^ 2).trace}
  have hsub : {v | ¬ QFBound (evaluate v f) r} ⊆ E := fun v hv =>
    (pow_lt_trace_of_not_QFBound (q := 1) (evaluate_isSymm f v) hr.le (by decide) hv).le
  have hnonneg : ∀ v : Fin m → Fin d → ℝ, 0 ≤ (evaluate v f ^ 2).trace :=
    fun v => trace_pow_two_mul_nonneg (evaluate_isSymm f v) 1
  have hmark : r^2 * μ.real E ≤ ∫ v, (evaluate v f ^ 2).trace ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hnonneg)
      (evaluate_trace_pow_integrable f 2) _
  calc
    _ ≤ μ E := measure_mono hsub
    _ = ENNReal.ofReal (μ.real E) := (ofReal_measureReal (measure_ne_top μ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((le_div_iff₀ (sq_pos_of_pos hr)).mpr
      ((mul_comm _ _).le.trans (hmark.trans (evaluate_second_trace_moment_le f d m hd hratio))))

/-- At a degree with `d ≤ K^300`, variance `K^-616` gives radius `K^-8`
with failure probability at most `1/d`. -/
theorem evaluate_failure_le_inverse_dimension {d m K : ℕ} (f : DerivationTree →₀ ℝ)
    {γ : ℝ} (hd : 0 < d) (hK : 0 < K) (hdK : (d : ℝ) ≤ (K : ℝ)^300)
    (hratio : (m : ℝ) / (d : ℝ)^2 ≤ γ/2)
    (hvar : leadingVariance γ f ≤ (K : ℝ)^(-(616 : ℝ))) :
    gaussianSample d m {v | ¬ QFBound (evaluate v f) ((K : ℝ)^(-(8 : ℝ)))} ≤
      ENNReal.ofReal (1/(d : ℝ)) := by
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd
  refine (evaluate_failure_le_second_moment f hd hratio (Real.rpow_pos_of_pos hk _)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvar hdp.le) (sq_nonneg _))
  rw [Real.rpow_neg hk.le, Real.rpow_neg hk.le, Real.rpow_ofNat, Real.rpow_ofNat,
    inv_pow, div_inv_eq_mul, ← pow_mul]
  norm_num1
  rw [show (K : ℝ)^616 = (K : ℝ)^600 * (K : ℝ)^16 by rw [← pow_add]]
  have hs : (d : ℝ)^2 ≤ (K : ℝ)^600 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ hdp.le hdK 2
  field_simp
  exact hs

end EllipsoidFitting.Graph.ProperRecursion

end

/-! ## `path_tail` -/

section

/-! # Truncating signed vertical paths at logarithmic depth

For a proper child expansion of ordered mass at most one, the root paths
beyond `48 log d` have polynomially small operator norm. Their length, arity
and child size may grow independently of the dimension.
-/

open MeasureTheory Matrix Filter
open scoped BigOperators ENNReal Classical

namespace EllipsoidFitting.Graph.PolynomialPathTail
open Quantitative ProperRecursion VerticalRawEvaluation VerticalTailVariance

private theorem long_geometric {d L : ℕ} (hd : 0 < d)
    (hL : 48 * Real.log (d : ℝ) ≤ L) :
    (7/8 : ℝ)^L ≤ (d : ℝ)⁻¹^6 := by
  have hdp : 0 < (d : ℝ) := by exact_mod_cast hd
  have hl : Real.log (7/8 : ℝ) ≤ -(1/8 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<7/8)]
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<7/8),
    ← Real.rpow_natCast, Real.rpow_def_of_pos (inv_pos.mpr hdp), Real.log_inv]
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg L)]

/-- Weighted signed levels include the seed, every nonlinear mode, and the
endpoint multipliers of the raw Marchenko–Pastur sum. -/
theorem path_tail_failure {d m D L M : ℕ} {γ A : ℝ} (hd : 0 < d)
    (hratio : (m : ℝ)/(d : ℝ)^2 ≤ γ/2) (hγ : 0 ≤ γ) (hu : γ ≤ 3/4)
    (b : ℕ → ℝ) (hb : b 1 = 0) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hmass : orderedMass γ f ≤ 1)
    (hA : 0 < A) (hcoeff : (∑ j : Fin (D+1), b j.val ^ 2) ≤ A^2)
    (c : ℕ → ℝ) (hc : ∀ l ∈ Finset.Ico L (M+1), |c l| ≤ 64)
    (hL : 48 * Real.log (d : ℝ) ≤ L) :
    gaussianSample d m {v | ¬ QFBound
      (∑ l ∈ Finset.Ico L (M+1), c l • (b 0 • seedLevel v l +
        verticalLevel v l (properHorizontalPolynomial b D f))) (512*A*(d : ℝ)⁻¹^2)} ≤
        ENNReal.ofReal ((d : ℝ)⁻¹^2) := by
  let lev := pathLevel b D f
  let s := Finset.Ico L (M+1)
  let g := ∑ l ∈ s, c l • lev l
  have hdp : 0 < (d : ℝ) := by exact_mod_cast hd
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hlevel (l : ℕ) : Real.sqrt (leadingVariance γ (lev l)) ≤ A*(7/8 : ℝ)^l := by
    have hv := (leadingVariance_le _ (pathLevel_support_proper b hb D f hf l) hγ).trans
      (pathLevel_mass_le γ hγ b D f hmass l)
    have hpow : γ^(l+1) ≤ ((7/8 : ℝ)^l)^2 := by
      calc
        _ ≤ γ^l := pow_le_pow_of_le_one hγ (by linarith) (by omega)
        _ ≤ ((7/8 : ℝ)^2)^l := pow_le_pow_left₀ hγ (by linarith) _
        _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg hA.le (by positivity), hv.trans ?_⟩
    rw [mul_pow, mul_comm (A^2)]
    exact mul_le_mul hpow hcoeff (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hvar : Real.sqrt (leadingVariance γ g) ≤ 512*A*((d : ℝ)⁻¹^6) := by
    apply (VarianceSeminorm.leadingVariance_sqrt_weighted_sum_le s hγ c lev).trans
    calc
      _ ≤ ∑ l ∈ s, (64*A)*(7/8 : ℝ)^l := by
        apply Finset.sum_le_sum
        intro l hl
        rw [mul_assoc]
        exact mul_le_mul (hc l hl) (hlevel l) (Real.sqrt_nonneg _) (by norm_num)
      _ = (64*A)*(∑ l ∈ s, (7/8 : ℝ)^l) := (Finset.mul_sum _ _ _).symm
      _ ≤ (64*A)*((7/8 : ℝ)^L/(1-7/8)) := mul_le_mul_of_nonneg_left
        (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)) (by positivity)
      _ = (512*A)*(7/8 : ℝ)^L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (long_geometric hd hL) (by positivity)
  have hvar2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hvar 2
  rw [Real.sq_sqrt (leadingVariance_nonneg hγ g)] at hvar2
  have hp := evaluate_failure_le_second_moment g hd hratio
    (show 0 < 512*A*(d : ℝ)⁻¹^2 by positivity)
  have he (v : Fin m → Fin d → ℝ) : evaluate v g = ∑ l ∈ s,
      c l • (b 0 • seedLevel v l + verticalLevel v l (properHorizontalPolynomial b D f)) := by
    simp only [g, lev, map_sum, map_smul, evaluate_pathLevel v b hb]
  simp_rw [he] at hp
  refine hp.trans (ENNReal.ofReal_le_ofReal ?_)
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ (d : ℝ) * (512*A*((d : ℝ)⁻¹^6))^2 := mul_le_mul_of_nonneg_left hvar2 hdp.le
    _ ≤ _ := by
      have h5 : 1 ≤ (d:ℝ)^5 := one_le_pow₀ hd1
      field_simp
      exact h5

private theorem proper_sub_raw {V : Type*} [AddCommGroup V] [Module ℝ V] {γ : ℝ}
    (hγ : γ ≠ 1) {L M : ℕ} (hlm : L+2 ≤ M) (x : ℕ → V) :
    (∑ l ∈ Finset.range (M+1), x l) -
        ∑ l ∈ Finset.range (L+2+1), rawPathCutMultiplier γ (L+2) l • x l =
      ∑ l ∈ Finset.Ico L (M+1), (1 - rawPathCutMultiplier γ (L+2) l) • x l := by
  have hz (l : ℕ) (hl : L+2 < l) : rawPathCutMultiplier γ (L+2) l = 0 := by
    have hk (k : Kind) : ¬ l+k.deleted ≤ L+2 := by omega
    simp only [rawPathCutMultiplier, ite_eq_right (hk _), Finset.sum_const_zero]
  have hpad : (∑ l ∈ Finset.range (L+2+1), rawPathCutMultiplier γ (L+2) l • x l) =
      ∑ l ∈ Finset.range (M+1), rawPathCutMultiplier γ (L+2) l • x l := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro l _ hl
    rw [hz l (by simp only [Finset.mem_range] at hl; omega), zero_smul]
  rw [hpad, ← Finset.sum_sub_distrib]
  simp_rw [sub_smul, one_smul]
  symm
  apply Finset.sum_subset
  · exact fun l hl => Finset.mem_range.mpr (Finset.mem_Ico.mp hl).2
  · intro l hl hnot
    have h1 := Finset.mem_range.mp hl
    have h2 : l < L := by simp only [Finset.mem_Ico, not_and, not_lt] at hnot; omega
    rw [rawPathCutMultiplier_eq_one γ hγ (by omega), one_smul, sub_self]

/-- The actual proper seed and vertical correction at depth `M` can share one
signed comparison to their raw evaluations at depth `L+2`. Only the lower
depth enters the failure bound. -/
theorem proper_sub_raw_failure {d m D L M : ℕ} {γ A : ℝ} (hd : 0 < d)
    (hratio : (m : ℝ)/(d : ℝ)^2 ≤ γ/2) (hγ : 0 ≤ γ) (hu : γ ≤ 3/4)
    (b : ℕ → ℝ) (hb : b 1 = 0) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) (hmass : orderedMass γ f ≤ 1)
    (hA : 0 < A) (hcoeff : (∑ j : Fin (D+1), b j.val^2) ≤ A^2)
    (hL : 48 * Real.log (d : ℝ) ≤ L) (hlm : L+2 ≤ M) :
    let H := properHorizontalPolynomial b D f
    gaussianSample d m {v | ¬ QFBound
      ((b 0 • verticalSeed v M + properVerticalLift v M H) -
        (b 0 • rawSeedLeading v γ (L+2) + rawVerticalLeading v γ (L+2) H))
        (512*A*(d : ℝ)⁻¹^2)} ≤ ENNReal.ofReal ((d : ℝ)⁻¹^2) := by
  let H := properHorizontalPolynomial b D f
  let c := fun l => 1 - rawPathCutMultiplier γ (L+2) l
  have hc (l : ℕ) : |c l| ≤ 64 := by
    apply (abs_sub _ _).trans
    have hh := VeryLongSeedTail.rawPathCutMultiplier_abs_le hγ hu (L+2) l
    rw [abs_one]
    linarith
  have he (v : Fin m → Fin d → ℝ) :
      (b 0 • verticalSeed v M + properVerticalLift v M H) -
        (b 0 • rawSeedLeading v γ (L+2) + rawVerticalLeading v γ (L+2) H) =
      ∑ l ∈ Finset.Ico L (M+1), c l • (b 0 • seedLevel v l + verticalLevel v l H) := by
    rw [← proper_sub_raw (by linarith : γ ≠ 1) hlm]
    simp only [verticalSeed_eq_sum, properVerticalLift_eq_sum, rawSeedLeading,
      rawVerticalLeading, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_add, Finset.sum_add_distrib, smul_comm (b 0)]
  change gaussianSample d m {v | ¬ QFBound _ _} ≤ _
  change gaussianSample d m {v | ¬ QFBound ((b 0 • verticalSeed v M + properVerticalLift v M H) -
    (b 0 • rawSeedLeading v γ (L+2) + rawVerticalLeading v γ (L+2) H)) _} ≤ _
  simp_rw [he]
  exact path_tail_failure hd hratio hγ hu b hb f hf hmass hA hcoeff c (fun l _ => hc l) hL

/-- The logarithmic comparison cap is eventually between the second-moment
cutoff and the polynomial witness degree. -/
theorem eventually_cap {κ : ℝ} (hκ : 64 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, let T := ⌈κ * Real.log (d : ℝ)⌉₊
      48 * Real.log (d : ℝ) ≤ ((T-2 : ℕ) : ℝ) ∧ 2 ≤ T ∧ T ≤ polynomialDegree d := by
  have ht := (isLittleO_log_rpow_atTop polynomialExponent_pos).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hκp : 0 < κ := by linarith
  filter_upwards [ht.bound (inv_pos.mpr hκp), tendsto_log_dimension.eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℕ)] with d hb hlog hd
  have hlog0 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  change ‖Real.log (d : ℝ)‖ ≤ κ⁻¹ * ‖(d : ℝ)^polynomialExponent‖ at hb
  rw [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hb
  change 1 ≤ Real.log (d : ℝ) at hlog
  let T := ⌈κ * Real.log (d : ℝ)⌉₊
  have hT : κ * Real.log (d : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
  have hl : 64 * Real.log (d : ℝ) ≤ (T : ℝ) :=
    (mul_le_mul_of_nonneg_right hκ hlog0).trans hT
  have h2 : 2 ≤ T := by exact_mod_cast (show (2 : ℝ) ≤ T by linarith)
  refine ⟨?_, h2, Nat.ceil_mono ?_⟩
  · change _ ≤ ((T-2 : ℕ) : ℝ)
    rw [Nat.cast_sub h2]
    norm_num
    linarith
  · have hx := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) d) polynomialExponent
    have hc : (polynomialDegreeScale : ℝ) = 1024 := by norm_num [polynomialDegreeScale]
    rw [hc]
    have := (le_inv_mul_iff₀ hκp).mp hb
    linarith

private theorem eventually_radius_le {A : ℝ} (hA : 0 < A) :
    ∀ᶠ d : ℕ in atTop, 512*A*(d : ℝ)⁻¹^2 ≤ inverseDegreeEighth polynomialDegree d := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), polynomialDegree.tendsto_degree.eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (512*2048^8*A)] with d hd hk hda
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := zero_lt_one.trans_le hdR
  have hkR : (0 : ℝ) < polynomialDegree d := by exact_mod_cast hk
  have h8 : (polynomialDegree d : ℝ)^8 ≤ 2048^8*(d : ℝ) := by
    calc
      _ ≤ (2048*(d : ℝ)^polynomialExponent)^8 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (polynomialDegree.bounds hd).2 _
      _ = 2048^8*(d : ℝ)^((8 : ℝ)*polynomialExponent) := by
        rw [mul_pow, ← Real.rpow_ofNat ((d:ℝ)^polynomialExponent), ← Real.rpow_mul hdpos.le]
        rw [mul_comm polynomialExponent]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hdR eight_exponent_le_one).trans_eq
          (Real.rpow_one _)) (by norm_num)
  change _ ≤ (polynomialDegree d : ℝ)^(-(8 : ℝ))
  rw [Real.rpow_neg hkR.le, Real.rpow_ofNat, ← one_div ((polynomialDegree d : ℝ)^8)]
  apply (le_div_iff₀ (pow_pos hkR _)).mpr
  calc
    _ ≤ 512*A*(d : ℝ)⁻¹^2 * (2048^8*(d : ℝ)) := mul_le_mul_of_nonneg_left h8 (by positivity)
    _ = 512*2048^8*A / (d:ℝ) := by field_simp
    _ ≤ 1 := (div_le_one hdpos).mpr hda

/-- At polynomial witness degree the signed cap difference fits the witness
margin, with failure at most the reciprocal square of the dimension. -/
theorem polynomial_cap_failure {κ A : ℝ} (hκ : 64 ≤ κ) (hA : 0 < A) :
    ∀ᶠ d : ℕ in atTop, ∀ {m D : ℕ} {γ : ℝ},
      (m : ℝ)/(d : ℝ)^2 ≤ γ/2 → 0 ≤ γ → γ ≤ 3/4 →
      ∀ (b : ℕ → ℝ), b 1 = 0 → ∀ f : DerivationTree →₀ ℝ,
      (∀ t ∈ f.support, Cactus.Proper t) → orderedMass γ f ≤ 1 →
      (∑ j : Fin (D+1), b j.val^2) ≤ A^2 →
      let H := properHorizontalPolynomial b D f
      let T := ⌈κ * Real.log (d : ℝ)⌉₊
      gaussianSample d m {v | ¬ QFBound
        ((b 0 • verticalSeed v (polynomialDegree d) + properVerticalLift v (polynomialDegree d) H) -
          (b 0 • rawSeedLeading v γ T + rawVerticalLeading v γ T H))
          (inverseDegreeEighth polynomialDegree d)} ≤ ENNReal.ofReal ((d : ℝ)⁻¹^2) := by
  filter_upwards [eventually_cap hκ, eventually_radius_le hA, eventually_gt_atTop (0 : ℕ)]
    with d hcap hr hd m D γ hratio hγ hu b hb f hf hmass hcoeff
  let T := ⌈κ * Real.log (d : ℝ)⌉₊
  have ht : T-2+2 = T := Nat.sub_add_cancel hcap.2.1
  have hp := proper_sub_raw_failure hd hratio hγ hu b hb f hf hmass hA hcoeff hcap.1
    (show T-2+2 ≤ polynomialDegree d by rw [ht]; exact hcap.2.2)
  change gaussianSample d m {v | ¬ QFBound _ _} ≤ _ at hp ⊢
  change gaussianSample d m {v | ¬ QFBound
    ((b 0 • verticalSeed v (polynomialDegree d) + properVerticalLift v (polynomialDegree d) _) -
      (b 0 • rawSeedLeading v γ (T-2+2) + rawVerticalLeading v γ (T-2+2) _)) _} ≤ _ at hp
  rw [ht] at hp
  refine (measure_mono ?_).trans hp
  intro v hv hsmall
  exact hv (hsmall.mono hr)

/-- The seed alone, compared with the same long raw cap with unit
coefficients, has radius and failure at most the reciprocal square of the dimension. -/
theorem polynomial_seed_cap_failure {κ : ℝ} (hκ : 64 ≤ κ) :
    ∀ᶠ d : ℕ in atTop, ∀ {m : ℕ} {γ : ℝ}, (m : ℝ)/(d : ℝ)^2 ≤ 3/8 →
      0 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v | ¬ QFBound (verticalSeed v (polynomialDegree d) -
          rawSeedLeading v γ ⌈κ*Real.log (d : ℝ)⌉₊) ((d:ℝ)^(-2 : ℝ))} ≤
        ENNReal.ofReal ((d : ℝ)^(-2 : ℝ)) := by
  filter_upwards [eventually_cap hκ, eventually_ge_atTop (8 : ℕ)]
    with d hcap hd m γ hratio hγ hu
  let T := ⌈κ*Real.log (d : ℝ)⌉₊
  have ht : T-2+2 = T := Nat.sub_add_cancel hcap.2.1
  let c := fun l => 1-rawPathCutMultiplier γ T l
  have he (v : Fin m → Fin d → ℝ) : verticalSeed v (polynomialDegree d) -
      rawSeedLeading v γ T = ∑ l ∈ Finset.Ico (T-2) (polynomialDegree d+1), c l • seedLevel v l := by
    have hh := proper_sub_raw (by linarith : γ ≠ 1)
      (show T-2+2 ≤ polynomialDegree d by rw [ht]; exact hcap.2.2) (seedLevel v)
    rw [ht] at hh
    rw [verticalSeed_eq_sum, rawSeedLeading]
    exact hh
  change gaussianSample d m {v | ¬QFBound (verticalSeed v _ - rawSeedLeading v γ T) _} ≤ _
  simp_rw [he]
  have hc (l : ℕ) : |c l| ≤ 64 :=
    (abs_sub _ _).trans (by
      rw [abs_one]
      linarith only [VeryLongSeedTail.rawPathCutMultiplier_abs_le hγ hu T l])
  simpa only [show (-2 : ℝ) = -(2 : ℝ) by norm_num,
    Real.rpow_neg (Nat.cast_nonneg d), Real.rpow_ofNat, inv_pow] using
    VeryLongSeedTail.seed_path_failure_long hd hratio c (fun l _ => hc l) hcap.1

end EllipsoidFitting.Graph.PolynomialPathTail

end

/-! ## `random_collision` -/

section

/-! # A fourth-moment test for the two random collision sectors

The nonbacktracking sector and the centered backtracking sector are summed
before taking the trace, so the test allows cancellation between them.
-/

open Filter MeasureTheory Matrix Topology
open scoped BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalJoin
open OriginalEstimatesProof OriginalEstimatesProof.ActualMixedCollision ProperRecursion Quantitative

/-- The two random sectors of one horizontal collision. -/
noncomputable def randomCollisionPart {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  nonbacktrackingCollisionLevel f s v + centeredBacktrackLevel f s v

/-- Total fourth trace moment of the signed random sectors below the terminal level. -/
noncomputable def randomCollisionFourthMoment (d m J : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ s ∈ Finset.Ico 1 J, ∫ v, let A := randomCollisionPart f s v
                            ((A * A.transpose)^2).trace
                            ∂gaussianSample d m

/-- A finite-dimensional bound for the joint event, without independence between levels. -/
theorem randomCollision_failure_le_fourth (d m J : ℕ) (f : DerivationTree →₀ ℝ)
    {r : ℝ} (hr : 0 < r) :
    gaussianSample d m {v | ∃ s ∈ Finset.Ico 1 J, r < ‖randomCollisionPart f s v‖} ≤
      ENNReal.ofReal (randomCollisionFourthMoment d m J f / r^4) := by
  let μ := gaussianSample d m
  let A := fun s (v : Fin m → Fin d → ℝ) => randomCollisionPart f s v
  let T := fun s v => ((A s v * (A s v).transpose)^2).trace
  let B := fun s => {v | r < ‖A s v‖}
  have hpoly (s : ℕ) (hs : 1 ≤ s) (i j : Fin d) : IsPolyFn (fun v => A s v i j) := by
    have hn := randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=s-1) f false i j
    have hb := randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=s-1) f true i j
    simpa only [A, randomCollisionPart, Matrix.add_apply, randomCollisionLevel, Bool.false_eq_true,
      ite_false, ite_true, show s-1+1 = s by omega] using hn.add hb
  have hT (s : ℕ) (hs : 1 ≤ s) : Integrable (T s) μ := by
    apply (IsPolyFn.trace_pow (fun i j => ?_) 2).integrable
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact IsPolyFn.sum _ (fun k _ => (hpoly s hs i k).mul (hpoly s hs j k))
  have hpos (s : ℕ) (v : Fin m → Fin d → ℝ) : ‖A s v‖^4 ≤ T s v :=
    norm_four_mul_le_trace_mul_transpose (A s v) (q:=1) (by decide)
  have hnn (s : ℕ) : 0 ≤ ∫ v, T s v ∂μ := integral_nonneg fun v => (by positivity : 0 ≤ ‖A s v‖^4).trans (hpos s v)
  have hsingle (s : ℕ) (hs : s ∈ Finset.Ico 1 J) :
      μ (B s) ≤ ENNReal.ofReal ((∫ v, T s v ∂μ)/r^4) := by
    let E := {v | r^4 ≤ T s v}
    have hsub : B s ⊆ E := fun v hv => (pow_le_pow_left₀ hr.le (le_of_lt hv) 4).trans (hpos s v)
    have hmark : r^4 * μ.real E ≤ ∫ v, T s v ∂μ := mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun v => (by positivity : 0 ≤ ‖A s v‖^4).trans (hpos s v)) (hT s (Finset.mem_Ico.mp hs).1) _
    exact (measure_mono hsub).trans ((ofReal_measureReal (measure_ne_top μ E)).symm.le.trans
      (ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).mpr (by linarith only [hmark]))))
  have hsub : {v | ∃ s ∈ Finset.Ico 1 J, r < ‖A s v‖} ⊆ ⋃ s ∈ Finset.Ico 1 J, B s := by
    rintro v ⟨s, hs, hv⟩
    exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs, hv⟩⟩
  apply ((measure_mono hsub).trans (measure_biUnion_finset_le _ _)).trans
  apply (Finset.sum_le_sum hsingle).trans_eq
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => div_nonneg (hnn s) (by positivity)), ← Finset.sum_div]
  simp only [randomCollisionFourthMoment, A, T, μ]

/-- A total fourth trace moment of order little-o of `K^(-20)` gives the
joint random-sector bound at the polynomial threshold tolerance. -/
theorem polynomial_random_collision_of_fourth (m : ℕ → ℕ) (f : ℕ → DerivationTree →₀ ℝ)
    (hfour : Tendsto (fun d => (polynomialDegree d : ℝ)^20 *
      randomCollisionFourthMoment d (m d) (polynomialEscapeLength polynomialDegree d) (f d)) atTop (𝓝 0)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (polynomialEscapeLength polynomialDegree d),
      polynomialCollisionRadius polynomialDegree d / 2 < ‖randomCollisionPart (f d) s v‖}) atTop (𝓝 0) := by
  have ht := hfour.const_mul 16
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht) (.of_forall fun _ => zero_le)
  filter_upwards [polynomialDegree.tendsto_degree.eventually_gt_atTop 0] with d hk
  have hk' : (0 : ℝ) < polynomialDegree d := by exact_mod_cast hk
  have hr : 0 < polynomialCollisionRadius polynomialDegree d / 2 := by
    unfold polynomialCollisionRadius
    positivity
  apply (randomCollision_failure_le_fourth d (m d) _ (f d) hr).trans_eq
  congr 1
  rw [polynomialCollisionRadius, Real.rpow_neg hk'.le, Real.rpow_ofNat]
  field_simp
  ring

end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `random_collision_mean` -/

section

/-! # Exact centering of the random collision sectors

At the first step, fixing the initial circle leaves exactly the Gaussian
second-moment coefficient. At later steps the finite backtrack correction
is a weighted sum of nonempty chains, each with Gaussian mean zero. -/

open MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin
open Quantitative ProperRecursion OriginalEstimatesProof

private theorem first_circle_ratio {d : ℕ} (hd : 0 < d) (k : ℕ) :
    finiteLabelRatio d (k+1) = finiteExtensionRatio d 1 k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  simp only [finiteLabelRatio, finiteExtensionRatio, Nat.succ_sub_one,
    Nat.succ_descFactorial_succ, Nat.cast_mul, pow_succ]
  field_simp

/-- The coefficient obtained by fixing one circle in a complete backtrack
is the exact finite normalized second trace for any signed input. -/
theorem normTerminalCoefficient_eq_second_trace {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {γ : ℝ} (hcal : (m:ℝ)/(d:ℝ)^2 = γ/2) (f : DerivationTree →₀ ℝ) :
    normTerminalCoefficient γ f d m =
      (∫ v : Fin m → Fin d → ℝ, (evaluate v f ^ 2).trace ∂gaussianSample d m) / d := by
  rw [evaluate_second_trace_moment_eq_entry_second, evaluate_second_moment_eq_sum_class_squares,
    normTerminalCoefficient, weightedCovariance_eq_classes]
  apply Finset.sum_congr rfl
  intro C hC
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hC
  rw [Cactus.classWeight_graphClass, Cactus.exactClassWeight_graphClass,
    Cactus.covarianceKernel_encode_eq_leading_mul_finiteLabelFactor _ _ hd hm hcal]
  congr 2
  rw [classTerminalRatio, graphClassCost_mk, finiteLabelFactor, first_circle_ratio hd]
  simp only [finiteExtensionRatio,finiteLabelRatio,Nat.sub_zero]
  ring

private theorem normCorrection_tail_mean {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {γ : ℝ} (hcal : (m:ℝ)/(d:ℝ)^2 = γ/2) (f : DerivationTree →₀ ℝ)
    (n : ℕ) (i k : Fin d) :
    (∫ v : Fin m → Fin d → ℝ, backtrackNormCorrection f (n+2) v i k ∂gaussianSample d m) = 0 := by
  simp_rw [backtrackNormCorrection_firstTail hd hm hcal f, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro tail _
    rw [integral_const_mul]
    have hn : List.ofFn (fun a : Fin (n+1) => (tail a).val) ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp at hlen
    have hz := FramedShape.integral_encoded_chain_entry_eq_zero (d:=d) (m:=m) hn i k
    simp only [List.map_ofFn, Function.comp_def] at hz
    rw [hz, mul_zero]
  · intro tail _
    exact (((FramedShape.chain (List.ofFn (fun a => Cactus.encode (tail a).val))).toShape.matrix_isPolyFn i k).smul _).integrable

/-- The sum of the nonbacktracking and centered backtracking sectors has exactly
zero entrywise Gaussian mean at every positive level and degree. -/
theorem randomCollisionPart_mean_eq_zero {d m s : ℕ} (hd : 0 < d) (hm : 0 < m)
    (f : DerivationTree →₀ ℝ) (hs : 1 ≤ s) (i k : Fin d) :
    (∫ v : Fin m → Fin d → ℝ, randomCollisionPart f s v i k ∂gaussianSample d m) = 0 := by
  let γ := aspect d m
  have hcal : (m:ℝ)/(d:ℝ)^2 = γ/2 := by dsimp [γ,aspect]; ring
  have split (v : Fin m → Fin d → ℝ) :
      randomCollisionPart f s v = semicircleCollision f s v - backtrackNormCorrection f s v := by
    rw [semicircleCollision_eq_three_sectors f hs, add_sub_cancel_right]
    rfl
  simp_rw [split, Matrix.sub_apply]
  rw [integral_sub (semicircleCollision_isPolyFn f s i k).integrable
    (backtrackNormCorrection_isPolyFn hd hm hcal f hs i k).integrable, sub_eq_zero]
  cases s with
  | zero => omega
  | succ t =>
    cases t with
    | zero =>
      change collisionMean d m f 1 i k = _
      rw [collisionMean_one, semicircleBias_two_eq_second_trace f hd, ← normTerminalCoefficient_eq_second_trace hd hm hcal]
      simp_rw [backtrackNormCorrection_one_eq_scalar hd hm hcal f]
      simp
    | succ n =>
      exact (semicircleCollision_mean_eq_zero f (by omega) i k).trans (normCorrection_tail_mean hd hm hcal f n i k).symm

end EllipsoidFitting.Graph.HorizontalJoin

end
