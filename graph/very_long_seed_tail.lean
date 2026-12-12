import graph.size_witness
import graph.vertical.tail_variance
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Unconditional control of very long seed paths

Exact Gaussian second moments give geometric decay for a finite sum of seed
paths, with no vertex window. At lengths at least `48 log d`, this controls
actual raw-cap differences at radius and failure `d⁻²`. This does not identify
the seed with the inverse correction or control the shorter middle tail.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.VeryLongSeedTail

open Quantitative ProperRecursion VerticalRawEvaluation VerticalTailVariance

private def seedTree (l : ℕ) : DerivationTree := .node l []

private theorem seedTree_injective : Function.Injective seedTree := by
  intro l k h
  exact (DerivationTree.node.inj h).1

private noncomputable def pathCombination (s : Finset ℕ) (c : ℕ → ℝ) :
    DerivationTree →₀ ℝ :=
  ∑ l ∈ s, Finsupp.single (seedTree l) (c l * (-1) ^ l)

private theorem pathCombination_apply (s : Finset ℕ) (c : ℕ → ℝ) (l : ℕ) (hl : l ∈ s) :
    pathCombination s c (seedTree l) = c l * (-1) ^ l := by
  simp only [pathCombination, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single l]
  · exact Finsupp.single_eq_same
  · intro k hk hkl
    exact Finsupp.single_eq_of_ne' (fun he => hkl (seedTree_injective he))
  · exact fun hn => (hn hl).elim

private theorem pathCombination_support (s : Finset ℕ) (c : ℕ → ℝ)
    (t : DerivationTree) (ht : t ∈ (pathCombination s c).support) :
    ∃ l ∈ s, seedTree l = t := by
  by_contra hn
  apply Finsupp.mem_support_iff.mp ht
  simp only [pathCombination, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro l hl
  exact Finsupp.single_eq_of_ne' (fun he => hn ⟨l, hl, he⟩)

private theorem pathCombination_proper (s : Finset ℕ) (c : ℕ → ℝ)
    (t : DerivationTree) (ht : t ∈ (pathCombination s c).support) : Cactus.Proper t := by
  obtain ⟨l, _hl, rfl⟩ := pathCombination_support s c t ht
  simp [seedTree, Cactus.Proper.node_iff]

private theorem evaluate_pathCombination {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (s : Finset ℕ) (c : ℕ → ℝ) :
    evaluate v (pathCombination s c) = ∑ l ∈ s, c l • seedLevel v l := by
  simp only [pathCombination, map_sum, evaluate_derivation_single]
  apply Finset.sum_congr rfl
  intro l _hl
  simp only [seedTree, Cactus.encode, List.map_nil, FramedShape.terminal,
    seedLevel, smul_smul]

private theorem orderedMass_pathCombination (s : Finset ℕ) (c : ℕ → ℝ) (ρ : ℝ) :
    orderedMass ρ (pathCombination s c) = ∑ l ∈ s, ρ ^ (l + 1) * c l ^ 2 := by
  let U := s.image seedTree
  have hsub : (pathCombination s c).support ⊆ U := by
    intro t ht
    obtain ⟨l, hl, rfl⟩ := pathCombination_support s c t ht
    exact Finset.mem_image.mpr ⟨l, hl, rfl⟩
  calc
    _ = ∑ t ∈ U, ρ ^ t.cost * (pathCombination s c t) ^ 2 := by
      apply Finset.sum_subset hsub
      intro t ht hnt
      simp [Finsupp.notMem_support_iff.mp hnt]
    _ = ∑ l ∈ s, ρ ^ (seedTree l).cost * (pathCombination s c (seedTree l)) ^ 2 :=
      Finset.sum_image (fun _ _ _ _ h => seedTree_injective h)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [pathCombination_apply s c l hl]
      have hsign : ((-1 : ℝ) ^ l) ^ 2 = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        norm_num
      simp only [seedTree, DerivationTree.cost_node, List.map_nil, List.sum_nil,
        add_zero, mul_pow, hsign, mul_one]
      rw [Nat.add_comm 1 l]

/-- The coefficient bound is constant per level: summing an arbitrary number
of long paths introduces no number-of-levels factor. -/
theorem seed_path_second_moment {d m L M : ℕ} (hd : 0 < d)
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 ≤ 3 / 8) (c : ℕ → ℝ)
    (hc : ∀ l ∈ Finset.Ico L (M + 1), |c l| ≤ 64) :
    (∫ v, ((∑ l ∈ Finset.Ico L (M + 1), c l • seedLevel v l) ^ 2).trace
      ∂gaussianSample d m) ≤ 16384 * d * (3 / 4 : ℝ) ^ L := by
  let f := pathCombination (Finset.Ico L (M + 1)) c
  have hm := evaluate_second_trace_moment_le f d m hd
    (γ := (3 / 4 : ℝ)) (by linarith)
  have hv := leadingVariance_le f
    (pathCombination_proper (Finset.Ico L (M + 1)) c) (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hmass : orderedMass (3 / 4 : ℝ) f ≤ 16384 * (3 / 4 : ℝ) ^ L := by
    rw [orderedMass_pathCombination]
    calc
      _ ≤ ∑ l ∈ Finset.Ico L (M + 1), (3 / 4 : ℝ) ^ l * 4096 := by
        apply Finset.sum_le_sum
        intro l hl
        have hc2 : c l ^ 2 ≤ 4096 := by nlinarith [sq_abs (c l), abs_nonneg (c l), hc l hl]
        have hp : (3 / 4 : ℝ) ^ (l + 1) ≤ (3 / 4 : ℝ) ^ l := by
          rw [pow_succ]
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) l]
        exact mul_le_mul hp hc2 (sq_nonneg _) (by positivity)
      _ = (∑ l ∈ Finset.Ico L (M + 1), (3 / 4 : ℝ) ^ l) * 4096 :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ ((3 / 4 : ℝ) ^ L / (1 - 3 / 4)) * 4096 :=
        mul_le_mul_of_nonneg_right
          (geom_sum_Ico_le_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)) (by norm_num)
      _ = 16384 * (3 / 4 : ℝ) ^ L := by ring
  have hvar : leadingVariance (3 / 4 : ℝ) f ≤ 16384 * (3 / 4 : ℝ) ^ L := hv.trans hmass
  have h := hm.trans (mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg d))
  simpa only [f, evaluate_pathCombination, mul_assoc, mul_left_comm, mul_comm] using h

/-- Finite second-moment tail for proper seed levels at any positive radius. -/
theorem path_failure {d m L M : ℕ} (hd : 0 < d)
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 ≤ 3 / 8) (c : ℕ → ℝ)
    (hc : ∀ l ∈ Finset.Ico L (M + 1), |c l| ≤ 64) (r : ℝ) (hr : 0 < r) :
    gaussianSample d m {v | ¬ QFBound (∑ l ∈ Finset.Ico L (M + 1), c l • seedLevel v l) r} ≤
      ENNReal.ofReal (16384 * d * (3 / 4 : ℝ) ^ L / r ^ 2) := by
  let f := pathCombination (Finset.Ico L (M + 1)) c
  have hint := evaluate_trace_pow_integrable (d := d) (m := m) f 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun v => trace_pow_two_mul_nonneg (evaluate_isSymm f v) 1)
    hint (r ^ 2)
  have htrace := seed_path_second_moment hd hratio c hc
  have hbound : (gaussianSample d m).real {v | r ^ 2 ≤ (evaluate v f ^ 2).trace} ≤
      16384 * d * (3 / 4 : ℝ) ^ L / r ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    rw [mul_comm]
    exact hmarkov.trans (by simpa only [f, evaluate_pathCombination] using htrace)
  calc
    _ ≤ gaussianSample d m {v | r ^ 2 ≤ (evaluate v f ^ 2).trace} := by
      apply measure_mono
      intro v hv
      change ¬ QFBound (∑ l ∈ Finset.Ico L (M + 1), c l • seedLevel v l) r at hv
      have hb : ¬ QFBound (evaluate v f) r := by simpa only [f, evaluate_pathCombination] using hv
      exact (pow_lt_trace_of_not_QFBound (evaluate_isSymm f v) hr.le (by norm_num : 0 < (1 : ℕ)) hb).le
    _ = ENNReal.ofReal ((gaussianSample d m).real {v | r ^ 2 ≤ (evaluate v f ^ 2).trace}) :=
      (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hbound

private theorem geometric_long_path {d L : ℕ} (hd : 0 < d)
    (hL : 48 * Real.log (d : ℝ) ≤ L) :
    (3 / 4 : ℝ) ^ L ≤ (d : ℝ)⁻¹ ^ 12 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hl : Real.log (3 / 4 : ℝ) ≤ -(1 / 4 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
  calc
    _ = Real.exp (Real.log (3 / 4 : ℝ) * (L : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    _ ≤ Real.exp (Real.log (d : ℝ) * (-12)) := by
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg L)
      nlinarith
    _ = (d : ℝ)⁻¹ ^ 12 := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (inv_pos.mpr hdR), Real.log_inv]
      congr 1
      ring

/-- Exact second moments alone control finite long seed-path sums at both
radius and failure `d⁻²`, uniformly in their upper endpoint. -/
theorem seed_path_failure_long {d m L M : ℕ} (hd : 8 ≤ d)
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 ≤ 3 / 8) (c : ℕ → ℝ)
    (hc : ∀ l ∈ Finset.Ico L (M + 1), |c l| ≤ 64)
    (hL : 48 * Real.log (d : ℝ) ≤ L) :
    gaussianSample d m {v | ¬ QFBound (∑ l ∈ Finset.Ico L (M + 1), c l • seedLevel v l)
      ((d : ℝ)⁻¹ ^ 2)} ≤ ENNReal.ofReal ((d : ℝ)⁻¹ ^ 2) := by
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdR
  have hdecay := geometric_long_path hdpos hL
  refine (path_failure hdpos hratio c hc _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((d : ℝ)⁻¹ ^ 2) ^ 2)).mpr
  have hd5 : (16384 : ℝ) ≤ (d : ℝ) ^ 5 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8)
      (show (8 : ℝ) ≤ d by exact_mod_cast hd) 5
    norm_num at hp
    linarith
  calc
    16384 * d * (3 / 4 : ℝ) ^ L ≤ 16384 * d * ((d : ℝ)⁻¹ ^ 12) :=
      mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ = 16384 * ((d : ℝ) * (d : ℝ)⁻¹ ^ 12) := by ring
    _ ≤ (d : ℝ) ^ 5 * ((d : ℝ) * (d : ℝ)⁻¹ ^ 12) :=
      mul_le_mul_of_nonneg_right hd5 (by positivity)
    _ = (d : ℝ)⁻¹ ^ 2 * ((d : ℝ)⁻¹ ^ 2) ^ 2 := by field_simp [hdne]

/-- In particular, an individual very long seed level has radius and failure
`d⁻²`, without an upper bound on its length. -/
theorem seed_level_failure_long {d m l : ℕ} (hd : 8 ≤ d)
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 ≤ 3 / 8)
    (hl : 48 * Real.log (d : ℝ) ≤ l) :
    gaussianSample d m {v | ¬ QFBound (seedLevel v l) ((d : ℝ)⁻¹ ^ 2)} ≤
      ENNReal.ofReal ((d : ℝ)⁻¹ ^ 2) := by
  simpa only [Nat.Ico_succ_singleton, Finset.sum_singleton, one_smul] using
    seed_path_failure_long (L := l) (M := l) hd hratio (fun _ => 1)
      (by intro k hk; norm_num) hl

/-- Every individual raw level has a constant multiplier throughout the
aspect window; the level count is not part of this estimate. -/
theorem rawPathCutMultiplier_abs_le {γ : ℝ} (hγ : 0 ≤ γ) (hu : γ ≤ 3 / 4)
    (N l : ℕ) : |rawPathCutMultiplier γ N l| ≤ 32 := by
  obtain ⟨hα, hβ⟩ := tail_multiplier_abs_le γ hγ hu
  have hne : γ ≠ 1 := by linarith
  by_cases hl : l ≤ N
  · by_cases h2 : l + 2 ≤ N
    · rw [rawPathCutMultiplier_eq_one γ hne h2]
      norm_num
    · have hn : N = l ∨ N = l + 1 := by omega
      rcases hn with rfl | rfl
      · simpa only [rawPathCutMultiplier_at_boundary, secondTailMultiplier] using hβ
      · simpa only [rawPathCutMultiplier_next_boundary, firstTailMultiplier] using hα
  · have hk (k : Kind) : ¬ l + k.deleted ≤ N := by omega
    simp only [rawPathCutMultiplier, ite_eq_right (hk _), Finset.sum_const_zero, abs_zero]
    norm_num

private noncomputable def differenceCoefficient (γ : ℝ) (B M l : ℕ) : ℝ :=
  rawPathCutMultiplier γ M l - if l ≤ B then rawPathCutMultiplier γ B l else 0

private theorem differenceCoefficient_abs_le {γ : ℝ} (hγ : 0 ≤ γ) (hu : γ ≤ 3 / 4)
    (B M l : ℕ) : |differenceCoefficient γ B M l| ≤ 64 := by
  unfold differenceCoefficient
  apply (abs_sub _ _).trans
  have h1 := rawPathCutMultiplier_abs_le hγ hu M l
  have h2 : |if l ≤ B then rawPathCutMultiplier γ B l else 0| ≤ 32 := by
    split_ifs
    · exact rawPathCutMultiplier_abs_le hγ hu B l
    · norm_num
  linarith

private theorem raw_seed_difference {d m L M : ℕ} (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hne : γ ≠ 1) (hLM : L + 2 ≤ M) :
    rawSeedLeading v γ M - rawSeedLeading v γ (L + 2) =
      ∑ l ∈ Finset.Ico L (M + 1), differenceCoefficient γ (L + 2) M l • seedLevel v l := by
  have hfilter : (Finset.range (M + 1)).filter (fun l => l ≤ L + 2) = Finset.range (L + 3) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hsmall : (∑ l ∈ Finset.range (M + 1),
      (if l ≤ L + 2 then rawPathCutMultiplier γ (L + 2) l else 0) • seedLevel v l) =
      rawSeedLeading v γ (L + 2) := by
    simp only [ite_smul, zero_smul]
    rw [← Finset.sum_filter, hfilter]
    rfl
  have hfull : rawSeedLeading v γ M - rawSeedLeading v γ (L + 2) =
      ∑ l ∈ Finset.range (M + 1), differenceCoefficient γ (L + 2) M l • seedLevel v l := by
    simp only [differenceCoefficient, sub_smul, Finset.sum_sub_distrib, hsmall]
    rfl
  rw [hfull]
  symm
  apply Finset.sum_subset
  · intro l hl
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hl).2
  · intro l hl hnot
    have hlt : l < L := by
      have hM := Finset.mem_range.mp hl
      simp only [Finset.mem_Ico, not_and, not_lt] at hnot
      omega
    have h1 := rawPathCutMultiplier_eq_one γ hne (show l + 2 ≤ M by omega)
    have h2 := rawPathCutMultiplier_eq_one γ hne (show l + 2 ≤ L + 2 by omega)
    simp [differenceCoefficient, show l ≤ L + 2 by omega, h1, h2]

/-- The actual raw seed cap is stable beyond a sufficiently long logarithmic
cutoff, by an unconditional second-moment bound. Neither cap is constrained by
a vertex window and the upper endpoint can be arbitrarily large. -/
theorem raw_seed_difference_long {d m L M : ℕ} {γ : ℝ} (hd : 8 ≤ d)
    (hγ : 0 ≤ γ) (hu : γ ≤ 3 / 4)
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 ≤ 3 / 8)
    (hL : 48 * Real.log (d : ℝ) ≤ L) (hLM : L + 2 ≤ M) :
    gaussianSample d m {v | ¬ QFBound
      (rawSeedLeading v γ M - rawSeedLeading v γ (L + 2)) ((d : ℝ)⁻¹ ^ 2)} ≤
      ENNReal.ofReal ((d : ℝ)⁻¹ ^ 2) := by
  have hne : γ ≠ 1 := by linarith
  simp_rw [raw_seed_difference _ hne hLM]
  exact seed_path_failure_long hd hratio (differenceCoefficient γ (L + 2) M)
    (fun l _ => differenceCoefficient_abs_le hγ hu _ _ l) hL

/-- The same actual raw-cap bound in the real-power notation used by the
original graph-estimate rates. -/
theorem raw_seed_difference_long_rpow {d m L M : ℕ} {γ : ℝ} (hd : 8 ≤ d)
    (hγ : 0 ≤ γ) (hu : γ ≤ 3 / 4)
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 ≤ 3 / 8)
    (hL : 48 * Real.log (d : ℝ) ≤ L) (hLM : L + 2 ≤ M) :
    gaussianSample d m {v | ¬ QFBound
      (rawSeedLeading v γ M - rawSeedLeading v γ (L + 2)) ((d : ℝ) ^ (-2 : ℝ))} ≤
      ENNReal.ofReal ((d : ℝ) ^ (-2 : ℝ)) := by
  simpa only [Real.rpow_neg (Nat.cast_nonneg d), Real.rpow_ofNat, inv_pow] using
    raw_seed_difference_long hd hγ hu hratio hL hLM

end EllipsoidFitting.Graph.VeryLongSeedTail
