import graph.original.estimates_budgets
import graph.vertical.raw_evaluation
import graph.horizontal.scaling

/-!
# Tail variance

This module collects the following parts, each in its own section:

- `coarse_envelope`
- `quarter_coarse_envelope`
- `branch_budget`
- `tail_variance`: Geometric variance of the two explicit vertical tails
-/

/-! ## `coarse_envelope` -/

section

open Matrix
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalCoarseEnvelope
open Quantitative ProperRecursion OriginalEstimatesProof

theorem weighted_fourth_root_le_add {x y t : ℝ}
    (_hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (h : x ^ 4 ≤ y ^ 3 * t) : x ≤ y + t := by
  by_contra hn
  have hlt : y + t < x := lt_of_not_ge hn
  have hyx : y < x := by linarith
  have htx : t < x := by linarith
  have hx0 : 0 < x := by linarith
  have hpow : y ^ 3 < x ^ 3 := pow_lt_pow_left₀ hyx hy (by decide)
  have hprod : y ^ 3 * t < x ^ 3 * x := by
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (le_of_lt hpow) htx ht (pow_pos hx0 _)
  nlinarith

theorem source_coefficient_power_le_original {N Dv q : ℕ} {A : ℝ}
    (hA : 0 ≤ A) (hq : 1 ≤ q) :
    A ^ 4 * (4096 : ℝ) ^ Dv * 16 ^ N ≤
      (coefficientMomentFactor (rawCoefficientBudget N A) (q : ℝ)
        (rawVertexBudget N Dv)) ^ 3 := by
  let B : ℝ := 3 * rawCoefficientBudget N A
  have hB : 3 ≤ B := by
    dsimp [B, rawCoefficientBudget]
    have hh : 0 ≤ 144 * (N + 1 : ℝ) * A := by positivity
    linarith
  have hB1 : 1 ≤ B := by linarith
  have hAB : A ≤ B := by
    dsimp [B, rawCoefficientBudget]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hbD : (4096 : ℝ) ≤ B ^ 9 :=
    (by norm_num : (4096 : ℝ) ≤ 3 ^ 9).trans
      (pow_le_pow_left₀ (by norm_num) hB _)
  have hbN : (16 : ℝ) ≤ B ^ 27 :=
    (by norm_num : (16 : ℝ) ≤ 3 ^ 27).trans
      (pow_le_pow_left₀ (by norm_num) hB _)
  have hco : A ^ 4 * (4096 : ℝ) ^ Dv * 16 ^ N ≤
      B ^ (9 * rawVertexBudget N Dv) := by
    calc
      _ ≤ B ^ 4 * (B ^ 9) ^ Dv * (B ^ 27) ^ N := by gcongr
      _ = B ^ (4 + 9 * Dv + 27 * N) := by
        simp only [← pow_mul, ← pow_add]
      _ ≤ _ := pow_le_pow_right₀ hB1 (by unfold rawVertexBudget; omega)
  have hV : 1 ≤ rawVertexBudget N Dv := by unfold rawVertexBudget; omega
  have hqV : (1 : ℝ) ≤ (q : ℝ) * (rawVertexBudget N Dv : ℝ) := by
    have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hVr : (1 : ℝ) ≤ rawVertexBudget N Dv := by exact_mod_cast hV
    simpa using mul_le_mul hqr hVr zero_le_one (by linarith)
  calc
    _ ≤ B ^ (9 * rawVertexBudget N Dv) := hco
    _ ≤ B ^ (9 * rawVertexBudget N Dv) *
        ((q : ℝ) * (rawVertexBudget N Dv : ℝ)) ^ 6 := by
      exact le_mul_of_one_le_right (pow_nonneg (by linarith) _)
        (one_le_pow₀ hqV)
    _ = _ := by
      change B ^ (9 * rawVertexBudget N Dv) *
        ((q : ℝ) * (rawVertexBudget N Dv : ℝ)) ^ 6 =
        (B ^ (3 * rawVertexBudget N Dv) *
          ((q : ℝ) * (rawVertexBudget N Dv : ℝ)) ^ 2) ^ 3
      have hp : B ^ (9 * rawVertexBudget N Dv) =
          (B ^ (3 * rawVertexBudget N Dv)) ^ 3 := by
        rw [← pow_mul]
        congr 1
        omega
      rw [hp, mul_pow (B ^ (3 * rawVertexBudget N Dv)) _ 3, ← pow_mul ((q : ℝ) * _) 2 3]

/-- A coarse fixed-moment radius fits the original budget plus its natural
geometric tail, without any trace-order power depending on the source size. -/
theorem coarse_radius_le_original_noise_add_tail {d N Dv q : ℕ} {A : ℝ}
    (hA : 0 ≤ A) (hq : 1 ≤ q) :
    A * (8 : ℝ) ^ Dv * (d : ℝ) ^ (-3 / 8 : ℝ) ≤
      rawGraphNoise d q N Dv A + tailEnvelope (1 / 16 : ℝ) N := by
  let x := A * (8 : ℝ) ^ Dv * (d : ℝ) ^ (-3 / 8 : ℝ)
  let y := rawGraphNoise d q N Dv A
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by
    dsimp [y, rawGraphNoise, coefficientMomentFactor, rawCoefficientBudget]
    positivity
  have hd4 : ((d : ℝ) ^ (-3 / 8 : ℝ)) ^ 4 =
      (d : ℝ) ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hd]
    norm_num
  have hd3 : ((d : ℝ) ^ (-1 / 2 : ℝ)) ^ 3 =
      (d : ℝ) ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hd]
    norm_num
  have h8 : ((8 : ℝ) ^ Dv) ^ 4 = (4096 : ℝ) ^ Dv := by
    rw [← pow_mul, Nat.mul_comm Dv 4, pow_mul]
    norm_num
  have hproduct : x ^ 4 * (16 : ℝ) ^ N ≤ y ^ 3 := by
    have hc := mul_le_mul_of_nonneg_left
      (source_coefficient_power_le_original (N := N) (Dv := Dv) hA hq)
      (Real.rpow_nonneg hd (-3 / 2 : ℝ))
    dsimp [x, y, rawGraphNoise]
    rw [mul_pow, mul_pow, hd4, h8, mul_pow, hd3]
    convert hc using 1; ring
  have hfour : x ^ 4 ≤ y ^ 3 * (1 / 16 : ℝ) ^ N := by
    rw [div_pow, one_pow, mul_one_div]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 16 ^ N)).mpr hproduct
  have hh := weighted_fourth_root_le_add hx hy
    (by positivity : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ N) hfour
  apply hh.trans
  have htail : (1 / 16 : ℝ) ^ N ≤ tailEnvelope (1 / 16 : ℝ) N :=
    le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N))
  exact add_le_add le_rfl htail

end EllipsoidFitting.Graph.VerticalCoarseEnvelope

end

/-! ## `quarter_coarse_envelope` -/

section

open Matrix
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalCoarseEnvelope
open Quantitative ProperRecursion OriginalEstimatesProof

theorem source_coefficient_square_le_original {N Dv q : ℕ} {A : ℝ}
    (hA : 0 ≤ A) (hq : 1 ≤ q) :
    A^2 * (16 : ℝ)^Dv * 16^N ≤
      coefficientMomentFactor (rawCoefficientBudget N A) (q : ℝ)
        (rawVertexBudget N Dv) := by
  let B : ℝ := 3 * rawCoefficientBudget N A
  have hB : 3 ≤ B := by
    dsimp [B, rawCoefficientBudget]
    have hh : 0 ≤ 144 * (N + 1 : ℝ) * A := by positivity
    linarith
  have hB1 : 1 ≤ B := by linarith
  have hAB : A ≤ B := by
    dsimp [B, rawCoefficientBudget]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hbD : (16 : ℝ) ≤ B^3 :=
    (by norm_num : (16 : ℝ) ≤ 3^3).trans
      (pow_le_pow_left₀ (by norm_num) hB _)
  have hbN : (16 : ℝ) ≤ B^9 :=
    (by norm_num : (16 : ℝ) ≤ 3^9).trans
      (pow_le_pow_left₀ (by norm_num) hB _)
  have hco : A^2 * (16 : ℝ)^Dv * 16^N ≤ B^(3*rawVertexBudget N Dv) := by
    calc
      _ ≤ B^2 * (B^3)^Dv * (B^9)^N := by gcongr
      _ = B^(2 + 3*Dv + 9*N) := by simp only [←pow_mul, ←pow_add]
      _ ≤ _ := pow_le_pow_right₀ hB1 (by unfold rawVertexBudget; omega)
  have hV : 1 ≤ rawVertexBudget N Dv := by unfold rawVertexBudget; omega
  have hqV : (1 : ℝ) ≤ (q : ℝ) * (rawVertexBudget N Dv : ℝ) := by
    have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hVr : (1 : ℝ) ≤ rawVertexBudget N Dv := by exact_mod_cast hV
    simpa using mul_le_mul hqr hVr zero_le_one (by linarith)
  exact hco.trans (le_mul_of_one_le_right (pow_nonneg (by linarith) _)
    (one_le_pow₀ hqV))

/-- The original radius absorbs the original `A*4^Dv` source scale at
quarter-power decay. This comparison does not require a dimension budget. -/
theorem quarter_radius_le_original_noise_add_tail {d N Dv q : ℕ} {A : ℝ}
    (hA : 0 ≤ A) (hq : 1 ≤ q) :
    A * (4 : ℝ)^Dv * (d : ℝ)^(-1/4 : ℝ) ≤
      rawGraphNoise d q N Dv A + tailEnvelope (1/16 : ℝ) N := by
  let x := A * (4 : ℝ)^Dv * (d : ℝ)^(-1/4 : ℝ)
  let y := rawGraphNoise d q N Dv A
  let t := (1/16 : ℝ)^N
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by
    dsimp [y, rawGraphNoise, coefficientMomentFactor, rawCoefficientBudget]
    positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hd2 : ((d : ℝ)^(-1/4 : ℝ))^2 = (d : ℝ)^(-1/2 : ℝ) := by
    rw [←Real.rpow_mul_natCast hd]
    norm_num
  have h4 : ((4 : ℝ)^Dv)^2 = (16 : ℝ)^Dv := by
    rw [←pow_mul, Nat.mul_comm Dv 2, pow_mul]
    norm_num
  have hproduct : x^2 * (16 : ℝ)^N ≤ y := by
    have hc := mul_le_mul_of_nonneg_left
      (source_coefficient_square_le_original (N := N) (Dv := Dv) hA hq)
      (Real.rpow_nonneg hd (-1/2 : ℝ))
    dsimp [x, y, rawGraphNoise]
    rw [mul_pow, mul_pow, hd2, h4]
    convert hc using 1
    ring
  have hsquare : x^2 ≤ y*t := by
    dsimp [t]
    rw [div_pow, one_pow, mul_one_div]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 16^N)).mpr hproduct
  have hh : x ≤ y+t := by
    nlinarith [sq_nonneg (y+t)]
  have htail : t ≤ tailEnvelope (1/16 : ℝ) N :=
    le_mul_of_one_le_left ht
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N))
  exact hh.trans (add_le_add le_rfl htail)

end EllipsoidFitting.Graph.VerticalCoarseEnvelope

end

/-! ## `branch_budget` -/

section

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.GeometricWord.BranchWeighted

/-- Source square counts occupy at least one third of the vertex budget. This
absorbs both the branching factor and the Hermite factorial into the base `16`. -/
theorem twelve_pow_mul_two_pow_le_sixteen_pow {v s : ℕ} (hs : 3 * s ≤ v) :
    (12 : ℝ) ^ v * 2 ^ s ≤ 16 ^ v := by
  have h2 : (2 : ℝ) ^ s ≤ (4 / 3 : ℝ) ^ v := by
    calc
      (2 : ℝ) ^ s ≤ ((4 / 3 : ℝ) ^ 3) ^ s :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) s
      _ = (4 / 3 : ℝ) ^ (3 * s) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hs
  calc
    (12 : ℝ) ^ v * 2 ^ s ≤ 12 ^ v * (4 / 3 : ℝ) ^ v := by gcongr
    _ = (12 * (4 / 3 : ℝ)) ^ v := by rw [mul_pow]
    _ = 16 ^ v := by norm_num

/-- A square-root Hermite-factorial bound in the convenient `2^s` form. -/
theorem sqrt_le_two_pow_of_le_four_pow {H : ℝ} {s : ℕ} (hH : H ≤ (4 : ℝ) ^ s) :
    Real.sqrt H ≤ (2 : ℝ) ^ s := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, hH.trans_eq ?_⟩
  rw [← pow_mul, Nat.mul_comm s 2, pow_mul]
  norm_num

/-- Two fixed additional exceptional vertices cost `144`, uniformly over the source. -/
theorem branch_factor_mul_sqrt_le_source_budget {v s : ℕ} {H : ℝ}
    (hs : 3 * s ≤ v) (hH : H ≤ (4 : ℝ) ^ s) :
    (12 : ℝ) ^ (v + 2) * Real.sqrt H ≤ 144 * 16 ^ v := by
  calc
    (12 : ℝ) ^ (v + 2) * Real.sqrt H ≤ 12 ^ (v + 2) * 2 ^ s := by
      gcongr
      exact sqrt_le_two_pow_of_le_four_pow hH
    _ = 144 * (12 ^ v * 2 ^ s) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (twelve_pow_mul_two_pow_le_sixteen_pow hs) (by norm_num)

end EllipsoidFitting.Graph.GeometricWord.BranchWeighted

end

/-! ## `tail_variance` -/

section

/-! # Geometric variance of the two explicit vertical tails

The fixed-root-path coefficient vector `pathLevel` is assembled from the
actual supported child tuples; summed over the path lengths it is one proper
recursion step (`sum_pathLevel_apply`). Its ordered squared mass factors
exactly into the MP path weight and the offspring polynomial at the retained
mass. The concrete graph counting bound then gives a geometric leading
variance, without an exponential L1 loss.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.VerticalTailVariance
open Quantitative ProperRecursion VerticalRawEvaluation

noncomputable def orderedMass (γ : ℝ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ t ∈ f.support, γ ^ t.cost * (f t) ^ 2

abbrev PathChoice (f : DerivationTree →₀ ℝ) (D : ℕ) :=
  Σ j : Fin (D + 1), (Fin j.val → f.support)

namespace PathChoice

def tree {f : DerivationTree →₀ ℝ} {D : ℕ} (l : ℕ) (a : PathChoice f D) : DerivationTree :=
  .node l (List.ofFn (fun i => (a.2 i).val))

noncomputable def coefficient {f : DerivationTree →₀ ℝ} {D : ℕ}
    (b : ℕ → ℝ) (l : ℕ) (a : PathChoice f D) : ℝ :=
  b a.1.val * (-1) ^ l * ∏ i, f (a.2 i).val

theorem tree_injective (f : DerivationTree →₀ ℝ) (D l : ℕ) :
    Function.Injective (tree (f := f) (D := D) l) := by
  intro ⟨j, cs⟩ ⟨k, ds⟩ h
  have ht := (DerivationTree.node.inj h).2
  have hj : j = k := Fin.ext (by simpa using congrArg List.length ht)
  subst k
  have hc : cs = ds := by
    funext i
    exact Subtype.ext (congrFun (List.ofFn_injective ht) i)
  subst ds
  rfl

theorem mass_factor (γ : ℝ) (b : ℕ → ℝ) {f : DerivationTree →₀ ℝ} {D : ℕ}
    (l : ℕ) (a : PathChoice f D) :
    γ ^ (a.tree l).cost * (a.coefficient b l) ^ 2 =
      γ ^ (l + 1) * b a.1.val ^ 2 *
        ∏ i, γ ^ (a.2 i).val.cost * (f (a.2 i).val) ^ 2 := by
  have hsign : ((-1 : ℝ) ^ l) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  simp only [tree, coefficient, DerivationTree.cost_node, List.map_ofFn,
    List.sum_ofFn, Function.comp_def, mul_pow, hsign, mul_one,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow, pow_add]
  ring

end PathChoice

/-- The actual finite signed coefficient vector at a fixed root path length. -/
noncomputable def pathLevel (b : ℕ → ℝ) (D : ℕ) (f : DerivationTree →₀ ℝ) (l : ℕ) :
    DerivationTree →₀ ℝ :=
  ∑ a : PathChoice f D, Finsupp.single (a.tree l) (a.coefficient b l)

theorem pathLevel_apply_choice (b : ℕ → ℝ) (D : ℕ) (f : DerivationTree →₀ ℝ) (l : ℕ)
    (a : PathChoice f D) : pathLevel b D f l (a.tree l) = a.coefficient b l := by
  simp only [pathLevel, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single a]
  · exact Finsupp.single_eq_same
  · intro c hc hca
    apply Finsupp.single_eq_of_ne'
    exact fun he => hca (PathChoice.tree_injective f D l he)
  · simp

theorem pathLevel_support_exists (b : ℕ → ℝ) (D : ℕ) (f : DerivationTree →₀ ℝ) (l : ℕ)
    (t : DerivationTree) (ht : t ∈ (pathLevel b D f l).support) :
    ∃ a : PathChoice f D, a.tree l = t := by
  by_contra hn
  apply Finsupp.mem_support_iff.mp ht
  simp only [pathLevel, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro a ha
  apply Finsupp.single_eq_of_ne'
  exact fun he => hn ⟨a, he⟩

/-- Summed over the allowed path lengths, the path levels are exactly one
proper recursion step applied to `f`.

Paper: Quantitative-sharpening note §6.2: vertical records. -/
theorem sum_pathLevel_apply (b : ℕ → ℝ) (L D : ℕ) (f : DerivationTree →₀ ℝ)
    (t : DerivationTree) :
    (∑ l ∈ Finset.range (L + 1), pathLevel b D f l) t = stepCoefficient b L D f t := by
  rw [Finsupp.finsetSum_apply]
  by_cases h : ∃ l ≤ L, ∃ a : PathChoice f D, a.tree l = t
  · obtain ⟨l, hl, a, rfl⟩ := h
    rw [Finset.sum_eq_single l, pathLevel_apply_choice]
    · rcases a with ⟨j, cs⟩
      simp only [PathChoice.coefficient, PathChoice.tree, stepCoefficient, List.length_ofFn,
        hl, Nat.le_of_lt_succ j.isLt, and_self, ite_true, List.map_ofFn, List.prod_ofFn,
        Function.comp_def]
    · intro l' _ hl'
      apply Finsupp.notMem_support_iff.mp
      intro hs
      obtain ⟨a', ha'⟩ := pathLevel_support_exists b D f l' _ hs
      exact hl' (DerivationTree.node.inj ha').1
    · exact fun hl' => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)) hl'
  · have hz : stepCoefficient b L D f t = 0 := by
      obtain ⟨l, ts⟩ := t
      by_contra hne
      have hroot : l ≤ L ∧ ts.length ≤ D := by
        by_contra hn
        exact hne (by simp [stepCoefficient, hn])
      have hp : (ts.map f).prod ≠ 0 := fun hz => hne (by simp [stepCoefficient, hz])
      have hc (i : Fin ts.length) : ts.get i ∈ f.support := by
        apply Finsupp.mem_support_iff.mpr
        intro hz
        exact hp (List.prod_eq_zero_iff.mpr
          (List.mem_map.mpr ⟨ts.get i, List.get_mem ts i, hz⟩))
      exact h ⟨l, hroot.1, ⟨⟨ts.length, by omega⟩, fun i => ⟨ts.get i, hc i⟩⟩,
        by simp only [PathChoice.tree, List.ofFn_get]⟩
    rw [hz]
    apply Finset.sum_eq_zero
    intro l hl
    apply Finsupp.notMem_support_iff.mp
    intro hs
    obtain ⟨a, ha⟩ := pathLevel_support_exists b D f l t hs
    exact h ⟨l, Nat.le_of_lt_succ (Finset.mem_range.mp hl), a, ha⟩

/-- The tuple encoding is injective before graph quotienting, so its exact
ordered mass is obtained by summing the actual tuple coefficients. -/
theorem pathLevel_mass_reindex (γ : ℝ) (b : ℕ → ℝ) (D : ℕ)
    (f : DerivationTree →₀ ℝ) (l : ℕ) :
    orderedMass γ (pathLevel b D f l) =
      ∑ a : PathChoice f D, γ ^ (a.tree l).cost * (a.coefficient b l) ^ 2 := by
  let U := (Finset.univ : Finset (PathChoice f D)).image (PathChoice.tree l)
  have hsub : (pathLevel b D f l).support ⊆ U := by
    intro t ht
    obtain ⟨a, rfl⟩ := pathLevel_support_exists b D f l t ht
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  calc
    _ = ∑ t ∈ U, γ ^ t.cost * (pathLevel b D f l t) ^ 2 := by
      apply Finset.sum_subset hsub
      intro t ht hnt
      simp [Finsupp.notMem_support_iff.mp hnt]
    _ = ∑ a : PathChoice f D,
        γ ^ (a.tree l).cost * (pathLevel b D f l (a.tree l)) ^ 2 :=
      Finset.sum_image (fun a ha c hc he => PathChoice.tree_injective f D l he)
    _ = _ := by simp only [pathLevel_apply_choice]

/-- Exact finite offspring-polynomial identity for one root path length. -/
theorem pathLevel_mass (γ : ℝ) (b : ℕ → ℝ) (D : ℕ)
    (f : DerivationTree →₀ ℝ) (l : ℕ) :
    orderedMass γ (pathLevel b D f l) =
      γ ^ (l + 1) * ∑ j : Fin (D + 1), b j.val ^ 2 * orderedMass γ f ^ j.val := by
  have hm : (∑ t : f.support, γ ^ t.val.cost * (f t.val) ^ 2) = orderedMass γ f :=
    by simpa only [orderedMass] using
      (Finset.sum_coe_sort f.support (fun t => γ ^ t.cost * (f t) ^ 2))
  rw [pathLevel_mass_reindex, Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp_rw [PathChoice.mass_factor]
  rw [← Finset.mul_sum, mul_assoc]
  congr 1
  rw [← Fintype.sum_pow (fun t : f.support => γ ^ t.val.cost * (f t.val) ^ 2) j.val, hm]

/-- The zero linear mode ensures that every supported tail graph is proper. -/
theorem pathLevel_support_proper (b : ℕ → ℝ) (hb : b 1 = 0) (D : ℕ)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t) (l : ℕ)
    (t : DerivationTree) (ht : t ∈ (pathLevel b D f l).support) : Cactus.Proper t := by
  obtain ⟨a, rfl⟩ := pathLevel_support_exists b D f l t ht
  have ha : a.coefficient b l ≠ 0 := by
    rw [← pathLevel_apply_choice b D f l a]
    exact Finsupp.mem_support_iff.mp ht
  change Cactus.Proper (.node l (List.ofFn (fun i => (a.2 i).val)))
  rw [Cactus.Proper.node_iff, List.length_ofFn, List.forall_mem_ofFn_iff]
  refine ⟨?_, fun i => hf _ (a.2 i).property⟩
  intro hj
  exact ha (by simp [PathChoice.coefficient, hj, hb])

/-- With retained mass at most one, a fixed root path has no coefficient-
growth penalty in its squared mass. -/
theorem pathLevel_mass_le (γ : ℝ) (hγ : 0 ≤ γ) (b : ℕ → ℝ) (D : ℕ)
    (f : DerivationTree →₀ ℝ) (hM : orderedMass γ f ≤ 1) (l : ℕ) :
    orderedMass γ (pathLevel b D f l) ≤ γ ^ (l + 1) * ∑ j : Fin (D + 1), b j.val ^ 2 := by
  rw [pathLevel_mass]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hγ _)
  apply Finset.sum_le_sum
  intro j hj
  have hnon : 0 ≤ orderedMass γ f :=
    Finset.sum_nonneg (fun t _ => mul_nonneg (pow_nonneg hγ _) (sq_nonneg _))
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (pow_le_one₀ hnon hM) (sq_nonneg (b j.val))

/-- A fixed-arity slice of one actual path level. -/
noncomputable def pathArity (b : ℕ → ℝ) (f : DerivationTree →₀ ℝ) (l j : ℕ) :
    DerivationTree →₀ ℝ :=
  ∑ cs : Fin j → f.support,
    Finsupp.single (.node l (List.ofFn (fun i => (cs i).val)))
      (b j * (-1) ^ l * ∏ i, f (cs i).val)

theorem pathLevel_eq_arities (b : ℕ → ℝ) (D : ℕ) (f : DerivationTree →₀ ℝ) (l : ℕ) :
    pathLevel b D f l = ∑ j : Fin (D + 1), pathArity b f l j.val := by
  simp only [pathLevel, Fintype.sum_sigma, PathChoice.tree, PathChoice.coefficient, pathArity]

@[simp] theorem pathArity_zero (b : ℕ → ℝ) (f : DerivationTree →₀ ℝ) (l : ℕ) :
    pathArity b f l 0 = Finsupp.single (.node l []) (b 0 * (-1) ^ l) := by
  simp [pathArity]

@[simp] theorem pathArity_one (b : ℕ → ℝ) (hb : b 1 = 0)
    (f : DerivationTree →₀ ℝ) (l : ℕ) : pathArity b f l 1 = 0 := by simp [pathArity, hb]

theorem evaluate_pathArity_pos {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (b : ℕ → ℝ) (f : DerivationTree →₀ ℝ) (l j : ℕ) (hj : 0 < j) :
    evaluate v (pathArity b f l j) =
      b j • verticalLevel v l (properHorizontalChain f j) := by
  simp only [pathArity, map_sum, evaluate_derivation_single, verticalLevel,
    properHorizontalChain, Finsupp.linearCombination_single, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro cs hcs
  rw [encode_assembled_nonempty f l j hj cs]
  congr 1
  ring

theorem evaluate_pathArity_zero {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (b : ℕ → ℝ) (f : DerivationTree →₀ ℝ) (l : ℕ) :
    evaluate v (pathArity b f l 0) = b 0 • seedLevel v l := by
  rw [pathArity_zero, evaluate_derivation_single]
  simp only [Cactus.encode, List.map_nil, FramedShape.terminal, seedLevel, smul_smul]

/-- Identification with the actual seed and nonlinear horizontal polynomial
at exactly one path length, before any matrix-norm input is applied. -/
theorem evaluate_pathLevel {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (b : ℕ → ℝ) (hb : b 1 = 0) (D : ℕ) (f : DerivationTree →₀ ℝ) (l : ℕ) :
    evaluate v (pathLevel b D f l) =
      b 0 • seedLevel v l + verticalLevel v l (properHorizontalPolynomial b D f) := by
  rw [pathLevel_eq_arities, map_sum]
  simp only [properHorizontalPolynomial, map_sum, Finset.sum_filter]
  have hs (j : Fin (D + 1)) :
      evaluate v (pathArity b f l j.val) =
        (if j = 0 then b 0 • seedLevel v l else 0) +
        (if 2 ≤ j.val then b j.val • verticalLevel v l (properHorizontalChain f j.val) else 0) := by
    by_cases h0 : j = 0
    · subst j
      simpa only [Fin.val_zero, ite_true, Nat.reduceLeDiff, ite_false, add_zero]
        using evaluate_pathArity_zero v b f l
    · by_cases h1 : j.val = 1
      · simp [h0, h1, pathArity_one b hb]
      · have h2 : 2 ≤ j.val := by have hv : j.val ≠ 0 := fun h => h0 (Fin.ext h); omega
        simp only [h0, h2, ite_false, ite_true, zero_add]
        exact evaluate_pathArity_pos v b f l j.val (by omega)
  rw [Finset.sum_congr rfl (fun j _ => hs j), Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs <;> simp

/-- The two additional path levels enlarge graph size only by two squares. -/
theorem pathLevel_support_cost (b : ℕ → ℝ) (D S : ℕ) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, t.cost ≤ S) (l : ℕ)
    (t : DerivationTree) (ht : t ∈ (pathLevel b D f l).support) :
    t.cost ≤ 1 + l + D * S := by
  obtain ⟨a, rfl⟩ := pathLevel_support_exists b D f l t ht
  apply DerivationTree.outer_cost_le
  · simpa only [List.length_ofFn] using Nat.le_of_lt_succ a.1.isLt
  · intro u hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
    exact hf _ (a.2 i).property

/-- A coefficient-square bound, without critical calibration, suffices for
geometric decay at each fixed path length. This allows the parent polynomial
and retained child expansion to have different coefficients.

Paper: Quantitative-sharpening note §6.2: vertical records. -/
theorem scaled_pathLevel_leadingVariance_le (b : ℕ → ℝ) (hb : b 1 = 0)
    (D L : ℕ) (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    {γ B : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hM : orderedMass γ f ≤ 1)
    (hB : ∑ j : Fin (D + 1), b j.val ^ 2 ≤ B)
    (a : ℝ) (ha : |a| ≤ 32) (l : ℕ) (hl : L ≤ l + 1) :
    leadingVariance γ (a • pathLevel b D f l) ≤ 1024 * B * γ ^ L := by
  have hB0 : 0 ≤ B := (Finset.sum_nonneg (fun j _ => sq_nonneg (b j.val))).trans hB
  have hv := (leadingVariance_le _ (pathLevel_support_proper b hb D f hf l) hγ).trans
    (pathLevel_mass_le γ hγ b D f hM l)
  have hvB : leadingVariance γ (pathLevel b D f l) ≤ B * γ ^ L := by
    apply hv.trans
    calc
      γ ^ (l + 1) * (∑ j : Fin (D + 1), b j.val ^ 2) ≤ γ ^ (l + 1) * B :=
        mul_le_mul_of_nonneg_left hB (pow_nonneg hγ _)
      _ ≤ γ ^ L * B := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hγ hγ1 hl) hB0
      _ = _ := mul_comm _ _
  rw [leadingVariance_smul]
  have ha2 : a ^ 2 ≤ 1024 := by nlinarith [sq_abs a, abs_nonneg a]
  calc
    _ ≤ a ^ 2 * (B * γ ^ L) := mul_le_mul_of_nonneg_left hvB (sq_nonneg a)
    _ ≤ 1024 * (B * γ ^ L) := mul_le_mul_of_nonneg_right ha2 (mul_nonneg hB0 (pow_nonneg hγ _))
    _ = _ := by ring

end EllipsoidFitting.Graph.VerticalTailVariance

end
