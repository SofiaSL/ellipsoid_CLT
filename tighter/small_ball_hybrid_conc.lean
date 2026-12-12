import Mathlib
import tighter.small_ball_hybrid_defs

/-!
# Hybrid small ball: Gaussian concentration for functions Lipschitz on a good set (worker A10)

`tail_of_lipschitzOn`: if `0 ≤ F ≤ 1` is measurable and Euclidean-`L`-Lipschitz on a measurable
set `K`, then under the standard Gaussian
`P(F ≥ E F + P(Kᶜ) + t) ≤ P(Kᶜ) + exp(-t² / (2 L²))`.
Proof: McShane extension of `F|K`, clamp to `[0,1]`, apply `tis_upper`, union bound.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace EllipsoidFitting.TighterWindow.Hybrid.Conc

open EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Concentration

lemma dist_toLp_eq {N : ℕ} (x y : Fin N → ℝ) :
    dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin N)) (WithLp.toLp 2 y) =
      Real.sqrt (∑ c, (x c - y c) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Real.dist_eq, sq_abs]

lemma euclidLip_clamp01 {N : ℕ} {f : (Fin N → ℝ) → ℝ} {L : ℝ} (hf : EuclidLip f L) :
    EuclidLip (fun x => max (min (f x) 1) 0) L := fun x y =>
  ((abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans
    (by simp))).trans (hf x y)

theorem tail_of_lipschitzOn {N : ℕ} {F : (Fin N → ℝ) → ℝ} (hFm : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1) {K : Set (Fin N → ℝ)} (hK : MeasurableSet K)
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x ∈ K, ∀ y ∈ K, |F x - F y| ≤ L * Real.sqrt (∑ c, (x c - y c) ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    stdGaussianPi N {x | (∫ y, F y ∂stdGaussianPi N) + (stdGaussianPi N).real Kᶜ + t ≤ F x} ≤
      ENNReal.ofReal ((stdGaussianPi N).real Kᶜ) +
        ENNReal.ofReal (Real.exp (-(t ^ 2) / (2 * L ^ 2))) := by
  set μ := stdGaussianPi N
  -- McShane extension on Euclidean space
  set f' : EuclideanSpace ℝ (Fin N) → ℝ := fun z => F (WithLp.ofLp z)
  set s : Set (EuclideanSpace ℝ (Fin N)) := {z | WithLp.ofLp z ∈ K}
  have hf' : LipschitzOnWith (Real.toNNReal L) f' s := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ hL.le, Real.dist_eq]
    have := hlip _ hx _ hy
    have hd := dist_toLp_eq (WithLp.ofLp x) (WithLp.ofLp y)
    simp only [WithLp.toLp_ofLp] at hd
    rw [hd]; exact this
  obtain ⟨g, hg, hfg⟩ := hf'.extend_real
  set G : (Fin N → ℝ) → ℝ := fun x => g (WithLp.toLp 2 x)
  have hG : EuclidLip G L := fun x y => by
    have := hg.dist_le_mul (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    rw [Real.coe_toNNReal _ hL.le, Real.dist_eq, dist_toLp_eq] at this
    exact this
  have hGK : ∀ x ∈ K, G x = F x := fun x hx => by
    have := hfg (show WithLp.toLp 2 x ∈ s from hx)
    simp only [f'] at this
    exact this.symm
  set H : (Fin N → ℝ) → ℝ := fun x => max (min (G x) 1) 0
  have hH : EuclidLip H L := euclidLip_clamp01 hG
  have hHc : Continuous H := hH.continuous hL.le
  have hHK : ∀ x ∈ K, H x = F x := fun x hx => by
    simp only [H, hGK x hx, min_eq_left (hF1 x), max_eq_left (hF0 x)]
  have hH1 : ∀ x, H x ≤ 1 := fun x => max_le (min_le_right _ _) zero_le_one
  have hH0 : ∀ x, 0 ≤ H x := fun x => le_max_right _ _
  -- E H ≤ E F + P(Kᶜ)
  have hFi : Integrable F μ := Integrable.of_bound hFm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 x)]; exact hF1 x)
  have hHi : Integrable H μ := Integrable.of_bound hHc.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hH0 x)]; exact hH1 x)
  have hIi : Integrable (Kᶜ.indicator (1 : (Fin N → ℝ) → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hK.compl
  have hEH : ∫ y, H y ∂μ ≤ (∫ y, F y ∂μ) + μ.real Kᶜ := by
    rw [← integral_indicator_one hK.compl, ← integral_add hFi hIi]
    refine integral_mono hHi (hFi.add hIi) fun x => ?_
    by_cases hx : x ∈ K
    · have : x ∉ Kᶜ := fun h => h hx
      simp [Set.indicator_of_notMem this, hHK x hx]
    · simp only [Set.indicator_of_mem (show x ∈ Kᶜ from hx), Pi.one_apply]
      linarith [hH1 x, hF0 x]
  -- inclusion and union bound
  have hsub : {x | (∫ y, F y ∂μ) + μ.real Kᶜ + t ≤ F x} ⊆
      Kᶜ ∪ {x | t ≤ H x - ∫ y, H y ∂μ} := by
    intro x hx
    by_cases hxK : x ∈ K
    · right
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [hHK x hxK]; linarith
    · left; exact hxK
  have htis := tis_upper (n := N) hL hH t
  rw [max_eq_left ht] at htis
  calc μ {x | (∫ y, F y ∂μ) + μ.real Kᶜ + t ≤ F x}
      ≤ μ (Kᶜ ∪ {x | t ≤ H x - ∫ y, H y ∂μ}) := measure_mono hsub
    _ ≤ μ Kᶜ + μ {x | t ≤ H x - ∫ y, H y ∂μ} := measure_union_le _ _
    _ ≤ _ := by
      rw [ofReal_measureReal]
      exact add_le_add le_rfl htis

end EllipsoidFitting.TighterWindow.Hybrid.Conc
