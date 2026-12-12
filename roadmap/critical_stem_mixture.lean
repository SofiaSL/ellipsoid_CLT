import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic

/-! # Products of a finite sum with one surviving coefficient

The probability space and the random variables may vary with the
sample count. Joint moment convergence at fixed indices suffices
to discard all terms whose scalar coefficients vanish.
-/

open Filter Topology MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Roadmap.Backtrack

theorem finite_word_mixture_limit {H W : Type*} [Fintype H] [Fintype W]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] (μ : (m : ℕ) → Measure (Ω m))
    (w₀ : W) (a : H → W → ℕ → ℝ) (a₀ : H → ℝ) (X : H → W → (m : ℕ) → Ω m → ℝ)
    (ha : ∀ h w, Tendsto (a h w) atTop (𝓝 (if w = w₀ then a₀ h else 0)))
    (hI : ∀ m (w : H → W), Integrable (fun x => ∏ h, X h (w h) m x) (μ m))
    (hlim : ∀ w : H → W, ∃ C : ℝ, Tendsto
      (fun m => ∫ x, ∏ h, X h (w h) m x ∂μ m) atTop (𝓝 C))
    {C₀ : ℝ} (htop : Tendsto (fun m => ∫ x, ∏ h, X h w₀ m x ∂μ m) atTop (𝓝 C₀)) :
    Tendsto (fun m => ∫ x, ∏ h, ∑ w : W, a h w m * X h w m x ∂μ m)
      atTop (𝓝 ((∏ h, a₀ h)*C₀)) := by
  classical
  choose C hC using hlim
  let top : H → W := fun _ => w₀
  have hdest : (∑ w : H → W, (∏ h, if w h = w₀ then a₀ h else 0) * C w) =
      (∏ h, a₀ h)*C₀ := by
    rw [Finset.sum_eq_single top]
    · have hc : C top = C₀ := tendsto_nhds_unique (hC top) htop
      simp only [top, ite_true] at ⊢
      exact congrArg (fun z => (∏ h, a₀ h)*z) hc
    · intro w _ hw
      obtain ⟨h,hh⟩ := Function.ne_iff.mp hw
      rw [Finset.prod_eq_zero (Finset.mem_univ h) (ite_eq_right (show w h ≠ w₀ from hh)), zero_mul]
    · simp
  rw [← hdest]
  have h := tendsto_finsetSum (Finset.univ : Finset (H → W)) (fun w _ =>
    (tendsto_finsetProd Finset.univ (fun h _ => ha h (w h))).mul (hC w))
  apply h.congr'
  refine .of_forall fun m => ?_
  have he (x : Ω m) : (∏ h, ∑ w : W, a h w m * X h w m x) =
      ∑ w : H → W, (∏ h, a h (w h) m) * ∏ h, X h (w h) m x := by
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.prod_mul_distrib)
  simp_rw [he]
  rw [integral_finsetSum _ (fun w _ => (hI m w).const_mul _)]
  simp only [integral_const_mul]

/-- Mixed-moment agreement implies agreement of every specified moment of
the sum of squared entries over a fixed finite set. The measures can vary
with the sample count. -/
theorem sum_of_squares_moment_difference {E : Type*} [Fintype E]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)] (μ : (m : ℕ) → Measure (Ω m))
    (q : ℕ) (P Q : (m : ℕ) → E → Ω m → ℝ) (b : ℝ)
    (hp : ∀ m, 0 < m → ∀ e : Fin q → E, Integrable (fun x => ∏ h, (P m (e h) x)^2) (μ m))
    (hq : ∀ m, 0 < m → ∀ e : Fin q → E, Integrable (fun x => ∏ h, (Q m (e h) x)^2) (μ m))
    (h : ∀ e : Fin q → E, Tendsto (fun m => (∫ x, ∏ h, (P m (e h) x)^2 ∂μ m) -
      b * (∫ x, ∏ h, (Q m (e h) x)^2 ∂μ m)) atTop (𝓝 0)) :
    Tendsto (fun m => (∫ x, (∑ e, (P m e x)^2)^q ∂μ m) -
      b * (∫ x, (∑ e, (Q m e x)^2)^q ∂μ m)) atTop (𝓝 0) := by
  classical
  have expand (f : E → ℝ) : (∑ e, (f e)^2)^q = ∑ e : Fin q → E, ∏ h, (f (e h))^2 := by
    calc _ = ∏ _ : Fin q, (∑ e, (f e)^2) := by simp
         _ = _ := Fintype.prod_sum _
  have hh := tendsto_finsetSum (Finset.univ : Finset (Fin q → E)) (fun e _ => h e)
  simp only [Finset.sum_const_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  simp_rw [expand]
  rw [integral_finsetSum _ (fun e _ => hp m hm e),integral_finsetSum _ (fun e _ => hq m hm e),
    Finset.mul_sum,Finset.sum_sub_distrib]

end EllipsoidFitting.Roadmap.Backtrack
