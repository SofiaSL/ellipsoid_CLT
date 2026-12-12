import roadmap.critical_weighted_second

/-! # Recovering a clipped second moment from bounded score weights -/

open MeasureTheory
open scoped ENNReal
namespace EllipsoidFitting.Roadmap.CriticalGram

/-- It suffices to test the first absolute moment against a bounded density.
Only weights whose second moment exceeds the desired bound need to be tested. -/
theorem clipped_score_of_weighted_first {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Q : Ω → ℝ} (qm : Measurable Q) (qL : MemLp Q 2 μ) {D M : ℝ} (hd : 0< D) (hm : 0≤ M)
    (test : ∀ y : Ω → ℝ, Measurable y → MemLp y 2 μ → scoreMeasure μ y ≤ μ →
      let s := Real.sqrt (∫v,(y v)^2 ∂μ)
      M < s → (∫v, |Q v| ∂scoreMeasure μ y) ≤ D*s*M) :
    (∫v,min ((Q v)^2) (D^2) ∂μ) ≤ D^2*M^2 := by
  let y := fun v => min |Q v| D/D
  have ym : Measurable y := (qm.abs.min measurable_const).div_const _
  have hy v : 0≤ y v := div_nonneg (le_min (abs_nonneg _) hd.le) hd.le
  have hy1 v : y v≤1 := (div_le_one hd).mpr (min_le_right ..)
  have hyQ v : D*y v≤|Q v| := by
    dsimp only [y]
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ hd.ne']
    exact min_le_left .. 
  have hY : MemLp y 2 μ := MemLp.of_bound ym.aestronglyMeasurable 1 (ae_of_all μ fun v => by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hy v)] using hy1 v)
  have hν : scoreMeasure μ y ≤ μ := by
    change μ.withDensity _ ≤ μ
    calc
      _ ≤ μ.withDensity 1 := withDensity_mono (ae_of_all μ fun v => by
        change ENNReal.ofReal |y v| ≤ 1
        rw [abs_of_nonneg (hy v),←ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hy1 v))
      _ = μ := withDensity_one
  let s := Real.sqrt (∫v,(y v)^2 ∂μ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2=∫v,(y v)^2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have bound : s≤ M := by
    by_contra! hn
    have upper := test y ym hY hν hn
    have qabs : MemLp (fun v => |Q v|) 2 μ := by simpa only [Real.norm_eq_abs] using qL.norm
    have prod : Integrable (fun v => |y v| * |Q v|) μ := by
      have ya : MemLp (fun v => |y v|) 2 μ := by simpa only [Real.norm_eq_abs] using hY.norm
      exact ya.integrable_mul qabs
    have low : D*s^2 ≤ ∫v, |Q v| ∂scoreMeasure μ y := by
      rw [hs2,←integral_const_mul,integral_scoreMeasure y _ ym]
      apply integral_mono (hY.integrable_sq.const_mul _) prod
      intro v
      change D*(y v)^2 ≤ |y v| * |Q v|
      rw [abs_of_nonneg (hy v)]
      calc D*(y v)^2 = y v*(D*y v) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (hyQ v) (hy v)
    have hmain : D*s*s ≤ D*s*M := (le_of_eq (by ring : D*s*s=D*s^2)).trans (low.trans upper)
    exact hn.not_ge (le_of_mul_le_mul_left hmain (mul_pos hd (hm.trans_lt hn)))
  have eq (v) : min ((Q v)^2) (D^2)=D^2*(y v)^2 := by
    have ha : (min |Q v| D)^2 = min ((Q v)^2) (D^2) := by
      rcases le_total |Q v| D with h|h
      · rw [min_eq_left h,min_eq_left (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2),sq_abs]
      · rw [min_eq_right h,min_eq_right (by simpa only [sq_abs] using pow_le_pow_left₀ hd.le h 2)]
    rw [←ha]; dsimp only [y]; field_simp
  simp only [eq,integral_const_mul,←hs2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs bound 2) (sq_nonneg _)

end EllipsoidFitting.Roadmap.CriticalGram
