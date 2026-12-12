import roadmap.critical_escape_marked_words
import roadmap.critical_mixed_leaf_fresh

/-! # Harmonic accumulation of collision moments on the activation horizon

An eighth or fourth trace at each location controls the weighted sum of
operator norms on one Gaussian sample. The harmonic weights cost a logarithm
in the radius. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof Quantitative.polynomialWitness

/-- A majorant for the fourth power of each operator norm gives a harmonic
bound for the whole family, including dependent locations. -/
theorem activation_fourth_failure {d m D : ℕ} (A : ℕ → (Fin m → Fin d → ℝ) → Mat d)
    {u r : ℝ} (hu : 0 < u) (hr : 0 < r)
    (hZ : ∀ s ∈ Finset.Ico 1 D, ∃ Z : (Fin m → Fin d → ℝ) → ℝ,
      (∀ v, ‖A s v‖^4 ≤ Z v) ∧ Integrable Z (gaussianSample d m) ∧
        (∫ v, Z v ∂gaussianSample d m) ≤ u^4) :
    gaussianSample d m {v | ¬ (∑ s ∈ Finset.Ico 1 D, ‖A s v‖/((s:ℝ)+1)) ≤ r} ≤
      ENNReal.ofReal (((∑ s ∈ Finset.Ico 1 D, u/((s:ℝ)+1))/r)^4) := by
  classical
  let Z s := if hs : s ∈ Finset.Ico 1 D then (hZ s hs).choose else fun _ => (0:ℝ)
  have spec s (hs : s ∈ Finset.Ico 1 D) :
      (∀ v, ‖A s v‖^4 ≤ Z s v) ∧ Integrable (Z s) (gaussianSample d m) ∧
        (∫ v, Z s v ∂gaussianSample d m) ≤ u^4 := by
    simpa only [Z,dite_eq_left hs] using (hZ s hs).choose_spec
  apply gaussian_fourth_budget_failure _ _ (fun s v => Z s v/((s:ℝ)+1)^4)
    hr _ (fun s _ => div_pos hu (by positivity)) (fun s _ v => by positivity)
  · intro s hs v
    rw [div_pow]
    exact div_le_div_of_nonneg_right ((spec s hs).1 v) (by positivity)
  · exact fun s hs => (spec s hs).2.1.div_const _
  · intro s hs
    rw [integral_div,div_pow]
    exact div_le_div_of_nonneg_right (spec s hs).2.2 (by positivity)

private theorem harmonic_budget (D : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∑ s ∈ Finset.Ico 1 D, u/((s:ℝ)+1) ≤ u*(1+Real.log D) := by
  simp_rw [div_eq_mul_inv]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hu
  calc
    _ ≤ ∑ s ∈ Finset.Ico 1 D, (s:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro s hs
      exact inv_anti₀ (by exact_mod_cast (Finset.mem_Ico.mp hs).1 : (0:ℝ) < s) (by linarith)
    _ ≤ ∑ s ∈ Finset.Icc 1 D, (s:ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => Finset.mem_Icc.mpr
        ⟨(Finset.mem_Ico.mp hs).1,(Finset.mem_Ico.mp hs).2.le⟩) (fun s _ _ => by positivity)
    _ ≤ 1+Real.log D := by
      simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log D

/-- Per-location eighth or fourth moments with norm scale d^(-b) give the
weighted activation bound at every strictly slower rate d^(-a). -/
theorem activation_weighted_of_moment_powers {ε a b : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hab : a < b)
    {m : ℕ → ℕ} (X : (d : ℕ) → ℕ → (Fin (m d) → Fin d → ℝ) → Mat d)
    (hX : ∀ d s i j, IsPolyFn (fun v => X d s v i j))
    (hm : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico 1 (12*degree ε d+2),
      let A := X d s
      (∫ v, ((A v*(A v).transpose)^4).trace ∂gaussianSample d (m d)) ≤ 2*(d:ℝ)^(-(8*b)) ∨
      (∫ v, ((A v*(A v).transpose)^2).trace ∂gaussianSample d (m d)) ≤ 3*(d:ℝ)^(-(4*b))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑ s ∈ Finset.Ico 1 (12*degree ε d+2),
        ‖X d s v‖/((s:ℝ)+1) ≤ (d:ℝ)^(-a)) := by
  let η := (b-a)/2
  have hη : 0 < η := by dsimp [η]; linarith
  have hz := (tendsto_rpow_neg_atTop hη).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply feedback_good_of_rate (r := fun d => ENNReal.ofReal (((d:ℝ)^(-η))^4))
    (by simpa only [Function.comp_def,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,ENNReal.ofReal_zero]
        using ENNReal.tendsto_ofReal (hz.pow 4))
  filter_upwards [hm, HorizontalTasks.activation_harmonic_subpower hε hu hη,
    eventually_ge_atTop (1:ℕ)] with d hm hh hd
  let D := 12*degree ε d+2
  let A := X d
  let u := 2*(d:ℝ)^(-b)
  let r := (d:ℝ)^(-a)
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hu' : 0< u := by dsimp [u]; positivity
  have hr : 0< r := Real.rpow_pos_of_pos hd0 _
  have hpow : u^4 = 16*(d:ℝ)^(-(4*b)) := by
    dsimp [u]
    rw [mul_pow,← Real.rpow_mul_natCast hd0.le]
    norm_num
    ring_nf
  apply (activation_fourth_failure A hu' hr (D := D) ?_).trans
  · apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun s _ => by positivity) hr.le)
    apply (div_le_iff₀ hr).mpr
    have hlog : 0 ≤ 1+Real.log D := by
      have h := Real.log_nonneg (show (1:ℝ) ≤ D by exact_mod_cast (show 1 ≤ D by dsimp [D]; omega))
      linarith
    have hh' : 2*(1+Real.log D) ≤ (d:ℝ)^η :=
      (mul_le_mul_of_nonneg_right (show 2 ≤ 4*Real.exp 2 by linarith [Real.add_one_le_exp (2:ℝ)]) hlog).trans hh
    calc
      _ ≤ u*(1+Real.log D) := harmonic_budget D hu'.le
      _ = (2*(1+Real.log D))*(d:ℝ)^(-b) := by dsimp [u]; ring
      _ ≤ (d:ℝ)^η*(d:ℝ)^(-b) := mul_le_mul_of_nonneg_right hh' (by positivity)
      _ = (d:ℝ)^(-η)*r := by dsimp only [r]; rw [← Real.rpow_add hd0,← Real.rpow_add hd0]; congr 1; dsimp [η]; ring
  · intro s hs
    let T := fun (k : ℕ) (v : Fin (m d) → Fin d → ℝ) => ((A s v*(A s v).transpose)^k).trace
    have hi k : Integrable (T k) (gaussianSample d (m d)) := by
      apply (IsPolyFn.trace_pow (fun i j => ?_) k).integrable
      simp only [Matrix.mul_apply,Matrix.transpose_apply]
      exact IsPolyFn.sum _ fun j' _ =>
        (hX d s i j').mul (hX d s j j')
    rcases hm s hs with h8 | h4
    · let t := (d:ℝ)^(-(4*b))
      have ht : 0 < t := Real.rpow_pos_of_pos hd0 _
      have he v : ‖A s v‖^8 ≤ T 4 v := norm_four_mul_le_trace_mul_transpose (A s v) (q:=2) (by decide)
      have hm8 : (∫ v, T 4 v ∂gaussianSample d (m d)) ≤ 2*t^2 := by
        dsimp only [t]
        rw [← Real.rpow_mul_natCast hd0.le]
        rw [show (-(4*b))*((2:ℕ):ℝ) = -(8*b) by push_cast; ring]
        exact h8
      refine ⟨fun v => t + T 4 v/t, ?_, (integrable_const _).add ((hi 4).div_const t), ?_⟩
      · intro v
        have hn : 0 ≤ T 4 v := (by positivity : 0 ≤ ‖A s v‖^8).trans (he v)
        rcases le_total (‖A s v‖^4) t with h | h
        · exact h.trans (le_add_of_nonneg_right (div_nonneg hn ht.le))
        · have h' : ‖A s v‖^4 * t ≤ T 4 v :=
            (mul_le_mul_of_nonneg_left h (by positivity)).trans ((by ring : ‖A s v‖^4 * ‖A s v‖^4 = ‖A s v‖^8).le.trans (he v))
          exact ((le_div_iff₀ ht).mpr h').trans (le_add_of_nonneg_left ht.le)
      · rw [integral_add (integrable_const _) ((hi 4).div_const _),integral_const,probReal_univ,one_smul,integral_div,hpow]
        have hdiv : (∫ v, T 4 v ∂gaussianSample d (m d))/t ≤ 2*t :=
          (div_le_iff₀ ht).mpr (hm8.trans_eq (by ring))
        change t + _ ≤ 16*t
        linarith
    · refine ⟨T 2, fun v => norm_four_mul_le_trace_mul_transpose (A s v) (q:=1) (by decide), hi 2, ?_⟩
      rw [hpow]
      exact h4.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

/-- The first location can be controlled in probability even if its raw
moments have an uncontrolled contribution from exceptional samples. -/
theorem activation_weighted_of_first_good {ε a b c : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hab : a < b) (hbc : b < c) {m : ℕ → ℕ}
    (X : (d : ℕ) → ℕ → (Fin (m d) → Fin d → ℝ) → Mat d)
    (hX : ∀ d s i j, IsPolyFn (fun v => X d s v i j))
    (hfirst : GaussianSampleGood (fun d v => ‖X d 1 v‖ ≤ (d:ℝ)^(-b)))
    (hm : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico 2 (12*degree ε d+2),
      let A := X d s
      (∫ v, ((A v*(A v).transpose)^4).trace ∂gaussianSample d (m d)) ≤ 2*(d:ℝ)^(-(8*c)) ∨
      (∫ v, ((A v*(A v).transpose)^2).trace ∂gaussianSample d (m d)) ≤ 3*(d:ℝ)^(-(4*c))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑ s ∈ Finset.Ico 1 (12*degree ε d+2), ‖X d s v‖/((s:ℝ)+1) ≤ (d:ℝ)^(-a)) := by
  let Y := fun d s v => if s=1 then 0 else X d s v
  have hY d s i j : IsPolyFn (fun v => Y d s v i j) := by
    by_cases hs : s=1
    · simpa only [Y,hs,ite_true,Matrix.zero_apply] using (IsPolyFn.const (d:=d) (m:=m d) 0)
    · simpa only [Y,hs,ite_false] using hX d s i j
  have hlater := activation_weighted_of_moment_powers hε hu hbc Y hY (by
    filter_upwards [hm] with d hm s hs
    rcases eq_or_ne s 1 with rfl | h
    · left
      simp [Y]; positivity
    · simpa only [Y,h,ite_false] using hm s (Finset.mem_Ico.mpr
        ⟨by have := (Finset.mem_Ico.mp hs).1; omega,(Finset.mem_Ico.mp hs).2⟩))
  apply (hfirst.and hlater).mono
  have hc := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hc.eventually_ge_atTop 2,eventually_gt_atTop (0:ℕ)] with d hd hd0 v h
  have hd' : (0:ℝ)< d := by exact_mod_cast hd0
  change 2 ≤ (d:ℝ)^(b-a) at hd
  let I := Finset.Ico 1 (12*degree ε d+2)
  have hpart (s : ℕ) : ‖X d s v‖/((s:ℝ)+1) ≤
      ‖Y d s v‖/((s:ℝ)+1) + (if s=1 then ‖X d 1 v‖ else 0) := by
    by_cases he : s=1
    · subst s
      simp only [Y,ite_true,norm_zero,zero_div,zero_add,Nat.cast_one]
      exact div_le_self (norm_nonneg _) (by norm_num)
    · simp [Y,he]
  have hsum := Finset.sum_le_sum (s:=I) (fun s _ => hpart s)
  rw [Finset.sum_add_distrib] at hsum
  have h1 : 1 ∈ I := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
  simp only [Finset.sum_ite_eq',h1,ite_true] at hsum
  apply hsum.trans ((add_le_add h.2 h.1).trans _)
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hd'.le (-b))).trans_eq
  rw [← Real.rpow_add hd']
  congr 1
  ring

/-- An eighth trace at scale d^(-11/5) or a fourth trace at scale
d^(-11/10) controls the summed operator norms at radius d^(-4/15).
The choice of trace order can differ from location to location. -/
theorem activation_weighted_of_moments {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} (X : (d : ℕ) → ℕ → (Fin (m d) → Fin d → ℝ) → Mat d)
    (hX : ∀ d s i j, IsPolyFn (fun v => X d s v i j))
    (hm : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico 1 (12*degree ε d+2),
      let A := X d s
      (∫ v, ((A v*(A v).transpose)^4).trace ∂gaussianSample d (m d)) ≤ 2*(d:ℝ)^(-(11/5:ℝ)) ∨
      (∫ v, ((A v*(A v).transpose)^2).trace ∂gaussianSample d (m d)) ≤ 3*(d:ℝ)^(-(11/10:ℝ))) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑ s ∈ Finset.Ico 1 (12*degree ε d+2),
        ‖X d s v‖/((s:ℝ)+1) ≤ (d:ℝ)^(-(4/15:ℝ))) := by
  apply activation_weighted_of_moment_powers (a := 4/15) (b := 11/40) hε hu (by norm_num) X hX
  norm_num only [show 8*(11/40:ℝ)=11/5 by norm_num, show 4*(11/40:ℝ)=11/10 by norm_num]
  exact hm

end EllipsoidFitting.Roadmap.ProfileEscape
