import Mathlib

/-!
# Fourth moment of a sum of independent centered variables

`iIndep_sum_fourth_moment`: if `X i` (`i ∈ s`) are independent and measurable, all their powers up
to `4` are integrable, `E Xᵢ = 0`, `E Xᵢ² = vᵢ` and `E Xᵢ⁴ ≤ K vᵢ²` with `K ≥ 3`, then
`E (∑ Xᵢ)⁴ ≤ K (∑ vᵢ)²` (and `E (∑ Xᵢ)² = ∑ vᵢ`).
-/

open MeasureTheory ProbabilityTheory Finset

namespace EllipsoidFitting.TighterWindow

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem integrable_pow_add_of_indep {S X : Ω → ℝ} (hSX : IndepFun S X μ)
    (hS : ∀ j ≤ 4, Integrable (fun ω => S ω ^ j) μ) (hX : ∀ j ≤ 4, Integrable (fun ω => X ω ^ j) μ)
    {m : ℕ} (hm : m ≤ 4) : Integrable (fun ω => (S ω + X ω) ^ m) μ := by
  have e : (fun ω => (S ω + X ω) ^ m) =
      fun ω => ∑ j ∈ range (m + 1), S ω ^ j * X ω ^ (m - j) * (m.choose j) := by
    funext ω; rw [add_pow]
  rw [e]
  refine integrable_finsetSum _ fun j hj => ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hind : IndepFun (fun ω => S ω ^ j) (fun ω => X ω ^ (m - j)) μ :=
    hSX.comp (measurable_id.pow_const j) (measurable_id.pow_const (m - j))
  exact (hind.integrable_mul (hS j (by omega)) (hX (m - j) (by omega))).mul_const _

theorem moments_add_of_indep {S X : Ω → ℝ} (hSX : IndepFun S X μ)
    (hSm : Measurable S) (hXm : Measurable X)
    (hS : ∀ j ≤ 4, Integrable (fun ω => S ω ^ j) μ) (hX : ∀ j ≤ 4, Integrable (fun ω => X ω ^ j) μ)
    (hS1 : ∫ ω, S ω ∂μ = 0) (hX1 : ∫ ω, X ω ∂μ = 0) :
    ∫ ω, (S ω + X ω) ^ 2 ∂μ = ∫ ω, S ω ^ 2 ∂μ + ∫ ω, X ω ^ 2 ∂μ ∧
    ∫ ω, (S ω + X ω) ^ 4 ∂μ =
      ∫ ω, S ω ^ 4 ∂μ + 6 * (∫ ω, S ω ^ 2 ∂μ) * (∫ ω, X ω ^ 2 ∂μ) + ∫ ω, X ω ^ 4 ∂μ := by
  have ip : ∀ a b : ℕ, a ≤ 4 → b ≤ 4 →
      Integrable (fun ω => S ω ^ a * X ω ^ b) μ := fun a b ha hb =>
    (hSX.comp (measurable_id.pow_const a) (measurable_id.pow_const b)).integrable_mul
      (hS a ha) (hX b hb)
  have ep : ∀ a b : ℕ, ∫ ω, S ω ^ a * X ω ^ b ∂μ = (∫ ω, S ω ^ a ∂μ) * ∫ ω, X ω ^ b ∂μ :=
    fun a b => (hSX.comp (measurable_id.pow_const a) (measurable_id.pow_const b)).integral_fun_mul_eq_mul_integral
      ((hSm.pow_const a).aestronglyMeasurable) ((hXm.pow_const b).aestronglyMeasurable)
  have p1 : ∀ ω, S ω = S ω ^ 1 * X ω ^ 0 := fun ω => by simp
  constructor
  · have e : (fun ω => (S ω + X ω) ^ 2) = fun ω =>
        S ω ^ 2 * X ω ^ 0 + 2 * (S ω ^ 1 * X ω ^ 1) + S ω ^ 0 * X ω ^ 2 := by
      funext ω; ring
    have a1 := ip 2 0 (by norm_num) (by norm_num)
    have a2 : Integrable (fun ω => 2 * (S ω ^ 1 * X ω ^ 1)) μ :=
      (ip 1 1 (by norm_num) (by norm_num)).const_mul 2
    have a12 : Integrable (fun ω => S ω ^ 2 * X ω ^ 0 + 2 * (S ω ^ 1 * X ω ^ 1)) μ := a1.add a2
    rw [e, integral_add a12 (ip 0 2 (by norm_num) (by norm_num)), integral_add a1 a2,
      integral_const_mul, ep 1 1, ep 2 0, ep 0 2]
    simp only [pow_one, pow_zero, mul_one, one_mul, integral_const, probReal_univ, smul_eq_mul]
    rw [hS1]; ring
  · have e : (fun ω => (S ω + X ω) ^ 4) = fun ω =>
        S ω ^ 4 * X ω ^ 0 + 4 * (S ω ^ 3 * X ω ^ 1) + 6 * (S ω ^ 2 * X ω ^ 2) +
          4 * (S ω ^ 1 * X ω ^ 3) + S ω ^ 0 * X ω ^ 4 := by
      funext ω; ring
    have i40 := ip 4 0 (by norm_num) (by norm_num)
    have i31 : Integrable (fun ω => 4 * (S ω ^ 3 * X ω ^ 1)) μ :=
      (ip 3 1 (by norm_num) (by norm_num)).const_mul 4
    have i22 : Integrable (fun ω => 6 * (S ω ^ 2 * X ω ^ 2)) μ :=
      (ip 2 2 (by norm_num) (by norm_num)).const_mul 6
    have i13 : Integrable (fun ω => 4 * (S ω ^ 1 * X ω ^ 3)) μ :=
      (ip 1 3 (by norm_num) (by norm_num)).const_mul 4
    have i04 := ip 0 4 (by norm_num) (by norm_num)
    have j2 : Integrable (fun ω => S ω ^ 4 * X ω ^ 0 + 4 * (S ω ^ 3 * X ω ^ 1)) μ := i40.add i31
    have j3 : Integrable (fun ω => S ω ^ 4 * X ω ^ 0 + 4 * (S ω ^ 3 * X ω ^ 1) +
        6 * (S ω ^ 2 * X ω ^ 2)) μ := j2.add i22
    have j4 : Integrable (fun ω => S ω ^ 4 * X ω ^ 0 + 4 * (S ω ^ 3 * X ω ^ 1) +
        6 * (S ω ^ 2 * X ω ^ 2) + 4 * (S ω ^ 1 * X ω ^ 3)) μ := j3.add i13
    rw [e, integral_add j4 i04, integral_add j3 i13, integral_add j2 i22, integral_add i40 i31,
      integral_const_mul, integral_const_mul, integral_const_mul,
      ep 3 1, ep 2 2, ep 1 3, ep 4 0, ep 0 4]
    simp only [pow_one, pow_zero, mul_one, one_mul, integral_const, probReal_univ, smul_eq_mul]
    rw [hS1, hX1]; ring

/-- Fourth moment of an independent centered sum. -/
theorem iIndep_sum_fourth_moment {X : ι → Ω → ℝ} (hind : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i)) (hint : ∀ i, ∀ j ≤ 4, Integrable (fun ω => X i ω ^ j) μ)
    (h1 : ∀ i, ∫ ω, X i ω ∂μ = 0) {K : ℝ} (hK : 3 ≤ K)
    (h4 : ∀ i, ∫ ω, X i ω ^ 4 ∂μ ≤ K * (∫ ω, X i ω ^ 2 ∂μ) ^ 2) (s : Finset ι) :
    (∀ j ≤ 4, Integrable (fun ω => (∑ i ∈ s, X i ω) ^ j) μ) ∧
    ∫ ω, (∑ i ∈ s, X i ω) ∂μ = 0 ∧
    ∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ∧
    ∫ ω, (∑ i ∈ s, X i ω) ^ 4 ∂μ ≤ K * (∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun j _ => ?_, by simp, by simp, by simp⟩
    simp
  | insert i s hi ih =>
    obtain ⟨hI, hE1, hE2, hE4⟩ := ih
    have hindep : IndepFun (fun ω => ∑ j ∈ s, X j ω) (X i) μ := by
      have := hind.indepFun_finsetSum_of_notMem hmeas hi
      convert this using 1
      funext ω; simp [Finset.sum_apply]
    have hSm : Measurable fun ω => ∑ j ∈ s, X j ω := Finset.measurable_sum _ fun j _ => hmeas j
    simp only [sum_insert hi]
    have hcomm : ∀ ω, X i ω + ∑ j ∈ s, X j ω = (∑ j ∈ s, X j ω) + X i ω := fun ω => add_comm _ _
    simp_rw [hcomm]
    obtain ⟨m2, m4⟩ := moments_add_of_indep hindep hSm (hmeas i) hI (hint i) hE1 (h1 i)
    have hv : 0 ≤ ∫ ω, X i ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    have hb : 0 ≤ ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂μ :=
      sum_nonneg fun j _ => integral_nonneg fun ω => sq_nonneg _
    refine ⟨fun j hj => integrable_pow_add_of_indep hindep hI (hint i) hj, ?_, ?_, ?_⟩
    · rw [integral_add (by simpa using hI 1 (by norm_num)) (by simpa using hint i 1 (by norm_num)),
        hE1, h1 i, add_zero]
    · rw [m2, hE2]; ring
    · rw [m4, hE2]
      have := h4 i
      nlinarith [mul_nonneg hb hv]

end EllipsoidFitting.TighterWindow
