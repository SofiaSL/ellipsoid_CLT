import Mathlib
import tighter.small_ball_hybrid_defs

/-!
# Hybrid small ball: population `L¹` values of the rows (worker A10)

For both row types `b` (`true`: actual quadratic feature of the diagonal; `false`: Gaussian
reference row) and Hermitian `R`, `X ↦ ⟨Z_b(X), R⟩` is centered with second moment
`frobRidge R` and fourth moment `≤ 15 (frobRidge R)²`. Consequences: the two-sided bounds
`√(frobRidge R + c²)/(2√240) ≤ popRow d b R c ≤ √(frobRidge R + c²)`, a Lipschitz bound, and
continuity of `popRow` on Hermitian matrices.
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow.Hybrid.Pop

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Hybrid

/-! ### The diagonal law -/

theorem continuous_diagSeed (d : ℕ) : Continuous (diagSeed : Seed d → Fin d → ℝ) :=
  continuous_pi fun k => continuous_apply (k, k)

theorem measurable_diagSeed (d : ℕ) : Measurable (diagSeed : Seed d → Fin d → ℝ) :=
  (continuous_diagSeed d).measurable

theorem map_diagSeed (d : ℕ) : (seedLaw d).map diagSeed = stdGaussianPi d := by
  unfold stdGaussianPi
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_diagSeed d) (MeasurableSet.univ_pi hs)]
  have hpre : diagSeed ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun q : Fin d × Fin d => if q.1 = q.2 then s q.1 else Set.univ) := by
    ext X
    simp only [Set.mem_preimage, Set.mem_univ_pi, diagSeed]
    constructor
    · intro h q
      obtain ⟨a, b⟩ := q
      split_ifs with hq
      · simp only at hq; subst hq; exact h a
      · trivial
    · intro h k; simpa using h (k, k)
  rw [hpre, seedLaw, Measure.pi_pi, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Finset.prod_eq_single k]
  · simp
  · intro l _ hl; simp [Ne.symm hl]
  · simp

theorem integral_diagSeed {d : ℕ} (f : (Fin d → ℝ) → ℝ) (hf : Continuous f) :
    ∫ X, f (diagSeed X) ∂seedLaw d = ∫ g, f g ∂stdGaussianPi d := by
  rw [← map_diagSeed, integral_map (measurable_diagSeed d).aemeasurable hf.aestronglyMeasurable]

theorem measurePreserving_diagSeed (d : ℕ) :
    MeasurePreserving (diagSeed : Seed d → Fin d → ℝ) (seedLaw d) (stdGaussianPi d) :=
  ⟨measurable_diagSeed d, map_diagSeed d⟩

/-! ### The Gaussian row as a linear form -/

/-- Coefficients of `X ↦ ⟨gaussMat d X, R⟩`. -/
noncomputable def gcoef (d : ℕ) (R : SqMat d) : Fin d × Fin d → ℝ :=
  fun p => Real.sqrt (2 / d) * ((1 / 2 : ℝ) • (R + Rᵀ)) p.1 p.2

theorem frobPair_gaussMat (d : ℕ) (X : Seed d) (R : SqMat d) :
    frobPair (gaussMat d X) R = ∑ p, gcoef d R p * X p := by
  rw [Fintype.sum_prod_type]
  simp only [gaussMat, gcoef, seedMat, frobPair_apply, Matrix.smul_apply, Matrix.add_apply,
    transpose_apply, smul_eq_mul, Matrix.of_apply]
  have : ∑ i, ∑ j, X (j, i) * R i j = ∑ i, ∑ j, X (i, j) * R j i := by rw [Finset.sum_comm]
  calc ∑ i, ∑ j, Real.sqrt (2 / d) * (1 / 2 * (X (i, j) + X (j, i))) * R i j
      = Real.sqrt (2 / d) * (1 / 2) *
          (∑ i, ∑ j, X (i, j) * R i j + ∑ i, ∑ j, X (j, i) * R i j) := by
        simp only [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
    _ = _ := by
        rw [this]
        simp only [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring

theorem sum_gcoef_sq {d : ℕ} {R : SqMat d} (hR : R.IsHermitian) :
    ∑ p, gcoef d R p ^ 2 = frobRidge R := by
  have hT : Rᵀ = R := by ext i j; simpa using hR.apply i j
  have hS : (1 / 2 : ℝ) • (R + Rᵀ) = R := by
    rw [hT, ← two_smul ℝ R, smul_smul]; norm_num
  rw [Fintype.sum_prod_type]
  simp only [gcoef, hS, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / d)]
  unfold frobRidge
  simp only [mul_sum]

/-! ### Regularity -/

theorem continuous_frobPair_rowMap (d : ℕ) (b : Bool) (R : SqMat d) :
    Continuous fun X : Seed d => frobPair (rowMap d b X) R := by
  cases b
  · simp only [rowMap, Bool.false_eq_true, ite_false, frobPair_gaussMat]
    fun_prop
  · simp only [rowMap, ite_true]
    exact (continuous_frobPair_quadFeature R).comp (continuous_diagSeed d)

theorem memLp_frobPair_rowMap (d : ℕ) (b : Bool) (R : SqMat d) :
    MemLp (fun X => frobPair (rowMap d b X) R) 4 (seedLaw d) := by
  cases b
  · simp only [rowMap, Bool.false_eq_true, ite_false, frobPair_gaussMat]
    have hco : ∀ p : Fin d × Fin d, MemLp (fun y : Seed d => y p) 4 (seedLaw d) := fun p =>
      (memLp_id_gaussianReal (μ := 0) (v := 1) 4).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin d × Fin d => gaussianReal 0 1) p)
    exact memLp_finsetSum _ fun p _ => (hco p).const_mul _
  · simp only [rowMap, ite_true]
    exact (memLp_frobPair_quadFeature R).comp_measurePreserving (measurePreserving_diagSeed d)

theorem integrable_rowFun (d : ℕ) (b : Bool) (R : SqMat d) (c : ℝ) :
    Integrable (rowFun d b R c) (seedLaw d) :=
  (((memLp_const c).sub (memLp_frobPair_rowMap d b R)).integrable (by norm_num)).abs

/-! ### Moments -/

theorem moments_rowMap {d : ℕ} (hd : 0 < d) {R : SqMat d} (hR : R.IsHermitian) (b : Bool) :
    ∫ X, frobPair (rowMap d b X) R ∂seedLaw d = 0 ∧
    ∫ X, (frobPair (rowMap d b X) R) ^ 2 ∂seedLaw d = frobRidge R := by
  cases b
  · simp only [rowMap, Bool.false_eq_true, ite_false, frobPair_gaussMat]
    obtain ⟨-, m2, m1⟩ := linear_gaussian_moments (gcoef d R)
    exact ⟨m1, by rw [seedLaw, m2, sum_gcoef_sq hR]⟩
  · simp only [rowMap, ite_true]
    obtain ⟨m1, m2⟩ := actual_feature_moments hd hR
    have hc := continuous_frobPair_quadFeature (d := d) R
    exact ⟨(integral_diagSeed (fun g => frobPair (quadFeature g) R) hc).trans m1,
      (integral_diagSeed (fun g => frobPair (quadFeature g) R ^ 2) (hc.pow 2)).trans m2⟩

theorem fourth_rowMap {d : ℕ} (hd : 0 < d) {R : SqMat d} (hR : R.IsHermitian) (b : Bool) :
    ∫ X, (frobPair (rowMap d b X) R) ^ 4 ∂seedLaw d ≤ 15 * frobRidge R ^ 2 := by
  cases b
  · simp only [rowMap, Bool.false_eq_true, ite_false, frobPair_gaussMat]
    obtain ⟨m4, -, -⟩ := linear_gaussian_moments (gcoef d R)
    rw [sum_gcoef_sq hR] at m4
    have := sq_nonneg (frobRidge R)
    rw [seedLaw]; linarith
  · simp only [rowMap, ite_true]
    have m4 := actual_feature_F1 hd R
    have hc := continuous_frobPair_quadFeature (d := d) R
    exact (integral_diagSeed (fun g => frobPair (quadFeature g) R ^ 4) (hc.pow 4)).trans_le m4

/-! ### Generic bounds from moments -/

theorem integral_sub_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 4 μ) {F : ℝ} (m1 : ∫ ω, X ω ∂μ = 0)
    (m2 : ∫ ω, X ω ^ 2 ∂μ = F) (b : ℝ) :
    ∫ ω, (b - X ω) ^ 2 ∂μ = F + b ^ 2 := by
  have hX1 : Integrable X μ := hX.integrable (by norm_num)
  have hX2 : Integrable (fun g => X g ^ 2) μ :=
    (hX.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
  have e : (fun g => (b - X g) ^ 2) = fun g => (b ^ 2 - 2 * b * X g) + X g ^ 2 := by
    funext g; ring
  have hc : Integrable (fun _ : Ω => b ^ 2) μ := integrable_const _
  have hm : Integrable (fun g => 2 * b * X g) μ := hX1.const_mul _
  have hA : Integrable (fun g => b ^ 2 - 2 * b * X g) μ := hc.sub hm
  have i1 : ∫ g, ((b ^ 2 - 2 * b * X g) + X g ^ 2) ∂μ =
      (∫ g, (b ^ 2 - 2 * b * X g) ∂μ) + ∫ g, X g ^ 2 ∂μ :=
    integral_add hA hX2
  have i2 : ∫ g, (b ^ 2 - 2 * b * X g) ∂μ =
      (∫ _g : Ω, b ^ 2 ∂μ) - ∫ g, 2 * b * X g ∂μ :=
    integral_sub hc hm
  have i3 : ∫ g, 2 * b * X g ∂μ = 2 * b * ∫ g, X g ∂μ := integral_const_mul _ _
  have i4 : ∫ _g : Ω, b ^ 2 ∂μ = b ^ 2 := by simp
  rw [e, i1, i2, i3, i4, m1, m2]
  ring

theorem lower_of_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 4 μ) {F : ℝ} (hF0 : 0 ≤ F) (m1 : ∫ ω, X ω ∂μ = 0)
    (m2 : ∫ ω, X ω ^ 2 ∂μ = F) (m4' : ∫ ω, X ω ^ 4 ∂μ ≤ 15 * F ^ 2) (b : ℝ) :
    Real.sqrt (F + b ^ 2) / (2 * Real.sqrt (2 * 120)) ≤ ∫ ω, |b - X ω| ∂μ := by
  have hY : MemLp (fun g => b - X g) 4 μ := (memLp_const b).sub hX
  have hX4 : Integrable (fun g => X g ^ 4) μ := by
    have := hX.integrable_norm_pow (p := 4) (by norm_num)
    exact this.congr (Filter.Eventually.of_forall fun g => by
      show ‖X g‖ ^ 4 = X g ^ 4
      rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)])
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt (F + b ^ 2) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = F + b ^ 2 := by rw [hsdef]; exact Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := by rw [hsdef]; exact Real.sqrt_nonneg _
  have h2 : ∫ g, (b - X g) ^ 2 ∂μ = s ^ 2 := by rw [integral_sub_sq hX m1 m2, hs2]
  have hYi : Integrable (fun g => (b - X g) ^ 4) μ := by
    have := hY.integrable_norm_pow (p := 4) (by norm_num)
    exact this.congr (Filter.Eventually.of_forall fun g => by
      show ‖b - X g‖ ^ 4 = (b - X g) ^ 4
      rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)])
  have h4 : ∫ g, (b - X g) ^ 4 ∂μ ≤ 120 * s ^ 4 := by
    have hpt : ∀ g, (b - X g) ^ 4 ≤ 8 * b ^ 4 + 8 * X g ^ 4 := fun g => by
      have h1 : (b - X g) ^ 2 ≤ 2 * b ^ 2 + 2 * X g ^ 2 := by nlinarith [sq_nonneg (b + X g)]
      have h2 : (b - X g) ^ 4 = ((b - X g) ^ 2) ^ 2 := by ring
      rw [h2]
      calc ((b - X g) ^ 2) ^ 2 ≤ (2 * b ^ 2 + 2 * X g ^ 2) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) h1 2
        _ ≤ 8 * b ^ 4 + 8 * X g ^ 4 := by nlinarith [sq_nonneg (b ^ 2 - X g ^ 2)]
    have hrhs : Integrable (fun g => 8 * b ^ 4 + 8 * X g ^ 4) μ :=
      (integrable_const _).add (hX4.const_mul 8)
    have hm := integral_mono hYi hrhs hpt
    rw [integral_add (f := fun _ => 8 * b ^ 4) (g := fun g => 8 * X g ^ 4)
      (integrable_const _) (hX4.const_mul 8), integral_const_mul] at hm
    simp only [integral_const, probReal_univ, one_smul] at hm
    have i8 : ∫ g, 8 * X g ^ 4 ∂μ = 8 * ∫ g, X g ^ 4 ∂μ := integral_const_mul _ _
    rw [i8] at hm
    have hs4 : s ^ 4 = (F + b ^ 2) ^ 2 := by rw [← hs2]; ring
    rw [hs4]
    nlinarith [sq_nonneg F, sq_nonneg b, mul_nonneg hF0 (sq_nonneg b), m4']
  have key := abs_moment_lower hY hs0 (by norm_num : (0 : ℝ) < 120) h2 h4
  rw [hsdef] at key
  exact key

/-! ### Population bounds -/

theorem popRow_lower {d : ℕ} (hd : 0 < d) {R : SqMat d} (hR : R.IsHermitian) (b : Bool) (c : ℝ) :
    Real.sqrt (frobRidge R + c ^ 2) / (2 * Real.sqrt (2 * 120)) ≤ popRow d b R c := by
  obtain ⟨m1, m2⟩ := moments_rowMap hd hR b
  exact lower_of_moments (memLp_frobPair_rowMap d b R) (frobRidge_nonneg R) m1 m2
    (fourth_rowMap hd hR b) c

theorem popRow_upper {d : ℕ} (hd : 0 < d) {R : SqMat d} (hR : R.IsHermitian) (b : Bool) (c : ℝ) :
    popRow d b R c ≤ Real.sqrt (frobRidge R + c ^ 2) := by
  obtain ⟨m1, m2⟩ := moments_rowMap hd hR b
  have hX := memLp_frobPair_rowMap d b R
  have hY : MemLp (fun X => c - frobPair (rowMap d b X) R) 2 (seedLaw d) :=
    ((memLp_const c).sub hX).mono_exponent (by norm_num)
  have h := sq_integral_abs_le hY
  rw [integral_sub_sq hX m1 m2] at h
  exact Real.le_sqrt_of_sq_le h

theorem abs_popRow_sub_le {d : ℕ} (hd : 0 < d) {R R' : SqMat d} (hRR : (R - R').IsHermitian)
    (b : Bool) (c c' : ℝ) :
    |popRow d b R c - popRow d b R' c'| ≤ |c - c'| + Real.sqrt (frobRidge (R - R')) := by
  have hD := memLp_frobPair_rowMap d b (R - R')
  have hDi : Integrable (fun X => |frobPair (rowMap d b X) (R - R')|) (seedLaw d) :=
    (hD.integrable (by norm_num)).abs
  unfold popRow
  rw [← integral_sub (integrable_rowFun d b R c) (integrable_rowFun d b R' c')]
  calc |∫ X, (rowFun d b R c X - rowFun d b R' c' X) ∂seedLaw d|
      ≤ ∫ X, (|c - c'| + |frobPair (rowMap d b X) (R - R')|) ∂seedLaw d := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ((integrable_const _).add hDi)
          (Eventually.of_forall fun X => ?_)
        rw [Real.norm_eq_abs, map_sub]
        unfold rowFun
        calc |(|c - frobPair (rowMap d b X) R| - |c' - frobPair (rowMap d b X) R'|)|
            ≤ |(c - frobPair (rowMap d b X) R) - (c' - frobPair (rowMap d b X) R')| :=
              abs_abs_sub_abs_le_abs_sub _ _
          _ = |(c - c') - (frobPair (rowMap d b X) R - frobPair (rowMap d b X) R')| := by
              ring_nf
          _ ≤ _ := abs_sub _ _
    _ = |c - c'| + ∫ X, |frobPair (rowMap d b X) (R - R')| ∂seedLaw d := by
        rw [integral_add (integrable_const _) hDi]; simp
    _ ≤ |c - c'| + Real.sqrt (frobRidge (R - R')) := by
        gcongr
        have h2 := sq_integral_abs_le (hD.mono_exponent (by norm_num))
        rw [(moments_rowMap hd hRR b).2] at h2
        exact Real.le_sqrt_of_sq_le h2

theorem continuousOn_popRow {d : ℕ} (hd : 0 < d) (b : Bool) :
    ContinuousOn (fun q : SqMat d × ℝ => popRow d b q.1 q.2) {q | q.1.IsHermitian} := by
  intro p0 hp0
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun p : SqMat d × ℝ => |p.2 - p0.2| + Real.sqrt (frobRidge (p.1 - p0.1)))
      (𝓝[{p | p.1.IsHermitian}] p0) (𝓝 0) := by
    have hc : Continuous fun p : SqMat d × ℝ =>
        |p.2 - p0.2| + Real.sqrt (frobRidge (p.1 - p0.1)) :=
      ((continuous_snd.sub continuous_const).abs).add
        (continuous_frobRidge.comp (continuous_fst.sub continuous_const)).sqrt
    have := (hc.tendsto p0).mono_left
      (nhdsWithin_le_nhds (s := {p : SqMat d × ℝ | p.1.IsHermitian}))
    have h0 : |p0.2 - p0.2| + Real.sqrt (frobRidge (p0.1 - p0.1)) = 0 := by
      simp [frobRidge]
    rwa [h0] at this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [Real.norm_eq_abs]
  exact abs_popRow_sub_le hd (hp.sub hp0) b p.2 p0.2

end EllipsoidFitting.TighterWindow.Hybrid.Pop
