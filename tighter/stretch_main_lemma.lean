import tighter.stretch_trace_moments

/-!
# The Main Lemma (hybrid leave-one-out scale moments) from the hybrid small ball (worker A08)

Prose: `round_parallel_lean/stretch/stretch_two_sided.md`, Sec. 1, Main Lemma.

`mainLemma_of_smallBall`: `HybridSmallBallHyp A c Cf q0 dR → MainLemmaHyp (mainConst A c Cf q0) (max dR 1)`.
The only analytic input is the hybrid small-ball event (Lemma B). The anchor moments
`E (Tr Z)^8 ≤ K₈` are proved in `tighter/stretch_trace_moments.lean`.
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology Real
open scoped ENNReal NNReal

namespace EllipsoidFitting.TighterWindow.Stretch

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Upper

variable {d n : ℕ}

/-! ### Facts about the admissible domains -/

theorem AdmissiblePair.facts {D : Set (SqMat d)} {B : SqMat d → ℝ} (h : AdmissiblePair d D B) :
    (1 : SqMat d) ∈ D ∧ (∀ R ∈ D, 0 ≤ B R) ∧ B 1 = 0 ∧
      ∀ R ∈ D, R.PosSemidef ∧ R.trace = d := by
  rcases h with ⟨rfl, rfl⟩ | ⟨a, b, ha0, ha1, hb1, rfl, rfl⟩
  · exact ⟨one_mem_traceDomain, fun R hR => logDetBarrier_nonneg hR, logDetBarrier_one,
      fun R hR => ⟨hR.1.posSemidef, hR.2⟩⟩
  · refine ⟨one_mem_boxDomain ha1 hb1, fun R hR => boxBarrier_nonneg ha1 hb1 hR,
      boxBarrier_one ha1 hb1, fun R hR => ⟨?_, hR.2.2.2⟩⟩
    have h1 : (a • (1 : SqMat d)).PosSemidef := PosSemidef.one.smul ha0.le
    have := hR.2.1.posSemidef.add h1
    rwa [sub_add_cancel] at this

/-! ### The deterministic anchor inequality -/

/-- `Yᵢ = (1/(2n)) ∑_{j ≠ i} (Tr Z_j)²`. -/
noncomputable def anchorY (Z : Fin n → SqMat d) (i : Fin n) : ℝ :=
  (1 / (2 * (n : ℝ))) * ∑ j ∈ Finset.univ.erase i, (frobPair d (Z j) 1) ^ 2

/-- The leave-one-out loss part of the objective. -/
noncomputable def looLoss (Z : Fin n → SqMat d) (i : Fin n) (θ : SqMat d) (b : ℝ) : ℝ :=
  (1 / (2 * (n : ℝ))) * ∑ j ∈ Finset.univ.erase i, (b - frobPair d (Z j) θ) ^ 2

theorem looLoss_nonneg (Z : Fin n → SqMat d) (i : Fin n) (θ : SqMat d) (b : ℝ) :
    0 ≤ looLoss Z i θ b := by
  unfold looLoss; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem anchorY_nonneg (Z : Fin n → SqMat d) (i : Fin n) : 0 ≤ anchorY Z i := by
  unfold anchorY; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem looObjB_eq (B : SqMat d → ℝ) (Z : Fin n → SqMat d) (i : Fin n) (β γ : ℝ) (θ : SqMat d)
    (b : ℝ) : looObjB B Z i β γ θ b = looLoss Z i θ b + β * scaleS d (θ, b) + γ * B θ := rfl

theorem looObjB_one (hd : 1 ≤ d) {B : SqMat d → ℝ} (hB1 : B 1 = 0) (Z : Fin n → SqMat d)
    (i : Fin n) (β γ : ℝ) : looObjB B Z i β γ 1 0 = anchorY Z i + 2 * β := by
  unfold looObjB anchorY
  rw [hB1, ridgeFrob_one hd]
  simp only [zero_sub, neg_sq, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  ring

/-- Comparison with `(I, 0)`: `loss + β S ≤ Yᵢ + 2β`. -/
theorem loss_add_scale_le (hd : 1 ≤ d) {D : Set (SqMat d)} {B : SqMat d → ℝ}
    (hadm : AdmissiblePair d D B) {Z : Fin n → SqMat d} {i : Fin n} {β γ : ℝ} (hγ : 0 ≤ γ)
    {q : SqMat d × ℝ} (hq : IsLOOMin D B Z i β γ q) :
    looLoss Z i q.1 q.2 + β * scaleS d q ≤ anchorY Z i + 2 * β := by
  obtain ⟨h1, hB0, hB1, -⟩ := hadm.facts
  have h := hq.2 1 h1 0
  rw [looObjB_one hd hB1, looObjB_eq] at h
  have := mul_nonneg hγ (hB0 _ hq.1)
  linarith

theorem scaleS_nonneg (q : SqMat d × ℝ) : 0 ≤ scaleS d q :=
  add_nonneg (ridgeFrob_nonneg _) (sq_nonneg _)

/-- Always: `S ≤ 2 + Yᵢ/β`. -/
theorem scale_le_ridge (hd : 1 ≤ d) {D : Set (SqMat d)} {B : SqMat d → ℝ}
    (hadm : AdmissiblePair d D B) {Z : Fin n → SqMat d} {i : Fin n} {β γ : ℝ} (hβ : 0 < β)
    (hγ : 0 ≤ γ) {q : SqMat d × ℝ} (hq : IsLOOMin D B Z i β γ q) :
    scaleS d q ≤ 2 + anchorY Z i / β := by
  have h := loss_add_scale_le hd hadm hγ hq
  have hl := looLoss_nonneg Z i q.1 q.2
  have : β * scaleS d q ≤ β * (2 + anchorY Z i / β) := by
    rw [mul_add, mul_div_cancel₀ _ hβ.ne']; linarith
  exact le_of_mul_le_mul_left this hβ

/-- On the small-ball event: `S ≤ a₀ + a₁ Yᵢ` with `a₀ = A + 4/c + 2`, `a₁ = 2/c + 1`. -/
theorem scale_le_of_smallBall (hd : 1 ≤ d) {D : Set (SqMat d)} {B : SqMat d → ℝ}
    (hadm : AdmissiblePair d D B) {Z : Fin n → SqMat d} {i : Fin n} {β γ A c : ℝ}
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hA : 0 < A) (hc : 0 < c) {q : SqMat d × ℝ}
    (hq : IsLOOMin D B Z i β γ q) (hsb : SmallBallGoodAbsLOO A c Z i) :
    scaleS d q ≤ (A + 4 / c + 2) + (2 / c + 1) * anchorY Z i := by
  have hY := anchorY_nonneg Z i
  have hS := scaleS_nonneg q
  have h4c : 0 ≤ 4 / c := by positivity
  have h2c : 0 ≤ 2 / c * anchorY Z i := by positivity
  rcases le_or_gt β 1 with hβ1 | hβ1
  · obtain ⟨-, -, -, hPSD⟩ := hadm.facts
    have hL := loss_add_scale_le hd hadm hγ hq
    rcases lt_or_ge (scaleS d q) A with hsA | hsA
    · nlinarith
    · have h1 := hsb q.1 (hPSD _ hq.1).1 (hPSD _ hq.1).2 q.2 hsA
      have hloss : (1 / (n : ℝ)) * ∑ j ∈ Finset.univ.erase i, (q.2 - frobPair d (Z j) q.1) ^ 2 =
          2 * looLoss Z i q.1 q.2 := by unfold looLoss; ring
      change c * scaleS d q ≤ _ at h1
      rw [hloss] at h1
      have hbS : 0 ≤ β * scaleS d q := mul_nonneg hβ.le hS
      have : c * scaleS d q ≤ 2 * anchorY Z i + 4 := by nlinarith
      have hS' : scaleS d q ≤ (2 * anchorY Z i + 4) / c := by
        rw [le_div_iff₀ hc]; linarith
      have e : (2 * anchorY Z i + 4) / c = 2 / c * anchorY Z i + 4 / c := by ring
      nlinarith
  · have h := scale_le_ridge hd hadm hβ hγ hq
    have : anchorY Z i / β ≤ anchorY Z i := div_le_self hY hβ1.le
    nlinarith

/-! ### Anchor moments under the hybrid law -/

instance (d n : ℕ) (p : Fin n → Bool) : IsProbabilityMeasure (hybridLaw d n p) := by
  unfold hybridLaw; infer_instance

/-- `Y = (1/(2n)) ∑_j (Tr Z_j)²` (all rows). -/
noncomputable def fullY (Z : Fin n → SqMat d) : ℝ := (1 / (2 * (n : ℝ))) * ∑ j, (Z j).trace ^ 2

theorem fullY_nonneg (Z : Fin n → SqMat d) : 0 ≤ fullY Z := by
  unfold fullY; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem anchorY_le_fullY (Z : Fin n → SqMat d) (i : Fin n) : anchorY Z i ≤ fullY Z := by
  unfold anchorY fullY
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [frobPair_apply, Matrix.mul_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _) fun j _ _ => sq_nonneg _

theorem measurable_fullY : Measurable (fullY : (Fin n → SqMat d) → ℝ) := by
  unfold fullY
  refine Measurable.const_mul (Finset.measurable_sum _ fun j _ => ?_) _
  exact (measurable_trace.comp (measurable_pi_apply j)).pow_const 2

theorem fullY_pow4_le (hn : 1 ≤ n) (Z : Fin n → SqMat d) :
    fullY Z ^ 4 ≤ (1 / (16 * (n : ℝ))) * ∑ j, (Z j).trace ^ 8 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hJ := pow_sum_div_card_le_sum_pow (s := (Finset.univ : Finset (Fin n)))
    (f := fun j => (Z j).trace ^ 2) (fun j _ => sq_nonneg _) 3
  rw [Finset.card_univ, Fintype.card_fin] at hJ
  have e8 : ∀ j, ((Z j).trace ^ 2) ^ (3 + 1) = (Z j).trace ^ 8 := fun j => by ring
  simp only [e8] at hJ
  set S2 := ∑ j, (Z j).trace ^ 2
  set S8 := ∑ j, (Z j).trace ^ 8
  have hfull : fullY Z = S2 / (2 * n) := by unfold fullY; ring
  rw [hfull, div_pow]
  rw [div_le_iff₀ (by positivity)] at hJ
  rw [div_le_iff₀ (by positivity)]
  have : (1 / (16 * (n : ℝ))) * S8 * (2 * n) ^ 4 = S8 * n ^ 3 := by field_simp; ring
  rw [this]; simpa using hJ

theorem hybrid_trace8 (hd : 1 ≤ d) (p : Fin n → Bool) (j : Fin n) :
    Integrable (fun Z : Fin n → SqMat d => (Z j).trace ^ 8) (hybridLaw d n p) ∧
      ∫ Z, (Z j).trace ^ 8 ∂hybridLaw d n p ≤ K8 := by
  obtain ⟨hi, hI⟩ := rowLaw_trace_pow8 hd (p j)
  refine ⟨integrable_comp_eval (μ := fun j => rowLaw d (p j)) (i := j)
    (f := fun Z : SqMat d => Z.trace ^ 8) hi, ?_⟩
  rw [hybridLaw, integral_comp_eval (μ := fun j => rowLaw d (p j)) (i := j)
    (f := fun Z : SqMat d => Z.trace ^ 8) (measurable_trace.pow_const 8).aestronglyMeasurable]
  exact hI

theorem hybrid_fullY4 (hd : 1 ≤ d) (hn : 1 ≤ n) (p : Fin n → Bool) :
    Integrable (fun Z : Fin n → SqMat d => fullY Z ^ 4) (hybridLaw d n p) ∧
      ∫ Z, fullY Z ^ 4 ∂hybridLaw d n p ≤ K8 / 16 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hdom : Integrable (fun Z : Fin n → SqMat d => (1 / (16 * (n : ℝ))) * ∑ j, (Z j).trace ^ 8)
      (hybridLaw d n p) :=
    (integrable_finsetSum _ fun j _ => (hybrid_trace8 hd p j).1).const_mul _
  have hint : Integrable (fun Z : Fin n → SqMat d => fullY Z ^ 4) (hybridLaw d n p) := by
    refine hdom.mono' (measurable_fullY.pow_const 4).aestronglyMeasurable
      (Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact fullY_pow4_le hn Z
  refine ⟨hint, ?_⟩
  calc ∫ Z, fullY Z ^ 4 ∂hybridLaw d n p
      ≤ ∫ Z, (1 / (16 * (n : ℝ))) * ∑ j, (Z j).trace ^ 8 ∂hybridLaw d n p :=
        integral_mono hint hdom fun Z => fullY_pow4_le hn Z
    _ = (1 / (16 * (n : ℝ))) * ∑ j, ∫ Z, (Z j).trace ^ 8 ∂hybridLaw d n p := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => (hybrid_trace8 hd p j).1]
    _ ≤ (1 / (16 * (n : ℝ))) * ∑ _j : Fin n, K8 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun j _ => (hybrid_trace8 hd p j).2
    _ = K8 / 16 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-! ### The Main Lemma -/

/-- The Main Lemma constant `M̄(A, c, C_f, q)`. -/
noncomputable def mainConst (A c Cf q0 : ℝ) : ℝ :=
  1 + 3 * (A + 4 / c + 2) ^ 2 + 3 * (2 / c + 1) ^ 2 * (1 + K8 / 16) + 24 +
    3 * (16 / q0 ^ 2) * (K8 / 16 + Cf)

theorem le_one_add_sq {S : ℝ} (_h : 0 ≤ S) : S ≤ 1 + S ^ 2 := by nlinarith [sq_nonneg (S - 1)]

theorem sq_le_pow4_add_one (x : ℝ) : x ^ 2 ≤ x ^ 4 + 1 := by nlinarith [sq_nonneg (x ^ 2 - 1)]

theorem mul_exp_neg_le_one {y : ℝ} (_hy : 0 ≤ y) : y * exp (-y) ≤ 1 := by
  have := Real.add_one_le_exp y
  rw [exp_neg, mul_inv_le_iff₀ (exp_pos y)]; linarith

theorem sq_mul_exp_half_le {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 * exp (-(q * x / 2)) ≤ 16 / q ^ 2 := by
  set y := q * x / 4
  have hy : 0 ≤ y := by positivity
  have hx' : x ^ 2 = 16 / q ^ 2 * (y * y) := by simp only [y]; field_simp; ring
  have he : exp (-(q * x / 2)) = exp (-y) * exp (-y) := by
    rw [← exp_add]; congr 1; simp only [y]; ring
  rw [hx', he]
  have h1 := mul_exp_neg_le_one hy
  have h0 : 0 ≤ y * exp (-y) := mul_nonneg hy (exp_pos _).le
  have h2 : (y * exp (-y)) * (y * exp (-y)) ≤ 1 := by nlinarith
  have h3 : 0 ≤ 16 / q ^ 2 := by positivity
  calc 16 / q ^ 2 * (y * y) * (exp (-y) * exp (-y))
      = 16 / q ^ 2 * ((y * exp (-y)) * (y * exp (-y))) := by ring
    _ ≤ 16 / q ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 h3
    _ = 16 / q ^ 2 := mul_one _

/-- Pointwise domination of `S²` (prose Main Lemma, both cases). -/
theorem scale_sq_le {S Y a0 a1 ind ρ D : ℝ} (hS : 0 ≤ S) (_hY : 0 ≤ Y) (hρ : 0 < ρ)
    (hind : ind = 0 ∨ ind = 1) (hb : S ≤ a0 + a1 * Y + ind * (2 + D * Y)) :
    S ^ 2 ≤ 3 * a0 ^ 2 + 3 * a1 ^ 2 * Y ^ 2 + 24 * ind + 3 * D ^ 2 * (ρ * Y ^ 4 + ind / ρ) := by
  have hρi : 0 < ρ⁻¹ := inv_pos.2 hρ
  rcases hind with rfl | rfl
  · simp only [zero_mul, add_zero, mul_zero, zero_div] at hb ⊢
    have h1 : S ^ 2 ≤ (a0 + a1 * Y) ^ 2 := pow_le_pow_left₀ hS hb 2
    have h2 : 0 ≤ 3 * D ^ 2 * (ρ * Y ^ 4) := by positivity
    nlinarith [sq_nonneg (a0 - a1 * Y)]
  · simp only [one_mul] at hb ⊢
    have h1 : S ^ 2 ≤ (a0 + a1 * Y + (2 + D * Y)) ^ 2 := pow_le_pow_left₀ hS hb 2
    have h2 : (a0 + a1 * Y + (2 + D * Y)) ^ 2 ≤
        3 * a0 ^ 2 + 3 * (a1 * Y) ^ 2 + 3 * (2 + D * Y) ^ 2 := by
      nlinarith [sq_nonneg (a0 - a1 * Y), sq_nonneg (a0 - (2 + D * Y)),
        sq_nonneg (a1 * Y - (2 + D * Y))]
    have h3 : (2 + D * Y) ^ 2 ≤ 8 + 2 * D ^ 2 * Y ^ 2 := by nlinarith [sq_nonneg (2 - D * Y)]
    have h4 : 2 * Y ^ 2 ≤ ρ * Y ^ 4 + 1 / ρ := by
      have e : ρ * Y ^ 4 + 1 / ρ - 2 * Y ^ 2 = (ρ * Y ^ 2 - 1) ^ 2 / ρ := by field_simp; ring
      have : 0 ≤ (ρ * Y ^ 2 - 1) ^ 2 / ρ := by positivity
      linarith
    have h5 : 6 * D ^ 2 * Y ^ 2 ≤ 3 * D ^ 2 * (ρ * Y ^ 4 + 1 / ρ) := by
      have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 3 * D ^ 2 by positivity); nlinarith
    have e2 : 3 * (a1 * Y) ^ 2 = 3 * a1 ^ 2 * Y ^ 2 := by ring
    nlinarith

theorem main_arith {a0 a1 Y2 Y4 mT ρ D2 K Cf q : ℝ} (hY2 : Y2 ≤ 1 + K / 16) (hY4 : Y4 ≤ K / 16)
    (_hmT0 : 0 ≤ mT) (hmT1 : mT ≤ 1) (hmT : mT ≤ Cf * (ρ * ρ)) (hρ : 0 < ρ) (hD2 : 0 ≤ D2)
    (hDρ : D2 * ρ ≤ 16 / q ^ 2) (_ha1 : 0 ≤ a1) (hK : 0 ≤ K) (hCf : 0 ≤ Cf) :
    3 * a0 ^ 2 + 3 * a1 ^ 2 * Y2 + 24 * mT + 3 * D2 * (ρ * Y4 + mT / ρ) ≤
      3 * a0 ^ 2 + 3 * a1 ^ 2 * (1 + K / 16) + 24 + 3 * (16 / q ^ 2) * (K / 16 + Cf) := by
  have e1 : 3 * a1 ^ 2 * Y2 ≤ 3 * a1 ^ 2 * (1 + K / 16) :=
    mul_le_mul_of_nonneg_left hY2 (by positivity)
  have hmρ : mT / ρ ≤ Cf * ρ := by
    rw [div_le_iff₀ hρ]; nlinarith
  have e2 : ρ * Y4 + mT / ρ ≤ ρ * (K / 16 + Cf) := by nlinarith
  have e3 : D2 * (ρ * Y4 + mT / ρ) ≤ 16 / q ^ 2 * (K / 16 + Cf) := by
    calc D2 * (ρ * Y4 + mT / ρ) ≤ D2 * (ρ * (K / 16 + Cf)) := mul_le_mul_of_nonneg_left e2 hD2
      _ = (D2 * ρ) * (K / 16 + Cf) := by ring
      _ ≤ 16 / q ^ 2 * (K / 16 + Cf) := mul_le_mul_of_nonneg_right hDρ (by positivity)
  nlinarith

/-- **The Main Lemma, from the hybrid small ball (Lemma B).** -/
theorem mainLemma_of_smallBall {A c Cf q0 : ℝ} {dR : ℕ} (hA : 0 < A) (hc : 0 < c)
    (hCf : 0 ≤ Cf) (hq0 : 0 < q0) (hsb : HybridSmallBallHyp A c Cf q0 dR) :
    MainLemmaHyp (mainConst A c Cf q0) (max dR 1) := by
  intro d n D B β γ hadm hdd hn hβd hγ p i sel hsel
  have hd1 : 1 ≤ d := le_trans (le_max_right _ _) hdd
  have hdR : dR ≤ d := le_trans (le_max_left _ _) hdd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) hβd
  have hdβ : 1 ≤ d * β := by rw [div_le_iff₀ hd0] at hβd; linarith
  have hn1 : 1 ≤ n := by have := i.2; omega
  have hn9 : (d : ℝ) ^ 2 / 9 ≤ n := by nlinarith
  set μ := hybridLaw d n p with hμ
  set bad := {Z : Fin n → SqMat d | ¬ SmallBallGoodAbsLOO A c Z i}
  set T := toMeasurable μ bad
  have hT : MeasurableSet T := measurableSet_toMeasurable μ bad
  have hbadT : bad ⊆ T := subset_toMeasurable μ bad
  set ρ := exp (-(q0 * d / 2))
  have hρ : 0 < ρ := exp_pos _
  have hρ2 : exp (-(q0 * d)) = ρ * ρ := by rw [← exp_add]; congr 1; ring
  have hμTr : μ.real T ≤ Cf * (ρ * ρ) := by
    have hμT : μ T ≤ ENNReal.ofReal (Cf * exp (-(q0 * d))) := by
      rw [measure_toMeasurable]; exact hsb d n hdR hn9 p i
    rw [← hρ2]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCf (exp_pos _).le) hμT
  have hT1 : μ.real T ≤ 1 := measureReal_le_one
  have hT0 : 0 ≤ μ.real T := measureReal_nonneg
  set a0 := A + 4 / c + 2
  set a1 := 2 / c + 1
  have ha1 : 0 ≤ a1 := by positivity
  set ind : (Fin n → SqMat d) → ℝ := T.indicator fun _ => (1 : ℝ)
  set g : (Fin n → SqMat d) → ℝ := fun Z => 3 * a0 ^ 2 + 3 * a1 ^ 2 * fullY Z ^ 2 + 24 * ind Z +
    3 * (d : ℝ) ^ 2 * (ρ * fullY Z ^ 4 + ind Z / ρ)
  have hpt : ∀ Z, scaleS d (sel Z) ^ 2 ≤ g Z := by
    intro Z
    have hS := scaleS_nonneg (sel Z)
    have hY := fullY_nonneg Z
    have hAY := anchorY_le_fullY Z i
    have hAY0 := anchorY_nonneg Z i
    by_cases hZ : Z ∈ T
    · have hi : ind Z = 1 := Set.indicator_of_mem hZ _
      refine scale_sq_le (D := (d : ℝ)) hS hY hρ (Or.inr hi) ?_
      rw [hi, one_mul]
      have h1 := scale_le_ridge hd1 hadm hβ hγ.le (hsel Z)
      have h2 : anchorY Z i / β ≤ d * fullY Z := by
        rw [div_le_iff₀ hβ]
        calc anchorY Z i ≤ fullY Z := hAY
          _ = fullY Z * 1 := (mul_one _).symm
          _ ≤ fullY Z * (d * β) := mul_le_mul_of_nonneg_left hdβ hY
          _ = d * fullY Z * β := by ring
      have h3 : 0 ≤ a0 + a1 * fullY Z := by positivity
      linarith
    · have hi : ind Z = 0 := Set.indicator_of_notMem hZ _
      refine scale_sq_le (D := (d : ℝ)) hS hY hρ (Or.inl hi) ?_
      rw [hi, zero_mul, add_zero]
      have hgood : SmallBallGoodAbsLOO A c Z i := by
        by_contra h; exact hZ (hbadT h)
      have h1 := scale_le_of_smallBall hd1 hadm hβ hγ.le hA hc (hsel Z) hgood
      have h2 : a1 * anchorY Z i ≤ a1 * fullY Z := mul_le_mul_of_nonneg_left hAY ha1
      linarith
  obtain ⟨hY4i, hY4⟩ := hybrid_fullY4 hd1 hn1 p
  have hY2i : Integrable (fun Z : Fin n → SqMat d => fullY Z ^ 2) μ := by
    have hdom : Integrable (fun Z : Fin n → SqMat d => fullY Z ^ 4 + 1) μ :=
      hY4i.add (integrable_const 1)
    refine hdom.mono' (measurable_fullY.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact sq_le_pow4_add_one _
  have hY2 : ∫ Z, fullY Z ^ 2 ∂μ ≤ 1 + K8 / 16 := by
    have hdom : Integrable (fun Z : Fin n → SqMat d => fullY Z ^ 4 + 1) μ :=
      hY4i.add (integrable_const 1)
    have h1 : ∫ Z, fullY Z ^ 2 ∂μ ≤ ∫ Z, (fullY Z ^ 4 + 1) ∂μ :=
      integral_mono hY2i hdom fun Z => sq_le_pow4_add_one _
    rw [integral_add hY4i (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
      mul_one] at h1
    linarith
  have hindi : Integrable ind μ := (integrable_const (1 : ℝ)).indicator hT
  have hindI : ∫ Z, ind Z ∂μ = μ.real T := integral_indicator_one hT
  have i11 : Integrable (fun Z => 3 * a0 ^ 2 + 3 * a1 ^ 2 * fullY Z ^ 2) μ :=
    (integrable_const _).add (hY2i.const_mul _)
  have i12 : Integrable (fun Z => 24 * ind Z) μ := hindi.const_mul _
  have i21 : Integrable (fun Z => ρ * fullY Z ^ 4 + ind Z / ρ) μ :=
    (hY4i.const_mul ρ).add (hindi.div_const ρ)
  have i1 : Integrable (fun Z => 3 * a0 ^ 2 + 3 * a1 ^ 2 * fullY Z ^ 2 + 24 * ind Z) μ :=
    i11.add i12
  have i2 : Integrable (fun Z => 3 * (d : ℝ) ^ 2 * (ρ * fullY Z ^ 4 + ind Z / ρ)) μ :=
    i21.const_mul _
  have hgi : Integrable g μ := i1.add i2
  have hgI : ∫ Z, g Z ∂μ = 3 * a0 ^ 2 + 3 * a1 ^ 2 * ∫ Z, fullY Z ^ 2 ∂μ + 24 * μ.real T +
      3 * (d : ℝ) ^ 2 * (ρ * ∫ Z, fullY Z ^ 4 ∂μ + μ.real T / ρ) := by
    simp only [g]
    rw [integral_add i1 i2, integral_add i11 i12, integral_add (integrable_const _)
      (hY2i.const_mul _), integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add (hY4i.const_mul ρ) (hindi.div_const ρ), integral_const_mul, integral_div,
      hindI]
  have hdρ : (d : ℝ) ^ 2 * ρ ≤ 16 / q0 ^ 2 := sq_mul_exp_half_le hq0 hd0.le
  have hgB : ∫ Z, g Z ∂μ ≤ mainConst A c Cf q0 - 1 := by
    rw [hgI]
    have := main_arith (a0 := a0) hY2 hY4 hT0 hT1 hμTr hρ (by positivity) hdρ ha1
      K8_pos.le hCf
    unfold mainConst
    linarith
  have hg0 : ∀ Z, 0 ≤ g Z := fun Z => (sq_nonneg _).trans (hpt Z)
  have hlg : ∫⁻ Z, ENNReal.ofReal (g Z) ∂μ = ENNReal.ofReal (∫ Z, g Z ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)).symm
  have hgi1 : Integrable (fun Z => 1 + g Z) μ := (integrable_const 1).add hgi
  have hlg1 : ∫⁻ Z, ENNReal.ofReal (1 + g Z) ∂μ = ENNReal.ofReal (∫ Z, (1 + g Z) ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hgi1
      (Eventually.of_forall fun Z => by simp only [Pi.zero_apply]; linarith [hg0 Z])).symm
  have hint1 : ∫ Z, (1 + g Z) ∂μ = 1 + ∫ Z, g Z ∂μ := by
    rw [integral_add (integrable_const 1) hgi, integral_const, probReal_univ, smul_eq_mul, one_mul]
  constructor
  · calc ∫⁻ Z, ENNReal.ofReal (scaleS d (sel Z)) ∂μ ≤ ∫⁻ Z, ENNReal.ofReal (1 + g Z) ∂μ := by
          refine lintegral_mono fun Z => ENNReal.ofReal_le_ofReal ?_
          have h1 := le_one_add_sq (scaleS_nonneg (sel Z))
          have h2 := hpt Z
          linarith
      _ ≤ ENNReal.ofReal (mainConst A c Cf q0) := by
          rw [hlg1, hint1]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · calc ∫⁻ Z, ENNReal.ofReal (scaleS d (sel Z) ^ 2) ∂μ ≤ ∫⁻ Z, ENNReal.ofReal (g Z) ∂μ :=
          lintegral_mono fun Z => ENNReal.ofReal_le_ofReal (hpt Z)
      _ ≤ ENNReal.ofReal (mainConst A c Cf q0) := by
          rw [hlg]; exact ENNReal.ofReal_le_ofReal (by linarith)

theorem mainConst_nonneg {A c Cf q0 : ℝ} (hA : 0 < A) (hc : 0 < c) (hCf : 0 ≤ Cf) :
    0 ≤ mainConst A c Cf q0 := by
  have := K8_pos; unfold mainConst; positivity

/-- **Theorem 2S with the Main Lemma discharged (conditional).** `MainLemmaHyp` is removed: it is
derived from `HybridSmallBallHyp` by `mainLemma_of_smallBall`. -/
theorem stretch_window_of_smallBall {C n0 A c Cf q0 CG CT : ℝ} {dR : ℕ}
    (hC : 0 ≤ C) (hA : 0 < A) (hc : 0 < c) (hCf : 0 ≤ Cf) (hq0 : 0 < q0) (hCG : 0 ≤ CG)
    (hCT : 0 ≤ CT) (hks : KSMomentForm C n0) (hsb : HybridSmallBallHyp A c Cf q0 dR)
    (hgap : HGapNear) (hgm : GaussMeanBoxHyp CG) (hhw : LOOHansonWrightUniform)
    (hex : ExactifierUniform CT) :
    ∃ K : ℝ, 0 < K ∧ RelativeWindow (fun d => K * (d : ℝ) ^ (-(1 / 8 : ℝ))) :=
  stretch_window_conditional hC (mainConst_nonneg hA hc hCf) hA hc hCf hq0 hCG hCT hks
    (mainLemma_of_smallBall hA hc hCf hq0 hsb) hsb hgap hgm hhw hex

end EllipsoidFitting.TighterWindow.Stretch
