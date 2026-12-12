import tighter.upper_integrated3
import tighter.comparison_lindeberg

/-!
# Assembly of the KS mean bound (KS Theorem 2.9, eq. (25)) — worker A02

Step 9 of `round_parallel_lean/stretch/ks_theorem_2_9_moment_form.md` (KS display on p.25), as a
statement about one inserted row with the shared randomness fixed:

* `row_step_bound`: from Prop. 2.14 (39) (quadratic approximation, error `e₁`), (38)
  (`E r⁴ ≤ M₄`), Prop. 2.16 (`E (ℓ - ℓ̄)² ≤ V`) and covariance matching (`E r_W² = E r_G²`),
  `|E Δ(W) - E Δ(G)| ≤ 2 e₁ + (t M₄ + V/t)/(2n²)` for every `t > 0`
  (`row_step_bound_sqrt`: with the optimal `t`, `2 e₁ + √(M₄ V)/n²`).

Everything is proved; inputs are ordinary hypotheses.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace EllipsoidFitting.TighterWindow.KSMean

open EllipsoidFitting.TighterWindow

variable {X : Type*} [MeasurableSpace X]

/-- AM-GM: `a |b| ≤ (t a² + b²/t)/2` for `t > 0`. -/
theorem mul_abs_le_amgm {a b t : ℝ} (ht : 0 < t) : a * |b| ≤ (t * a ^ 2 + b ^ 2 / t) / 2 := by
  have h := sq_nonneg (t * a - |b|)
  have hb : |b| ^ 2 = b ^ 2 := sq_abs b
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have : (t * a ^ 2 + b ^ 2 / t) * t = (t * a) ^ 2 + b ^ 2 := by field_simp
  nlinarith [mul_pos ht ht]

/-- One-sided resolvent comparison in expectation:
`|∫ r²/(2(n+ℓ)) - ∫ r²/(2(n+ℓ̄))| ≤ (t ∫ r⁴ + ∫ (ℓ-ℓ̄)²/t)/(4n²)`. -/
theorem resolvent_integral_le (μ : Measure X) {n : ℝ} (hn : 0 < n) (r ℓ : X → ℝ) (ℓbar : ℝ)
    (hℓ : ∀ z, 0 ≤ ℓ z) (hℓbar : 0 ≤ ℓbar) {t : ℝ} (ht : 0 < t)
    (hq : Integrable (fun z => r z ^ 2 / (2 * (n + ℓ z))) μ)
    (hq' : Integrable (fun z => r z ^ 2 / (2 * (n + ℓbar))) μ)
    (hr4 : Integrable (fun z => r z ^ 4) μ) (hv : Integrable (fun z => (ℓ z - ℓbar) ^ 2) μ) :
    |∫ z, r z ^ 2 / (2 * (n + ℓ z)) ∂μ - ∫ z, r z ^ 2 / (2 * (n + ℓbar)) ∂μ| ≤
      (t * ∫ z, r z ^ 4 ∂μ + (∫ z, (ℓ z - ℓbar) ^ 2 ∂μ) / t) / (4 * n ^ 2) := by
  set F : X → ℝ := fun z => (t * r z ^ 4 + (ℓ z - ℓbar) ^ 2 / t) / (4 * n ^ 2)
  have hF : Integrable F μ :=
    ((hr4.const_mul t).add (hv.div_const t)).div_const _
  have hpt : ∀ z, |r z ^ 2 / (2 * (n + ℓ z)) - r z ^ 2 / (2 * (n + ℓbar))| ≤ F z := by
    intro z
    refine (abs_resolvent_sub_le hn (hℓ z) hℓbar).trans ?_
    have h := mul_abs_le_amgm (a := r z ^ 2) (b := ℓ z - ℓbar) ht
    have e : (r z ^ 2) ^ 2 = r z ^ 4 := by ring
    rw [e] at h
    show r z ^ 2 * |ℓ z - ℓbar| / (2 * n ^ 2) ≤ (t * r z ^ 4 + (ℓ z - ℓbar) ^ 2 / t) / (4 * n ^ 2)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg n]
  rw [← integral_sub hq hq']
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono (hq.sub hq').abs hF hpt).trans ?_
  simp only [F]
  rw [integral_div, integral_add (hr4.const_mul t) (hv.div_const t), integral_const_mul,
    integral_div]

/-- **Step 9 (one row, shared randomness fixed).** -/
theorem row_step_bound (μW μG : Measure X) [IsProbabilityMeasure μW] [IsProbabilityMeasure μG]
    {n : ℝ} (hn : 0 < n) (Δ r ℓ : X → ℝ) (ℓbar : ℝ) (hℓ : ∀ z, 0 ≤ ℓ z) (hℓbar : 0 ≤ ℓbar)
    {e₁ M₄ V t : ℝ} (ht : 0 < t)
    (hqW : Integrable (fun z => r z ^ 2 / (2 * (n + ℓ z))) μW)
    (hqG : Integrable (fun z => r z ^ 2 / (2 * (n + ℓ z))) μG)
    (hr2W : Integrable (fun z => r z ^ 2) μW) (hr2G : Integrable (fun z => r z ^ 2) μG)
    (hr4W : Integrable (fun z => r z ^ 4) μW) (hr4G : Integrable (fun z => r z ^ 4) μG)
    (hvW : Integrable (fun z => (ℓ z - ℓbar) ^ 2) μW)
    (hvG : Integrable (fun z => (ℓ z - ℓbar) ^ 2) μG)
    (h39W : |∫ z, Δ z ∂μW - ∫ z, r z ^ 2 / (2 * (n + ℓ z)) ∂μW| ≤ e₁)
    (h39G : |∫ z, Δ z ∂μG - ∫ z, r z ^ 2 / (2 * (n + ℓ z)) ∂μG| ≤ e₁)
    (hmatch : ∫ z, r z ^ 2 ∂μW = ∫ z, r z ^ 2 ∂μG)
    (h38W : ∫ z, r z ^ 4 ∂μW ≤ M₄) (h38G : ∫ z, r z ^ 4 ∂μG ≤ M₄)
    (h216W : ∫ z, (ℓ z - ℓbar) ^ 2 ∂μW ≤ V) (h216G : ∫ z, (ℓ z - ℓbar) ^ 2 ∂μG ≤ V) :
    |∫ z, Δ z ∂μW - ∫ z, Δ z ∂μG| ≤ 2 * e₁ + (t * M₄ + V / t) / (2 * n ^ 2) := by
  have hq'W : Integrable (fun z => r z ^ 2 / (2 * (n + ℓbar))) μW := hr2W.div_const _
  have hq'G : Integrable (fun z => r z ^ 2 / (2 * (n + ℓbar))) μG := hr2G.div_const _
  have aW := resolvent_integral_le μW hn r ℓ ℓbar hℓ hℓbar ht hqW hq'W hr4W hvW
  have aG := resolvent_integral_le μG hn r ℓ ℓbar hℓ hℓbar ht hqG hq'G hr4G hvG
  have hbar : ∫ z, r z ^ 2 / (2 * (n + ℓbar)) ∂μW = ∫ z, r z ^ 2 / (2 * (n + ℓbar)) ∂μG := by
    rw [integral_div, integral_div, hmatch]
  have hn2 : 0 < 4 * n ^ 2 := by positivity
  have bW : (t * ∫ z, r z ^ 4 ∂μW + (∫ z, (ℓ z - ℓbar) ^ 2 ∂μW) / t) / (4 * n ^ 2) ≤
      (t * M₄ + V / t) / (4 * n ^ 2) := by
    apply div_le_div_of_nonneg_right _ hn2.le
    have := div_le_div_of_nonneg_right h216W ht.le
    nlinarith
  have bG : (t * ∫ z, r z ^ 4 ∂μG + (∫ z, (ℓ z - ℓbar) ^ 2 ∂μG) / t) / (4 * n ^ 2) ≤
      (t * M₄ + V / t) / (4 * n ^ 2) := by
    apply div_le_div_of_nonneg_right _ hn2.le
    have := div_le_div_of_nonneg_right h216G ht.le
    nlinarith
  have e2 : (t * M₄ + V / t) / (2 * n ^ 2) = 2 * ((t * M₄ + V / t) / (4 * n ^ 2)) := by
    field_simp; ring
  rw [e2]
  rw [abs_le] at h39W h39G aW aG ⊢
  constructor <;> linarith [h39W.1, h39W.2, h39G.1, h39G.2, aW.1, aW.2, aG.1, aG.2]

/-- Step 9 with the optimal `t = √(V/M₄)`: `|E Δ(W) - E Δ(G)| ≤ 2 e₁ + √(M₄ V)/n²`. -/
theorem row_step_bound_sqrt (μW μG : Measure X) [IsProbabilityMeasure μW]
    [IsProbabilityMeasure μG] {n : ℝ} (hn : 0 < n) (Δ r ℓ : X → ℝ) (ℓbar : ℝ)
    (hℓ : ∀ z, 0 ≤ ℓ z) (hℓbar : 0 ≤ ℓbar) {e₁ M₄ V : ℝ} (hM : 0 < M₄) (hV : 0 < V)
    (hqW : Integrable (fun z => r z ^ 2 / (2 * (n + ℓ z))) μW)
    (hqG : Integrable (fun z => r z ^ 2 / (2 * (n + ℓ z))) μG)
    (hr2W : Integrable (fun z => r z ^ 2) μW) (hr2G : Integrable (fun z => r z ^ 2) μG)
    (hr4W : Integrable (fun z => r z ^ 4) μW) (hr4G : Integrable (fun z => r z ^ 4) μG)
    (hvW : Integrable (fun z => (ℓ z - ℓbar) ^ 2) μW)
    (hvG : Integrable (fun z => (ℓ z - ℓbar) ^ 2) μG)
    (h39W : |∫ z, Δ z ∂μW - ∫ z, r z ^ 2 / (2 * (n + ℓ z)) ∂μW| ≤ e₁)
    (h39G : |∫ z, Δ z ∂μG - ∫ z, r z ^ 2 / (2 * (n + ℓ z)) ∂μG| ≤ e₁)
    (hmatch : ∫ z, r z ^ 2 ∂μW = ∫ z, r z ^ 2 ∂μG)
    (h38W : ∫ z, r z ^ 4 ∂μW ≤ M₄) (h38G : ∫ z, r z ^ 4 ∂μG ≤ M₄)
    (h216W : ∫ z, (ℓ z - ℓbar) ^ 2 ∂μW ≤ V) (h216G : ∫ z, (ℓ z - ℓbar) ^ 2 ∂μG ≤ V) :
    |∫ z, Δ z ∂μW - ∫ z, Δ z ∂μG| ≤ 2 * e₁ + Real.sqrt (M₄ * V) / n ^ 2 := by
  set t := Real.sqrt (V / M₄)
  have ht : 0 < t := Real.sqrt_pos.2 (div_pos hV hM)
  have h := row_step_bound μW μG hn Δ r ℓ ℓbar hℓ hℓbar ht hqW hqG hr2W hr2G hr4W hr4G
    hvW hvG h39W h39G hmatch h38W h38G h216W h216G
  have htt : t ^ 2 = V / M₄ := Real.sq_sqrt (div_pos hV hM).le
  have hs : Real.sqrt (M₄ * V) = t * M₄ := by
    rw [show M₄ * V = (t * M₄) ^ 2 by rw [mul_pow, htt]; field_simp]
    exact Real.sqrt_sq (by positivity)
  have e : (t * M₄ + V / t) / (2 * n ^ 2) = Real.sqrt (M₄ * V) / n ^ 2 := by
    rw [hs]
    have : V / t = t * M₄ := by
      rw [div_eq_iff ht.ne', show t * M₄ * t = t ^ 2 * M₄ by ring, htt]
      field_simp
    rw [this]; field_simp; ring
  rwa [e] at h

/-! ### From the per-row Lindeberg step on the joint space to `KSMeanBound` -/

section Joint

open EllipsoidFitting.TighterWindow.Upper

variable {d n : ℕ}

/-- The joint space of the actual sample and the Gaussian design (independent). -/
noncomputable def jointMeasure (d n : ℕ) :
    Measure ((Fin n → Fin d → ℝ) × (Fin n → MatE d)) :=
  (gaussianSample d n).prod (designMeasure (MatE d) n)

instance (d n : ℕ) : IsProbabilityMeasure (jointMeasure d n) := by
  unfold jointMeasure; infer_instance

/-- Actual features on the joint space. -/
noncomputable def WJ (ω : (Fin n → Fin d → ℝ) × (Fin n → MatE d)) : Fin n → SqMat d := wArr ω.1
/-- Gaussian features on the joint space. -/
noncomputable def GJ (ω : (Fin n → Fin d → ℝ) × (Fin n → MatE d)) : Fin n → SqMat d :=
  featG (d := d) ω.2

/-- The per-row Lindeberg step (KS (35) summand) on the joint space, error `e`. Named. -/
def KSRowStep (d n : ℕ) (β γ e : ℝ) : Prop :=
  ∀ i < n, |∫ ω, barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
      (hybrid (WJ ω) (GJ ω) (i + 1)) β γ ∂jointMeasure d n -
    ∫ ω, barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
      (hybrid (WJ ω) (GJ ω) i) β γ ∂jointMeasure d n| ≤ e

theorem continuous_wArr : Continuous fun v : Fin n → Fin d → ℝ => wArr v := by
  refine continuous_pi fun i => ?_
  exact continuous_quadFeature.comp ((continuous_apply i).const_smul (Real.sqrt d))

theorem continuous_hybrid_joint (i : ℕ) :
    Continuous fun ω : (Fin n → Fin d → ℝ) × (Fin n → MatE d) => hybrid (WJ ω) (GJ ω) i := by
  refine continuous_pi fun j => ?_
  simp only [hybrid]
  split_ifs
  · exact (continuous_apply j).comp (continuous_wArr.comp continuous_fst)
  · exact (continuous_apply j).comp (continuous_featG.comp continuous_snd)

/-- Anchor of a hybrid array is bounded by the two anchors. -/
theorem objF_hybrid_le {β : ℝ} (hβ : 0 ≤ β) (W G : Fin n → SqMat d) (i : ℕ) :
    objF TighterWindow.frobPair frobRidge (hybrid W G i) β 1 0 ≤
      objF TighterWindow.frobPair frobRidge W β 1 0 + objF TighterWindow.frobPair frobRidge G β 1 0 := by
  unfold objF
  have hs : ∑ j, ((0 : ℝ) - TighterWindow.frobPair (hybrid W G i j) 1) ^ 2 ≤
      ∑ j, ((0 : ℝ) - TighterWindow.frobPair (W j) 1) ^ 2 +
        ∑ j, ((0 : ℝ) - TighterWindow.frobPair (G j) 1) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [hybrid]
    split_ifs
    · nlinarith [sq_nonneg ((0 : ℝ) - TighterWindow.frobPair (G j) 1)]
    · nlinarith [sq_nonneg ((0 : ℝ) - TighterWindow.frobPair (W j) 1)]
  have hc : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hs hc
  have h2 : 0 ≤ β * (frobRidge (1 : SqMat d) + (0 : ℝ) ^ 2) :=
    mul_nonneg hβ (add_nonneg (frobRidge_nonneg _) (sq_nonneg _))
  nlinarith

theorem integrable_anchor_W (hd : 0 < d) (β : ℝ) :
    Integrable (fun v : Fin n → Fin d → ℝ => objF TighterWindow.frobPair frobRidge (wArr v) β 1 0)
      (gaussianSample d n) := by
  have h := integrable_anchorF (n := n) (by omega : 1 ≤ d) β
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  show anchorF (featArr v) β = objF TighterWindow.frobPair frobRidge (wArr v) β 1 0
  unfold anchorF
  rw [objF_eq_of_isHermitian (featArr v) β Matrix.isHermitian_one 0, featArr_eq_wArr]

theorem integrable_anchor_G (hd : 0 < d) {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun X : Fin n → MatE d => objF TighterWindow.frobPair frobRidge (featG X) β 1 0)
      (designMeasure (MatE d) n) := by
  have hnorm : ∀ i : Fin n, Integrable (fun X : Fin n → MatE d => ‖X i‖ ^ 2)
      (designMeasure (MatE d) n) := by
    intro i
    have h0 : Integrable (fun v : MatE d => ‖v‖ ^ 2) (stdGaussian (MatE d)) := by
      have := (IsGaussian.memLp_two_id (μ := stdGaussian (MatE d))).integrable_norm_pow
        (by norm_num)
      simpa using this
    exact (measurePreserving_eval (fun _ : Fin n => stdGaussian (MatE d)) i).integrable_comp_of_integrable h0
  have hbound : Integrable (fun X : Fin n → MatE d =>
      (1 / (2 * (n : ℝ))) * ∑ i, (2 / d * d ^ 2) * ‖X i‖ ^ 2 + 2 * β)
      (designMeasure (MatE d) n) :=
    ((integrable_finsetSum _ fun i _ => (hnorm i).const_mul _).const_mul _).add (integrable_const _)
  have hmeas : Continuous fun X : Fin n → MatE d =>
      objF TighterWindow.frobPair frobRidge (featG X) β 1 0 := by
    have hs : Continuous fun X : Fin n → MatE d =>
        ∑ i, ((0 : ℝ) - TighterWindow.frobPair (featG (d := d) X i) 1) ^ 2 :=
      continuous_finsetSum _ fun i _ => (continuous_const.sub ((continuous_frobPair_left _).comp
        ((continuous_apply i).comp continuous_featG))).pow 2
    show Continuous fun X : Fin n → MatE d => (1 / (2 * (n : ℝ))) *
      ∑ i, ((0 : ℝ) - TighterWindow.frobPair (featG X i) 1) ^ 2 +
        β * (frobRidge (1 : SqMat d) + (0 : ℝ) ^ 2)
    exact (continuous_const.mul hs).add continuous_const
  refine Integrable.mono' hbound hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (objF_nonneg hβ frobRidge_nonneg _ _)]
  unfold objF
  rw [frobRidge_one hd]
  have hterm : ∀ i, ((0 : ℝ) - TighterWindow.frobPair (featG X i) 1) ^ 2 ≤
      (2 / d * d ^ 2) * ‖X i‖ ^ 2 := by
    intro i
    have h := abs_frobPair_featG_one_le (X i)
    have hs : Real.sqrt (2 / d) ^ 2 = 2 / d := Real.sq_sqrt (by positivity)
    have hsq : (TighterWindow.frobPair (featG X i) 1) ^ 2 ≤ (Real.sqrt (2 / d) * (d * ‖X i‖)) ^ 2 :=
      sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    calc ((0 : ℝ) - TighterWindow.frobPair (featG X i) 1) ^ 2
        = (TighterWindow.frobPair (featG X i) 1) ^ 2 := by ring
      _ ≤ (Real.sqrt (2 / d) * (d * ‖X i‖)) ^ 2 := hsq
      _ = (2 / d * d ^ 2) * ‖X i‖ ^ 2 := by rw [mul_pow, mul_pow, hs]; ring
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  have hc : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsum hc]

/-- Integrability of every hybrid barrier value on the joint space. -/
theorem integrable_hybrid (hd : 0 < d) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (i : ℕ) :
    Integrable (fun ω => barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge
      logDetBarrier (hybrid (WJ ω) (GJ ω) i) β γ) (jointMeasure d n) := by
  have hW := (integrable_anchor_W (n := n) hd β).comp_fst (designMeasure (MatE d) n)
  have hG := (integrable_anchor_G (n := n) hd hβ).comp_snd (gaussianSample d n)
  refine Integrable.mono' (hW.add hG)
    (measurable_barrierPhi_comp _ (continuous_hybrid_joint i) hβ hγ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  have hne : Nonempty (traceDomain d × ℝ) := ⟨(⟨1, one_mem_traceDomain⟩, 0)⟩
  have h0 : 0 ≤ barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
      (hybrid (WJ ω) (GJ ω) i) β γ := by
    unfold barrierPhi
    exact le_ciInf fun p => add_nonneg (objF_nonneg hβ frobRidge_nonneg _ _)
      (mul_nonneg hγ (logDetBarrier_nonneg p.1.2))
  have h1 := barrierPhi_le (pair := TighterWindow.frobPair) (Z := hybrid (WJ ω) (GJ ω) i) hβ hγ
    frobRidge_nonneg (fun R hR => logDetBarrier_nonneg hR) one_mem_traceDomain 0
  rw [logDetBarrier_one, mul_zero, add_zero] at h1
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1.trans (objF_hybrid_le hβ _ _ i)

/-- **KS (25) from the per-row step.** `KSRowStep` with error `e` gives `KSMeanBound` with `n e`. -/
theorem ksMeanBound_of_rowStep (hd : 0 < d) {β γ e : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hstep : KSRowStep d n β γ e) :
    KSMeanBound (gaussianSample d n) (designMeasure (MatE d) n) (traceDomain d) logDetBarrier β γ
      (fun v => wArr v) (fun X => featG (d := d) X) (n * e) := by
  have h := abs_integral_sub_le_mul (μ := jointMeasure d n)
    (fun Z => barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier Z β γ)
    WJ GJ (fun i _ => integrable_hybrid hd hβ hγ i) e hstep
  unfold KSMeanBound
  have e1 : ∫ ω, barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
      (WJ ω) β γ ∂jointMeasure d n = ∫ v, barrierPhi (traceDomain d) TighterWindow.frobPair
        frobRidge logDetBarrier (wArr v) β γ ∂gaussianSample d n := by
    have := integral_fun_fst (μ := gaussianSample d n) (ν := designMeasure (MatE d) n)
      (fun v => barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
        (wArr v) β γ)
    simpa [jointMeasure, WJ] using this
  have e2 : ∫ ω, barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
      (GJ ω) β γ ∂jointMeasure d n = ∫ X, barrierPhi (traceDomain d) TighterWindow.frobPair
        frobRidge logDetBarrier (featG (d := d) X) β γ ∂designMeasure (MatE d) n := by
    have := integral_fun_snd (μ := gaussianSample d n) (ν := designMeasure (MatE d) n)
      (fun X => barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
        (featG (d := d) X) β γ)
    simpa [jointMeasure, GJ] using this
  rw [← e1, ← e2]
  exact h

/-- `KSRowStep` at the per-row error `A/n` gives `KSMeanBound` at `A`. -/
theorem ksMeanBound_of_rowStep' (hd : 0 < d) (hn : 0 < n) {β γ A : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hstep : KSRowStep d n β γ (A / n)) :
    KSMeanBound (gaussianSample d n) (designMeasure (MatE d) n) (traceDomain d) logDetBarrier β γ
      (fun v => wArr v) (fun X => featG (d := d) X) A := by
  have h := ksMeanBound_of_rowStep hd hβ hγ hstep
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rwa [mul_div_cancel₀ _ hn'] at h

/-- **Upper window, integration round 4**: `KSMeanBound` replaced by the per-row Lindeberg step
`KSRowStep` (KS (35) summand) on the joint space. -/
theorem upper_tendsto_zero_integrated5 {Cm n0 A : ℝ} {dR : ℕ} (hCm : 0 ≤ Cm) (hA : 0 < A)
    (hG : ∀ d : ℕ, GordonEscapeStatement (MatE d))
    (hrow : ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
      KSRowStep d n β γ
        (Cm / β ^ 2 * ((Real.sqrt ((n : ℝ) * γ))⁻¹ + (d : ℝ) * Real.sqrt d / n) / n))
    {pd : ℕ → ℝ} (hpd : Tendsto pd atTop (𝓝 0))
    (hdev : ∀ d n : ℕ, dR ≤ d → (d : ℝ) ^ 2 / 5 ≤ n → (n : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10 →
      SmallBallDeviation (gaussianSample d n) (psdTraceSet d) (fun v i => Real.sqrt d • v i)
        (1 / (4 * Real.sqrt 240)) (A * Real.log d) (ENNReal.ofReal (pd d))) :
    0 < upperK0 Cm A ∧ ∀ K : ℝ, upperK0 Cm A < K → ∀ m : ℕ → ℕ,
      (∀ᶠ d : ℕ in atTop, (1 + fK K d) * center d ≤ m d) →
        Tendsto (fun d => fitProb d (m d)) atTop (𝓝 0) :=
  upper_tendsto_zero_integrated4 hCm hA hG
    (fun d n β γ hd hn hβ hβ1 hγ hng => ksMeanBound_of_rowStep' (by omega) (by omega) hβ.le hγ.le
      (hrow d n β γ hd hn hβ hβ1 hγ hng)) hpd hdev

end Joint

end EllipsoidFitting.TighterWindow.KSMean
