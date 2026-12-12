import tighter.ks_mean_discharge
import tighter.stretch_discharge

/-!
# KS (25) in moment form from A02's generic chain (worker A08)

* `rowLocalG_mono`: `RowLocalG` is monotone in the `(38)` bound `M₄`.
* `ksMeanBoundG_of_dom`: KS (25) when the leave-one-out scale `S` (any function) is dominated by a
  measurable `S_d ≥ S` with `∫ S_d² ≤ M₂` (the moment input of Theorem 2.9'); no measurability of
  `S` is needed.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology Matrix
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow.Stretch

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Upper
  EllipsoidFitting.TighterWindow.KSMeanGen

variable {d n : ℕ}

theorem rowLocalG_mono {D : Set (SqMat d)} {B : SqMat d → ℝ} {P : Measure (Fin d → ℝ)}
    {φ : (Fin d → ℝ) → SqMat d} {β γ V : ℝ} {M₄ M₄' : Fin n → (Fin n → KSMean.Row d) → ℝ}
    (h : RowLocalG D B P φ n β γ M₄ V) (hM : ∀ i x, M₄ i x ≤ M₄' i x) :
    RowLocalG D B P φ n β γ M₄' V := by
  intro i x
  obtain ⟨m, ℓbar, r, ℓ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20⟩ := h i x
  exact ⟨m, ℓbar, r, ℓ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17.trans (hM i x), h18.trans (hM i x), h19, h20⟩

/-- **KS (25), moment form, generic domain.** -/
theorem ksMeanBoundG_of_dom {D : Set (SqMat d)} {B : SqMat d → ℝ} {P : Measure (Fin d → ℝ)}
    [IsProbabilityMeasure P] {φ : (Fin d → ℝ) → SqMat d} (hg : GenData D B P φ) (hd : 0 < d)
    (hn : 0 < n) {β γ V C8 M2 : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) (hV : 0 < V) (hC8 : 0 < C8)
    (S Sd : Fin n → (Fin n → KSMean.Row d) → ℝ) (hS0 : ∀ i x, 0 ≤ S i x)
    (hSd : ∀ i x, S i x ≤ Sd i x) (hSdm : ∀ i, Measurable (Sd i))
    (hSd2 : ∀ i, Integrable (fun x => Sd i x ^ 2) (Measure.pi fun _ : Fin n => rowLawG P))
    (hSd2b : ∀ i, ∫ x, Sd i x ^ 2 ∂(Measure.pi fun _ : Fin n => rowLawG P) ≤ M2)
    (hloc : RowLocalG D B P φ n β γ (fun i x => C8 * (S i x ^ 2 + 1)) V) :
    KSMeanBound (Measure.pi fun _ : Fin n => P) (designMeasure (MatE d) n) D B β γ
      (fun v i => φ (v i)) (fun X => featG (d := d) X)
      (n * (2 * (2 * (1 + 2 * (C8 * (M2 + 1))) / (√γ * n * √n)) +
        Real.sqrt V * (Real.sqrt C8 * ((M2 + 1) / 2 + 1)) / n ^ 2)) := by
  set μ := Measure.pi fun _ : Fin n => rowLawG P
  have hSd0 : ∀ i x, 0 ≤ Sd i x := fun i x => (hS0 i x).trans (hSd i x)
  have hloc' : RowLocalG D B P φ n β γ (fun i x => C8 * (Sd i x ^ 2 + 1)) V :=
    rowLocalG_mono hloc fun i x => by
      have := pow_le_pow_left₀ (hS0 i x) (hSd i x) 2
      exact mul_le_mul_of_nonneg_left (by linarith) hC8.le
  have hM : ∀ i x, 0 < C8 * (Sd i x ^ 2 + 1) := fun i x => by positivity
  have hMi : ∀ i, Integrable (fun x => C8 * (Sd i x ^ 2 + 1)) μ := fun i =>
    ((hSd2 i).add (integrable_const 1)).const_mul C8
  have hsq : ∀ i x, Real.sqrt (C8 * (Sd i x ^ 2 + 1)) ≤ Real.sqrt C8 * ((Sd i x ^ 2 + 1) / 2 + 1) := by
    intro i x
    rw [Real.sqrt_mul hC8.le]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (Sd i x ^ 2 + 1), sq_nonneg (Sd i x)]
  have iB : ∀ i, Integrable (fun x => Real.sqrt C8 * ((Sd i x ^ 2 + 1) / 2 + 1)) μ := fun i =>
    ((((hSd2 i).add (integrable_const 1)).div_const 2).add (integrable_const 1)).const_mul _
  have hSi : ∀ i, Integrable (fun x => Real.sqrt (C8 * (Sd i x ^ 2 + 1))) μ := fun i =>
    (iB i).mono' (((((hSdm i).pow_const 2).add measurable_const).const_mul C8).sqrt
      |>.aestronglyMeasurable) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hsq i x)
  have hMb : ∀ i, ∫ x, C8 * (Sd i x ^ 2 + 1) ∂μ ≤ C8 * (M2 + 1) := by
    intro i
    rw [integral_const_mul, integral_add (hSd2 i) (integrable_const 1)]
    simp only [integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left (by linarith [hSd2b i]) hC8.le
  have hSqb : ∀ i, ∫ x, Real.sqrt (C8 * (Sd i x ^ 2 + 1)) ∂μ ≤
      Real.sqrt C8 * ((M2 + 1) / 2 + 1) := by
    intro i
    refine (integral_mono (hSi i) (iB i) (hsq i)).trans ?_
    have i1 : Integrable (fun x => (Sd i x ^ 2 + 1) / 2) μ :=
      ((hSd2 i).add (integrable_const 1)).div_const 2
    have i2 : Integrable (fun x => Sd i x ^ 2 + 1) μ := (hSd2 i).add (integrable_const 1)
    rw [integral_const_mul, integral_add i1 (integrable_const 1), integral_div,
      integral_add (hSd2 i) (integrable_const 1)]
    simp only [integral_const, probReal_univ, one_smul]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    linarith [hSd2b i]
  exact ksMeanBound_of_rowStepG hg hd hβ hγ.le
    (rowStepG_of_local hg hd hn hβ hγ hV (fun i x => C8 * (Sd i x ^ 2 + 1)) hM hMi hSi hMb hSqb
      hloc')

/-! ### Measurable domination of the leave-one-out scale (from the Main Lemma) -/

/-- The measurable dominating scale `S_d(Z) = a₀ + a₁ Y(Z) + 𝟙_T(Z) (2 + d Y(Z))`. -/
noncomputable def domScale (d : ℕ) (A c : ℝ) (T : Set (Fin n → SqMat d)) (Z : Fin n → SqMat d) :
    ℝ :=
  (A + 4 / c + 2) + (2 / c + 1) * fullY Z + T.indicator (fun _ => (1 : ℝ)) Z * (2 + d * fullY Z)

theorem measurable_domScale {A c : ℝ} {T : Set (Fin n → SqMat d)} (hT : MeasurableSet T) :
    Measurable (domScale d A c T) := by
  unfold domScale
  have h1 := (measurable_fullY (d := d) (n := n))
  have h2 : Measurable (T.indicator fun _ : Fin n → SqMat d => (1 : ℝ)) :=
    measurable_const.indicator hT
  exact (measurable_const.add (measurable_const.mul h1)).add (h2.mul (measurable_const.add
    (measurable_const.mul h1)))

/-- **Main Lemma, dominated form.** For the hybrid law with pattern `p` and deleted row `i`,
there is a measurable `S_d ≥ 0` dominating every leave-one-out minimizer scale, with
`∫ S_d² ≤ M̄`. -/
theorem mainDom {A c Cf q0 : ℝ} {dR : ℕ} (hA : 0 < A) (hc : 0 < c) (hCf : 0 ≤ Cf)
    (hq0 : 0 < q0) (hsb : HybridSmallBallHyp A c Cf q0 dR) {D : Set (SqMat d)}
    {B : SqMat d → ℝ} (hadm : AdmissiblePair d D B) (hdd : max dR 1 ≤ d)
    (hn : (d : ℝ) ^ 2 / 8 ≤ n) {β γ : ℝ} (hβd : 1 / (d : ℝ) ≤ β) (hγ : 0 < γ)
    (p : Fin n → Bool) (i : Fin n) :
    ∃ Sd : (Fin n → SqMat d) → ℝ, Measurable Sd ∧ (∀ Z, 0 ≤ Sd Z) ∧
      (∀ Z q, IsLOOMin D B Z i β γ q → scaleS d q ≤ Sd Z) ∧
      Integrable (fun Z => Sd Z ^ 2) (hybridLaw d n p) ∧
      ∫ Z, Sd Z ^ 2 ∂hybridLaw d n p ≤ mainConst A c Cf q0 := by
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
  set ρ := Real.exp (-(q0 * d / 2))
  have hρ : 0 < ρ := Real.exp_pos _
  have hρ2 : Real.exp (-(q0 * d)) = ρ * ρ := by rw [← Real.exp_add]; congr 1; ring
  have hμTr : μ.real T ≤ Cf * (ρ * ρ) := by
    have hμT : μ T ≤ ENNReal.ofReal (Cf * Real.exp (-(q0 * d))) := by
      rw [measure_toMeasurable]; exact hsb d n hdR hn9 p i
    rw [← hρ2]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCf (Real.exp_pos _).le) hμT
  have hT1 : μ.real T ≤ 1 := measureReal_le_one
  have hT0 : 0 ≤ μ.real T := measureReal_nonneg
  set a0 := A + 4 / c + 2
  set a1 := 2 / c + 1
  have ha1 : 0 ≤ a1 := by positivity
  set ind : (Fin n → SqMat d) → ℝ := T.indicator fun _ => (1 : ℝ)
  have hind01 : ∀ Z, ind Z = 0 ∨ ind Z = 1 := fun Z => by
    by_cases hZ : Z ∈ T
    · exact Or.inr (Set.indicator_of_mem hZ _)
    · exact Or.inl (Set.indicator_of_notMem hZ _)
  refine ⟨domScale d A c T, measurable_domScale hT, fun Z => ?_, fun Z q hq => ?_, ?_⟩
  · have := fullY_nonneg Z
    rcases hind01 Z with h | h <;>
    · unfold domScale; simp only [ind] at h; rw [h]; positivity
  · have hS := scaleS_nonneg q
    have hY := fullY_nonneg Z
    have hAY := anchorY_le_fullY Z i
    have hAY0 := anchorY_nonneg Z i
    unfold domScale
    by_cases hZ : Z ∈ T
    · rw [Set.indicator_of_mem hZ, one_mul]
      have h1 := scale_le_ridge hd1 hadm hβ hγ.le hq
      have h2 : anchorY Z i / β ≤ d * fullY Z := by
        rw [div_le_iff₀ hβ]
        calc anchorY Z i ≤ fullY Z := hAY
          _ = fullY Z * 1 := (mul_one _).symm
          _ ≤ fullY Z * (d * β) := mul_le_mul_of_nonneg_left hdβ hY
          _ = d * fullY Z * β := by ring
      have h3 : 0 ≤ a0 + a1 * fullY Z := by positivity
      linarith
    · rw [Set.indicator_of_notMem hZ, zero_mul, add_zero]
      have hgood : SmallBallGoodAbsLOO A c Z i := by
        by_contra h; exact hZ (hbadT h)
      have h1 := scale_le_of_smallBall hd1 hadm hβ hγ.le hA hc hq hgood
      have h2 : a1 * anchorY Z i ≤ a1 * fullY Z := mul_le_mul_of_nonneg_left hAY ha1
      linarith
  -- moments of `S_d`
  set g : (Fin n → SqMat d) → ℝ := fun Z => 3 * a0 ^ 2 + 3 * a1 ^ 2 * fullY Z ^ 2 + 24 * ind Z +
    3 * (d : ℝ) ^ 2 * (ρ * fullY Z ^ 4 + ind Z / ρ)
  have hpt : ∀ Z, domScale d A c T Z ^ 2 ≤ g Z := by
    intro Z
    have h0 : 0 ≤ domScale d A c T Z := by
      have := fullY_nonneg Z
      rcases hind01 Z with h | h <;>
      · unfold domScale; simp only [ind] at h; rw [h]; positivity
    exact scale_sq_le (D := (d : ℝ)) h0 (fullY_nonneg Z) hρ (hind01 Z) le_rfl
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
  have hSd2i : Integrable (fun Z => domScale d A c T Z ^ 2) μ :=
    hgi.mono' ((measurable_domScale hT).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt Z)
  refine ⟨hSd2i, ?_⟩
  have := integral_mono hSd2i hgi hpt
  linarith

/-! ### The Lindeberg hybrid on row space has the fixed hybrid law -/

/-- The row map of `hybRowsG quadFeature · i` at coordinate `j`. -/
noncomputable def hybRowMap (d : ℕ) (i : ℕ) (j : ℕ) (y : KSMean.Row d) : SqMat d :=
  if j < i then quadFeature y.1 else KSMean.rowFeatG d y.2

theorem measurable_hybRowMap (d i j : ℕ) : Measurable (hybRowMap d i j) := by
  unfold hybRowMap
  split_ifs
  · exact (continuous_quadFeature.comp continuous_fst).measurable
  · exact (KSMean.continuous_rowFeatG.comp continuous_snd).measurable

theorem quadFeature_eq_featW {d : ℕ} (hd : 0 < d) (g : Fin d → ℝ) :
    quadFeature g = featW d ((Real.sqrt d)⁻¹ • g) := by
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hd)).ne'
  unfold quadFeature featW
  rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

theorem rowLawG_map_hybRowMap {d : ℕ} (hd : 0 < d) (i j : ℕ) :
    (rowLawG (stdGaussianPoint d)).map (hybRowMap d i j) = rowLaw d (decide (j < i)) := by
  unfold rowLawG hybRowMap rowLaw
  by_cases h : j < i
  · simp only [h, ite_true, decide_true]
    have e : (fun y : KSMean.Row d => quadFeature y.1) = quadFeature ∘ Prod.fst := rfl
    rw [e, ← Measure.map_map continuous_quadFeature.measurable measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul, featLaw_eq_map]
    congr 1
    funext g
    exact quadFeature_eq_featW hd g
  · simp only [h, ite_false, decide_false]
    have e : (fun y : KSMean.Row d => KSMean.rowFeatG d y.2) = KSMean.rowFeatG d ∘ Prod.snd := rfl
    rw [e, ← Measure.map_map KSMean.continuous_rowFeatG.measurable measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, frobGaussPoint_eq_gaussRow]
    rfl

theorem map_hybRowsG {d : ℕ} (hd : 0 < d) (i : Fin n) :
    (Measure.pi fun _ : Fin n => rowLawG (stdGaussianPoint d)).map
        (fun x => hybRowsG quadFeature x i) =
      hybridLaw d n (fun j => decide ((j : ℕ) < i)) := by
  have hf : (fun x : Fin n → KSMean.Row d => hybRowsG quadFeature x i) =
      fun (x : Fin n → KSMean.Row d) (j : Fin n) => hybRowMap d i j (x j) := by
    funext x j
    simp only [hybRowsG, hybrid, hybRowMap]
  rw [hf, Measure.pi_map_pi (fun j : Fin n => (measurable_hybRowMap d i j).aemeasurable)]
  unfold hybridLaw
  congr 1
  funext j
  exact rowLawG_map_hybRowMap hd i j

theorem measurable_hybRowsG {d : ℕ} (i : Fin n) :
    Measurable fun x : Fin n → KSMean.Row d => hybRowsG quadFeature x i := by
  have hf : (fun x : Fin n → KSMean.Row d => hybRowsG quadFeature x i) =
      fun (x : Fin n → KSMean.Row d) (j : Fin n) => hybRowMap d i j (x j) := by
    funext x j
    simp only [hybRowsG, hybrid, hybRowMap]
  rw [hf]
  exact measurable_pi_iff.mpr fun j => (measurable_hybRowMap d i j).comp (measurable_pi_apply j)

/-! ### Leave-one-out minimizers in the shared (A04) pairing -/

/-- The KS leave-one-out barrier objective with A04's pairing (the form A05 constructs). -/
noncomputable def looObjStd (B : SqMat d → ℝ) (Z : Fin n → SqMat d) (i : Fin n) (β γ : ℝ)
    (θ : SqMat d) (b : ℝ) : ℝ :=
  (1 / (2 * (n : ℝ))) * ∑ j ∈ Finset.univ.erase i, (b - TighterWindow.frobPair (Z j) θ) ^ 2 +
    β * (frobRidge θ + b ^ 2) + γ * B θ

/-- `q` is a leave-one-out minimizer (A04 pairing). -/
def IsLOOMinStd (D : Set (SqMat d)) (B : SqMat d → ℝ) (Z : Fin n → SqMat d) (i : Fin n)
    (β γ : ℝ) (q : SqMat d × ℝ) : Prop :=
  q.1 ∈ D ∧ ∀ θ ∈ D, ∀ b : ℝ, looObjStd B Z i β γ q.1 q.2 ≤ looObjStd B Z i β γ θ b

theorem looObjStd_eq {B : SqMat d → ℝ} {Z : Fin n → SqMat d} (hZ : ∀ j, (Z j)ᵀ = Z j)
    (i : Fin n) (β γ : ℝ) (θ : SqMat d) (b : ℝ) :
    looObjStd B Z i β γ θ b = looObjB B Z i β γ θ b := by
  unfold looObjStd looObjB
  rw [← ridgeFrob_eq_frobRidge]
  congr 3
  exact Finset.sum_congr rfl fun j _ => by rw [upperPair_eq (hZ j)]

theorem isLOOMin_of_std {D : Set (SqMat d)} {B : SqMat d → ℝ} {Z : Fin n → SqMat d}
    (hZ : ∀ j, (Z j)ᵀ = Z j) {i : Fin n} {β γ : ℝ} {q : SqMat d × ℝ}
    (h : IsLOOMinStd D B Z i β γ q) : IsLOOMin D B Z i β γ q := by
  refine ⟨h.1, fun θ hθ b => ?_⟩
  rw [← looObjStd_eq hZ, ← looObjStd_eq hZ]
  exact h.2 θ hθ b

theorem hybRowsG_transpose (x : Fin n → KSMean.Row d) (i : ℕ) (j : Fin n) :
    (hybRowsG quadFeature x i j)ᵀ = hybRowsG quadFeature x i j := by
  simp only [hybRowsG, hybrid]
  split_ifs
  · exact quadFeature_transpose _
  · unfold KSMean.rowFeatG symPart
    rw [transpose_smul, transpose_smul, transpose_add, transpose_transpose, add_comm]

theorem AdmissiblePair.continuousOn {D : Set (SqMat d)} {B : SqMat d → ℝ}
    (h : AdmissiblePair d D B) : ContinuousOn B D := by
  rcases h with ⟨rfl, rfl⟩ | ⟨a, b, -, -, -, rfl, rfl⟩
  · exact continuousOn_logDetBarrier
  · exact continuousOn_boxBarrier

/-! ### KS (25) in moment form, shared formalism -/

/-- **KS (25), moment form (Theorem 2.9' mean part), for the actual and reference features in
the shared formalism.** Inputs: the hybrid small ball (A10, proved), the per-row KS structure
`RowLocalG` with `M₄ = C₈(S² + 1)` for the true leave-one-out scale `S` (A05/A10's
`looScaleStd`), and `√V ≤ ...` is not needed here (it enters through `V`). The moment bound
`M₂ = M̄` comes from the Main Lemma; no measurability of `S` is assumed. -/
theorem ksMeanBound_std_moment {A c Cf q0 : ℝ} {dR : ℕ} (hA : 0 < A) (hc : 0 < c)
    (hCf : 0 ≤ Cf) (hq0 : 0 < q0) (hsb : HybridSmallBallHyp A c Cf q0 dR)
    {D : Set (SqMat d)} {B : SqMat d → ℝ} (hadm : AdmissiblePair d D B) (hdd : max dR 1 ≤ d)
    (hn8 : (d : ℝ) ^ 2 / 8 ≤ n) {β γ V C8 : ℝ} (hβd : 1 / (d : ℝ) ≤ β) (hγ : 0 < γ)
    (hV : 0 < V) (hC8 : 0 < C8) (S : Fin n → (Fin n → KSMean.Row d) → ℝ)
    (hSmin : ∀ (i : Fin n) (x : Fin n → KSMean.Row d), ∃ q, IsLOOMinStd D B (hybRowsG quadFeature x i) i β γ q ∧ S i x = scaleS d q)
    (hloc : RowLocalG D B (stdGaussianPoint d) quadFeature n β γ
      (fun i x => C8 * (S i x ^ 2 + 1)) V) :
    KSMeanBound (stdGaussianSample d n) (designMeasure (MatE d) n) D B β γ
      (fun v i => quadFeature (v i)) (fun X => featG (d := d) X)
      (n * (2 * (2 * (1 + 2 * (C8 * (mainConst A c Cf q0 + 1))) / (√γ * n * √n)) +
        Real.sqrt V * (Real.sqrt C8 * ((mainConst A c Cf q0 + 1) / 2 + 1)) / n ^ 2)) := by
  have hd1 : 1 ≤ d := le_trans (le_max_right _ _) hdd
  have hd : 0 < d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) hβd
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn8
  have hn : 0 < n := by exact_mod_cast hn0
  obtain ⟨hD1, hB0, hB1, -⟩ := hadm.facts
  have hg := genData_std hD1 hB0 hB1 hadm.continuousOn
  have hdom := fun i : Fin n =>
    mainDom hA hc hCf hq0 hsb hadm hdd hn8 hβd hγ (fun j : Fin n => decide ((j : ℕ) < i)) i
  choose Sd hSdm hSd0 hSdmin hSdi hSdb using hdom
  have hmap := fun i : Fin n => map_hybRowsG (n := n) hd i
  refine ksMeanBoundG_of_dom hg hd hn hβ.le hγ hV hC8 S
    (fun i x => Sd i (hybRowsG quadFeature x i)) (fun i x => ?_) (fun i x => ?_)
    (fun i => (hSdm i).comp (measurable_hybRowsG i)) (fun i => ?_) (fun i => ?_) hloc
  · obtain ⟨q, -, hq⟩ := hSmin i x; rw [hq]; exact scaleS_nonneg q
  · obtain ⟨q, hqm, hq⟩ := hSmin i x
    rw [hq]
    exact hSdmin i _ q (isLOOMin_of_std (hybRowsG_transpose x i) hqm)
  · have h := hSdi i
    rw [← hmap i] at h
    exact (integrable_map_measure (((hSdm i).pow_const 2).aestronglyMeasurable)
      (measurable_hybRowsG i).aemeasurable).mp h
  · have h := hSdb i
    rw [← hmap i, integral_map (measurable_hybRowsG i).aemeasurable
      ((hSdm i).pow_const 2).aestronglyMeasurable] at h
    exact h

/-! ### Measurability of `Φ(D, B; β, γ)` as a function of the feature array -/

theorem continuous_upperPair_right (Z : SqMat d) :
    Continuous fun θ : SqMat d => Upper.frobPair d Z θ := by
  simp only [Upper.frobPair_apply]
  exact (continuous_const.matrix_mul continuous_id).matrix_trace

theorem continuous_upperPair_left (θ : SqMat d) :
    Continuous fun Z : SqMat d => Upper.frobPair d Z θ := by
  simp only [Upper.frobPair_apply]
  exact (continuous_id.matrix_mul continuous_const).matrix_trace

theorem measurable_phiDB {D : Set (SqMat d)} {B : SqMat d → ℝ} (hD1 : (1 : SqMat d) ∈ D)
    (hBc : ContinuousOn B D) (hB0 : ∀ θ ∈ D, 0 ≤ B θ) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    Measurable fun G : Fin n → SqMat d => phiDB D B G β γ := by
  have hne0 : Nonempty (D × ℝ) := ⟨(⟨1, hD1⟩, 0)⟩
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (D × ℝ)
  have : Nonempty S := by
    obtain ⟨s, hs⟩ := hSd.nonempty
    exact ⟨⟨s, hs⟩⟩
  have hcount : Countable S := hSc.to_subtype
  have hB : Continuous fun p : D × ℝ => B (p.1 : SqMat d) :=
    (continuousOn_iff_continuous_domRestrict.1 hBc).comp continuous_fst
  have hθ : Continuous fun p : D × ℝ => (p.1 : SqMat d) := continuous_subtype_val.comp continuous_fst
  have hpar : ∀ G : Fin n → SqMat d, Continuous fun p : D × ℝ =>
      objF (Upper.frobPair d) (ridgeFrob d) G β p.1 p.2 + γ * B p.1 := by
    intro G
    have hs : Continuous fun p : D × ℝ =>
        ∑ i, (p.2 - Upper.frobPair d (G i) (p.1 : SqMat d)) ^ 2 :=
      continuous_finsetSum _ fun i _ =>
        (continuous_snd.sub ((continuous_upperPair_right _).comp hθ)).pow 2
    have hr : Continuous fun R : SqMat d => ridgeFrob d R := by
      unfold ridgeFrob
      fun_prop
    show Continuous fun p : D × ℝ =>
      (1 / (2 * (n : ℝ))) * ∑ i, (p.2 - Upper.frobPair d (G i) (p.1 : SqMat d)) ^ 2 +
        β * (ridgeFrob d (p.1 : SqMat d) + p.2 ^ 2) + γ * B (p.1 : SqMat d)
    exact ((continuous_const.mul hs).add (continuous_const.mul
      ((hr.comp hθ).add (continuous_snd.pow 2)))).add (continuous_const.mul hB)
  have hsam : ∀ p : D × ℝ, Measurable fun G : Fin n → SqMat d =>
      objF (Upper.frobPair d) (ridgeFrob d) G β p.1 p.2 + γ * B p.1 := by
    intro p
    have hs : Measurable fun G : Fin n → SqMat d =>
        ∑ i, (p.2 - Upper.frobPair d (G i) (p.1 : SqMat d)) ^ 2 :=
      Finset.measurable_sum _ fun i _ => (measurable_const.sub
        (((continuous_upperPair_left _).measurable).comp (measurable_pi_apply i))).pow_const 2
    show Measurable fun G : Fin n → SqMat d =>
      (1 / (2 * (n : ℝ))) * ∑ i, (p.2 - Upper.frobPair d (G i) (p.1 : SqMat d)) ^ 2 +
        β * (ridgeFrob d (p.1 : SqMat d) + p.2 ^ 2) + γ * B (p.1 : SqMat d)
    exact ((measurable_const.mul hs).add measurable_const).add measurable_const
  have heq : (fun G : Fin n → SqMat d => phiDB D B G β γ) = fun G => ⨅ s : S,
      (objF (Upper.frobPair d) (ridgeFrob d) G β s.1.1 s.1.2 + γ * B s.1.1) := by
    funext G
    exact iInf_eq_iInf_dense (hpar G) (bddBelow_barrier hβ hγ (ridgeFrob_nonneg) hB0) hSd
  rw [heq]
  exact Measurable.iInf fun s => hsam s.1

/-! ### Transfer between the repository and the shared formalisms -/

theorem featArr_eq_quad (v : Fin n → Fin d → ℝ) :
    featArr v = fun i => quadFeature (Real.sqrt d • v i) := rfl

theorem phiDB_featArr {D : Set (SqMat d)} {B : SqMat d → ℝ} (β γ : ℝ) (v : Fin n → Fin d → ℝ) :
    phiDB D B (featArr v) β γ = phiGen D B β γ (sampleSmul (Real.sqrt d) v) := by
  unfold phiDB phiGen
  exact barrierPhi_pair_eq (Z := featArr v) (fun i => quadFeature_transpose (Real.sqrt d • v i))
    D B β γ

theorem sampleSmul_cancel (hd : 0 < d) (g : Fin n → Fin d → ℝ) :
    sampleSmul (Real.sqrt d) (sampleSmul (Real.sqrt d)⁻¹ g) = g := by
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hd)).ne'
  funext i; simp only [sampleSmul, smul_smul, mul_inv_cancel₀ hs, one_smul]

theorem phiDB_featArr_comp (hd : 0 < d) {D : Set (SqMat d)} {B : SqMat d → ℝ} (β γ : ℝ) :
    (fun v : Fin n → Fin d → ℝ => phiDB D B (featArr v) β γ) ∘ sampleSmul (Real.sqrt d)⁻¹ =
      phiGen D B β γ := by
  funext g; simp only [Function.comp_apply, phiDB_featArr, sampleSmul_cancel hd]

theorem phiDB_featG {D : Set (SqMat d)} {B : SqMat d → ℝ} (β γ : ℝ) (X : Fin n → MatE d) :
    phiDB D B (featG X) β γ = barrierPhi D TighterWindow.frobPair frobRidge B (featG X) β γ := by
  unfold phiDB; exact barrierPhi_pair_eq (featG_transpose X) _ _ _ _

/-- **The non-mean clauses of `KSMeanVarAt`, unconditionally** (A03's `memLp_phiGen`,
`variance_phiGen_le`, `integrable_phiGGen`, transferred). -/
theorem ksVarClauses {D : Set (SqMat d)} {B : SqMat d → ℝ} (hadm : AdmissiblePair d D B)
    (hd : 0 < d) (hn : 0 < n) {β γ : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hγ : 0 ≤ γ) :
    MemLp (fun v : Fin n → Fin d → ℝ => phiDB D B (featArr v) β γ) 2 (gaussianSample d n) ∧
      variance (fun v : Fin n → Fin d → ℝ => phiDB D B (featArr v) β γ) (gaussianSample d n) ≤
        2280 / (β ^ 2 * n) ∧
      Integrable (fun G : Fin n → SqMat d => phiDB D B G β γ) (frobGaussSample d n) := by
  obtain ⟨hD1, hB0, hB1, hPSD⟩ := hadm.facts
  have hBc := hadm.continuousOn
  have hDH : ∀ θ ∈ D, θ.IsHermitian := by
    rcases hadm with ⟨rfl, rfl⟩ | ⟨a, b, -, -, -, rfl, rfl⟩
    · exact fun θ hθ => hθ.1.isHermitian
    · exact fun θ hθ => hθ.1
  have hm : Measurable fun v : Fin n → Fin d → ℝ => phiDB D B (featArr v) β γ := by
    have : (fun v : Fin n → Fin d → ℝ => phiDB D B (featArr v) β γ) =
        phiGen D B β γ ∘ sampleSmul (Real.sqrt d) := by
      funext v; exact phiDB_featArr β γ v
    rw [this]
    exact (measurable_phiGen D B hD1 hBc hB0 hβ.le hγ).comp (measurable_sampleSmul _)
  have hsm := (measurable_sampleSmul (d := d) (m := n) (Real.sqrt d)⁻¹).aemeasurable
    (μ := stdGaussianSample d n)
  refine ⟨?_, ?_, ?_⟩
  · rw [gaussianSample_eq_map_smul, memLp_map_measure_iff hm.aestronglyMeasurable hsm,
      phiDB_featArr_comp hd]
    exact memLp_phiGen (n := n) D B hd hD1 hBc hB0 hB1 hβ.le hγ
  · rw [gaussianSample_eq_map_smul, variance_map hm.aemeasurable hsm, phiDB_featArr_comp hd]
    have h := variance_phiGen_le (n := n) D B hd hn hD1 hDH hBc hB0 hB1 hβ hγ
    unfold KSVarianceW at h
    refine h.trans ?_
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : β ^ 2 ≤ 1 := by nlinarith
    have h3 : 60 * (30 + 8 * β ^ 2) ≤ 2280 := by nlinarith
    have h4 : (0 : ℝ) ≤ β ^ 2 * n := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h3 h4]
  · rw [frobGaussSample_eq_refFeatureSample, refFeatureSample,
      integrable_map_measure (measurable_phiDB hD1 hBc hB0 hβ.le hγ).aestronglyMeasurable
        (measurable_featG d n).aemeasurable]
    have h := integrable_phiGGen (n := n) D B hd hD1 hBc hB0 hB1 hβ.le hγ
    refine h.congr (Eventually.of_forall fun X => ?_)
    simp only [Function.comp_apply, phiDB_featG]

/-- **Mean transfer**: `KSMeanBound` in the shared formalism gives the mean clause of
`KSMeanVarAt` in the repository formalism. -/
theorem mean_transfer {D : Set (SqMat d)} {B : SqMat d → ℝ} (hadm : AdmissiblePair d D B)
    (hd : 0 < d) {β γ A : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (h : KSMeanBound (stdGaussianSample d n) (designMeasure (MatE d) n) D B β γ
      (fun v i => quadFeature (v i)) (fun X => featG (d := d) X) A) :
    |(∫ v, phiDB D B (featArr v) β γ ∂gaussianSample d n) -
        ∫ G, phiDB D B G β γ ∂frobGaussSample d n| ≤ A := by
  obtain ⟨hD1, hB0, -, -⟩ := hadm.facts
  have hBc := hadm.continuousOn
  have hm : Measurable fun v : Fin n → Fin d → ℝ => phiDB D B (featArr v) β γ := by
    have : (fun v : Fin n → Fin d → ℝ => phiDB D B (featArr v) β γ) =
        phiGen D B β γ ∘ sampleSmul (Real.sqrt d) := by
      funext v; exact phiDB_featArr β γ v
    rw [this]
    exact (measurable_phiGen D B hD1 hBc hB0 hβ hγ).comp (measurable_sampleSmul _)
  have e1 : (∫ v, phiDB D B (featArr v) β γ ∂gaussianSample d n) =
      ∫ g, phiGen D B β γ g ∂stdGaussianSample d n := by
    rw [gaussianSample_eq_map_smul, integral_map (measurable_sampleSmul _).aemeasurable
      hm.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    exact congrFun (phiDB_featArr_comp (n := n) hd (D := D) (B := B) β γ) g
  have e2 : (∫ G, phiDB D B G β γ ∂frobGaussSample d n) =
      ∫ X, barrierPhi D TighterWindow.frobPair frobRidge B (featG X) β γ
        ∂designMeasure (MatE d) n := by
    rw [frobGaussSample_eq_refFeatureSample, refFeatureSample,
      integral_map (measurable_featG d n).aemeasurable
        (measurable_phiDB hD1 hBc hB0 hβ hγ).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun X => phiDB_featG β γ X)
  rw [e1, e2]
  exact h

/-! ### `KSMeanVarAt` from the shared per-row inputs -/

/-- **Shared per-row input** (agreed with A02; delivered by A05/A10 as `looScaleStd`): for every
admissible domain and parameters in range, the leave-one-out scale `S` of the true minimizer and
the KS Prop. 2.14 / 2.16 row structure `RowLocalG` with `M₄ = C₈ (S² + 1)`, `√V ≤ c_V β⁻¹ d^{3/2}`. -/
def KSRowInputS (C8 cV n0 : ℝ) : Prop :=
  ∀ (d n : ℕ) (D : Set (SqMat d)) (B : SqMat d → ℝ) (β γ : ℝ), AdmissiblePair d D B → 1 ≤ d →
    2 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
    ∃ (V : ℝ) (S : Fin n → (Fin n → KSMean.Row d) → ℝ), 0 < V ∧
      Real.sqrt V ≤ cV / β * (d * Real.sqrt d) ∧
      (∀ (i : Fin n) (x : Fin n → KSMean.Row d),
        ∃ q, IsLOOMinStd D B (hybRowsG quadFeature x i) i β γ q ∧ S i x = scaleS d q) ∧
      RowLocalG D B (stdGaussianPoint d) quadFeature n β γ (fun i x => C8 * (S i x ^ 2 + 1)) V

/-- The moment-form mean constant. -/
noncomputable def cmMom (C8 cV M : ℝ) : ℝ :=
  4 * (1 + 2 * (C8 * (M + 1))) + cV * (Real.sqrt C8 * ((M + 1) / 2 + 1))

theorem moment_error_le {n d β γ V C8 cV M : ℝ} (hn : 0 < n) (hd : 0 ≤ d) (hβ : 0 < β)
    (hγ : 0 < γ) (hV : 0 < V) (hC8 : 0 ≤ C8) (hcV : 0 ≤ cV) (hM : 0 ≤ M)
    (hVb : Real.sqrt V ≤ cV / β * (d * Real.sqrt d)) :
    n * (2 * (2 * (1 + 2 * (C8 * (M + 1))) / (√γ * n * √n)) +
        Real.sqrt V * (Real.sqrt C8 * ((M + 1) / 2 + 1)) / n ^ 2) ≤
      cmMom C8 cV M * ((Real.sqrt (n * γ))⁻¹ + β⁻¹ * (d * Real.sqrt d / n)) := by
  set X := 1 + 2 * (C8 * (M + 1))
  set Y := Real.sqrt C8 * ((M + 1) / 2 + 1)
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hsn : 0 < √n := Real.sqrt_pos.2 hn
  have hsg : 0 < √γ := Real.sqrt_pos.2 hγ
  set u := (Real.sqrt (n * γ))⁻¹
  set w := β⁻¹ * (d * Real.sqrt d / n)
  have hu : 0 ≤ u := by positivity
  have hw : 0 ≤ w := by positivity
  have e1 : n * (2 * (2 * X / (√γ * n * √n))) = 4 * X * u := by
    simp only [u]; rw [Real.sqrt_mul hn.le]; field_simp; ring
  have e2 : n * (Real.sqrt V * Y / n ^ 2) ≤ cV * Y * w := by
    have : n * (Real.sqrt V * Y / n ^ 2) = Real.sqrt V * Y / n := by field_simp
    rw [this]
    have h1 : Real.sqrt V * Y / n ≤ cV / β * (d * Real.sqrt d) * Y / n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hVb hY) hn.le
    refine h1.trans (le_of_eq ?_)
    simp only [w]; field_simp
  rw [mul_add, e1]
  unfold cmMom
  change 4 * X * u + n * (Real.sqrt V * Y / n ^ 2) ≤ (4 * X + cV * Y) * (u + w)
  nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hX) hw,
    mul_nonneg (mul_nonneg hcV hY) hu]

/-- **`KSMeanVarAt` from the shared per-row inputs and the hybrid small ball.** -/
theorem ksMeanVarAt_of_rowInput {C8 cV n0 A c Cf q0 : ℝ} {dR : ℕ} (hC8 : 0 < C8)
    (hcV : 0 ≤ cV) (hrow : KSRowInputS C8 cV n0) (hA : 0 < A) (hc : 0 < c) (hCf : 0 ≤ Cf)
    (hq0 : 0 < q0) (hsb : HybridSmallBallHyp A c Cf q0 dR) :
    KSMeanVarAt (cmMom C8 cV (mainConst A c Cf q0)) 2280 n0 (max dR 1) := by
  intro d n D B β γ hadm hdd hn2 hn8 hβd hβ1 hγ hng
  have hd1 : 1 ≤ d := le_trans (le_max_right _ _) hdd
  have hd : 0 < d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) hβd
  have hn : 0 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨V, S, hV, hVb, hSmin, hloc⟩ := hrow d n D B β γ hadm hd1 hn2 hβ hβ1 hγ hng
  have hK := ksMeanBound_std_moment hA hc hCf hq0 hsb hadm hdd hn8 hβd hγ hV hC8 S hSmin hloc
  have hmean := mean_transfer hadm hd hβ.le hγ.le hK
  obtain ⟨h2, h3, h4⟩ := ksVarClauses (n := n) hadm hd hn hβ hβ1 hγ.le
  refine ⟨hmean.trans ?_, h2, h3, h4⟩
  exact moment_error_le hn0 hd0.le hβ hγ hV hC8.le hcV (mainConst_nonneg hA hc hCf) hVb

end EllipsoidFitting.TighterWindow.Stretch
