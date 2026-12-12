import tighter.ks_mean_row
import tighter.efron_stein

/-!
# Conditioning on the shared rows (KS (32)-(35)) — worker A02

The joint space of `jointMeasure d n` is identified with `n` i.i.d. rows
`(wⱼ, Xⱼ) ∼ gaussianPoint d ⊗ stdGaussian (MatE d)` (`measurePreserving_arrowProdEquivProdArrow`).
Fubini at the row `i` (`integral_pi_update`) then reduces one Lindeberg step to a statement with
all other rows frozen:

* `rowFeatW w = quadFeature (√d w)`, `rowFeatG X = √(2/d) symPart X` (the row-`i` features), with
  laws `lawW d`, `lawG d` on `SqMat d`;
* `psiRow x i z = Φ(R_d°, B₊; β, γ)` of the hybrid array `Z^[i]` built from the frozen rows `x`,
  with its row `i` replaced by `z`;
* `ksRowStep_of_conditional`: if for every `i < n` and every frozen configuration `x`,
  `|∫ psiRow x i dlawW - ∫ psiRow x i dlawG| ≤ e`, then `KSRowStep d n β γ e`.

The conditional statement is exactly the form of `row_step_of_loc` (`Δ := psiRow x i - m⁽ⁱ⁾`).
-/

open MeasureTheory ProbabilityTheory Finset Filter

namespace EllipsoidFitting.TighterWindow.KSMean

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Upper

variable {d n : ℕ}

/-- The row space and its law. -/
abbrev Row (d : ℕ) := (Fin d → ℝ) × MatE d

noncomputable def rowLaw (d : ℕ) : Measure (Row d) :=
  (gaussianPoint d).prod (stdGaussian (MatE d))

instance (d : ℕ) : IsProbabilityMeasure (rowLaw d) := by unfold rowLaw; infer_instance

noncomputable def rowFeatW (d : ℕ) (w : Fin d → ℝ) : SqMat d := quadFeature (Real.sqrt d • w)
noncomputable def rowFeatG (d : ℕ) (X : MatE d) : SqMat d := Real.sqrt (2 / d) • symPart (toMat X)

/-- Laws of the inserted row features. -/
noncomputable def lawW (d : ℕ) : Measure (SqMat d) := (gaussianPoint d).map (rowFeatW d)
noncomputable def lawG (d : ℕ) : Measure (SqMat d) := (stdGaussian (MatE d)).map (rowFeatG d)

theorem continuous_rowFeatW : Continuous (rowFeatW d) :=
  continuous_quadFeature.comp (continuous_const_smul (Real.sqrt d))

theorem continuous_rowFeatG : Continuous (rowFeatG d) := by
  unfold rowFeatG symPart
  exact (((continuous_toMat (d := d)).add (continuous_toMat (d := d)).matrix_transpose).const_smul
    (1 / 2 : ℝ)).const_smul (Real.sqrt (2 / (d : ℝ)))

/-- The hybrid array `Z^[i]` of a configuration of rows. -/
noncomputable def hybRows (x : Fin n → Row d) (i : ℕ) : Fin n → SqMat d :=
  hybrid (fun j => rowFeatW d (x j).1) (fun j => rowFeatG d (x j).2) i

theorem arrowProd_apply (x : Fin n → Row d) :
    MeasurableEquiv.arrowProdEquivProdArrow (Fin d → ℝ) (MatE d) (Fin n) x =
      (fun j => (x j).1, fun j => (x j).2) := rfl

theorem hybRows_eq (x : Fin n → Row d) (i : ℕ) :
    hybRows x i = hybrid (WJ (MeasurableEquiv.arrowProdEquivProdArrow _ _ _ x))
      (GJ (MeasurableEquiv.arrowProdEquivProdArrow _ _ _ x)) i := rfl

/-- `Φ` of the hybrid `Z^[i]` with its row `i` replaced by `z`. -/
noncomputable def psiRow (β γ : ℝ) (x : Fin n → Row d) (i : Fin n) (z : SqMat d) : ℝ :=
  barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
    (Function.update (hybRows x i) i z) β γ

theorem hybRows_update_succ (x : Fin n → Row d) (i : Fin n) (y : Row d) :
    hybRows (Function.update x i y) (i + 1) =
      Function.update (hybRows x i) i (rowFeatW d y.1) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [hybRows, hybrid]
  · have hji : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
    have : ((j : ℕ) < i + 1) ↔ ((j : ℕ) < i) := by omega
    simp [hybRows, hybrid, Function.update_of_ne hj, this]

theorem hybRows_update_self (x : Fin n → Row d) (i : Fin n) (y : Row d) :
    hybRows (Function.update x i y) i =
      Function.update (hybRows x i) i (rowFeatG d y.2) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [hybRows, hybrid]
  · simp [hybRows, hybrid, Function.update_of_ne hj]

theorem measurePreserving_rows (d n : ℕ) :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow (Fin d → ℝ) (MatE d) (Fin n))
      (Measure.pi fun _ : Fin n => rowLaw d) (jointMeasure d n) := by
  unfold jointMeasure gaussianSample designMeasure rowLaw
  exact measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _ => gaussianPoint d)
    (fun _ => stdGaussian (MatE d))

theorem measurable_psiRow {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (x : Fin n → Row d) (i : Fin n) :
    Measurable (psiRow β γ x i) := by
  have hc : Continuous fun z : SqMat d => Function.update (hybRows x i) i z := by
    refine continuous_pi fun j => ?_
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; exact continuous_id
    · simp only [Function.update_of_ne hj]; exact continuous_const
  exact measurable_barrierPhi_comp _ hc hβ hγ

/-- Inner integrals of a Fubini section are integrable. -/
theorem integrable_pi_update_inner {X : Type*} [MeasurableSpace X] {m : ℕ}
    (μ : Fin m → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin m)
    {F : (Fin m → X) → ℝ} (hF : Integrable F (Measure.pi μ)) :
    Integrable (fun x => ∫ y, F (Function.update x i y) ∂μ i) (Measure.pi μ) := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) i
    set ρ := (μ i).prod (Measure.pi fun j => μ (i.succAbove j))
    have hFe : Integrable (fun p => F (e.symm p)) ρ :=
      (EfronStein.integrable_pi_iff_prod μ i F).mpr hF
    set ψ : (Fin m → X) → ℝ := fun z => ∫ y, F (e.symm (y, z)) ∂μ i
    have hψ : Integrable ψ (Measure.pi fun j => μ (i.succAbove j)) := hFe.integral_prod_right
    have hmp : MeasurePreserving (fun x => (e x).2) (Measure.pi μ)
        (Measure.pi fun j => μ (i.succAbove j)) :=
      (measurePreserving_snd (μ := μ i)).comp (measurePreserving_piFinSuccAbove μ i)
    have h2 := hmp.integrable_comp_of_integrable hψ
    refine h2.congr (ae_of_all _ fun x => ?_)
    have hupd : ∀ y, Function.update x i y = e.symm (y, (e x).2) := by
      intro y
      show Function.update x i y = Fin.insertNth i y (e x).2
      simp [e, MeasurableEquiv.piFinSuccAbove_apply]
    simp only [Function.comp, ψ, hupd]

theorem integral_joint_eq_rows {β γ : ℝ} (i : ℕ) :
    ∫ ω, barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
        (hybrid (WJ ω) (GJ ω) i) β γ ∂jointMeasure d n =
      ∫ x, barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
        (hybRows x i) β γ ∂Measure.pi fun _ : Fin n => rowLaw d := by
  set g : ((Fin n → Fin d → ℝ) × (Fin n → MatE d)) → ℝ := fun ω => barrierPhi (traceDomain d)
    TighterWindow.frobPair frobRidge logDetBarrier (hybrid (WJ ω) (GJ ω) i) β γ
  have h := (measurePreserving_rows d n).integral_comp' g
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [g, arrowProd_apply]
  rfl

theorem integrable_rows (hd : 0 < d) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (i : ℕ) :
    Integrable (fun x => barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge
      logDetBarrier (hybRows x i) β γ) (Measure.pi fun _ : Fin n => rowLaw d) := by
  have h := ((measurePreserving_rows d n).integrable_comp_emb
    (MeasurableEquiv.arrowProdEquivProdArrow (Fin d → ℝ) (MatE d) (Fin n)).measurableEmbedding).2
    (integrable_hybrid (n := n) hd hβ hγ i)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [Function.comp_apply, arrowProd_apply]
  rfl

theorem inner_succ_eq {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (x : Fin n → Row d) (ii : Fin n) :
    ∫ y, barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
      (hybRows (Function.update x ii y) ((ii : ℕ) + 1)) β γ ∂rowLaw d =
      ∫ z, psiRow β γ x ii z ∂lawW d := by
  have h := integral_fun_fst (μ := gaussianPoint d) (ν := stdGaussian (MatE d))
    (fun w => psiRow β γ x ii (rowFeatW d w))
  simp only [probReal_univ, one_smul] at h
  rw [lawW, integral_map continuous_rowFeatW.measurable.aemeasurable
    (measurable_psiRow hβ hγ x ii).aestronglyMeasurable, ← h]
  unfold rowLaw
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [hybRows_update_succ, psiRow]

theorem inner_self_eq {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (x : Fin n → Row d) (ii : Fin n) :
    ∫ y, barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
      (hybRows (Function.update x ii y) (ii : ℕ)) β γ ∂rowLaw d =
      ∫ z, psiRow β γ x ii z ∂lawG d := by
  have h := integral_fun_snd (μ := gaussianPoint d) (ν := stdGaussian (MatE d))
    (fun X => psiRow β γ x ii (rowFeatG d X))
  simp only [probReal_univ, one_smul] at h
  rw [lawG, integral_map continuous_rowFeatG.measurable.aemeasurable
    (measurable_psiRow hβ hγ x ii).aestronglyMeasurable, ← h]
  unfold rowLaw
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [hybRows_update_self, psiRow]

/-- **Conditioning.** A uniform bound on the one-row comparison with all other rows frozen gives
the per-row Lindeberg step `KSRowStep`. -/
theorem ksRowStep_of_conditional' (hd : 0 < d) {β γ e : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (ef : Fin n → (Fin n → Row d) → ℝ)
    (hef : ∀ i, Integrable (ef i) (Measure.pi fun _ : Fin n => rowLaw d))
    (hefe : ∀ i, ∫ x, ef i x ∂(Measure.pi fun _ : Fin n => rowLaw d) ≤ e)
    (hcond : ∀ (i : Fin n) (x : Fin n → Row d),
      |∫ z, psiRow β γ x i z ∂lawW d - ∫ z, psiRow β γ x i z ∂lawG d| ≤ ef i x) :
    KSRowStep d n β γ e := by
  intro i hi
  set ii : Fin n := ⟨i, hi⟩
  have j1 := integrable_rows (n := n) hd hβ hγ (i + 1)
  have j0 := integrable_rows (n := n) hd hβ hγ i
  rw [integral_joint_eq_rows, integral_joint_eq_rows,
    integral_pi_update (fun _ : Fin n => rowLaw d) ii j1,
    integral_pi_update (fun _ : Fin n => rowLaw d) ii j0]
  have a1 := integrable_pi_update_inner (fun _ : Fin n => rowLaw d) ii j1
  have a0 := integrable_pi_update_inner (fun _ : Fin n => rowLaw d) ii j0
  rw [← integral_sub a1 a0]
  refine (abs_integral_le_integral_abs).trans ?_
  have hb : ∀ x : Fin n → Row d,
      |(∫ y, barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
        (hybRows (Function.update x ii y) (i + 1)) β γ ∂rowLaw d) -
       ∫ y, barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
        (hybRows (Function.update x ii y) i) β γ ∂rowLaw d| ≤ ef ii x := by
    intro x
    have e1 := inner_succ_eq hβ hγ x ii
    have e0 := inner_self_eq hβ hγ x ii
    simp only [ii] at e1 e0
    rw [e1, e0]
    exact hcond ii x
  calc ∫ x, |(∫ y, barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
        (hybRows (Function.update x ii y) (i + 1)) β γ ∂rowLaw d) -
       ∫ y, barrierPhi (traceDomain d) TighterWindow.frobPair frobRidge logDetBarrier
        (hybRows (Function.update x ii y) i) β γ ∂rowLaw d| ∂(Measure.pi fun _ : Fin n => rowLaw d)
      ≤ ∫ x, ef ii x ∂(Measure.pi fun _ : Fin n => rowLaw d) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hef ii)
          (ae_of_all _ hb)
    _ ≤ e := hefe ii

theorem ksRowStep_of_conditional (hd : 0 < d) {β γ e : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hcond : ∀ (i : Fin n) (x : Fin n → Row d),
      |∫ z, psiRow β γ x i z ∂lawW d - ∫ z, psiRow β γ x i z ∂lawG d| ≤ e) :
    KSRowStep d n β γ e :=
  ksRowStep_of_conditional' hd hβ hγ (fun _ _ => e) (fun _ => integrable_const e)
    (fun _ => by simp) hcond

/-- Named per-row hypothesis: for every row `i` and frozen configuration `x`, the insertion cost
`Δ = psiRow x i - m` (for some leave-one-out value `m`) has the KS structure of Prop. 2.14 / 2.16
with residual `r`, leverage `ℓ ≥ 0`, mean leverage `ℓ̄ ≥ 0`, (38) bound `M₄`, Prop. 2.16 bound `V`. -/
def KSRowLocal (d n : ℕ) (β γ : ℝ) (M₄ : Fin n → (Fin n → Row d) → ℝ) (V : ℝ) : Prop :=
  ∀ (i : Fin n) (x : Fin n → Row d), ∃ (m ℓbar : ℝ) (r ℓ : SqMat d → ℝ),
    0 ≤ ℓbar ∧ (∀ z, 0 ≤ ℓ z) ∧
    (∀ z, r z ^ 4 ≤ n * γ → |(psiRow β γ x i z - m) - r z ^ 2 / (2 * (n + ℓ z))| ≤
      2 * |r z| ^ 3 / (√γ * n * √n)) ∧
    (∀ z, 0 ≤ psiRow β γ x i z - m) ∧ (∀ z, psiRow β γ x i z - m ≤ r z ^ 2 / (2 * n)) ∧
    Integrable (psiRow β γ x i) (lawW d) ∧ Integrable (psiRow β γ x i) (lawG d) ∧
    Integrable (fun z => r z ^ 2 / (2 * (n + ℓ z))) (lawW d) ∧
    Integrable (fun z => r z ^ 2 / (2 * (n + ℓ z))) (lawG d) ∧
    Integrable (fun z => r z ^ 2) (lawW d) ∧ Integrable (fun z => r z ^ 2) (lawG d) ∧
    Integrable (fun z => r z ^ 4) (lawW d) ∧ Integrable (fun z => r z ^ 4) (lawG d) ∧
    Integrable (fun z => (ℓ z - ℓbar) ^ 2) (lawW d) ∧ Integrable (fun z => (ℓ z - ℓbar) ^ 2) (lawG d) ∧
    ∫ z, r z ^ 2 ∂lawW d = ∫ z, r z ^ 2 ∂lawG d ∧
    ∫ z, r z ^ 4 ∂lawW d ≤ M₄ i x ∧ ∫ z, r z ^ 4 ∂lawG d ≤ M₄ i x ∧
    ∫ z, (ℓ z - ℓbar) ^ 2 ∂lawW d ≤ V ∧ ∫ z, (ℓ z - ℓbar) ^ 2 ∂lawG d ≤ V

instance (d : ℕ) : IsProbabilityMeasure (lawW d) := by
  unfold lawW; infer_instance
instance (d : ℕ) : IsProbabilityMeasure (lawG d) := by
  unfold lawG; infer_instance

/-- `KSRowLocal` gives `KSRowStep` with the explicit per-row error
`4(1 + 2 M̄₄)/(√γ n √n) + √V · S̄/n²`, where `M̄₄ ≥ ∫ M₄(x)` and `S̄ ≥ ∫ √M₄(x)` over the frozen rows. -/
theorem ksRowStep_of_local (hd : 0 < d) (hn : 0 < n) {β γ V M4bar Sbar : ℝ} (hβ : 0 ≤ β)
    (hγ : 0 < γ) (hV : 0 < V) (M₄ : Fin n → (Fin n → Row d) → ℝ) (hM : ∀ i x, 0 < M₄ i x)
    (hMi : ∀ i, Integrable (M₄ i) (Measure.pi fun _ : Fin n => rowLaw d))
    (hSi : ∀ i, Integrable (fun x => Real.sqrt (M₄ i x)) (Measure.pi fun _ : Fin n => rowLaw d))
    (hMb : ∀ i, ∫ x, M₄ i x ∂(Measure.pi fun _ : Fin n => rowLaw d) ≤ M4bar)
    (hSb : ∀ i, ∫ x, Real.sqrt (M₄ i x) ∂(Measure.pi fun _ : Fin n => rowLaw d) ≤ Sbar)
    (hloc : KSRowLocal d n β γ M₄ V) :
    KSRowStep d n β γ (2 * (2 * (1 + 2 * M4bar) / (√γ * n * √n)) +
      Real.sqrt V * Sbar / n ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : 0 < √γ * n * √n := by
    have := Real.sqrt_pos.2 hγ; have := Real.sqrt_pos.2 hn'; positivity
  set ef : Fin n → (Fin n → Row d) → ℝ := fun i x =>
    2 * (2 * (1 + 2 * M₄ i x) / (√γ * n * √n)) + Real.sqrt V * Real.sqrt (M₄ i x) / n ^ 2
  refine ksRowStep_of_conditional' hd hβ hγ.le ef (fun i => ?_) (fun i => ?_) (fun i x => ?_)
  · exact ((((integrable_const 1).add ((hMi i).const_mul 2)).const_mul 2).div_const _
      |>.const_mul 2).add (((hSi i).const_mul _).div_const _)
  · have e1 : ∫ x, ef i x ∂(Measure.pi fun _ : Fin n => rowLaw d) =
        2 * (2 * (1 + 2 * ∫ x, M₄ i x ∂(Measure.pi fun _ : Fin n => rowLaw d)) / (√γ * n * √n)) +
          Real.sqrt V * (∫ x, Real.sqrt (M₄ i x) ∂(Measure.pi fun _ : Fin n => rowLaw d)) / n ^ 2 := by
      simp only [ef]
      rw [integral_add, integral_const_mul, integral_div, integral_const_mul, integral_add,
        integral_const_mul, integral_div, integral_const_mul]
      · simp
      · exact integrable_const 1
      · exact (hMi i).const_mul 2
      · exact ((((integrable_const 1).add ((hMi i).const_mul 2)).const_mul 2).div_const _).const_mul 2
      · exact ((hSi i).const_mul _).div_const _
    rw [e1]
    have a := hMb i
    have b := hSb i
    have hsv := Real.sqrt_nonneg V
    have c1 : 2 * (2 * (1 + 2 * ∫ x, M₄ i x ∂(Measure.pi fun _ : Fin n => rowLaw d)) /
        (√γ * n * √n)) ≤ 2 * (2 * (1 + 2 * M4bar) / (√γ * n * √n)) := by
      have := div_le_div_of_nonneg_right (show 2 * (1 + 2 * ∫ x, M₄ i x ∂(Measure.pi
        fun _ : Fin n => rowLaw d)) ≤ 2 * (1 + 2 * M4bar) by linarith) hden.le
      linarith
    have c2 : Real.sqrt V * (∫ x, Real.sqrt (M₄ i x) ∂(Measure.pi fun _ : Fin n => rowLaw d)) /
        n ^ 2 ≤ Real.sqrt V * Sbar / n ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b hsv) (by positivity)
    linarith
  · obtain ⟨m, ℓbar, r, ℓ, hℓbar, hℓ, hl, h0, h1, iW, iG, qW, qG, r2W, r2G, r4W, r4G, vW, vG,
      hmatch, m4W, m4G, vbW, vbG⟩ := hloc i x
    have key := row_step_of_loc (lawW d) (lawG d) hn' hγ (fun z => psiRow β γ x i z - m) r ℓ ℓbar
      hℓ hℓbar (hM i x) hV hl h0 h1 (iW.sub (integrable_const m)) (iG.sub (integrable_const m))
      qW qG r2W r2G r4W r4G vW vG hmatch m4W m4G vbW vbG
    rw [integral_sub iW (integrable_const m), integral_sub iG (integrable_const m)] at key
    simp only [integral_const, probReal_univ, one_smul] at key
    have : (∫ z, psiRow β γ x i z ∂lawW d - m) - (∫ z, psiRow β γ x i z ∂lawG d - m) =
        ∫ z, psiRow β γ x i z ∂lawW d - ∫ z, psiRow β γ x i z ∂lawG d := by ring
    rw [this] at key
    refine key.trans (le_of_eq ?_)
    simp only [ef]
    rw [Real.sqrt_mul (hM i x).le]
    ring

end EllipsoidFitting.TighterWindow.KSMean
