import Mathlib

/-!
# The Efron–Stein inequality for product measures (worker A05)

For probability measures `μ i` on a measurable space `X` and the product `P = Measure.pi μ` on
`Fin n → X`:

* `efronStein_pi`: if `f` is measurable with `f² ∈ L¹(P)`, and each `g i` is measurable,
  `(g i)² ∈ L¹(P)` and `g i` does not depend on coordinate `i`
  (`g i (update x i y) = g i x`), then `Var[f; P] ≤ ∑ᵢ ∫ (f - g i)² dP`.
* `efronStein_integral`: the same with `∫ (f - ∫ f)²` in place of `Var`.
* `integral_pi_update`: Fubini at one coordinate,
  `∫ F dP = ∫ x, ∫ y, F (update x i y) ∂μ i ∂P` for integrable `F`.

The proof is a tensorization by induction on `n`, splitting off coordinate `0` with
`MeasurableEquiv.piFinSuccAbove`. A two-factor step does the work: the one-dimensional identity
`∫ (u - c)² = ∫ (u - ū)² + (ū - c)²`, Jensen `(∫ u)² ≤ ∫ u²`, and Fubini.
-/

open MeasureTheory ProbabilityTheory

namespace EllipsoidFitting.TighterWindow

namespace EfronStein

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

theorem integrable_of_sq {μ : Measure A} [IsFiniteMeasure μ] {u : A → ℝ}
    (hu : AEStronglyMeasurable u μ) (h2 : Integrable (fun a => u a ^ 2) μ) : Integrable u μ := by
  refine Integrable.mono' ((integrable_const 1).add h2) hu (ae_of_all _ fun a => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [abs_nonneg (u a), sq_abs (u a), sq_nonneg (|u a| - 1)]

theorem integrable_sq_sub {μ : Measure A} {u v : A → ℝ} (hu : AEStronglyMeasurable u μ)
    (hv : AEStronglyMeasurable v μ) (hu2 : Integrable (fun a => u a ^ 2) μ)
    (hv2 : Integrable (fun a => v a ^ 2) μ) : Integrable (fun a => (u a - v a) ^ 2) μ := by
  refine Integrable.mono' ((hu2.add hv2).const_mul 2)
    ((continuous_pow 2).comp_aestronglyMeasurable (hu.sub hv)) (ae_of_all _ fun a => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (u a + v a)]

/-- `∫ (u - c)² = ∫ u² - 2 c ∫ u + c²` on a probability space. -/
theorem integral_sq_sub_const {μ : Measure A} [IsProbabilityMeasure μ] {u : A → ℝ}
    (hu : AEStronglyMeasurable u μ) (hu2 : Integrable (fun a => u a ^ 2) μ) (c : ℝ) :
    ∫ a, (u a - c) ^ 2 ∂μ = ∫ a, u a ^ 2 ∂μ - 2 * c * ∫ a, u a ∂μ + c ^ 2 := by
  have hu1 := integrable_of_sq hu hu2
  have e : (fun a => (u a - c) ^ 2) = fun a => (u a ^ 2 - (2 * c) * u a) + c ^ 2 := by
    funext a; ring
  have h1 : ∫ a, (u a ^ 2 - (2 * c) * u a + c ^ 2) ∂μ =
      ∫ a, (u a ^ 2 - (2 * c) * u a) ∂μ + ∫ _a, c ^ 2 ∂μ :=
    integral_add (hu2.sub (hu1.const_mul _)) (integrable_const _)
  have h2 : ∫ a, (u a ^ 2 - (2 * c) * u a) ∂μ = ∫ a, u a ^ 2 ∂μ - ∫ a, (2 * c) * u a ∂μ :=
    integral_sub hu2 (hu1.const_mul _)
  rw [e, h1, h2, integral_const_mul, integral_const]
  simp

/-- One-dimensional decomposition `∫ (u - c)² = ∫ (u - ū)² + (ū - c)²`. -/
theorem integral_sq_sub_decomp {μ : Measure A} [IsProbabilityMeasure μ] {u : A → ℝ}
    (hu : AEStronglyMeasurable u μ) (hu2 : Integrable (fun a => u a ^ 2) μ) (c : ℝ) :
    ∫ a, (u a - c) ^ 2 ∂μ = ∫ a, (u a - ∫ b, u b ∂μ) ^ 2 ∂μ + (∫ b, u b ∂μ - c) ^ 2 := by
  rw [integral_sq_sub_const hu hu2 c, integral_sq_sub_const hu hu2]; ring

/-- Jensen: `(∫ u)² ≤ ∫ u²`. -/
theorem sq_integral_le {μ : Measure A} [IsProbabilityMeasure μ] {u : A → ℝ}
    (hu : AEStronglyMeasurable u μ) (hu2 : Integrable (fun a => u a ^ 2) μ) :
    (∫ a, u a ∂μ) ^ 2 ≤ ∫ a, u a ^ 2 ∂μ := by
  have h := integral_sq_sub_decomp hu hu2 0
  simp only [sub_zero] at h
  have : 0 ≤ ∫ a, (u a - ∫ b, u b ∂μ) ^ 2 ∂μ := integral_nonneg fun a => sq_nonneg _
  linarith

/-- The mean minimizes the quadratic loss. -/
theorem integral_sq_sub_mean_le {μ : Measure A} [IsProbabilityMeasure μ] {u : A → ℝ}
    (hu : AEStronglyMeasurable u μ) (hu2 : Integrable (fun a => u a ^ 2) μ) (c : ℝ) :
    ∫ a, (u a - ∫ b, u b ∂μ) ^ 2 ∂μ ≤ ∫ a, (u a - c) ^ 2 ∂μ := by
  rw [integral_sq_sub_decomp hu hu2 c]
  nlinarith [sq_nonneg (∫ b, u b ∂μ - c)]

/-! ## The two-factor step -/

section TwoFactor

variable {α : Measure A} {β : Measure B} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
  {F : A × B → ℝ}

theorem measurable_bar (hF : Measurable F) : Measurable fun b => ∫ a, F (a, b) ∂α :=
  (hF.stronglyMeasurable.integral_prod_left').measurable

theorem ae_section_sq (hF2 : Integrable (fun p => F p ^ 2) (α.prod β)) :
    ∀ᵐ b ∂β, Integrable (fun a => F (a, b) ^ 2) α :=
  hF2.prod_left_ae

theorem section_measurable (hF : Measurable F) (b : B) : Measurable fun a => F (a, b) :=
  hF.comp measurable_prodMk_right

theorem ae_bar_sq_le (hF : Measurable F) (hF2 : Integrable (fun p => F p ^ 2) (α.prod β)) :
    ∀ᵐ b ∂β, (∫ a, F (a, b) ∂α) ^ 2 ≤ ∫ a, F (a, b) ^ 2 ∂α := by
  filter_upwards [ae_section_sq hF2] with b hb
  exact sq_integral_le (section_measurable hF b).aestronglyMeasurable hb

theorem integrable_bar_sq (hF : Measurable F) (hF2 : Integrable (fun p => F p ^ 2) (α.prod β)) :
    Integrable (fun b => (∫ a, F (a, b) ∂α) ^ 2) β := by
  refine Integrable.mono' hF2.integral_prod_right
    ((measurable_bar hF).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_bar_sq_le hF hF2] with b hb
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hb

theorem integral_bar (hF : Measurable F) (hF2 : Integrable (fun p => F p ^ 2) (α.prod β)) :
    ∫ b, (∫ a, F (a, b) ∂α) ∂β = ∫ p, F p ∂(α.prod β) :=
  (integral_prod_symm F (integrable_of_sq hF.aestronglyMeasurable hF2)).symm

theorem integral_bar_sq_le (hF : Measurable F) (hF2 : Integrable (fun p => F p ^ 2) (α.prod β)) :
    ∫ b, (∫ a, F (a, b) ∂α) ^ 2 ∂β ≤ ∫ p, F p ^ 2 ∂(α.prod β) := by
  rw [integral_prod_symm (fun p => F p ^ 2) hF2]
  exact integral_mono_ae (integrable_bar_sq hF hF2) hF2.integral_prod_right (ae_bar_sq_le hF hF2)

/-- The averaged difference: `∫ (F̄ - Ḡ)² dβ ≤ ∫ (F - G)² d(α ⊗ β)`. -/
theorem integral_sq_sub_bar_le {G : A × B → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hF2 : Integrable (fun p => F p ^ 2) (α.prod β))
    (hG2 : Integrable (fun p => G p ^ 2) (α.prod β)) :
    ∫ b, ((∫ a, F (a, b) ∂α) - ∫ a, G (a, b) ∂α) ^ 2 ∂β ≤
      ∫ p, (F p - G p) ^ 2 ∂(α.prod β) := by
  have hH : Measurable fun p => F p - G p := hF.sub hG
  have hH2 := integrable_sq_sub hF.aestronglyMeasurable hG.aestronglyMeasurable hF2 hG2
  refine le_trans (le_of_eq ?_) (integral_bar_sq_le (F := fun p => F p - G p) hH hH2)
  refine integral_congr_ae ?_
  filter_upwards [ae_section_sq hF2, ae_section_sq hG2] with b hFb hGb
  rw [integral_sub (integrable_of_sq (section_measurable hF b).aestronglyMeasurable hFb)
    (integrable_of_sq (section_measurable hG b).aestronglyMeasurable hGb)]

/-- **Two-factor step.** For `G` depending only on the second factor,
`∫ (F - c)² ≤ ∫ (F - G)² + ∫ (F̄ - c)²`. -/
theorem two_factor_step (hF : Measurable F) (hF2 : Integrable (fun p => F p ^ 2) (α.prod β))
    {G : B → ℝ} (hG : Measurable G) (hG2 : Integrable (fun b => G b ^ 2) β) (c : ℝ) :
    ∫ p, (F p - c) ^ 2 ∂(α.prod β) ≤
      ∫ p, (F p - G p.2) ^ 2 ∂(α.prod β) + ∫ b, ((∫ a, F (a, b) ∂α) - c) ^ 2 ∂β := by
  have hGs : Measurable fun p : A × B => G p.2 := hG.comp measurable_snd
  have hGs2 : Integrable (fun p : A × B => G p.2 ^ 2) (α.prod β) := hG2.comp_snd α
  have hc2 : Integrable (fun _ : A × B => c ^ 2) (α.prod β) := integrable_const _
  have i1 := integrable_sq_sub hF.aestronglyMeasurable aestronglyMeasurable_const hF2 hc2
  have i2 := integrable_sq_sub hF.aestronglyMeasurable hGs.aestronglyMeasurable hF2 hGs2
  have i3 : Integrable (fun b => ((∫ a, F (a, b) ∂α) - c) ^ 2) β :=
    integrable_sq_sub (measurable_bar hF).aestronglyMeasurable aestronglyMeasurable_const
      (integrable_bar_sq hF hF2) (integrable_const _)
  rw [integral_prod_symm _ i1, integral_prod_symm _ i2, ← integral_add i2.integral_prod_right i3]
  refine integral_mono_ae i1.integral_prod_right (i2.integral_prod_right.add i3) ?_
  filter_upwards [ae_section_sq hF2] with b hb
  have hm : AEStronglyMeasurable (fun a => F (a, b)) α :=
    (section_measurable hF b).aestronglyMeasurable
  rw [integral_sq_sub_decomp hm hb c]
  have := integral_sq_sub_mean_le hm hb (G b)
  linarith

end TwoFactor

/-! ## Transport along `piFinSuccAbove` -/

variable {X : Type*} [MeasurableSpace X]

theorem integral_pi_eq_prod {n : ℕ} (μ : Fin (n + 1) → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (i : Fin (n + 1)) (h : (Fin (n + 1) → X) → ℝ) :
    ∫ x, h x ∂Measure.pi μ = ∫ p, h ((MeasurableEquiv.piFinSuccAbove (fun _ => X) i).symm p)
      ∂((μ i).prod (Measure.pi fun j => μ (i.succAbove j))) := by
  rw [← (measurePreserving_piFinSuccAbove μ i).integral_comp']
  simp

theorem integrable_pi_iff_prod {n : ℕ} (μ : Fin (n + 1) → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (i : Fin (n + 1)) (h : (Fin (n + 1) → X) → ℝ) :
    Integrable (fun p => h ((MeasurableEquiv.piFinSuccAbove (fun _ => X) i).symm p))
      ((μ i).prod (Measure.pi fun j => μ (i.succAbove j))) ↔ Integrable h (Measure.pi μ) :=
  (measurePreserving_piFinSuccAbove μ i).symm.integrable_comp_emb
    (MeasurableEquiv.piFinSuccAbove (fun _ => X) i).symm.measurableEmbedding

end EfronStein

open EfronStein

variable {X : Type*} [MeasurableSpace X]

/-- **Efron–Stein inequality** (integral form). -/
theorem efronStein_integral {n : ℕ} (μ : Fin n → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin n → X) → ℝ} (hf : Measurable f)
    (hf2 : Integrable (fun x => f x ^ 2) (Measure.pi μ))
    (g : Fin n → (Fin n → X) → ℝ) (hg : ∀ i, Measurable (g i))
    (hg2 : ∀ i, Integrable (fun x => g i x ^ 2) (Measure.pi μ))
    (hgi : ∀ i x y, g i (Function.update x i y) = g i x) :
    ∫ x, (f x - ∫ y, f y ∂Measure.pi μ) ^ 2 ∂Measure.pi μ ≤
      ∑ i, ∫ x, (f x - g i x) ^ 2 ∂Measure.pi μ := by
  induction n with
  | zero =>
    have hc : ∀ x y : Fin 0 → X, f y = f x := fun x y => congrArg f (Subsingleton.elim y x)
    have : ∀ x : Fin 0 → X, (f x - ∫ y, f y ∂Measure.pi μ) = 0 := by
      intro x
      rw [integral_congr_ae (ae_of_all _ (hc x)), integral_const]
      simp
    simp [this]
  | succ n ih =>
    obtain ⟨e, he⟩ : ∃ e : (Fin (n + 1) → X) ≃ᵐ X × (Fin n → X),
        e = MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0 := ⟨_, rfl⟩
    have hpi : ∀ h : (Fin (n + 1) → X) → ℝ, ∫ x, h x ∂Measure.pi μ =
        ∫ p, h (e.symm p) ∂((μ 0).prod (Measure.pi fun j => μ (Fin.succAbove 0 j))) := by
      rw [he]; exact integral_pi_eq_prod μ 0
    have hint : ∀ h : (Fin (n + 1) → X) → ℝ, Integrable (fun p => h (e.symm p))
        ((μ 0).prod (Measure.pi fun j => μ (Fin.succAbove 0 j))) ↔ Integrable h (Measure.pi μ) := by
      rw [he]; exact integrable_pi_iff_prod μ 0
    have hes : ∀ (a : X) (z : Fin n → X), e.symm (a, z) = Fin.insertNth 0 a z := by
      rw [he]; intro a z; rfl
    set μ' : Fin n → Measure X := fun j => μ (Fin.succAbove 0 j) with hμ'
    set ρ := (μ 0).prod (Measure.pi μ') with hρ
    have he_meas : Measurable e.symm := e.symm.measurable
    set F : X × (Fin n → X) → ℝ := fun p => f (e.symm p) with hFdef
    have hF : Measurable F := hf.comp he_meas
    have hF2 : Integrable (fun p => F p ^ 2) ρ :=
      (hint (fun x => f x ^ 2)).mpr hf2
    have a0 : X := (nonempty_of_isProbabilityMeasure (μ 0)).some
    -- the coordinate-0 function
    set G0 : (Fin n → X) → ℝ := fun z => g 0 (e.symm (a0, z)) with hG0
    have hG0eq : ∀ p : X × (Fin n → X), G0 p.2 = g 0 (e.symm p) := by
      rintro ⟨a, z⟩
      simp only [hG0, hes]
      rw [← hgi 0 (Fin.insertNth 0 a z) a0, Fin.update_insertNth]
    have hG0m : Measurable G0 := (hg 0).comp (he_meas.comp (measurable_const.prodMk measurable_id))
    have hG0sq : Integrable (fun p : X × (Fin n → X) => g 0 (e.symm p) ^ 2) ρ :=
      (hint (fun x => g 0 x ^ 2)).mpr (hg2 0)
    have hG02 : Integrable (fun z => G0 z ^ 2) (Measure.pi μ') := by
      have h := hG0sq.integral_prod_right
      refine h.congr (ae_of_all _ fun z => ?_)
      have hx : ∀ x : X, g 0 (e.symm (x, z)) ^ 2 = G0 z ^ 2 := fun x => by rw [hG0eq (x, z)]
      change ∫ x, g 0 (e.symm (x, z)) ^ 2 ∂μ 0 = G0 z ^ 2
      rw [integral_congr_ae (ae_of_all _ hx), integral_const]
      simp
    -- the averaged functions
    set fbar : (Fin n → X) → ℝ := fun z => ∫ a, F (a, z) ∂μ 0 with hfbar
    set gbar : Fin n → (Fin n → X) → ℝ :=
      fun j z => ∫ a, g (Fin.succAbove 0 j) (e.symm (a, z)) ∂μ 0 with hgbar
    have hGj : ∀ j, Measurable fun p : X × (Fin n → X) => g (Fin.succAbove 0 j) (e.symm p) :=
      fun j => (hg _).comp he_meas
    have hGj2 : ∀ j, Integrable (fun p : X × (Fin n → X) =>
        g (Fin.succAbove 0 j) (e.symm p) ^ 2) ρ :=
      fun j => (hint (fun x => g (Fin.succAbove 0 j) x ^ 2)).mpr (hg2 _)
    have hc : ∫ x, f x ∂Measure.pi μ = ∫ z, fbar z ∂Measure.pi μ' := by
      rw [hpi f, integral_bar hF hF2]
    have hfbm : Measurable fbar := measurable_bar hF
    have hfb2 : Integrable (fun z => fbar z ^ 2) (Measure.pi μ') := integrable_bar_sq hF hF2
    have hgbm : ∀ j, Measurable (gbar j) := fun j =>
      measurable_bar (F := fun p : X × (Fin n → X) => g (Fin.succAbove 0 j) (e.symm p)) (hGj j)
    have hgb2 : ∀ j, Integrable (fun z => gbar j z ^ 2) (Measure.pi μ') := fun j =>
      integrable_bar_sq (F := fun p : X × (Fin n → X) => g (Fin.succAbove 0 j) (e.symm p))
        (hGj j) (hGj2 j)
    have ih' := ih μ' (f := fbar) hfbm hfb2 gbar hgbm hgb2
      (fun j z y => by
        simp only [hgbar, hes]
        refine integral_congr_ae (ae_of_all _ fun a => ?_)
        simp only
        rw [Fin.insertNth_update, hgi])
    -- assemble
    rw [Fin.sum_univ_succAbove _ 0]
    have hstep := two_factor_step hF hF2 hG0m hG02 (∫ x, f x ∂Measure.pi μ)
    have hL : ∫ x, (f x - ∫ y, f y ∂Measure.pi μ) ^ 2 ∂Measure.pi μ =
        ∫ p, (F p - ∫ y, f y ∂Measure.pi μ) ^ 2 ∂ρ :=
      hpi (fun x => (f x - ∫ y, f y ∂Measure.pi μ) ^ 2)
    have h0 : ∫ p, (F p - G0 p.2) ^ 2 ∂ρ = ∫ x, (f x - g 0 x) ^ 2 ∂Measure.pi μ := by
      rw [hpi (fun x => (f x - g 0 x) ^ 2)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      change (F p - G0 p.2) ^ 2 = (f (e.symm p) - g 0 (e.symm p)) ^ 2
      rw [hG0eq p]
    have hj : ∀ j, ∫ z, (fbar z - gbar j z) ^ 2 ∂Measure.pi μ' ≤
        ∫ x, (f x - g (Fin.succAbove 0 j) x) ^ 2 ∂Measure.pi μ := by
      intro j
      rw [hpi (fun x => (f x - g (Fin.succAbove 0 j) x) ^ 2)]
      exact integral_sq_sub_bar_le (F := F)
        (G := fun p : X × (Fin n → X) => g (Fin.succAbove 0 j) (e.symm p)) hF (hGj j) hF2 (hGj2 j)
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
    rw [hL]
    rw [hc] at hstep ⊢
    linarith

/-- **Efron–Stein inequality**: `Var[f; P] ≤ ∑ᵢ ∫ (f - g i)² dP` for `g i` not depending on
coordinate `i`. -/
theorem efronStein_pi {n : ℕ} (μ : Fin n → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (Fin n → X) → ℝ} (hf : Measurable f)
    (hf2 : Integrable (fun x => f x ^ 2) (Measure.pi μ))
    (g : Fin n → (Fin n → X) → ℝ) (hg : ∀ i, Measurable (g i))
    (hg2 : ∀ i, Integrable (fun x => g i x ^ 2) (Measure.pi μ))
    (hgi : ∀ i x y, g i (Function.update x i y) = g i x) :
    variance f (Measure.pi μ) ≤ ∑ i, ∫ x, (f x - g i x) ^ 2 ∂(Measure.pi μ) := by
  rw [variance_eq_integral hf.aemeasurable]
  exact efronStein_integral μ hf hf2 g hg hg2 hgi

/-- **Fubini at one coordinate**: `∫ F dP = ∫ x, ∫ y, F (update x i y) ∂μ i ∂P`. -/
theorem integral_pi_update {n : ℕ} (μ : Fin n → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (i : Fin n) {F : (Fin n → X) → ℝ} (hF : Integrable F (Measure.pi μ)) :
    ∫ x, F x ∂Measure.pi μ = ∫ x, ∫ y, F (Function.update x i y) ∂μ i ∂Measure.pi μ := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) i
    set ρ := (μ i).prod (Measure.pi fun j => μ (i.succAbove j))
    have hes : ∀ (a : X) (z : Fin n → X), e.symm (a, z) = Fin.insertNth i a z := fun a z => rfl
    have hFe : Integrable (fun p => F (e.symm p)) ρ := (integrable_pi_iff_prod μ i F).mpr hF
    set ψ : (Fin n → X) → ℝ := fun z => ∫ y, F (e.symm (y, z)) ∂μ i
    have hψ : Integrable ψ (Measure.pi fun j => μ (i.succAbove j)) := hFe.integral_prod_right
    have hupd : ∀ x : Fin (n + 1) → X, ∀ y, Function.update x i y = e.symm (y, (e x).2) := by
      intro x y
      rw [hes]
      simp [e, MeasurableEquiv.piFinSuccAbove_apply]
    calc ∫ x, F x ∂Measure.pi μ = ∫ p, F (e.symm p) ∂ρ := integral_pi_eq_prod μ i F
      _ = ∫ z, ψ z ∂(Measure.pi fun j => μ (i.succAbove j)) := integral_prod_symm _ hFe
      _ = ∫ p, ψ p.2 ∂ρ := by
          rw [integral_prod _ (hψ.comp_snd (μ i))]
          simp
      _ = ∫ x, ψ (e x).2 ∂Measure.pi μ := by
          rw [integral_pi_eq_prod μ i (fun x => ψ (e x).2)]
          refine integral_congr_ae (ae_of_all _ fun p => ?_)
          change ψ p.2 = ψ (e (e.symm p)).2
          rw [e.apply_symm_apply]
      _ = ∫ x, ∫ y, F (Function.update x i y) ∂μ i ∂Measure.pi μ := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only [ψ, hupd]

end EllipsoidFitting.TighterWindow
