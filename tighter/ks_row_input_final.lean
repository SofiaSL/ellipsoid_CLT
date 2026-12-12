import tighter.ks_row_input_lev
import tighter.ks_row_vgauss
import tighter.two_sided_rowinput

/-!
# `KSRowInput`, unconditional (worker A10)

* `levHyp_holds`: Prop. 2.16 under both row laws (`LevHyp d β (Vd d β)`), from
  `levH_eq_ellZ` and A14's `V_bound_both` (with `b = dirE`, `N = dirDim d`; the case
  `dirDim d = 0` is trivial, the leverage is constant).
* `ksRowInput_upper`, `ksRowInput_box`: `KSRowInput … 120 (Vd d β)` for `nγ ≥ 64`.
* `upperKSMeanInput_holds`, `lowerKSMeanInput_holds`: A03's inputs with `n0 = 64`.
* `two_sided_window_of_hyps`: A03's `two_sided_window_rowInput` with the row inputs discharged.
-/

open MeasureTheory Finset Matrix

namespace EllipsoidFitting.TighterWindow.KSRowInputA10

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.KSMeanGen
open EllipsoidFitting.TighterWindow.KS214 EllipsoidFitting.TighterWindow.KS216

variable {d n : ℕ}

/-- The variance bound `V = 2 β⁻² max(N, 1) (√(30000/d)/(2/d) + 1)²`, `N = dirDim d`. -/
noncomputable def Vd (d : ℕ) (β : ℝ) : ℝ :=
  2 * (β ^ 2)⁻¹ * ((max (dirDim d) 1 : ℕ) : ℝ) * (Real.sqrt (30000 / d) / (2 / d) + 1) ^ 2

theorem Vd_pos (hd : 0 < d) {β : ℝ} (hβ : 0 < β) : 0 < Vd d β := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : (0 : ℝ) < ((max (dirDim d) 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  unfold Vd; positivity

theorem dirDim_le (d : ℕ) : dirDim d ≤ d ^ 2 := by
  have h := Submodule.finrank_le (dirSpace d)
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin] at h
  unfold dirDim; nlinarith [h]

theorem levHyp_holds (hd : 0 < d) {β : ℝ} (hβ : 0 < β) : LevHyp d β (Vd d β) := by
  intro H hHs hHr
  have hfun : levH H = ellZ dirE (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹) :=
    funext (levH_eq_ellZ hHs)
  simp only [hfun]
  rcases Nat.eq_zero_or_pos (dirDim d) with h0 | hN
  · haveI : IsEmpty (Fin (dirDim d)) := by rw [h0]; infer_instance
    have hc : ∀ z, ellZ (d := d) dirE (blockQ H⁻¹) (blockV H⁻¹) (blockC H⁻¹) z = blockC H⁻¹ := by
      intro z; simp [ellZ, ell, quadY, linY]
    simp only [hc, integral_const, probReal_univ, one_smul, sub_self]
    have hV := (Vd_pos hd hβ).le
    refine ⟨integrable_const _, integrable_const _, ?_, ?_⟩ <;> simp [hV]
  · obtain ⟨h1, h2, h3, h4⟩ := V_bound_both hd hβ hN dirE dirE_isHermitian dirE_orth H hHs hHr
    have hmono : 2 * (β ^ 2)⁻¹ * (dirDim d : ℝ) * (Real.sqrt (30000 / d) / (2 / d) + 1) ^ 2 ≤
        Vd d β := by
      unfold Vd
      have : (dirDim d : ℝ) ≤ ((max (dirDim d) 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
      gcongr
    exact ⟨h1, h2, h3.trans hmono, h4.trans hmono⟩

theorem sqrt_Vd_le (hd : 0 < d) {β : ℝ} (hβ : 0 < β) :
    Real.sqrt (Vd d β) ≤ Real.sqrt 2 * (Real.sqrt 7500 + 1) / β * (d * Real.sqrt d) := by
  have hNd : (((max (dirDim d) 1 : ℕ) : ℝ)) ≤ (d : ℝ) ^ 2 := by
    have : max (dirDim d) 1 ≤ d ^ 2 := max_le (dirDim_le d) (Nat.one_le_pow _ _ hd)
    exact_mod_cast this
  exact sqrt_V_le (N := max (dirDim d) 1) hd hβ hNd

theorem ksRowInput_upper (hd : 0 < d) (hn : 0 < n) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hnγ : 64 ≤ n * γ) : KSRowInput (traceDomain d) logDetBarrier n β γ 120 (Vd d β) :=
  ksRowInput_upper_of_lev hd hn hβ hγ hnγ (levHyp_holds hd hβ)

theorem ksRowInput_box {m M : ℝ} (hm : m < 1) (hM : 1 < M) (hd : 0 < d) (hn : 0 < n)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hnγ : 64 ≤ n * γ) :
    KSRowInput (boxDomain d m M) (boxBarrier m M) n β γ 120 (Vd d β) :=
  ksRowInput_box_of_lev hm hM hd hn hβ hγ hnγ (levHyp_holds hd hβ)

/-- The constant `c_V = √2 (√7500 + 1)`. -/
noncomputable def cVA10 : ℝ := Real.sqrt 2 * (Real.sqrt 7500 + 1)

theorem upperKSMeanInput_holds : UpperKSMeanInput (cmOf 120 480 cVA10) 64 :=
  upperKSMeanInput_of_rowInput (by norm_num) (by unfold cVA10; positivity)
    fun d n β γ hd hn hβ _ hγ hng => ⟨Vd d β, Vd_pos (by omega) hβ,
      by simpa [cVA10, mul_div_assoc] using sqrt_Vd_le (d := d) (by omega) hβ,
      ksRowInput_upper (by omega) (by omega) hβ hγ hng⟩

theorem lowerKSMeanInput_holds : LowerKSMeanInput (cmOf 120 480 cVA10) 64 :=
  lowerKSMeanInput_of_rowInput (by norm_num) (by unfold cVA10; positivity)
    fun d n β γ f hd hn hβ _ hγ hng hf0 hf1 => by
      have hm : f / 98 < 1 := by linarith [div_le_self hf0.le (by norm_num : (1 : ℝ) ≤ 98)]
      have hM : 1 < 2450 / f := by rw [lt_div_iff₀ hf0]; linarith
      exact ⟨Vd d β, Vd_pos (by omega) hβ,
        by simpa [cVA10, mul_div_assoc] using sqrt_Vd_le (d := d) (by omega) hβ,
        ksRowInput_box hm hM (by omega) (by omega) hβ hγ hng⟩

/-- **A03's two-sided window with both KS mean inputs discharged.** -/
theorem two_sided_window_of_hyps
    (hup : ∀ K : ℝ, 0 < K → KSUpperHyp (mMinus (fK K)))
    (h44 : ∀ K : ℝ, 0 < K → KS44Hyp (mMinus (fK K)))
    (hlt : ∀ K : ℝ, 0 < K → KSLightTailHyp (mMinus (fK K))) :
    ∃ K : ℝ, 0 < K ∧ RelativeWindow (fK K) :=
  two_sided_window_rowInput (n0U := 64) (n0L := 64) (C8 := 120) (cV := cVA10) (by norm_num)
    (by unfold cVA10; positivity)
    (fun d n β γ hd hn hβ _ hγ hng => ⟨Vd d β, Vd_pos (by omega) hβ,
      by simpa [cVA10, mul_div_assoc] using sqrt_Vd_le (d := d) (by omega) hβ,
      ksRowInput_upper (by omega) (by omega) hβ hγ hng⟩)
    (fun d n β γ f hd hn hβ _ hγ hng hf0 hf1 => by
      have hm : f / 98 < 1 := by linarith [div_le_self hf0.le (by norm_num : (1 : ℝ) ≤ 98)]
      have hM : 1 < 2450 / f := by rw [lt_div_iff₀ hf0]; linarith
      exact ⟨Vd d β, Vd_pos (by omega) hβ,
        by simpa [cVA10, mul_div_assoc] using sqrt_Vd_le (d := d) (by omega) hβ,
        ksRowInput_box hm hM (by omega) (by omega) hβ hγ hng⟩)
    hup h44 hlt

end EllipsoidFitting.TighterWindow.KSRowInputA10
