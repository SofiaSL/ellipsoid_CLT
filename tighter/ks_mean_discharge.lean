import tighter.ks_mean_instances
import tighter.lower_generic_domain
import tighter.two_sided_conditional

/-!
# Discharging A03's `UpperKSMeanInput` / `LowerKSMeanInput` from per-row inputs (worker A02)

The leave-one-out scale is taken as `S := F_ref/β` with `F_ref(i, x) = F(I, 0; β)` of the hybrid
array (measurable, nonnegative, `β S ≤ F_ref` with equality); KS (37) is then
`integral_anchor_hyb_sq_le`. Since `RowLocalG` only needs an upper bound `∫ r⁴ ≤ M₄(i, x)`,
the true leave-one-out scale `S⁽ⁱ⁾ ≤ F_ref/β` (KS (65)) yields the required
`∫ r⁴ ≤ C₈ ((F_ref/β)² + 1)`.

Named per-row hypothesis (A05 delivers it): `KSRowInput D B n β γ C8 V`.
* `upperKSMeanInput_of_rowInput`: `UpperKSMeanInput (cmOf C₈ 480 c_V) n0`.
* `lowerKSMeanInput_of_rowInput`: `LowerKSMeanInput (cmOf C₈ 480 c_V) n0`, uniformly in `f`.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace EllipsoidFitting.TighterWindow.KSMeanGen

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Upper

variable {d n : ℕ}

/-- The reference anchor of the hybrid array `Z^[i]`. -/
noncomputable def fRef (β : ℝ) (x : Fin n → KSMean.Row d) (i : Fin n) : ℝ :=
  objF TighterWindow.frobPair frobRidge (hybRowsG quadFeature x i) β 1 0

theorem continuous_fRef (β : ℝ) (i : Fin n) : Continuous fun x : Fin n → KSMean.Row d =>
    fRef β x i := by
  have hh : Continuous fun x : Fin n → KSMean.Row d => hybRowsG quadFeature x i := by
    refine continuous_pi fun j => ?_
    simp only [hybRowsG, hybrid]
    split_ifs
    · exact continuous_quadFeature.comp (continuous_fst.comp (continuous_apply j))
    · exact KSMean.continuous_rowFeatG.comp (continuous_snd.comp (continuous_apply j))
  have hs : Continuous fun x : Fin n → KSMean.Row d =>
      ∑ j, ((0 : ℝ) - TighterWindow.frobPair (hybRowsG quadFeature x i j) 1) ^ 2 :=
    continuous_finsetSum _ fun j _ => (continuous_const.sub ((continuous_frobPair_left _).comp
      ((continuous_apply j).comp hh))).pow 2
  show Continuous fun x : Fin n → KSMean.Row d => (1 / (2 * (n : ℝ))) *
    ∑ j, ((0 : ℝ) - TighterWindow.frobPair (hybRowsG quadFeature x i j) 1) ^ 2 +
      β * (frobRidge (1 : SqMat d) + (0 : ℝ) ^ 2)
  exact (continuous_const.mul hs).add continuous_const

/-- **Named per-row hypothesis** (KS Prop. 2.14 + 2.16 in the row-local form, with the
leave-one-out scale bounded by the reference anchor). -/
def KSRowInput (D : Set (SqMat d)) (B : SqMat d → ℝ) (n : ℕ) (β γ C8 V : ℝ) : Prop :=
  RowLocalG D B (stdGaussianPoint d) quadFeature n β γ
    (fun i x => C8 * ((fRef β x i / β) ^ 2 + 1)) V

theorem ksMeanBound_of_rowInput {D : Set (SqMat d)} {B : SqMat d → ℝ}
    (hD1 : (1 : SqMat d) ∈ D) (hB0 : ∀ R ∈ D, 0 ≤ B R) (hB1 : B 1 = 0) (hBc : ContinuousOn B D)
    (hd : 0 < d) (hn : 0 < n) {β γ V C8 cV : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hγ : 0 < γ)
    (hV : 0 < V) (hC8 : 0 < C8) (hcV : 0 ≤ cV)
    (hVb : Real.sqrt V ≤ cV / β * (d * Real.sqrt d)) (hrow : KSRowInput D B n β γ C8 V) :
    KSMeanBound (stdGaussianSample d n) (designMeasure (MatE d) n) D B β γ
      (fun v i => quadFeature (v i)) (fun X => featG (d := d) X)
      (cmOf C8 480 cV / β ^ 2 * ((Real.sqrt ((n : ℝ) * γ))⁻¹ + (d : ℝ) * Real.sqrt d / n)) := by
  refine ksMeanBound_std_of_scale hD1 hB0 hB1 hBc hd hn hβ hβ1 hγ hV hC8 hcV
    (fun i x => fRef β x i / β) (fun i => ((continuous_fRef β i).div_const β).measurable)
    (fun i x => div_nonneg (objF_nonneg hβ.le frobRidge_nonneg _ _) hβ.le)
    (fun i x => by
      show β * (fRef β x i / β) ≤ fRef β x i
      rw [mul_div_cancel₀ _ hβ.ne'])
    hVb hrow

/-- **Discharge of `UpperKSMeanInput`.** -/
theorem upperKSMeanInput_of_rowInput {n0 C8 cV : ℝ} (hC8 : 0 < C8) (hcV : 0 ≤ cV)
    (hrow : ∀ (d n : ℕ) (β γ : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ → n0 ≤ (n : ℝ) * γ →
      ∃ V : ℝ, 0 < V ∧ Real.sqrt V ≤ cV / β * (d * Real.sqrt d) ∧
        KSRowInput (traceDomain d) logDetBarrier n β γ C8 V) :
    UpperKSMeanInput (cmOf C8 480 cV) n0 := by
  intro d n β γ hd hn hβ hβ1 hγ hng
  obtain ⟨V, hV, hVb, hr⟩ := hrow d n β γ hd hn hβ hβ1 hγ hng
  exact ksMeanBound_wArr_of_std (by omega) hβ.le hγ.le
    (ksMeanBound_of_rowInput one_mem_traceDomain (fun R hR => logDetBarrier_nonneg hR)
      logDetBarrier_one continuousOn_logDetBarrier (by omega) (by omega) hβ hβ1 hγ hV hC8 hcV
      hVb hr)

/-- **Discharge of `LowerKSMeanInput`** (moving box, constant independent of `f`). -/
theorem lowerKSMeanInput_of_rowInput {n0 C8 cV : ℝ} (hC8 : 0 < C8) (hcV : 0 ≤ cV)
    (hrow : ∀ (d n : ℕ) (β γ f : ℝ), 1 ≤ d → 1 ≤ n → 0 < β → β ≤ 1 → 0 < γ →
      n0 ≤ (n : ℝ) * γ → 0 < f → f < 1 →
      ∃ V : ℝ, 0 < V ∧ Real.sqrt V ≤ cV / β * (d * Real.sqrt d) ∧
        KSRowInput (boxDomain d (f / 98) (2450 / f)) (boxBarrier (f / 98) (2450 / f)) n β γ C8 V) :
    LowerKSMeanInput (cmOf C8 480 cV) n0 := by
  intro d n β γ f hd hn hβ hβ1 hγ hng hf0 hf1
  obtain ⟨V, hV, hVb, hr⟩ := hrow d n β γ f hd hn hβ hβ1 hγ hng hf0 hf1
  have hm : f / 98 < 1 := by linarith [div_le_self hf0.le (by norm_num : (1 : ℝ) ≤ 98)]
  have hM : 1 < 2450 / f := by rw [lt_div_iff₀ hf0]; linarith
  exact ksMeanBound_of_rowInput (one_mem_boxDomain hm hM) (fun R hR => boxBarrier_nonneg hm hM hR)
    (boxBarrier_one hm hM) continuousOn_boxBarrier (by omega) (by omega) hβ hβ1 hγ hV hC8 hcV
    hVb hr

end EllipsoidFitting.TighterWindow.KSMeanGen
