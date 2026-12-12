import tighter.stretch_final
import tighter.ks_row_input_final

/-!
# `KSRowInputS` with the true leave-one-out scale (worker A08)

A10's generic wiring `ksRowInput_of_local` (A05's `ks_row_local_actual` / `ks_row_local_box`,
A10/A14's integrability, matching, `levHyp_holds`) with `S := frobRidge θ⋆ + b⋆²`, the scale of the
leave-one-out minimizer itself (instead of `F_ref/β`). Then `KSRowInputS 120 cVA10 64` holds and the
`d^(-1/8)` window depends only on the uniform KS Section 3 inputs.
-/

open MeasureTheory Finset Matrix Filter

namespace EllipsoidFitting.TighterWindow.Stretch

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.KSMeanGen
  EllipsoidFitting.TighterWindow.KS214 EllipsoidFitting.TighterWindow.KSRowInputA10

variable {d n : ℕ}

/-- The row-local data chosen from `LocalConcl` for the hybrid array `Z^[i]`. -/
noncomputable def locTheta {D : Set (SqMat d)} {B : SqMat d → ℝ} {β γ : ℝ}
    (hL : LocalConcl D B n β γ) (x : Fin n → KSMean.Row d) (i : Fin n) : SqMat d :=
  Classical.choose (hL (hybRowsG quadFeature x i) i)

noncomputable def locB {D : Set (SqMat d)} {B : SqMat d → ℝ} {β γ : ℝ}
    (hL : LocalConcl D B n β γ) (x : Fin n → KSMean.Row d) (i : Fin n) : ℝ :=
  Classical.choose (Classical.choose_spec (hL (hybRowsG quadFeature x i) i))

/-- The true leave-one-out scale `S⁽ⁱ⁾ = λ‖θ⋆‖² + b⋆²`. -/
noncomputable def looScaleStd {D : Set (SqMat d)} {B : SqMat d → ℝ} {β γ : ℝ}
    (hL : LocalConcl D B n β γ) (i : Fin n) (x : Fin n → KSMean.Row d) : ℝ :=
  frobRidge (locTheta hL x i) + locB hL x i ^ 2

theorem locSpec {D : Set (SqMat d)} {B : SqMat d → ℝ} {β γ : ℝ} (hL : LocalConcl D B n β γ)
    (x : Fin n → KSMean.Row d) (i : Fin n) :
    ∃ H : Matrix (Fin (dirDim d) ⊕ Unit) (Fin (dirDim d) ⊕ Unit) ℝ,
      locTheta hL x i ∈ D ∧
      looValue D TighterWindow.frobPair frobRidge B (hybRowsG quadFeature x i) i β γ =
        looF TighterWindow.frobPair frobRidge (hybRowsG quadFeature x i) i β (locTheta hL x i)
          (locB hL x i) + γ * B (locTheta hL x i) ∧
      H.IsSymm ∧ (∀ y, ridgeForm β (2 / d) y ≤ y ⬝ᵥ (H *ᵥ y)) ∧
      (∀ z, 0 ≤ alphaZ z ⬝ᵥ (H⁻¹ *ᵥ alphaZ z)) ∧
      (∀ z, 0 ≤ insertionCost D TighterWindow.frobPair frobRidge B
        (hybRowsG quadFeature x i) i β γ z) ∧
      (∀ z, insertionCost D TighterWindow.frobPair frobRidge B (hybRowsG quadFeature x i) i β γ z ≤
        (locB hL x i - TighterWindow.frobPair z (locTheta hL x i)) ^ 2 / (2 * n)) ∧
      (64 ≤ n * γ → ∀ z, (locB hL x i - TighterWindow.frobPair z (locTheta hL x i)) ^ 4 ≤ n * γ →
        |insertionCost D TighterWindow.frobPair frobRidge B (hybRowsG quadFeature x i) i β γ z -
          (locB hL x i - TighterWindow.frobPair z (locTheta hL x i)) ^ 2 /
            (2 * (n + alphaZ z ⬝ᵥ (H⁻¹ *ᵥ alphaZ z)))| ≤
          2 * |locB hL x i - TighterWindow.frobPair z (locTheta hL x i)| ^ 3 / (√γ * n * √n)) :=
  Classical.choose_spec (Classical.choose_spec (hL (hybRowsG quadFeature x i) i))

/-- The chosen pair is a leave-one-out minimizer. -/
theorem isLOOMinStd_loc {D : Set (SqMat d)} {B : SqMat d → ℝ} {β γ : ℝ} (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hB0 : ∀ R ∈ D, 0 ≤ B R) (hL : LocalConcl D B n β γ)
    (x : Fin n → KSMean.Row d) (i : Fin n) :
    IsLOOMinStd D B (hybRowsG quadFeature x i) i β γ (locTheta hL x i, locB hL x i) := by
  obtain ⟨H, hθD, hval, -⟩ := locSpec hL x i
  refine ⟨hθD, fun θ hθ b => ?_⟩
  have hle : looValue D TighterWindow.frobPair frobRidge B (hybRowsG quadFeature x i) i β γ ≤
      looF TighterWindow.frobPair frobRidge (hybRowsG quadFeature x i) i β θ b + γ * B θ := by
    unfold looValue
    have hbdd : BddBelow (Set.range fun p : D × ℝ =>
        looF TighterWindow.frobPair frobRidge (hybRowsG quadFeature x i) i β p.1 p.2 +
          γ * B p.1) :=
      ⟨0, by
        rintro _ ⟨p, rfl⟩
        exact add_nonneg (looF_nonneg _ _ i hβ frobRidge_nonneg _ _)
          (mul_nonneg hγ (hB0 _ p.1.2))⟩
    exact ciInf_le hbdd ((⟨θ, hθ⟩ : D), b)
  have e : ∀ θ' b', looObjStd B (hybRowsG quadFeature x i) i β γ θ' b' =
      looF TighterWindow.frobPair frobRidge (hybRowsG quadFeature x i) i β θ' b' + γ * B θ' :=
    fun _ _ => rfl
  rw [e, e, ← hval]
  exact hle

/-- **Generic wiring with the true scale**: `RowLocalG` with `M₄ = 120 (S² + 1)`. -/
theorem rowLocalG_trueScale {D : Set (SqMat d)} {B : SqMat d → ℝ} (hD1 : (1 : SqMat d) ∈ D)
    (hB0 : ∀ R ∈ D, 0 ≤ B R) (hB1 : B 1 = 0) (hBc : ContinuousOn B D)
    (hDH : ∀ θ ∈ D, θ.IsHermitian) (hd : 0 < d) (hn : 0 < n) {β γ V : ℝ} (hβ : 0 < β)
    (hγ : 0 < γ) (hnγ : 64 ≤ n * γ) (hlev : LevHyp d β V) (hL : LocalConcl D B n β γ) :
    RowLocalG D B (stdGaussianPoint d) quadFeature n β γ
      (fun i x => 120 * (looScaleStd hL i x ^ 2 + 1)) V := by
  intro i x
  set Z := hybRowsG quadFeature x i
  obtain ⟨H, hθD, hval, hHs, hHr, hℓ0, hΔ0, hΔ1, hloc⟩ := locSpec hL x i
  set θs := locTheta hL x i
  set bs := locB hL x i
  have hθ := hDH θs hθD
  obtain ⟨vW1, vG1, vW, vG⟩ := hlev H hHs hHr
  set r : SqMat d → ℝ := fun z => bs - TighterWindow.frobPair z θs
  have hrm : Measurable r := (continuous_const.sub (continuous_frobPair_left θs)).measurable
  have hg := genData_std (d := d) hD1 hB0 hB1 hBc
  have hS0 : 0 ≤ frobRidge θs + bs ^ 2 := add_nonneg (frobRidge_nonneg θs) (sq_nonneg bs)
  have hψ : ∀ z, psiRowG D B quadFeature β γ x i z -
      looValue D TighterWindow.frobPair frobRidge B Z i β γ =
      insertionCost D TighterWindow.frobPair frobRidge B Z i β γ z := fun z => rfl
  have r2W := (r2_lawW hd hθ bs).1
  have r2G := (r2_lawG hθ bs).1
  refine ⟨looValue D TighterWindow.frobPair frobRidge B Z i β γ,
    ∫ z, levH H z ∂lawWg (stdGaussianPoint d) quadFeature, r, levH H,
    integral_nonneg fun z => hℓ0 z, hℓ0, ?_, ?_, ?_,
    integrable_psiRowG_lawW hd hg hβ.le hγ.le x i, integrable_psiRowG_lawG hg hβ.le hγ.le x i,
    integrable_r2_div hn r2W hrm (continuous_levH H).measurable hℓ0,
    integrable_r2_div hn r2G hrm (continuous_levH H).measurable hℓ0,
    r2W, r2G, r4_integrable_lawW hθ bs, r4_integrable_lawG hθ bs, vW1, vG1,
    r2_match hd hθ bs, r4_le_M4_of hS0 le_rfl (r4_lawW_le hd hθ bs),
    r4_le_M4_of hS0 le_rfl (r4_lawG_le hd hθ bs), vW, vG⟩
  · intro z hz
    rw [hψ]
    exact hloc hnγ z hz
  · intro z; rw [hψ]; exact hΔ0 z
  · intro z; rw [hψ]; exact hΔ1 z

/-- **`KSRowInputS` holds** (`C₈ = 120`, `c_V = √2 (√7500 + 1)`, `n₀ = 64`). -/
theorem ksRowInputS_holds : KSRowInputS 120 cVA10 64 := by
  intro d n D B β γ hadm hd1 hn2 hβ hβ1 hγ hnγ
  have hd : 0 < d := by omega
  have hn : 0 < n := by omega
  obtain ⟨hD1, hB0, hB1, -⟩ := hadm.facts
  have hBc := hadm.continuousOn
  have hL : LocalConcl D B n β γ := by
    rcases hadm with ⟨rfl, rfl⟩ | ⟨a, b, -, ha1, hb1, rfl, rfl⟩
    · exact fun Z i => ks_row_local_actual hd hn Z i hβ hγ
    · exact fun Z i => ks_row_local_box ha1 hb1 hd hn Z i hβ hγ
  have hDH : ∀ θ ∈ D, θ.IsHermitian := by
    rcases hadm with ⟨rfl, rfl⟩ | ⟨a, b, -, -, -, rfl, rfl⟩
    · exact fun θ h => isHermitian_of_traceDomain h
    · exact fun θ h => h.1
  refine ⟨Vd d β, looScaleStd hL, Vd_pos hd hβ, ?_, fun i x => ⟨_, isLOOMinStd_loc hβ.le hγ.le
    hB0 hL x i, rfl⟩, rowLocalG_trueScale hD1 hB0 hB1 hBc hDH hd hn hβ hγ hnγ
    (levHyp_holds hd hβ) hL⟩
  exact sqrt_Vd_le hd hβ

/-- **Two-sided window `K d^(-1/8)`, conditional only on the uniform KS Section 3 inputs**
(KS Propositions 3.1 (45), 3.1 (44), 3.4, uniformly over `m ≤ 3d²/10`). -/
theorem stretch_window_of_KS3 {CU K γ C44 : ℝ} (hCU : 0 < CU) (hK : 0 < K) (hγ : 0 < γ)
    (hC44 : 0 < C44) (hup : KSUpperUniform CU) (h44 : KS44Uniform (5 * K) C44)
    (hlt : KSLightTailUniform K γ (5 * K)) :
    ∃ K' : ℝ, 0 < K' ∧ RelativeWindow (fun d => K' * (d : ℝ) ^ (-(1 / 8 : ℝ))) :=
  stretch_window_of_rowInput (by norm_num) (by unfold cVA10; positivity) ksRowInputS_holds hCU hK
    hγ hC44 hup h44 hlt

end EllipsoidFitting.TighterWindow.Stretch
