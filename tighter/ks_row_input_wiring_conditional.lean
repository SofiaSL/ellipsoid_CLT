import tighter.ks_row_input_scale
import tighter.ks_prop_2_14_actual
import tighter.ks_prop_2_14_box

/-!
# Wiring A05's `ks_row_local_actual` into `KSRowInput` on `(R_d°, B₊)` (worker A10, conditional)

`ksRowInput_upper_of_lev`: for `nγ ≥ 64`, `KSRowInput (traceDomain d) logDetBarrier n β γ 120 V`
follows from the named Prop. 2.16 hypothesis `LevHyp d β V` (leverage fluctuation under both row
laws, stated for every symmetric `H ⪰ 2β diag(λ, …, λ, 1)`; it does not involve the rows).

Per `(i, x)`: `Z = hybRowsG quadFeature x i`, `m = looValue`, `r z = b⋆ − ⟨z, θ⋆⟩`,
`ℓ z = a(z)ᵀ H⁻¹ a(z)`, `ℓ̄ = E_W ℓ`, all from `KS214.ks_row_local_actual`; `psiRowG − m` is
`insertionCost` by definition. The scale step `λ‖θ⋆‖² + b⋆² ≤ F_ref/β` is `scale_le_fRef`;
(38) is `r4_le_M4_lawW/G` (`C₈ = 120`); matching and integrability are in
`tighter/ks_row_input_integrability.lean`.
-/

open MeasureTheory Finset Matrix

namespace EllipsoidFitting.TighterWindow.KSRowInputA10

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.KSMeanGen
open EllipsoidFitting.TighterWindow.KS214

variable {d n : ℕ}

/-- The leverage `ℓ(z) = a(z)ᵀ H⁻¹ a(z)`. -/
noncomputable def levH (H : Matrix (Fin (dirDim d) ⊕ Unit) (Fin (dirDim d) ⊕ Unit) ℝ)
    (z : SqMat d) : ℝ :=
  alphaZ z ⬝ᵥ (H⁻¹ *ᵥ alphaZ z)

/-- **Named hypothesis (KS Prop. 2.16 under both row laws).** For every symmetric `H` above
`2β diag(λ, …, λ, 1)`, with `ℓ̄ = E_W ℓ`, the fluctuation `(ℓ − ℓ̄)²` is integrable under both
laws with integral `≤ V`. -/
def LevHyp (d : ℕ) (β V : ℝ) : Prop :=
  ∀ H : Matrix (Fin (dirDim d) ⊕ Unit) (Fin (dirDim d) ⊕ Unit) ℝ, H.IsSymm →
    (∀ y, ridgeForm β (2 / d) y ≤ y ⬝ᵥ (H *ᵥ y)) →
    let ℓbar := ∫ z, levH H z ∂lawWg (stdGaussianPoint d) quadFeature
    Integrable (fun z => (levH H z - ℓbar) ^ 2) (lawWg (stdGaussianPoint d) quadFeature) ∧
    Integrable (fun z => (levH H z - ℓbar) ^ 2) (KSMean.lawG d) ∧
    ∫ z, (levH H z - ℓbar) ^ 2 ∂lawWg (stdGaussianPoint d) quadFeature ≤ V ∧
    ∫ z, (levH H z - ℓbar) ^ 2 ∂KSMean.lawG d ≤ V

theorem continuous_alphaZ : Continuous (alphaZ (d := d)) := by
  refine continuous_pi fun a => ?_
  rcases a with a | u
  · exact (continuous_frobPair_left (dirE a)).neg
  · exact continuous_const

theorem continuous_levH (H : Matrix (Fin (dirDim d) ⊕ Unit) (Fin (dirDim d) ⊕ Unit) ℝ) :
    Continuous (levH H) := by
  unfold levH
  exact continuous_alphaZ.dotProduct (continuous_const.matrix_mulVec continuous_alphaZ)

theorem isHermitian_of_traceDomain {θ : SqMat d} (h : θ ∈ traceDomain d) : θ.IsHermitian :=
  h.1.isHermitian

/-- The conclusion of A05's `ks_row_local_actual` / `ks_row_local_box`, for a domain `D` and a
barrier `B`. -/
def LocalConcl (D : Set (SqMat d)) (B : SqMat d → ℝ) (n : ℕ) (β γ : ℝ) : Prop :=
  ∀ (Z : Fin n → SqMat d) (i : Fin n),
    ∃ (θs : SqMat d) (bs : ℝ) (H : Matrix (Fin (dirDim d) ⊕ Unit) (Fin (dirDim d) ⊕ Unit) ℝ),
      θs ∈ D ∧
      looValue D TighterWindow.frobPair frobRidge B Z i β γ =
        looF TighterWindow.frobPair frobRidge Z i β θs bs + γ * B θs ∧
      H.IsSymm ∧ (∀ x, ridgeForm β (2 / d) x ≤ x ⬝ᵥ (H *ᵥ x)) ∧
      (∀ z, 0 ≤ alphaZ z ⬝ᵥ (H⁻¹ *ᵥ alphaZ z)) ∧
      (∀ z, 0 ≤ insertionCost D TighterWindow.frobPair frobRidge B Z i β γ z) ∧
      (∀ z, insertionCost D TighterWindow.frobPair frobRidge B Z i β γ z ≤
        (bs - TighterWindow.frobPair z θs) ^ 2 / (2 * n)) ∧
      (64 ≤ n * γ → ∀ z, (bs - TighterWindow.frobPair z θs) ^ 4 ≤ n * γ →
        |insertionCost D TighterWindow.frobPair frobRidge B Z i β γ z -
          (bs - TighterWindow.frobPair z θs) ^ 2 /
            (2 * (n + alphaZ z ⬝ᵥ (H⁻¹ *ᵥ alphaZ z)))| ≤
          2 * |bs - TighterWindow.frobPair z θs| ^ 3 / (√γ * n * √n))

/-- **Generic wiring**: `KSRowInput D B n β γ 120 V` from the row-local conclusion and `LevHyp`. -/
theorem ksRowInput_of_local {D : Set (SqMat d)} {B : SqMat d → ℝ} (hD1 : (1 : SqMat d) ∈ D)
    (hB0 : ∀ R ∈ D, 0 ≤ B R) (hB1 : B 1 = 0) (hBc : ContinuousOn B D)
    (hDH : ∀ θ ∈ D, θ.IsHermitian) (hd : 0 < d) (hn : 0 < n) {β γ V : ℝ} (hβ : 0 < β)
    (hγ : 0 < γ) (hnγ : 64 ≤ n * γ) (hlev : LevHyp d β V) (hL : LocalConcl D B n β γ) :
    KSRowInput D B n β γ 120 V := by
  intro i x
  set Z := hybRowsG quadFeature x i
  obtain ⟨θs, bs, H, hθD, hval, hHs, hHr, hℓ0, hΔ0, hΔ1, hloc⟩ := hL Z i
  have hθ := hDH θs hθD
  obtain ⟨vW1, vG1, vW, vG⟩ := hlev H hHs hHr
  set r : SqMat d → ℝ := fun z => bs - TighterWindow.frobPair z θs
  have hrm : Measurable r := (continuous_const.sub (continuous_frobPair_left θs)).measurable
  have hg := genData_std (d := d) hD1 hB0 hB1 hBc
  have hS := scale_le_fRef hD1 hB0 hB1 hβ hγ.le x i hθD hval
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
    r2_match hd hθ bs, r4_le_M4_lawW hd x i hθ hS, r4_le_M4_lawG hd x i hθ hS, vW, vG⟩
  · intro z hz
    rw [hψ]
    exact hloc hnγ z hz
  · intro z; rw [hψ]; exact hΔ0 z
  · intro z; rw [hψ]; exact hΔ1 z

/-- **`KSRowInput` on `(R_d°, B₊)` from Prop. 2.16 (`LevHyp`).** -/
theorem ksRowInput_upper_of_lev (hd : 0 < d) (hn : 0 < n) {β γ V : ℝ} (hβ : 0 < β)
    (hγ : 0 < γ) (hnγ : 64 ≤ n * γ) (hlev : LevHyp d β V) :
    KSRowInput (traceDomain d) logDetBarrier n β γ 120 V :=
  ksRowInput_of_local one_mem_traceDomain (fun R hR => logDetBarrier_nonneg hR)
    logDetBarrier_one continuousOn_logDetBarrier (fun θ h => isHermitian_of_traceDomain h)
    hd hn hβ hγ hnγ hlev fun Z i => ks_row_local_actual hd hn Z i hβ hγ

/-- **`KSRowInput` on the spectral box from Prop. 2.16 (`LevHyp`).** -/
theorem ksRowInput_box_of_lev {m M : ℝ} (hm : m < 1) (hM : 1 < M) (hd : 0 < d) (hn : 0 < n)
    {β γ V : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hnγ : 64 ≤ n * γ) (hlev : LevHyp d β V) :
    KSRowInput (boxDomain d m M) (boxBarrier m M) n β γ 120 V :=
  ksRowInput_of_local (one_mem_boxDomain hm hM) (fun R hR => boxBarrier_nonneg hm hM hR)
    (boxBarrier_one hm hM) continuousOn_boxBarrier (fun θ h => h.1)
    hd hn hβ hγ hnγ hlev fun Z i => ks_row_local_box hm hM hd hn Z i hβ hγ

end EllipsoidFitting.TighterWindow.KSRowInputA10
