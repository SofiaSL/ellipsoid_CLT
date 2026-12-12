import tighter.ks_row_input_final
import tighter.stretch_ks_moment

/-!
# A08's `KSRowInputS` (worker A10)

`ksRowInputS_holds : Stretch.KSRowInputS 120 cVA10 64`: for every admissible pair (the trace domain
with `-log det`, or a spectral box), the scale `S i x = λ‖θ⋆‖² + b⋆²` of A05's leave-one-out minimizer
(an `IsLOOMinStd` point) and `RowLocalG … (fun i x => 120 (S i x² + 1)) (Vd d β)`.
-/

open MeasureTheory Finset Matrix

namespace EllipsoidFitting.TighterWindow.KSRowInputA10

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.KSMeanGen
open EllipsoidFitting.TighterWindow.KS214

variable {d n : ℕ}

theorem isLOOMinStd_of_val {D : Set (SqMat d)} {B : SqMat d → ℝ} (hB0 : ∀ R ∈ D, 0 ≤ B R)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (Z : Fin n → SqMat d) (i : Fin n) {θs : SqMat d}
    {bs : ℝ} (hθD : θs ∈ D)
    (hval : looValue D TighterWindow.frobPair frobRidge B Z i β γ =
      looF TighterWindow.frobPair frobRidge Z i β θs bs + γ * B θs) :
    Stretch.IsLOOMinStd D B Z i β γ (θs, bs) := by
  refine ⟨hθD, fun θ hθ b => ?_⟩
  have hbdd : BddBelow (Set.range fun p : D × ℝ =>
      looF TighterWindow.frobPair frobRidge Z i β p.1 p.2 + γ * B p.1) :=
    ⟨0, by
      rintro _ ⟨p, rfl⟩
      exact add_nonneg (looF_nonneg _ Z i hβ frobRidge_nonneg _ _) (mul_nonneg hγ (hB0 _ p.1.2))⟩
  have h := ciInf_le hbdd ((⟨θ, hθ⟩ : D), b)
  have e : ∀ θ' b', Stretch.looObjStd B Z i β γ θ' b' =
      looF TighterWindow.frobPair frobRidge Z i β θ' b' + γ * B θ' := fun _ _ => rfl
  rw [e, e, ← hval]
  exact h

/-- Generic: the `KSRowInputS` data from the row-local conclusion and `LevHyp`. -/
theorem rowInputS_of_local {D : Set (SqMat d)} {B : SqMat d → ℝ} (hD1 : (1 : SqMat d) ∈ D)
    (hB0 : ∀ R ∈ D, 0 ≤ B R) (hB1 : B 1 = 0) (hBc : ContinuousOn B D)
    (hDH : ∀ θ ∈ D, θ.IsHermitian) (hd : 0 < d) (hn : 0 < n) {β γ V : ℝ} (hβ : 0 < β)
    (hγ : 0 < γ) (hnγ : 64 ≤ n * γ) (hlev : LevHyp d β V) (hL : LocalConcl D B n β γ) :
    ∃ S : Fin n → (Fin n → KSMean.Row d) → ℝ,
      (∀ (i : Fin n) (x : Fin n → KSMean.Row d),
        ∃ q, Stretch.IsLOOMinStd D B (hybRowsG quadFeature x i) i β γ q ∧
          S i x = Stretch.scaleS d q) ∧
      RowLocalG D B (stdGaussianPoint d) quadFeature n β γ (fun i x => 120 * (S i x ^ 2 + 1)) V := by
  choose θF bF HF hspec using hL
  refine ⟨fun i x => frobRidge (θF (hybRowsG quadFeature x i) i) +
    bF (hybRowsG quadFeature x i) i ^ 2, fun i x => ⟨_, isLOOMinStd_of_val hB0 hβ.le hγ.le _ i
      (hspec _ i).1 (hspec _ i).2.1, rfl⟩, ?_⟩
  intro i x
  set Z := hybRowsG quadFeature x i
  obtain ⟨hθD, hval, hHs, hHr, hℓ0, hΔ0, hΔ1, hloc⟩ := hspec Z i
  set θs := θF Z i
  set bs := bF Z i
  set H := HF Z i
  have hθ := hDH θs hθD
  obtain ⟨vW1, vG1, vW, vG⟩ := hlev H hHs hHr
  set r : SqMat d → ℝ := fun z => bs - TighterWindow.frobPair z θs
  have hrm : Measurable r := (continuous_const.sub (continuous_frobPair_left θs)).measurable
  have hg := genData_std (d := d) hD1 hB0 hB1 hBc
  have hψ : ∀ z, psiRowG D B quadFeature β γ x i z -
      looValue D TighterWindow.frobPair frobRidge B Z i β γ =
      insertionCost D TighterWindow.frobPair frobRidge B Z i β γ z := fun z => rfl
  have r2W := (r2_lawW hd hθ bs).1
  have r2G := (r2_lawG hθ bs).1
  have hS0 : 0 ≤ frobRidge θs + bs ^ 2 := add_nonneg (frobRidge_nonneg θs) (sq_nonneg bs)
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

/-- **A08's per-row input, unconditional.** -/
theorem ksRowInputS_holds : Stretch.KSRowInputS 120 cVA10 64 := by
  intro d n D B β γ hadm hd hn hβ _ hγ hng
  have hd0 : 0 < d := by omega
  have hn0 : 0 < n := by omega
  have hV := sqrt_Vd_le (d := d) hd0 hβ
  rcases hadm with ⟨rfl, rfl⟩ | ⟨a, b, ha, hab, hb, rfl, rfl⟩
  · obtain ⟨S, hS, hR⟩ := rowInputS_of_local one_mem_traceDomain
      (fun R hR => logDetBarrier_nonneg hR) logDetBarrier_one continuousOn_logDetBarrier
      (fun θ h => isHermitian_of_traceDomain h) hd0 hn0 hβ hγ hng (levHyp_holds hd0 hβ)
      fun Z i => ks_row_local_actual hd0 hn0 Z i hβ hγ
    exact ⟨Vd d β, S, Vd_pos hd0 hβ, by simpa [cVA10, mul_div_assoc] using hV, hS, hR⟩
  · obtain ⟨S, hS, hR⟩ := rowInputS_of_local (one_mem_boxDomain hab hb)
      (fun R hR => boxBarrier_nonneg hab hb hR) (boxBarrier_one hab hb) continuousOn_boxBarrier
      (fun θ h => h.1) hd0 hn0 hβ hγ hng (levHyp_holds hd0 hβ)
      fun Z i => ks_row_local_box hab hb hd0 hn0 Z i hβ hγ
    exact ⟨Vd d β, S, Vd_pos hd0 hβ, by simpa [cVA10, mul_div_assoc] using hV, hS, hR⟩

end EllipsoidFitting.TighterWindow.KSRowInputA10
