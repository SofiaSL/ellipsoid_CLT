import tighter.ks_row_input_integrability

/-!
# `KSRowInput`: the leave-one-out scale and the (38) bound `M₄` (worker A10)

* `scale_le_fRef`: if the leave-one-out value is attained at `(θ⋆, b⋆) ∈ D`, then
  `λ‖θ⋆‖² + b⋆² ≤ F_ref/β` (KS (65): `β S ≤ looValue ≤ F(I, 0; β) ≤ F_ref`).
* `r4_le_M4_lawW`, `r4_le_M4_lawG`: hence `∫ r⁴ ≤ 120 ((F_ref/β)² + 1)` under both row laws
  (with A02's `r4_lawW_le`, `r4_lawG_le`), i.e. the `M₄` of `KSRowInput` with `C₈ = 120`.
-/

open MeasureTheory Finset

namespace EllipsoidFitting.TighterWindow.KSRowInputA10

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.KSMeanGen

variable {d n : ℕ} {D : Set (SqMat d)} {B : SqMat d → ℝ}

theorem scale_le_fRef (hD1 : (1 : SqMat d) ∈ D) (hB0 : ∀ R ∈ D, 0 ≤ B R) (hB1 : B 1 = 0)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) (x : Fin n → KSMean.Row d) (i : Fin n)
    {θs : SqMat d} {bs : ℝ} (hθD : θs ∈ D)
    (hval : looValue D TighterWindow.frobPair frobRidge B (hybRowsG quadFeature x i) i β γ =
      looF TighterWindow.frobPair frobRidge (hybRowsG quadFeature x i) i β θs bs + γ * B θs) :
    frobRidge θs + bs ^ 2 ≤ fRef β x i / β := by
  set Z := hybRowsG quadFeature x i
  -- `β S ≤ looF ≤ looValue`
  have h1 : β * (frobRidge θs + bs ^ 2) ≤ looValue D TighterWindow.frobPair frobRidge B Z i β γ := by
    rw [hval]
    unfold looF
    have : 0 ≤ (1 / (2 * (n : ℝ))) * ∑ j ∈ univ.erase i, (bs - TighterWindow.frobPair (Z j) θs) ^ 2 :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
    have := mul_nonneg hγ (hB0 θs hθD)
    linarith
  -- `looValue ≤ looF(I, 0) ≤ F_ref`
  have h2 : looValue D TighterWindow.frobPair frobRidge B Z i β γ ≤
      looF TighterWindow.frobPair frobRidge Z i β 1 0 + γ * B 1 := by
    unfold looValue
    have hbdd : BddBelow (Set.range fun p : D × ℝ =>
        looF TighterWindow.frobPair frobRidge Z i β p.1 p.2 + γ * B p.1) :=
      ⟨0, by
        rintro _ ⟨p, rfl⟩
        exact add_nonneg (looF_nonneg _ Z i hβ.le frobRidge_nonneg _ _)
          (mul_nonneg hγ (hB0 _ p.1.2))⟩
    exact ciInf_le hbdd ((⟨1, hD1⟩ : D), (0 : ℝ))
  have h3 : looF TighterWindow.frobPair frobRidge Z i β 1 0 ≤ fRef β x i := by
    unfold looF fRef objF
    have : ∑ j ∈ univ.erase i, ((0 : ℝ) - TighterWindow.frobPair (Z j) 1) ^ 2 ≤
        ∑ j, ((0 : ℝ) - TighterWindow.frobPair (Z j) 1) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (erase_subset i _) fun _ _ _ => sq_nonneg _
    have hc : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hc]
  rw [hB1, mul_zero, add_zero] at h2
  rw [le_div_iff₀ hβ]
  linarith

theorem r4_le_M4_of {S F : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ F) {I : ℝ} (hI : I ≤ 120 * S ^ 2) :
    I ≤ 120 * (F ^ 2 + 1) := by
  have : S ^ 2 ≤ F ^ 2 := pow_le_pow_left₀ hS0 hS 2
  nlinarith

theorem r4_le_M4_lawW (hd : 0 < d) {β : ℝ} (x : Fin n → KSMean.Row d) (i : Fin n)
    {θs : SqMat d} (hθ : θs.IsHermitian) {bs : ℝ}
    (hS : frobRidge θs + bs ^ 2 ≤ fRef β x i / β) :
    ∫ z, (bs - TighterWindow.frobPair z θs) ^ 4 ∂lawWg (stdGaussianPoint d) quadFeature ≤
      120 * ((fRef β x i / β) ^ 2 + 1) :=
  r4_le_M4_of (add_nonneg (frobRidge_nonneg θs) (sq_nonneg bs)) hS (r4_lawW_le hd hθ bs)

theorem r4_le_M4_lawG (hd : 0 < d) {β : ℝ} (x : Fin n → KSMean.Row d) (i : Fin n)
    {θs : SqMat d} (hθ : θs.IsHermitian) {bs : ℝ}
    (hS : frobRidge θs + bs ^ 2 ≤ fRef β x i / β) :
    ∫ z, (bs - TighterWindow.frobPair z θs) ^ 4 ∂KSMean.lawG d ≤
      120 * ((fRef β x i / β) ^ 2 + 1) :=
  r4_le_M4_of (add_nonneg (frobRidge_nonneg θs) (sq_nonneg bs)) hS (r4_lawG_le hd hθ bs)

end EllipsoidFitting.TighterWindow.KSRowInputA10
