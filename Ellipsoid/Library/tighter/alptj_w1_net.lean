import Mathlib
import Ellipsoid.Library.tighter.exact_lighttail

/-! # ALPTJ plan, lemma L2: nets `N(F, ε, α)` of sparse balls (worker W1) -/

open Finset

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

section net

variable {N : ℕ}

/-- Sum over `Fin N` of `g ∘ z`, for `z` supported in `F` and `g 0 = 0`, as a sum over
`Fin |F|` via `F.equivFin`. -/
theorem sum_supported_eq (F : Finset (Fin N)) (g : ℝ → ℝ) (hg : g 0 = 0) (z : Fin N → ℝ)
    (hz : ∀ i, i ∉ F → z i = 0) :
    ∑ i, g (z i) = ∑ j : Fin F.card, g (z (F.equivFin.symm j)) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ F) (fun i _ hi => by rw [hz i hi, hg])]
  rw [← Finset.sum_coe_sort F]
  exact (Equiv.sum_comp F.equivFin.symm (fun x : F => g (z x))).symm

/-- Extension by zero from `Fin |F|` to `Fin N`. -/
noncomputable def extF (F : Finset (Fin N)) (u : Fin F.card → ℝ) : Fin N → ℝ :=
  fun i => if h : i ∈ F then u (F.equivFin ⟨i, h⟩) else 0

theorem extF_supp (F : Finset (Fin N)) (u : Fin F.card → ℝ) : ∀ i, i ∉ F → extF F u i = 0 :=
  fun i hi => by simp [extF, hi]

theorem extF_apply_symm (F : Finset (Fin N)) (u : Fin F.card → ℝ) (j : Fin F.card) :
    extF F u (F.equivFin.symm j) = u j := by
  simp [extF]

theorem extF_restr (F : Finset (Fin N)) (z : Fin N → ℝ) (hz : ∀ i, i ∉ F → z i = 0) :
    extF F (fun j => z (F.equivFin.symm j)) = z := by
  funext i
  by_cases h : i ∈ F
  · simp [extF, h]
  · simp [extF, h, hz i h]

theorem extF_sub (F : Finset (Fin N)) (u v : Fin F.card → ℝ) :
    extF F u - extF F v = extF F (u - v) := by
  funext i; by_cases h : i ∈ F <;> simp [extF, h]

theorem sum_sq_extF (F : Finset (Fin N)) (u : Fin F.card → ℝ) :
    ∑ i, extF F u i ^ 2 = ∑ j, u j ^ 2 := by
  rw [sum_supported_eq F (fun t => t ^ 2) (by simp) _ (extF_supp F u)]
  simp [extF_apply_symm]

/-- **L2, absolute form.** For `α ≥ 0` and `δ > 0`, the set `{z : supp z ⊆ F, ‖z‖₂ ≤ α}` has a
`δ`-net contained in it with at most `(1 + 2α/δ)^{|F|}` points. -/
theorem alptj_exists_net_abs (F : Finset (Fin N)) {δ α : ℝ} (hδ : 0 < δ) (hα : 0 ≤ α) :
    ∃ T : Finset (Fin N → ℝ),
      (∀ y ∈ T, (∀ i, i ∉ F → y i = 0) ∧ ∑ i, y i ^ 2 ≤ α ^ 2) ∧
      (T.card : ℝ) ≤ (1 + 2 * α / δ) ^ F.card ∧
      ∀ z : Fin N → ℝ, (∀ i, i ∉ F → z i = 0) → ∑ i, z i ^ 2 ≤ α ^ 2 →
        ∃ y ∈ T, Real.sqrt (∑ i, (z i - y i) ^ 2) ≤ δ := by
  classical
  rcases hα.eq_or_lt with h0 | hpos
  · -- `α = 0`: the set is `{0}`
    subst h0
    refine ⟨{0}, ?_, ?_, ?_⟩
    · intro y hy; rw [Finset.mem_singleton] at hy; subst hy; simp
    · simp only [Finset.card_singleton, Nat.cast_one, mul_zero, zero_div, add_zero, one_pow,
        le_refl]
    · intro z _ hz
      refine ⟨0, Finset.mem_singleton_self _, ?_⟩
      have : ∑ i, (z i - (0 : Fin N → ℝ) i) ^ 2 = 0 := by
        simp only [Pi.zero_apply, sub_zero]
        exact le_antisymm (by simpa using hz) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [this, Real.sqrt_zero]; exact hδ.le
  set k := F.card
  set S : Set (Fin k → ℝ) := {u | sqSum u ≤ 1}
  obtain ⟨T', hT'S, hT'card, hT'net⟩ :=
    exists_l2_net S (fun x hx => hx) (δ := δ / α) (div_pos hδ hpos)
  refine ⟨T'.image fun u => extF F (α • u), ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨extF_supp F _, ?_⟩
    rw [sum_sq_extF]
    have h1 : sqSum (α • u) = α ^ 2 * sqSum u := sqSum_smul α u
    have h2 : sqSum u ≤ 1 := hT'S hu
    have : ∑ j, (α • u) j ^ 2 = sqSum (α • u) := rfl
    rw [this, h1]; nlinarith [sq_nonneg α]
  · calc ((T'.image fun u => extF F (α • u)).card : ℝ) ≤ T'.card := by
          exact_mod_cast Finset.card_image_le
      _ ≤ (1 + 2 / (δ / α)) ^ k := hT'card
      _ = (1 + 2 * α / δ) ^ k := by congr 2; field_simp
  · intro z hz hzα
    set r : Fin k → ℝ := fun j => z (F.equivFin.symm j)
    have hzr : extF F r = z := extF_restr F z hz
    have hr : sqSum r ≤ α ^ 2 := by
      have := sum_supported_eq F (fun t => t ^ 2) (by simp) z hz
      change ∑ j, r j ^ 2 ≤ α ^ 2
      rw [← this]; exact hzα
    set u : Fin k → ℝ := α⁻¹ • r
    have hu : u ∈ S := by
      change sqSum (α⁻¹ • r) ≤ 1
      rw [sqSum_smul, inv_pow]
      rw [inv_mul_le_iff₀ (by positivity)]; linarith
    obtain ⟨y, hy, hyd⟩ := hT'net u hu
    refine ⟨extF F (α • y), Finset.mem_image_of_mem _ hy, ?_⟩
    have hαu : α • u = r := by simp [u, smul_smul, hpos.ne']
    have hdiff : (fun i => z i - extF F (α • y) i) = extF F (α • (u - y)) := by
      rw [smul_sub, hαu, ← extF_sub, hzr]; rfl
    have e1 : ∑ i, (z i - extF F (α • y) i) ^ 2 = α ^ 2 * sqSum (u - y) := by
      have := congrArg (fun f : Fin N → ℝ => ∑ i, f i ^ 2) hdiff
      rw [this, sum_sq_extF]
      exact sqSum_smul α (u - y)
    rw [e1, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hpos.le]
    have : l2 (u - y) ≤ δ / α := hyd
    rw [l2] at this
    calc α * Real.sqrt (sqSum (u - y)) ≤ α * (δ / α) := mul_le_mul_of_nonneg_left this hpos.le
      _ = δ := by field_simp

end net

end EllipsoidFitting.TighterWindow
