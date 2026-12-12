import tighter.alptj_w1_net
import tighter.alptj_w3_defs

/-!
# W3's `ALPTJNetExists` (ALPTJ §2 nets `N(E, ε, α)`, inside `B₂ ∩ αB∞ ∩ ℝ^E`) (worker W1)

Volumetric net (A11's `exists_l2_net`) in dimension `|E|`, transported by extension by zero
(`extF`, tighter/alptj_w1_net.lean).
-/

open Finset

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

/-- Nets inside `{z : supp z ⊆ F, ∑ z² ≤ 1, P z}` with `≤ (1 + 2/ε)^{|F|}` points, for any
predicate `P`. -/
theorem exists_net_supported_pred {N : ℕ} (F : Finset (Fin N)) (P : (Fin N → ℝ) → Prop)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Fin N → ℝ),
      (∀ u ∈ T, (∀ i, i ∉ F → u i = 0) ∧ ∑ i, u i ^ 2 ≤ 1 ∧ P u) ∧
      (T.card : ℝ) ≤ (1 + 2 / ε) ^ F.card ∧
      ∀ y : Fin N → ℝ, (∀ i, i ∉ F → y i = 0) → ∑ i, y i ^ 2 ≤ 1 → P y →
        ∃ u ∈ T, Real.sqrt (∑ i, (y i - u i) ^ 2) ≤ ε := by
  classical
  set k := F.card
  set S : Set (Fin k → ℝ) := {u | sqSum u ≤ 1 ∧ P (extF F u)}
  obtain ⟨T', hT'S, hT'card, hT'net⟩ := exists_l2_net S (fun x hx => hx.1) hε
  refine ⟨T'.image (extF F), ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨extF_supp F v, by rw [sum_sq_extF]; exact (hT'S hv).1, (hT'S hv).2⟩
  · exact (by exact_mod_cast Finset.card_image_le : ((T'.image (extF F)).card : ℝ) ≤ T'.card).trans
      hT'card
  · intro y hy hy1 hyP
    set r : Fin k → ℝ := fun j => y (F.equivFin.symm j)
    have hyr : extF F r = y := extF_restr F y hy
    have hr : r ∈ S := by
      refine ⟨?_, by rw [hyr]; exact hyP⟩
      have := sum_supported_eq F (fun t => t ^ 2) (by simp) y hy
      change ∑ j, r j ^ 2 ≤ 1
      rw [← this]; exact hy1
    obtain ⟨v, hv, hvd⟩ := hT'net r hr
    refine ⟨extF F v, Finset.mem_image_of_mem _ hv, ?_⟩
    have hdiff : (fun i => y i - extF F v i) = extF F (r - v) := by
      rw [← extF_sub, hyr]; rfl
    have e1 : ∑ i, (y i - extF F v i) ^ 2 = sqSum (r - v) := by
      have := congrArg (fun f : Fin N → ℝ => ∑ i, f i ^ 2) hdiff
      rw [this, sum_sq_extF]; rfl
    rw [e1]; exact hvd

/-- **`ALPTJNetExists`** (W3's interface, tighter/alptj_w3_defs.lean). -/
theorem alptjNetExists : ALPTJNetExists := by
  intro N E ε α hε hε1 _
  obtain ⟨T, h1, h2, h3⟩ := exists_net_supported_pred E (fun u => ∀ i, |u i| ≤ α) hε
  refine ⟨T, h1, h2.trans ?_, h3⟩
  apply pow_le_pow_left₀ (by positivity)
  rw [show (3 : ℝ) / ε = 1 / ε + 2 / ε by ring]
  have : 1 ≤ 1 / ε := (one_le_div hε).mpr hε1
  linarith

end EllipsoidFitting.TighterWindow
