import tighter.alptj_w3_approx

/-!
# ALPTJ plan L8, deterministic part: the bootstrap at the end of the proof of Theorem 5.1 (W3)

ALPTJ, arXiv:0904.4723, p. 28. If `|D_x| ≤ γ a` for every `x ∈ M(θ)` and every valid bound
`a` of `A_m` (the form of the good event of W2's Lemmas 5.2/5.3), and `‖Xᵢ‖ ≤ c`, then
`B_m² ≤ max{(6γ)², c·6γ, 24θc²}`.

The paper states `max{24θC_m², 6C_mγ, 6γ²}`. The last constant does not follow from its
inequality `(1-2θ)B_m² ≤ 4θC_m² + C_mγ + B_mγ`; `36γ²` does.

The random value `B_m²` is `alptjBOf X m = sup_{U_m} |D_z|`.
-/

open Finset Real

namespace EllipsoidFitting.TighterWindow

variable {n N : ℕ}

/-- `B_m² = sup_{z ∈ U_m} |D_z|`. -/
noncomputable def alptjBOf (X : Fin N → Fin n → ℝ) (m : ℕ) : ℝ :=
  sSup ((fun z => |alptjD X z|) ''
    {z : Fin N → ℝ | (univ.filter fun i => z i ≠ 0).card ≤ m ∧ ∑ i, z i ^ 2 = 1})

theorem absD_le_total (X : Fin N → Fin n → ℝ) {z : Fin N → ℝ} (hz1 : ∑ i, z i ^ 2 = 1) :
    |alptjD X z| ≤ ∑ k, ∑ i, X i k ^ 2 := by
  have h1 : ∑ k, (∑ i, z i * X i k) ^ 2 ≤ ∑ k, ∑ i, X i k ^ 2 := by
    apply Finset.sum_le_sum; intro k _
    have := Finset.sum_mul_sq_le_sq_mul_sq univ z (fun i => X i k)
    rw [hz1, one_mul] at this; exact this
  have hzi : ∀ i, z i ^ 2 ≤ 1 := fun i => by
    rw [← hz1]
    exact Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : ∑ i, z i ^ 2 * ∑ k, X i k ^ 2 ≤ ∑ k, ∑ i, X i k ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro i _
    have : 0 ≤ ∑ k, X i k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [hzi i]
  have h3 : 0 ≤ ∑ k, (∑ i, z i * X i k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 : 0 ≤ ∑ i, z i ^ 2 * ∑ k, X i k ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold alptjD
  rw [abs_le]; constructor <;> linarith

theorem absD_le_alptjBOf (X : Fin N → Fin n → ℝ) {m : ℕ} {z : Fin N → ℝ}
    (hz : (univ.filter fun i => z i ≠ 0).card ≤ m) (hz1 : ∑ i, z i ^ 2 = 1) :
    |alptjD X z| ≤ alptjBOf X m := by
  apply le_csSup
  · refine ⟨∑ k, ∑ i, X i k ^ 2, ?_⟩
    rintro _ ⟨w, ⟨_, hw1⟩, rfl⟩
    exact absD_le_total X hw1
  · exact ⟨z, ⟨hz, hz1⟩, rfl⟩

theorem alptjBOf_nonneg (X : Fin N → Fin n → ℝ) (m : ℕ) : 0 ≤ alptjBOf X m := by
  apply Real.sSup_nonneg
  rintro _ ⟨w, _, rfl⟩
  exact abs_nonneg _

/-- **L8, deterministic bootstrap** (ALPTJ p. 28). -/
theorem bm_of_net_event (net : Finset (Fin N) → ℝ → ℝ → Set (Fin N → ℝ))
    (hnet : ∀ E ε α, 0 < ε → ε ≤ 1 → IsNetFor (net E ε α) E ε α)
    {X : Fin N → Fin n → ℝ} {m ℓ : ℕ} (hℓ : 2 ^ ℓ ≤ m) {θ c γ : ℝ} (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    (hc : 0 ≤ c) (hγ : 0 ≤ γ) (hC : ∀ i, Real.sqrt (∑ k, X i k ^ 2) ≤ c)
    (hM : ∀ a, AmLe X m a → ∀ x ∈ alptjM net m ℓ θ, |alptjD X x| ≤ γ * a) :
    BmLe X m (Real.sqrt (max ((6 * γ) ^ 2) (max (c * (6 * γ)) (24 * θ * c ^ 2)))) := by
  have hC2 : ∀ i, ∑ k, X i k ^ 2 ≤ c ^ 2 := by
    intro i
    have h0 : 0 ≤ ∑ k, X i k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have := Real.sq_sqrt h0
    have hs := Real.sqrt_nonneg (∑ k, X i k ^ 2)
    nlinarith [hC i]
  set b := alptjBOf X m
  have hb0 : 0 ≤ b := alptjBOf_nonneg X m
  set a := Real.sqrt (b + c ^ 2)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = b + c ^ 2 := Real.sq_sqrt (by positivity)
  have hA : AmLe X m a := by
    intro z hz hz1
    apply Real.sqrt_le_sqrt
    have h1 : |alptjD X z| ≤ b := absD_le_alptjBOf X hz hz1
    have h2 : ∑ i, z i ^ 2 * ∑ k, X i k ^ 2 ≤ c ^ 2 := by
      calc ∑ i, z i ^ 2 * ∑ k, X i k ^ 2 ≤ ∑ i, z i ^ 2 * c ^ 2 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hC2 i) (sq_nonneg _)
        _ = c ^ 2 := by rw [← Finset.sum_mul, hz1, one_mul]
    have h3 := le_abs_self (alptjD X z)
    unfold alptjD at h1 h3
    linarith
  have hb : b ≤ γ * a + 2 * θ * (a ^ 2 + c ^ 2) := by
    apply Real.sSup_le
    · rintro _ ⟨z, ⟨hz, hz1⟩, rfl⟩
      exact absD_le_of_net net hnet hℓ hθ (by linarith) hA hC2 (hM a hA) z hz hz1
    · positivity
  set β := Real.sqrt b
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  have hβ2 : β ^ 2 = b := Real.sq_sqrt hb0
  have haβ : a ≤ β + c := by nlinarith
  have key : β ^ 2 ≤ 2 * γ * β + 2 * γ * c + 8 * θ * c ^ 2 := by
    have : γ * a ≤ γ * (β + c) := mul_le_mul_of_nonneg_left haβ hγ
    nlinarith
  have hM' : b ≤ max ((6 * γ) ^ 2) (max (c * (6 * γ)) (24 * θ * c ^ 2)) := by
    rw [← hβ2]
    by_contra hcon
    push Not at hcon
    rw [max_lt_iff, max_lt_iff] at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    have h6 : 6 * γ ≤ β := by nlinarith
    have : 2 * γ * β ≤ β ^ 2 / 3 := by nlinarith
    linarith
  intro z hz hz1
  rw [Real.sq_sqrt (le_trans hb0 hM')]
  exact (absD_le_alptjBOf X hz hz1).trans hM'

end EllipsoidFitting.TighterWindow
