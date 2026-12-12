import roadmap.ellipsoid_clt_support_grid

/-!
# Averaging light coefficients within bins
-/
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Real Finset
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow
variable {m : ℕ}

def binPerms (b : Fin m → ℝ) := univ.filter fun σ : Equiv.Perm (Fin m) => ∀ i, b (σ i) = b i

theorem binPerms_pos (b : Fin m → ℝ) : 0 < (binPerms b).card :=
  card_pos.mpr ⟨Equiv.refl _,by simp [binPerms]⟩

private lemma perm_sum (b w : Fin m → ℝ) {i j : Fin m} (h : b j = b i) :
    (∑ σ ∈ binPerms b, w (σ i)) = ∑ σ ∈ binPerms b, w (σ j) := by
  let τ := Equiv.swap i j
  have he (k : Fin m) : b (τ k) = b k := by
    by_cases h₁ : k = i
    · subst k; simpa [τ] using h
    by_cases h₂ : k = j
    · subst k; simpa [τ] using h.symm
    rw [show τ = _ from rfl,Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have hc (σ : Equiv.Perm (Fin m)) (hσ : σ ∈ binPerms b) : τ.trans σ ∈ binPerms b :=
    mem_filter.mpr ⟨mem_univ _,fun k => ((mem_filter.mp hσ).2 (τ k)).trans (he k)⟩
  have h2 (σ : Equiv.Perm (Fin m)) : τ.trans (τ.trans σ) = σ := by
    ext k; simp [τ]
  refine sum_bij (fun σ _ => τ.trans σ) hc ?_ ?_ ?_
  · intro σ _ ρ₀ _ hp
    exact (h2 σ).symm.trans ((congrArg (fun ρ => τ.trans ρ) hp).trans (h2 ρ₀))
  · exact fun σ hσ => ⟨_,hc σ hσ,h2 σ⟩
  · intro σ _
    simp [τ]

private lemma bin_unchanged (b w : Fin m → ℝ) (i : Fin m)
    (σ : Equiv.Perm (Fin m)) (hσ : σ ∈ binPerms b) :
    (∑ j with b j = b i, w (σ j)) = ∑ j with b j = b i, w j := by
  have h := (mem_filter.mp hσ).2
  refine sum_bij (fun j _ => σ j) ?_ (fun _ _ _ _ h' => σ.injective h') ?_ (by intros; rfl)
  · exact fun j hj => mem_filter.mpr ⟨mem_univ _,(h j).trans (mem_filter.mp hj).2⟩
  · intro j hj
    refine ⟨σ.symm j,mem_filter.mpr ⟨mem_univ _,?_⟩,σ.apply_symm_apply _⟩
    rw [← h (σ.symm j),σ.apply_symm_apply]
    exact (mem_filter.mp hj).2

theorem binMean_eq (b w : Fin m → ℝ) :
    binMean b w = ∑ σ ∈ binPerms b, ((binPerms b).card : ℝ)⁻¹ • (w ∘ σ) := by
  ext i
  let s := univ.filter fun j => b j = b i
  have hs : 0 < s.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hb := binPerms_pos b
  have he : (s.card:ℝ) * (∑ σ ∈ binPerms b, w (σ i)) =
      ((binPerms b).card:ℝ) * (∑ j ∈ s,w j) := by
    calc
      _ = ∑ j ∈ s, ∑ σ ∈ binPerms b, w (σ j) := by
        rw [← nsmul_eq_mul,← sum_const]
        exact sum_congr rfl fun j hj => perm_sum b w (mem_filter.mp hj).2
      _ = _ := by
        rw [sum_comm]
        rw [← nsmul_eq_mul,← sum_const]
        exact sum_congr rfl (bin_unchanged b w i)
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply,← mul_sum]
  change (∑ j ∈ s, w j) / (s.card:ℝ) = _
  field_simp
  linarith

theorem binMean_jensen {F : (Fin m → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ F)
    (b w : Fin m → ℝ) (hs : ∀ σ : Equiv.Perm (Fin m), (∀ i, b (σ i) = b i) → F (w ∘ σ) ≤ F w) :
    F (binMean b w) ≤ F w := by
  have hb := binPerms_pos b
  have he : (∑ _σ ∈ binPerms b, ((binPerms b).card:ℝ)⁻¹) = 1 := by
    rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
  rw [binMean_eq]
  refine (hf.map_sum_le (fun _ _ => by positivity) he (fun _ _ => Set.mem_univ _)).trans ?_
  calc
    _ ≤ ∑ _σ ∈ binPerms b, ((binPerms b).card:ℝ)⁻¹ * F w :=
      sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (hs σ (mem_filter.mp hσ).2) (by positivity)
    _ = _ := by rw [← sum_mul,he,one_mul]
end EllipsoidFitting.CriticalCLT.Spectral
