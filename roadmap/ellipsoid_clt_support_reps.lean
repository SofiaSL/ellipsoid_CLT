import roadmap.ellipsoid_clt_support_bins

/-!
# Counting the possible averaged directions up to permutation
-/
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Real Finset
namespace EllipsoidFitting.CriticalCLT.Spectral
variable {m : ℕ}

private lemma sum_grid {t : ℝ} {N : ℕ} {w : Fin m → ℝ} (hw : ∀ i, w i ∈ grid t N)
    (s : Finset (Fin m)) : ∑ i ∈ s, w i ∈ grid t (m*N) := by
  choose z hz he using (fun i => mem_image.mp (hw i))
  refine mem_image.mpr ⟨∑ i ∈ s, z i,?_,?_⟩
  · have h : s.card ≤ m := by simpa using card_le_univ s
    have hle : (s.card:ℤ)*N ≤ (m:ℤ)*N :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
    have hl := sum_le_sum (s := s) fun i _ => (mem_Icc.mp (hz i)).1
    have hu := sum_le_sum (s := s) fun i _ => (mem_Icc.mp (hz i)).2
    rw [sum_const,nsmul_eq_mul,mul_neg] at hl
    rw [sum_const,nsmul_eq_mul] at hu
    rw [mem_Icc,Nat.cast_mul]
    exact ⟨(neg_le_neg hle).trans hl,hu.trans hle⟩
  · rw [Int.cast_sum,sum_mul]
    exact sum_congr rfl fun i _ => he i

private def tally (b : Fin m → ℝ) (x : ℝ) := univ.filter (fun i => b i = x)

private theorem matched {b c w y : Fin m → ℝ} {A : Finset ℝ}
    (hb : ∀ i, b i ∈ A) (hc : ∀ i, c i ∈ A)
    (hn : ∀ x ∈ A, (tally b x).card = (tally c x).card)
    (hs : ∀ x ∈ A, (∑ i ∈ tally b x, w i) = ∑ i ∈ tally c x, y i) :
    ∃ σ : Equiv.Perm (Fin m), binMean b w = binMean c y ∘ σ := by
  have he (x : ℝ) : Nonempty ({i // b i = x} ≃ {i // c i = x}) := by
    apply Fintype.card_eq.mp
    rw [Fintype.card_subtype,Fintype.card_subtype]
    by_cases hx : x ∈ A
    · exact hn x hx
    · have h₁ (i) : b i ≠ x := fun h => hx (h ▸ hb i)
      have h₂ (i) : c i ≠ x := fun h => hx (h ▸ hc i)
      simp [h₁,h₂]
  let e := fun x => (he x).some
  refine ⟨Equiv.ofFiberEquiv e,?_⟩
  funext i
  simp only [Function.comp_apply,binMean,Equiv.ofFiberEquiv_map]
  exact congrArg₂ (fun s (n : ℕ) => s / (n:ℝ)) (hs _ (hb i)) (hn _ (hb i))

/-- Each bin is described by one multiplicity and one sum on the fine grid.
The representative need not depend on the order of the original weights. -/
theorem meanReps (m : ℕ) (A : Finset ℝ) (t : ℝ) (N : ℕ) :
    ∃ R : Finset (Fin m → ℝ), R.card ≤ ((m+1)*(2*(m*N)+1))^A.card ∧
      ∀ b w : Fin m → ℝ, (∀ i, b i ∈ A) → (∀ i, w i ∈ grid t N) →
      ∃ u ∈ R, ∃ σ : Equiv.Perm (Fin m), binMean b w = u ∘ σ := by
  classical
  let X := {p : (Fin m → ℝ) × (Fin m → ℝ) // (∀ i, p.1 i ∈ A) ∧ (∀ i, p.2 i ∈ grid t N)}
  let Y := ↥A → Fin (m+1) × ↥(grid t (m*N))
  let key : X → Y := fun p a =>
    (⟨(tally p.val.1 a).card,Nat.lt_succ_of_le (by simpa using card_le_univ (tally p.val.1 a))⟩,
      ⟨_,sum_grid p.property.2 (tally p.val.1 a)⟩)
  have ex (k : Set.range key) : ∃ p, key p = k.val := k.property
  choose rep hrep using ex
  let r := fun k => binMean (rep k).val.1 (rep k).val.2
  refine ⟨univ.image r,?_,?_⟩
  · apply card_image_le.trans
    rw [card_univ]
    apply (Fintype.card_subtype_le (fun k : Y => k ∈ Set.range key)).trans
    unfold Y
    rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (grid_card _ _)) _
  · intro b w hb hw
    let p : X := ⟨(b,w),hb,hw⟩
    let k : Set.range key := ⟨key p,p,rfl⟩
    have he (x) (hx : x ∈ A) : key p ⟨x,hx⟩ = key (rep k) ⟨x,hx⟩ :=
      congrFun (hrep k).symm _
    refine ⟨r k,mem_image.mpr ⟨k,mem_univ _,rfl⟩,matched hb (rep k).property.1 ?_ ?_⟩
    · intro x hx
      exact congrArg (fun z => z.1.val) (he x hx)
    · intro x hx
      exact congrArg (fun z => z.2.val) (he x hx)

end EllipsoidFitting.CriticalCLT.Spectral
