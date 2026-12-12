import roadmap.ellipsoid_clt_spectral_comparison
import roadmap.ellipsoid_clt_support_gain

/-!
# Discretizing the weights of the final block

Fine rounding on the reserved coordinates and coarse labels for light
coefficients allow counting mean witnesses by bin multiplicities and sums.
-/
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Real Finset
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow
variable {d m : ℕ}

/-- Mean support lower bound for a fixed light direction, as in equation (8). -/
def MeanBound (T : Set (MatE d)) (D K a h : ℝ) (s : Finset (Fin m)) : Prop :=
  ∀ w : Fin m → ℝ, (∀ i ∉ s, w i = 0) → (∑ i, w i^2 = 1) → (∀ i, |√d * w i| ≤ 8*a) →
    √D * (1 - K * SupportAlignment.loss (2*a) h (√d) w) ≤
      ∫ v, support T (sampleMatrix w (1-4/(d:ℝ)) v) ∂pilotLawMeasure d m

def grid (t : ℝ) (N : ℕ) : Finset ℝ :=
  (Icc (-(N:ℤ)) (N:ℤ)).image fun z : ℤ => (z:ℝ)*t

def gridPoints (s : Finset (Fin m)) (A : Finset ℝ) : Finset (Fin m → ℝ) :=
  univ.image (fun f : ↥s → ↥A => fun i => if hi : i ∈ s then (f ⟨i,hi⟩ : ℝ) else 0)

def binMean (b w : Fin m → ℝ) (i : Fin m) :=
  (∑ j with b j = b i, w j) / (univ.filter fun j => b j = b i).card

theorem grid_card (t : ℝ) (N : ℕ) : (grid t N).card ≤ 2*N+1 := by
  apply card_image_le.trans
  rw [Int.card_Icc]
  omega

theorem zero_grid (t : ℝ) (N : ℕ) : 0 ∈ grid t N := by
  exact mem_image.mpr ⟨0,mem_Icc.mpr (by omega),by simp⟩

theorem grid_round {x t : ℝ} {N : ℕ} (ht : 0 < t) (hx : |x| ≤ N*t) :
    ∃ y ∈ grid t N, |x-y| ≤ t ∧ |y| ≤ |x| := by
  let k := ⌊|x|/t⌋₊
  have hk : (k:ℝ)*t ≤ |x| := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have hl : k ≤ N := by exact_mod_cast (le_of_mul_le_mul_right (hk.trans hx) ht)
  have hu : |x| < ((k:ℝ)+1)*t := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  have hn : 0 ≤ (k:ℝ)*t := by positivity
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at hk hu ⊢
    exact ⟨_,mem_image.mpr ⟨(k:ℤ),mem_Icc.mpr (by omega),rfl⟩,by
      push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩,by simpa [abs_of_nonneg hn] using hk⟩
  · rw [abs_of_nonpos h] at hk hu ⊢
    refine ⟨_,mem_image.mpr ⟨-(k:ℤ),mem_Icc.mpr (by omega),rfl⟩,?_,?_⟩
    · push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · push_cast; rw [neg_mul,abs_neg,abs_of_nonneg hn]; exact hk

theorem gridPoints_card (s : Finset (Fin m)) (A : Finset ℝ) :
    (gridPoints s A).card ≤ A.card^s.card := by
  apply card_image_le.trans
  simp

theorem mem_gridPoints {s : Finset (Fin m)} {A : Finset ℝ} {x : Fin m → ℝ} :
    x ∈ gridPoints s A ↔ (∀ i ∈ s, x i ∈ A) ∧ (∀ i ∉ s, x i = 0) := by
  constructor
  · rintro hx
    obtain ⟨f,_,rfl⟩ := mem_image.mp hx
    exact ⟨fun i hi => by simp [hi],fun i hi => by simp [hi]⟩
  · rintro ⟨h,h'⟩
    refine mem_image.mpr ⟨fun i => ⟨x i,h i.1 i.2⟩,mem_univ _,?_⟩
    funext i
    by_cases hi : i ∈ s <;> simp [hi,h']

end EllipsoidFitting.CriticalCLT.Spectral
