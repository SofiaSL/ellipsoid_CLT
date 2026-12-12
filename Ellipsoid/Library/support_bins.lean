import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Finite profiles of vectors under coordinate permutations

Averaging on the fibers of any labeling lowers every symmetric convex objective.
For grid vectors, the multiplicity and sum in each fiber determine the average
up to permutation. This gives a list of representatives whose size depends
exponentially on the number of labels. A coarser grid supplies labels that
keep the average close to the original vector and preserve all zero entries.
-/
noncomputable section
open Matrix Real Finset
namespace EllipsoidFitting.CriticalCLT.Spectral

/-! ## Symmetric convex functions and fiber averages -/

/-- Replace every coordinate by the mean over its fiber under an arbitrary labeling. -/
def binMean {ι β : Type*} [Fintype ι] [DecidableEq β] (b : ι → β) (w : ι → ℝ) (i : ι) :=
  (∑ j with b j = b i, w j) / (univ.filter fun j => b j = b i).card

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

/-- The Birkhoff decomposition reduces symmetric convexity to Jensen's inequality. -/
theorem mixing_le {F : (ι → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ F)
    (w : ι → ℝ) (hs : ∀ σ : Equiv.Perm ι, F (w ∘ σ) = F w)
    {P : Matrix ι ι ℝ} (hP : P ∈ doublyStochastic ℝ ι) : F (P *ᵥ w) ≤ F w := by
  obtain ⟨a,ha,ha',rfl⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hP
  rw [Matrix.sum_mulVec]
  simp only [smul_mulVec,permMatrix_mulVec]
  refine (hf.map_sum_le (fun σ _ => ha σ) ha' (fun _ _ => Set.mem_univ _)).trans_eq ?_
  simp only [hs,smul_eq_mul,← sum_mul,ha',one_mul]

theorem binMean_jensen {F : (ι → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ F)
    (b : ι → β) (w : ι → ℝ) (hs : ∀ σ : Equiv.Perm ι, F (w ∘ σ) = F w) :
    F (binMean b w) ≤ F w := by
  let n (x : β) : ℝ := (univ.filter fun j => b j = x).card
  let P : Matrix ι ι ℝ := fun i j => if b j = b i then (n (b i))⁻¹ else 0
  have row (i) : ∑ j, P i j = 1 := by
    have hi : 0 < n (b i) := Nat.cast_pos.mpr (card_pos.mpr ⟨i,by simp⟩)
    simp only [P,← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ hi.ne'
  have symm (i j) : P i j = P j i := by
    by_cases h : b i = b j <;> simp [P,h,Ne.symm]
  have he : binMean b w = P *ᵥ w := by
    ext i
    simp only [binMean,P,mulVec,dotProduct,ite_mul,zero_mul,← sum_filter,← mul_sum,n,
      div_eq_inv_mul]
  rw [he]
  apply mixing_le hf w hs
  exact mem_doublyStochastic_iff_sum.mpr ⟨fun i j => by unfold P n; split <;> positivity,
    row,fun j => by simpa only [fun i => symm j i] using row j⟩

/-! ## Fine grid and coordinate rounding -/

variable {m : ℕ}

def grid (t : ℝ) (N : ℕ) : Finset ℝ :=
  (Icc (-(N:ℤ)) (N:ℤ)).image fun z : ℤ => (z:ℝ)*t

def gridPoints (s : Finset (Fin m)) (A : Finset ℝ) : Finset (Fin m → ℝ) :=
  univ.image (fun f : ↥s → ↥A => fun i => if hi : i ∈ s then (f ⟨i,hi⟩ : ℝ) else 0)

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

/-! ## Counting the possible averages up to permutation -/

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

variable {A : Type*} [DecidableEq A]
private def tally (b : Fin m → A) (x : A) := univ.filter (fun i => b i = x)

/-- Matching each fiber separately assembles the permutation of averaged vectors. -/
private theorem matched {b c : Fin m → A} {w y : Fin m → ℝ}
    (hn : ∀ x, (tally b x).card = (tally c x).card)
    (hs : ∀ x, (∑ i ∈ tally b x, w i) = ∑ i ∈ tally c x, y i) :
    ∃ σ : Equiv.Perm (Fin m), binMean b w = binMean c y ∘ σ := by
  let e (x : A) : {i // b i = x} ≃ {i // c i = x} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype,tally] using hn x)
  refine ⟨Equiv.ofFiberEquiv e,?_⟩
  funext i
  simp only [Function.comp_apply,binMean,Equiv.ofFiberEquiv_map]
  exact congrArg₂ (fun s (n : ℕ) => s / (n:ℝ)) (hs _) (hn _)

/-- For each label, record just the number and sum of its fine-grid coefficients.
Choosing one representative per profile suffices for every symmetric mean support. -/
theorem meanReps (m : ℕ) (A : Type*) [Fintype A] [DecidableEq A] (t : ℝ) (N : ℕ) :
    ∃ R : Finset (Fin m → ℝ), R.card ≤ ((m+1)*(2*(m*N)+1))^(Fintype.card A) ∧
      ∀ (b : Fin m → A) (w : Fin m → ℝ), (∀ i, w i ∈ grid t N) →
      ∃ u ∈ R, ∃ σ : Equiv.Perm (Fin m), binMean b w = u ∘ σ := by
  classical
  let X := (Fin m → A) × {w : Fin m → ℝ // ∀ i, w i ∈ grid t N}
  let Y := A → Fin (m+1) × ↥(grid t (m*N))
  let key : X → Y := fun p a =>
    (⟨(tally p.1 a).card,Nat.lt_succ_of_le (by simpa using card_le_univ (tally p.1 a))⟩,
      ⟨_,sum_grid p.2.property (tally p.1 a)⟩)
  choose rep hrep using fun k : Set.range key => k.property
  let r := fun k => binMean (rep k).1 (rep k).2.val
  refine ⟨univ.image r,?_,?_⟩
  · apply card_image_le.trans
    rw [card_univ]
    apply (Fintype.card_subtype_le (fun k : Y => k ∈ Set.range key)).trans
    unfold Y
    rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (grid_card _ _)) _
  · intro b w hw
    let p : X := (b,⟨w,hw⟩)
    let k : Set.range key := ⟨key p,p,rfl⟩
    have he (x) : key p x = key (rep k) x := congrFun (hrep k).symm _
    exact ⟨r k,mem_image.mpr ⟨k,mem_univ _,rfl⟩,matched
      (fun x => congrArg (fun z => z.1.val) (he x))
      (fun x => congrArg (fun z => z.2.val) (he x))⟩

/-! ## A small label set with a uniform error bound -/

theorem bin_bound {β : Type*} [DecidableEq β] (b : Fin m → β) (w : Fin m → ℝ) (i : Fin m) {c u : ℝ}
    (h : ∀ j, b j = b i → |w j-c| ≤ u) : |binMean b w i - c| ≤ u := by
  let s := univ.filter fun j => b j = b i
  have hs : 0 < s.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  change |(∑ j ∈ s, w j)/(s.card:ℝ)-c| ≤ u
  rw [div_sub' (by positivity : (s.card:ℝ) ≠ 0),abs_div,abs_of_pos (by positivity : (0:ℝ)<s.card),
    div_le_iff₀ (by positivity)]
  rw [mul_comm u,← nsmul_eq_mul,← sum_const]
  rw [← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => h j (mem_filter.mp hj).2)

/-- A separate class for structural zeros keeps averaging inside the original support. -/
abbrev bins (t : ℝ) (N : ℕ) := Option ↥(grid t N)

theorem bins_card (t : ℝ) (N : ℕ) : Fintype.card (bins t N) ≤ 2*N+2 := by
  simpa [bins] using Nat.succ_le_succ (grid_card t N)

theorem coarse {w : Fin m → ℝ} {a t : ℝ} {N : ℕ} (ht : 0 < t) (ha : a ≤ N*t)
    (hw : ∀ i, |w i| ≤ a) :
    ∃ b : Fin m → bins t N, (∀ i, w i = 0 → binMean b w i = 0) ∧
      (∀ i, |binMean b w i| ≤ a) ∧ (∀ i, |binMean b w i - w i| ≤ 2*t) := by
  choose y hy hh using (fun i => grid_round ht ((hw i).trans ha))
  let b : Fin m → bins t N := fun i => if w i = 0 then none else some ⟨y i,hy i⟩
  have hz (i) (hi : w i = 0) : binMean b w i = 0 := by
    have hl : |binMean b w i - 0| ≤ 0 := by
      apply bin_bound
      intro j hj
      have hj' : w j = 0 := by simpa [b,hi] using hj
      simp [hj']
    simpa using hl
  refine ⟨b,hz,fun i => ?_,fun i => ?_⟩
  · simpa using bin_bound b w i (c:=0) (u:=a) (fun j _ => by simpa using hw j)
  · by_cases hi : w i = 0
    · rw [hz i hi,hi,sub_zero,abs_zero]; positivity
    apply bin_bound
    intro j hj
    have hij : y j = y i := by
      by_cases hj' : w j = 0 <;> simp [b,hi,hj'] at hj
      exact hj
    have h := (hh j).1
    rw [hij] at h
    linarith [abs_sub_le (w j) (y i) (w i),(hh i).1,abs_sub_comm (w i) (y i)]

end EllipsoidFitting.CriticalCLT.Spectral
