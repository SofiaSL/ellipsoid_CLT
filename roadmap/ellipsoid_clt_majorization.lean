import Mathlib

/-!
# Comparing centered spectra by partial sums

A summation by parts transfers ordered prefix inequalities to all decreasing
linear tests. Rearrangement and strict separation put the smaller vector in
the convex hull of the permutations of the larger vector. This gives a
comparison for any symmetric convex function, in particular the orthogonally
averaged support of a compact set of matrices.
-/

noncomputable section
open Finset
namespace EllipsoidFitting.CriticalCLT.Spectral

variable {d : ℕ}

def top (x : Fin d → ℝ) (k : ℕ) := ∑ i with i.val < k, x i

private def extend (w : Fin d → ℝ) (i : ℕ) := if h : i < d then w ⟨i,h⟩ else 0

private theorem abel (w x : Fin d → ℝ) :
    ∑ i, x i * w i = ∑ k ∈ range d, top x (k+1) * (extend w k - extend w (k+1)) := by
  simp only [top, Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm (s := range d)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ite_mul,zero_mul,Nat.lt_succ_iff]
  rw [← sum_filter, ← mul_sum]
  have he : (range d).filter (fun k => i.val ≤ k) = Ico i.val d := by
    ext k; simp [and_comm]
  rw [he, sum_Ico_eq_sub _ i.isLt.le, sum_range_sub', sum_range_sub']
  simp [extend]

theorem ordered_dot {x y w : Fin d → ℝ} (hw : Antitone w)
    (he : ∑ i, x i = ∑ i, y i) (h : ∀ k ≤ d, top x k ≤ top y k) :
    ∑ i, x i * w i ≤ ∑ i, y i * w i := by
  rw [abel,abel]
  apply sum_le_sum
  intro k hk
  have hk' := mem_range.mp hk
  by_cases hu : k+1 < d
  · apply mul_le_mul_of_nonneg_right (h _ hu.le)
    apply sub_nonneg.mpr
    rw [extend,extend,dite_eq_left hk',dite_eq_left hu]
    exact hw (show (⟨k,hk'⟩:Fin d) ≤ ⟨k+1,hu⟩ from Nat.le_succ k)
  have ht (x : Fin d → ℝ) : top x (k+1) = ∑ i, x i := by
    have h₀ (i : Fin d) : i.val < k+1 := by omega
    simp [top, h₀]
  rw [ht, ht, he]

theorem permuted_dot {x y : Fin d → ℝ} (hx : Antitone x)
    (he : ∑ i, x i = ∑ i, y i) (h : ∀ k ≤ d, top x k ≤ top y k) (w : Fin d → ℝ) :
    ∃ σ : Equiv.Perm (Fin d), ∑ i, x i * w i ≤ ∑ i, y (σ i) * w i := by
  let π := Tuple.sortDesc w
  have hp : Antitone (w ∘ π) := Tuple.antitone_sortDesc _
  refine ⟨π.symm,?_⟩
  have h₁ := (hx.monovary hp).sum_mul_comp_perm_le_sum_mul (σ := π.symm)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at h₁
  apply h₁.trans
  apply (ordered_dot hp he h).trans
  exact le_of_eq (by
    rw [← Equiv.sum_comp π (fun i => y (π.symm i) * w i)]
    simp)

private theorem as_dot (f : (Fin d → ℝ) →L[ℝ] ℝ) (x : Fin d → ℝ) :
    (∑ i, x i * (-f (Pi.single i 1))) = -f x := by
  have he : x = ∑ i, x i • (Pi.single i 1 : Fin d → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  simp_rw [mul_neg, ← smul_eq_mul, ← map_smul, Finset.sum_neg_distrib, ← map_sum]
  rw [← he]

/-- The finite-dimensional majorization theorem, allowing unsorted upper spectra.
Paper: Completing a narrow pilot cone, Section 3, from spectra to support functions. -/
theorem convexHull_permutations {x y : Fin d → ℝ} (hx : Antitone x)
    (he : ∑ i, x i = ∑ i, y i) (h : ∀ k ≤ d, top x k ≤ top y k) :
    x ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin d) => y ∘ σ) := by
  by_contra hn
  obtain ⟨f,r,hx',hf⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) ((Set.finite_range _).isCompact_convexHull ℝ).isClosed hn
  obtain ⟨σ,hσ⟩ := permuted_dot hx he h (fun i => -f (Pi.single i 1))
  change (∑ i, x i * (-f (Pi.single i 1))) ≤ ∑ i, (y ∘ σ) i * (-f (Pi.single i 1)) at hσ
  rw [as_dot, as_dot, neg_le_neg_iff] at hσ
  exact (not_le_of_gt (hx'.trans (hf _ (subset_convexHull ℝ _ ⟨σ,rfl⟩)))) hσ

theorem convex_comparison {x y : Fin d → ℝ} (hx : Antitone x)
    (he : ∑ i, x i = ∑ i, y i) (h : ∀ k ≤ d, top x k ≤ top y k)
    {F : (Fin d → ℝ) → ℝ} (hc : ConvexOn ℝ Set.univ F)
    (hs : ∀ σ : Equiv.Perm (Fin d), F (y ∘ σ) = F y) : F x ≤ F y := by
  have hmem := convexHull_permutations hx he h
  have ht : Convex ℝ {z | F z ≤ F y} := by
    simpa using hc.convex_le (F y)
  refine (convexHull_min ?_ ht) hmem
  rintro _ ⟨σ,rfl⟩
  exact (hs σ).le

/-! ## Quantitative errors at both edges -/

private theorem prefix_size {k : ℕ} (hk : k ≤ d) :
    (univ.filter (fun i : Fin d => i.val < k)).card = k := by
  rcases hk.eq_or_lt with h|h
  · subst k; simp
  · have he : univ.filter (fun i : Fin d => i.val < k) = Iio (⟨k,h⟩ : Fin d) := by
      ext; simp [Fin.lt_def]
    rw [he, Fin.card_Iio]

private lemma mean_bound (f : Fin d → ℝ) (s : Finset (Fin d))
    (h : ∀ i ∈ s, ∀ j ∉ s, f j ≤ f i) :
    (s.card:ℝ) * ∑ j, f j ≤ d * ∑ i ∈ s, f i := by
  have h₁ : ∑ i ∈ s, ∑ j ∈ sᶜ, f j ≤ ∑ i ∈ s, ∑ _j ∈ sᶜ, f i :=
    sum_le_sum fun i hi => sum_le_sum fun j hj => h i hi j (mem_compl.mp hj)
  simp only [sum_const, nsmul_eq_mul, ← mul_sum, card_compl, Fintype.card_fin] at h₁
  have hc : s.card ≤ d := by simpa using s.card_le_univ
  rw [Nat.cast_sub hc] at h₁
  rw [← sum_add_sum_compl s f]
  linarith only [h₁]

private theorem half_mass {x : Fin d → ℝ} (h : ∑ i, x i = 0) {s : Finset (Fin d)}
    (hn : ∀ i ∈ s, 0 ≤ x i) (hs : ∀ i ∈ s, ∀ j ∉ s, x j ≤ x i) :
    (s.card:ℝ) * ∑ j, |x j| ≤ 2*d * ∑ i ∈ s, x i := by
  have hb := mean_bound (fun i => |x i| + x i) s (fun i hi j hj => by
    rw [abs_of_nonneg (hn i hi)]
    rcases le_total 0 (x j) with e|e
    · rw [abs_of_nonneg e]; linarith [hs i hi j hj]
    · rw [abs_of_nonpos e]; linarith [hn i hi])
  rw [sum_add_distrib, h, add_zero, sum_add_distrib,
      sum_congr (rfl : s = s) (fun i hi => abs_of_nonneg (hn i hi))] at hb
  linarith only [hb]

/-- A spectral box and nonvanishing variance imply a lower bound for every
prefix. The centering allows the shorter of the two tails to be used. -/
theorem prefix_floor {x : Fin d → ℝ} (hx : Antitone x) (h : ∑ i, x i = 0)
    {c B : ℝ} (hb : 0 < B) (hu : ∀ i, |x i| ≤ B) (hv : 2*B*c*d ≤ ∑ i, x i^2)
    {k : ℕ} (hk : k ≤ d) : c*(min k (d-k):ℕ) ≤ top x k := by
  by_cases hd : 0 < d
  · let s := univ.filter (fun i : Fin d => i.val < k)
    have hs : s.card = k := prefix_size hk
    have ho (i : Fin d) (hi : i ∈ s) (j : Fin d) (hj : j ∉ s) : x j ≤ x i := by
      simp [s] at hi hj
      exact hx (show i ≤ j from (hi.trans_le hj).le)
    have hv' : 2*c*d ≤ ∑ i, |x i| := by
      apply le_of_mul_le_mul_left _ hb
      rw [mul_sum]
      refine le_trans (b := ∑ i, x i^2) ?_ ?_
      · linarith
      · refine sum_le_sum fun i _ => ?_
        simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_right (hu i) (abs_nonneg (x i))
    have hm : ((min k (d-k) : ℕ):ℝ) * ∑ i, |x i| ≤ 2*d * top x k := by
      by_cases hpos : ∀ i ∈ s, 0 ≤ x i
      · apply le_trans _ (half_mass h hpos ho)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (show min k (d-k) ≤ s.card by rw [hs]; exact min_le_left _ _)
      push Not at hpos
      obtain ⟨i,hi,hneg⟩ := hpos
      have hs' (j) (hj : j ∈ sᶜ) : 0 ≤ -(x j) := neg_nonneg.mpr
        ((ho i hi j (mem_compl.mp hj)).trans hneg.le)
      have hx' : ∑ i, -(x i) = 0 := by rw [sum_neg_distrib, h, neg_zero]
      have ht := half_mass hx' hs' (fun i hi j hj =>
        neg_le_neg (ho j (by simpa using hj) i (mem_compl.mp hi)))
      have ht' : -(∑ i ∈ sᶜ, x i) = top x k := by
        change _ = ∑ i ∈ s, x i
        linarith only [sum_add_sum_compl s x, h]
      simp only [abs_neg, sum_neg_distrib, ht', card_compl, Fintype.card_fin, hs] at ht
      exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _))
        (by positivity : 0 ≤ ∑ i, |x i|)) ht
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2*d)
    apply le_trans _ hm
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg (min k (d-k)))
  have hd' : d = 0 := by omega
  subst d
  simp [top]

/-- Quantile control in the inward direction at both edges yields a prefix
comparison. No control on exterior outliers of the larger spectrum is needed. -/
theorem top_difference {x y : Fin d → ℝ} (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    {δ : ℝ} (hu : ∀ i : Fin d, i.val < d/2 → x i - y i ≤ δ)
    (hl : ∀ i : Fin d, d/2 ≤ i.val → y i - x i ≤ δ) {k : ℕ} (hk : k ≤ d) :
    top x k - top y k ≤ (min k (d-k):ℕ) * δ := by
  let s := univ.filter (fun i : Fin d => i.val < k)
  have hs : s.card = k := prefix_size hk
  change (∑ i ∈ s, x i) - (∑ i ∈ s, y i) ≤ _
  by_cases h : k ≤ d/2
  · rw [min_eq_left (by omega : k ≤ d-k), ← sum_sub_distrib]
    have hb := sum_le_card_nsmul s (fun i => x i - y i) δ
      (fun i hi => hu i ((mem_filter.mp hi).2.trans_le h))
    rwa [hs,nsmul_eq_mul] at hb
  rw [min_eq_right (by omega : d-k ≤ k)]
  have he : (∑ i ∈ s, x i) - (∑ i ∈ s, y i) = ∑ i ∈ sᶜ, (y i - x i) := by
    rw [sum_sub_distrib]
    linarith only [sum_add_sum_compl s x, sum_add_sum_compl s y, hx,hy]
  rw [he]
  have hb := sum_le_card_nsmul sᶜ (fun i => y i - x i) δ fun i hi =>
    hl i (by simp [s] at hi; omega)
  rwa [card_compl,Fintype.card_fin,hs,nsmul_eq_mul] at hb

theorem scaled_spectrum {x y : Fin d → ℝ} (ho : Antitone x)
    (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) {c B δ : ℝ}
    (hb : 0 < B) (hu : ∀ i, |x i| ≤ B) (hv : 2*B*c*d ≤ ∑ i, x i^2)
    (hc : 0 < c) (hδ : 0 ≤ δ) (he : δ ≤ c)
    (ht : ∀ i : Fin d, i.val < d/2 → x i - y i ≤ δ)
    (hl : ∀ i : Fin d, d/2 ≤ i.val → y i - x i ≤ δ)
    {F : (Fin d → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ F)
    (hs : ∀ σ : Equiv.Perm (Fin d), F (y ∘ σ) = F y)
    (ha : ∀ a : ℝ, 0 ≤ a → F (a • x) = a * F x) :
    (1 - δ/c) * F x ≤ F y := by
  have hn : 0 ≤ 1-δ/c := sub_nonneg.mpr ((div_le_one hc).mpr he)
  rw [← ha _ hn]
  apply convex_comparison _ _ _ hf hs
  · exact fun _ _ hij => mul_le_mul_of_nonneg_left (ho hij) hn
  · simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,hx,hy,mul_zero]
  intro k hk
  have h1 := prefix_floor ho hx hb hu hv hk
  have h2 := top_difference hx hy ht hl hk
  have h3 := mul_le_mul_of_nonneg_left h1 (div_nonneg hδ hc.le)
  rw [← mul_assoc,div_mul_cancel₀ _ hc.ne'] at h3
  have heq : top ((1-δ/c) • x) k = (1-δ/c)*top x k := by
    simp only [top,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [heq]
  linear_combination h2 + h3

end EllipsoidFitting.CriticalCLT.Spectral
