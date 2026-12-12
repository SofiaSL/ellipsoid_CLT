import tighter.alptj_w3_approx

/-!
# ALPTJ plan L8, deterministic part: the splitting `D_x = D'_x + D''_x` (W3)

ALPTJ, arXiv:0904.4723, pp. 23–26, r = 1. For `x = ∑_k y_k`, with the `y_k` supported in disjoint
blocks `E_k`:
* `D'_x = ∑_k (‖∑ y_k(i)Xᵢ‖² - ∑ y_k(i)²‖Xᵢ‖²)`. Each summand is bounded by
  `4 sup_{E ⊆ E_k} |⟪∑_{E} y_k X, ∑_{E_k∖E} y_k X⟫|` (Lemma 5.4, `decouple_sum`).
* `D''_x = ∑_{s≠t} ⟪∑ y_s X, ∑ y_t X⟫ = 2 ∑_{k ≥ 1} ⟪∑ y_k X, ∑ v^{(k)} X⟫`, with
  `v^{(k)} = ∑_{t ∈ G_k} y_t` and `G_k = {0} ∪ {t > k}`.

`absD_le_split` gives `|D_x| ≤ 4 ∑_k t4_k + 2 ∑_{k≥1} t5_k`. It assumes
the two-sided block bounds `t4`, `t5`, and that `v^{(k)}` lies in a given set `B k`.
-/

open Finset Real

namespace EllipsoidFitting.TighterWindow

variable {n N : ℕ}

/-- The partner index set `G_k = {0} ∪ {t > k}` (empty for `k = 0`). -/
def alptjG {ℓ : ℕ} (k t : Fin (ℓ + 1)) : Prop := k.val ≠ 0 ∧ (t.val = 0 ∨ k.val < t.val)

instance {ℓ : ℕ} (k t : Fin (ℓ + 1)) : Decidable (alptjG k t) := by
  unfold alptjG; infer_instance

/-- The partner vector `v^{(k)} = ∑_{t ∈ G_k} y_t`. -/
def alptjV {ℓ : ℕ} (y : Fin (ℓ + 1) → Fin N → ℝ) (k : Fin (ℓ + 1)) : Fin N → ℝ :=
  ∑ t ∈ univ.filter (alptjG k), y t

/-- At most one nonzero term. -/
theorem sum_sq_of_single {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (h : ∀ t t', t ≠ t' → f t = 0 ∨ f t' = 0) (S : Finset ι) :
    (∑ t ∈ S, f t) ^ 2 ≤ (∑ t, f t) ^ 2 ∧ (∑ t, f t) ^ 2 = ∑ t, f t ^ 2 := by
  by_cases hz : ∀ t, f t = 0
  · simp [hz]
  push Not at hz
  obtain ⟨t0, ht0⟩ := hz
  have hoth : ∀ t, t ≠ t0 → f t = 0 := fun t ht => (h t t0 ht).resolve_right ht0
  have hsum : ∑ t, f t = f t0 :=
    Finset.sum_eq_single t0 (fun t _ ht => hoth t ht) (by simp)
  have hsq : ∑ t, f t ^ 2 = f t0 ^ 2 :=
    Finset.sum_eq_single t0 (fun t _ ht => by rw [hoth t ht]; ring) (by simp)
  refine ⟨?_, by rw [hsum, hsq]⟩
  rw [hsum]
  by_cases hS : t0 ∈ S
  · rw [Finset.sum_eq_single t0 (fun t _ ht => hoth t ht) (fun h' => absurd hS h')]
  · rw [Finset.sum_eq_zero (fun t ht => hoth t (fun h' => hS (h' ▸ ht)))]
    simp [sq_nonneg]

/-- Off-diagonal part of a quadratic form, ALPTJ Lemma 5.4 form: for `u` supported in `F`,
`|‖∑ uᵢXᵢ‖² - ∑ uᵢ²‖Xᵢ‖²| ≤ 4 t` if every `|⟪∑_{E} uX, ∑_{F∖E} uX⟫| ≤ t` for `E ⊆ F`. -/
theorem absDiag_le (X : Fin N → Fin n → ℝ) (F : Finset (Fin N)) (u : Fin N → ℝ)
    (hu : ∀ i, i ∉ F → u i = 0) (t : ℝ)
    (ht : ∀ E ⊆ F, |∑ l, (∑ i ∈ E, u i * X i l) * (∑ j ∈ F \ E, u j * X j l)| ≤ t) :
    |∑ l, (∑ i, u i * X i l) ^ 2 - ∑ i, u i ^ 2 * ∑ l, X i l ^ 2| ≤ 4 * t := by
  classical
  set f : Fin N → Fin N → ℝ := fun i j => u i * u j * ∑ l, X i l * X j l
  have hexp : ∑ l, (∑ i, u i * X i l) ^ 2 - ∑ i, u i ^ 2 * ∑ l, X i l ^ 2 =
      ∑ i, ∑ j, (if i = j then 0 else f i j) := by
    have h1 : ∑ l, (∑ i, u i * X i l) ^ 2 = ∑ i, ∑ j, f i j := by
      calc ∑ l, (∑ i, u i * X i l) ^ 2 = ∑ l, ∑ i, ∑ j, (u i * X i l) * (u j * X j l) := by
            apply Finset.sum_congr rfl; intro l _; rw [sq, Finset.sum_mul_sum]
        _ = ∑ i, ∑ j, ∑ l, (u i * X i l) * (u j * X j l) := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
        _ = ∑ i, ∑ j, f i j := by
            apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
            simp only [f, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro l _; ring
    have h2 : ∀ i, ∑ j, f i j = (∑ j, (if i = j then 0 else f i j)) + u i ^ 2 * ∑ l, X i l ^ 2 := by
      intro i
      rw [← Finset.add_sum_erase _ (f i) (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j => if i = j then 0 else f i j) (Finset.mem_univ i)]
      rw [if_pos rfl, zero_add,
        Finset.sum_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj).symm)]
      simp only [f, sq]
      ring
    rw [h1, Finset.sum_congr rfl (fun i _ => h2 i), Finset.sum_add_distrib]
    ring
  rw [hexp]
  have ht0 : 0 ≤ t := le_trans (abs_nonneg _) (ht ∅ (Finset.empty_subset _))
  rcases lt_or_ge N 2 with hN | hN
  · have : ∑ i : Fin N, ∑ j : Fin N, (if i = j then 0 else f i j) = 0 := by
      apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      have : i = j := by ext; omega
      simp [this]
    rw [this, abs_zero]; linarith
  rw [decouple_sum hN f]
  have hblock : ∀ E : Finset (Fin N), ∑ i ∈ E, ∑ j ∈ Eᶜ, f i j =
      ∑ l, (∑ i ∈ E ∩ F, u i * X i l) * (∑ j ∈ F \ (E ∩ F), u j * X j l) := by
    intro E
    have hA : ∀ l, ∑ i ∈ E, u i * X i l = ∑ i ∈ E ∩ F, u i * X i l := by
      intro l
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro i hi hni
      have : i ∉ F := fun hF => hni (Finset.mem_inter.mpr ⟨hi, hF⟩)
      rw [hu i this, zero_mul]
    have hB : ∀ l, ∑ j ∈ Eᶜ, u j * X j l = ∑ j ∈ F \ (E ∩ F), u j * X j l := by
      intro l
      symm
      apply Finset.sum_subset
      · intro j hj
        simp only [Finset.mem_sdiff, Finset.mem_inter] at hj
        simp only [Finset.mem_compl]
        exact fun hE => hj.2 ⟨hE, hj.1⟩
      · intro j hjc hj
        have : j ∉ F := by
          intro hF; apply hj
          simp only [Finset.mem_sdiff, Finset.mem_inter]
          exact ⟨hF, fun h => (Finset.mem_compl.mp hjc) h.1⟩
        rw [hu j this, zero_mul]
    have key : ∑ l, (∑ i ∈ E, u i * X i l) * (∑ j ∈ Eᶜ, u j * X j l) =
        ∑ i ∈ E, ∑ j ∈ Eᶜ, f i j := by
      simp_rw [Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      simp only [f, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _; ring
    rw [← key]
    simp only [hA, hB]
  have hcard : ((univ : Finset (Finset (Fin N))).card : ℝ) = 2 ^ N := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]; push_cast; ring
  calc |4 * (2 : ℝ)⁻¹ ^ N * ∑ E : Finset (Fin N), ∑ i ∈ E, ∑ j ∈ Eᶜ, f i j|
      = 4 * (2 : ℝ)⁻¹ ^ N * |∑ E : Finset (Fin N), ∑ i ∈ E, ∑ j ∈ Eᶜ, f i j| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ 4 * (2 : ℝ)⁻¹ ^ N * ∑ _E : Finset (Fin N), t := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun E _ => ?_)
        rw [hblock]
        exact ht _ Finset.inter_subset_right
    _ = 4 * t := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, ← mul_assoc, mul_assoc 4, inv_pow,
          inv_mul_cancel₀ (by positivity), mul_one, mul_comm]

/-- **The `D' + D''` splitting bound** (ALPTJ pp. 23–26). -/
theorem absD_le_split (X : Fin N → Fin n → ℝ) {ℓ : ℕ} (E : Fin (ℓ + 1) → Finset (Fin N))
    (y : Fin (ℓ + 1) → Fin N → ℝ) (hE : Pairwise fun k k' => Disjoint (E k) (E k'))
    (hy : ∀ k i, i ∉ E k → y k i = 0) (t4 t5 : Fin (ℓ + 1) → ℝ)
    (h4 : ∀ k, ∀ F ⊆ E k,
      |∑ l, (∑ i ∈ F, y k i * X i l) * (∑ j ∈ E k \ F, y k j * X j l)| ≤ t4 k)
    (h5 : ∀ k, k.val ≠ 0 →
      |∑ l, (∑ i ∈ E k, y k i * X i l) * (∑ j ∈ (E k)ᶜ, alptjV y k j * X j l)| ≤ t5 k) :
    |alptjD X (∑ k, y k)| ≤ 4 * ∑ k, t4 k + 2 * ∑ k, (if k.val = 0 then 0 else t5 k) := by
  classical
  set A : Fin (ℓ + 1) → Fin n → ℝ := fun s l => ∑ i, y s i * X i l
  set c : Fin (ℓ + 1) → Fin (ℓ + 1) → ℝ := fun s t => ∑ l, A s l * A t l
  set g : Fin N → ℝ := fun i => ∑ l, X i l ^ 2
  have hsingle : ∀ i, ∀ t t', t ≠ t' → y t i = 0 ∨ y t' i = 0 := by
    intro i t t' htt'
    by_cases hi : i ∈ E t
    · right; exact hy t' i (Finset.disjoint_left.mp (hE htt') hi)
    · left; exact hy t i hi
  have hxA : ∀ l, ∑ i, (∑ k, y k) i * X i l = ∑ s, A s l := by
    intro l
    simp only [A, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  -- quadratic part
  have hQ : ∑ l, (∑ i, (∑ k, y k) i * X i l) ^ 2 = ∑ s, ∑ t, c s t := by
    simp only [hxA, c, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s _
    rw [Finset.sum_comm]
  -- diagonal part
  have hDg : ∑ i, (∑ k, y k) i ^ 2 * g i = ∑ s, ∑ i, y s i ^ 2 * g i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_apply, (sum_sq_of_single (fun k => y k i) (hsingle i) univ).2, Finset.sum_mul]
  -- the splitting
  have hsplit : alptjD X (∑ k, y k) =
      ∑ s, (c s s - ∑ i, y s i ^ 2 * g i) + ∑ s, ∑ t, (if s = t then 0 else c s t) := by
    unfold alptjD
    rw [hQ]
    change _ - ∑ i, (∑ k, y k) i ^ 2 * g i = _
    rw [hDg, Finset.sum_sub_distrib]
    have : ∀ s, ∑ t, c s t = c s s + ∑ t, (if s = t then 0 else c s t) := by
      intro s
      rw [← Finset.add_sum_erase _ (c s) (Finset.mem_univ s),
        ← Finset.add_sum_erase _ (fun t => if s = t then 0 else c s t) (Finset.mem_univ s)]
      rw [if_pos rfl, zero_add,
        Finset.sum_congr rfl (fun t ht => if_neg (Finset.ne_of_mem_erase ht).symm)]
    rw [Finset.sum_congr rfl (fun s _ => this s), Finset.sum_add_distrib]
    ring
  -- cross terms
  have hc_symm : ∀ s t, c s t = c t s := fun s t => by
    simp only [c]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hcross : ∑ s, ∑ t, (if s = t then 0 else c s t) =
      2 * ∑ s, ∑ t, (if alptjG s t then c s t else 0) := by
    have hpt : ∀ s t : Fin (ℓ + 1), (if s = t then 0 else c s t) =
        (if alptjG s t then c s t else 0) + (if alptjG t s then c t s else 0) := by
      intro s t
      by_cases hst : s = t
      · subst hst; simp [alptjG]
      · have hv : s.val ≠ t.val := fun h => hst (Fin.ext h)
        rw [if_neg hst]
        unfold alptjG
        by_cases hs0 : s.val = 0
        · have ht0 : t.val ≠ 0 := by omega
          simp [hs0, ht0, hc_symm s t]
        · by_cases ht0 : t.val = 0
          · simp [hs0, ht0]
          · rcases lt_or_gt_of_ne hv with h | h
            · simp [hs0, ht0, h, not_lt.mpr h.le]
            · simp [hs0, ht0, h, not_lt.mpr h.le, hc_symm s t]
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun s t => if alptjG t s then c t s else 0)]
    ring
  have hV : ∀ s, ∑ t, (if alptjG s t then c s t else 0) =
      ∑ l, (∑ i ∈ E s, y s i * X i l) * (∑ j ∈ (E s)ᶜ, alptjV y s j * X j l) := by
    intro s
    have hAs : ∀ l, ∑ i ∈ E s, y s i * X i l = A s l := by
      intro l
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi; rw [hy s i hi, zero_mul]
    have hVs : ∀ l, ∑ j ∈ (E s)ᶜ, alptjV y s j * X j l =
        ∑ t ∈ univ.filter (alptjG s), A t l := by
      intro l
      have h1 : ∑ j ∈ (E s)ᶜ, alptjV y s j * X j l = ∑ j, alptjV y s j * X j l := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        simp only [Finset.mem_compl, not_not] at hj
        have : alptjV y s j = 0 := by
          simp only [alptjV, Finset.sum_apply]
          apply Finset.sum_eq_zero
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, alptjG] at ht
          have hts : t ≠ s := by
            rintro rfl; omega
          exact hy t j (Finset.disjoint_right.mp (hE hts) hj)
        rw [this, zero_mul]
      rw [h1]
      simp only [alptjV, Finset.sum_apply, Finset.sum_mul, A]
      exact Finset.sum_comm
    simp only [hAs, hVs, Finset.mul_sum, c]
    rw [Finset.sum_comm, ← Finset.sum_filter]
  rw [hsplit, hcross]
  have hd : ∀ s, |c s s - ∑ i, y s i ^ 2 * g i| ≤ 4 * t4 s := by
    intro s
    have := absDiag_le X (E s) (y s) (hy s) (t4 s) (h4 s)
    simpa [c, A, g, sq] using this
  have hx : ∀ s, |∑ t, (if alptjG s t then c s t else 0)| ≤ (if s.val = 0 then 0 else t5 s) := by
    intro s
    by_cases hs : s.val = 0
    · rw [if_pos hs]
      have : ∀ t, ¬ alptjG s t := fun t h => h.1 hs
      simp [this]
    · rw [if_neg hs, hV s]; exact h5 s hs
  calc _ ≤ |∑ s, (c s s - ∑ i, y s i ^ 2 * g i)| + |2 * ∑ s, ∑ t, (if alptjG s t then c s t else 0)| :=
        abs_add_le _ _
    _ ≤ ∑ s, 4 * t4 s + 2 * ∑ s, (if s.val = 0 then 0 else t5 s) := by
        gcongr
        · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => hd s)
        · rw [abs_mul, abs_two]
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => hx s)
    _ = _ := by simp [Finset.mul_sum]

end EllipsoidFitting.TighterWindow
