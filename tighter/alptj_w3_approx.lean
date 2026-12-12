import tighter.alptj_defs

/-!
# ALPTJ plan L7: the dyadic net `M(θ)` and the approximation step (W3)

ALPTJ, arXiv:0904.4723, proof of Theorem 5.1 (pp. 22–23 and 27–28), r = 1.

* `IsNetFor S E ε α`: `S` is an `ε`-net (Euclidean, `√∑(yᵢ-xᵢ)² ≤ ε`) of `B₂ ∩ αB∞ ∩ ℝ^E`, by
  points supported in `E`. W1's `alptj_exists_net` (with `α = 1`) produces such nets.
* `alptjM net m ℓ θ`: the set `M(θ)` of sums `∑_{k ≤ ℓ} x_k` over admissible tuples: disjoint
  `E_k` with `|E_k| ≤ a_k`, `x_k ∈ net (E_k) ε_k α_k`, `‖∑ x_k‖ ≤ 2`, where
  `a_0 = ⌊m/2^ℓ⌋`, `a_k = ⌊m/2^{k-1}⌋ - ⌊m/2^k⌋`, `ε_0 = θ/4`, `ε_k = θ 2^{-k}`, `α_0 = 1`,
  `α_k = √(2^{k+1}/m)`. (The paper writes `α_k = √(2^k/m)`; the floor `⌊m/2^k⌋` costs a factor 2.)
* `exists_dyadic_approx`: every `m`-sparse unit `z` has `x ∈ M(θ)` with `supp x ⊆ supp z`
  and `‖z - x‖² ≤ (2/5) θ²` (needs `2^ℓ ≤ m`).
* `absD_le_of_close`: `|D_z| ≤ |D_x| + 2θ(a² + c²)` for such a pair.
* `bm_le_of_net` (L7): `sup_{U_m} |D| ≤ sup_{M(θ)} |D| + 2θ(a² + c²)`. This is the paper's
  bound `B_m² ≤ sup_M |D_x| + 2θ(A_m² + C_m²)`. The plan's shorthand `(1-θ)^{-2}` is not what the
  paper proves for `D`.
-/

open Finset Real

namespace EllipsoidFitting.TighterWindow

variable {n N : ℕ}

/-- `D_z = ‖∑ zᵢXᵢ‖² - ∑ zᵢ²‖Xᵢ‖²` (the quantity bounded in `BmLe`). -/
def alptjD (X : Fin N → Fin n → ℝ) (z : Fin N → ℝ) : ℝ :=
  ∑ k, (∑ i, z i * X i k) ^ 2 - ∑ i, z i ^ 2 * ∑ k, X i k ^ 2

/-- `S` is an `ε`-net of `B₂ ∩ αB∞ ∩ ℝ^E` by points supported in `E`. -/
def IsNetFor (S : Set (Fin N → ℝ)) (E : Finset (Fin N)) (ε α : ℝ) : Prop :=
  ∀ y : Fin N → ℝ, (∀ i, i ∉ E → y i = 0) → ∑ i, y i ^ 2 ≤ 1 → (∀ i, |y i| ≤ α) →
    ∃ x ∈ S, (∀ i, i ∉ E → x i = 0) ∧ Real.sqrt (∑ i, (y i - x i) ^ 2) ≤ ε

/-- Level sizes `a_0 = ⌊m/2^ℓ⌋`, `a_k = ⌊m/2^{k-1}⌋ - ⌊m/2^k⌋`. -/
def alptjCard (m ℓ k : ℕ) : ℕ := if k = 0 then m / 2 ^ ℓ else m / 2 ^ (k - 1) - m / 2 ^ k

/-- Level net scales `ε_0 = θ/4`, `ε_k = θ 2^{-k}`. -/
noncomputable def alptjEps (θ : ℝ) (k : ℕ) : ℝ := if k = 0 then θ / 4 else θ * (2 : ℝ)⁻¹ ^ k

/-- Level sup-norm bounds `α_0 = 1`, `α_k = √(2^{k+1}/m)`. -/
noncomputable def alptjAlpha (m k : ℕ) : ℝ :=
  if k = 0 then 1 else Real.sqrt ((2 : ℝ) ^ (k + 1) / m)

/-- **The set `M(θ)`** of ALPTJ's proof of Theorem 5.1, for a net family `net E ε α`. -/
def alptjM (net : Finset (Fin N) → ℝ → ℝ → Set (Fin N → ℝ)) (m ℓ : ℕ) (θ : ℝ) :
    Set (Fin N → ℝ) :=
  {x | ∃ (E : Fin (ℓ + 1) → Finset (Fin N)) (y : Fin (ℓ + 1) → Fin N → ℝ),
    (Pairwise fun k k' => Disjoint (E k) (E k')) ∧
    (∀ k, (E k).card ≤ alptjCard m ℓ k) ∧
    (∀ k, y k ∈ net (E k) (alptjEps θ k) (alptjAlpha m k)) ∧
    (∀ k i, i ∉ E k → y k i = 0) ∧
    x = ∑ k, y k ∧ ∑ i, x i ^ 2 ≤ 4}

/-! ## Ranks -/

/-- `j` precedes `i`: larger modulus, ties broken by index. -/
abbrev alptjPrec (z : Fin N → ℝ) (j i : Fin N) : Prop := |z i| < |z j| ∨ (|z j| = |z i| ∧ j < i)

/-- Rank of `i` in the decreasing rearrangement of `|z|` (0-based). -/
noncomputable def alptjRank (z : Fin N → ℝ) (i : Fin N) : ℕ :=
  (univ.filter fun j => alptjPrec z j i).card

theorem alptjPrec_trans {z : Fin N → ℝ} {a b c : Fin N} (h1 : alptjPrec z a b)
    (h2 : alptjPrec z b c) : alptjPrec z a c := by
  unfold alptjPrec at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · left; linarith
  · left; linarith
  · left; linarith
  · right; exact ⟨h1.trans h2, h1'.trans h2'⟩

theorem alptjPrec_irrefl (z : Fin N → ℝ) (i : Fin N) : ¬ alptjPrec z i i := by
  unfold alptjPrec; rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

theorem alptjPrec_total (z : Fin N → ℝ) {i j : Fin N} (h : i ≠ j) :
    alptjPrec z i j ∨ alptjPrec z j i := by
  unfold alptjPrec
  rcases lt_trichotomy |z i| |z j| with h1 | h1 | h1
  · right; left; exact h1
  · rcases lt_or_gt_of_ne h with h2 | h2
    · left; right; exact ⟨h1, h2⟩
    · right; right; exact ⟨h1.symm, h2⟩
  · left; left; exact h1

theorem alptjRank_lt {z : Fin N → ℝ} {i j : Fin N} (h : alptjPrec z j i) :
    alptjRank z j < alptjRank z i := by
  unfold alptjRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨j, by simp [h], by simp [alptjPrec_irrefl]⟩
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact alptjPrec_trans ha h

theorem alptjRank_injective (z : Fin N → ℝ) : Function.Injective (alptjRank z) := by
  intro i j hij
  by_contra h
  rcases alptjPrec_total z h with h' | h'
  · exact absurd hij (alptjRank_lt h').ne
  · exact absurd hij (alptjRank_lt h').ne'

/-- Indices of nonzero coordinates have rank `< |supp z|`. -/
theorem alptjRank_lt_card {z : Fin N → ℝ} {i : Fin N} (hi : z i ≠ 0) :
    alptjRank z i < (univ.filter fun j => z j ≠ 0).card := by
  unfold alptjRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨i, by simp [hi], by simp [alptjPrec_irrefl]⟩
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have hpos : 0 < |z i| := abs_pos.mpr hi
    intro h0
    rcases ha with ha | ⟨ha, _⟩
    · rw [h0, abs_zero] at ha; linarith
    · rw [h0, abs_zero] at ha; linarith

/-- If `i` has rank `≥ s`, then `s zᵢ² ≤ ∑ z²`. -/
theorem rank_mul_sq_le (z : Fin N → ℝ) (i : Fin N) :
    (alptjRank z i : ℝ) * z i ^ 2 ≤ ∑ j, z j ^ 2 := by
  unfold alptjRank
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  calc ∑ _j ∈ univ.filter (fun j => alptjPrec z j i), z i ^ 2
      ≤ ∑ j ∈ univ.filter (fun j => alptjPrec z j i), z j ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have : |z i| ≤ |z j| := by rcases hj with h | ⟨h, _⟩ <;> [exact h.le; exact h.ge]
        rw [← sq_abs (z i), ← sq_abs (z j)]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
    _ ≤ ∑ j, z j ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun j _ _ => sq_nonneg _)


/-! ## Levels -/

theorem exists_div_pow_le (m r : ℕ) : ∃ k, m / 2 ^ k ≤ r :=
  ⟨m, by rw [Nat.div_eq_of_lt (Nat.lt_two_pow_self)]; exact Nat.zero_le _⟩

/-- Level of rank `r`: `0` if `r < ⌊m/2^ℓ⌋`, else the `k ∈ [1, ℓ]` with
`⌊m/2^k⌋ ≤ r < ⌊m/2^{k-1}⌋`. -/
noncomputable def alptjLvl (m ℓ r : ℕ) : ℕ :=
  if Nat.find (exists_div_pow_le m r) ≤ ℓ then Nat.find (exists_div_pow_le m r) else 0

theorem alptjLvl_le (m ℓ r : ℕ) : alptjLvl m ℓ r ≤ ℓ := by
  unfold alptjLvl; split_ifs with h <;> omega

theorem alptjLvl_zero {m ℓ r : ℕ} (hr : r < m) (h : alptjLvl m ℓ r = 0) : r < m / 2 ^ ℓ := by
  unfold alptjLvl at h
  split_ifs at h with h1
  · have := Nat.find_spec (exists_div_pow_le m r)
    rw [h, pow_zero, Nat.div_one] at this; omega
  · push Not at h1
    have := Nat.find_min (exists_div_pow_le m r) h1
    omega

theorem alptjLvl_pos {m ℓ r k : ℕ} (_hr : r < m) (h : alptjLvl m ℓ r = k) (hk : k ≠ 0) :
    m / 2 ^ k ≤ r ∧ r < m / 2 ^ (k - 1) := by
  unfold alptjLvl at h
  split_ifs at h with h1
  · subst h
    refine ⟨Nat.find_spec (exists_div_pow_le m r), ?_⟩
    have := Nat.find_min (exists_div_pow_le m r) (Nat.sub_lt (Nat.pos_of_ne_zero hk) one_pos)
    omega
  · exact absurd h.symm hk

/-- The blocks `E_k`. -/
noncomputable def alptjBlock (z : Fin N → ℝ) (m ℓ : ℕ) (k : Fin (ℓ + 1)) : Finset (Fin N) :=
  (univ.filter fun i => z i ≠ 0).filter fun i => alptjLvl m ℓ (alptjRank z i) = k.val

theorem mem_alptjBlock {z : Fin N → ℝ} {m ℓ : ℕ} {k : Fin (ℓ + 1)} {i : Fin N} :
    i ∈ alptjBlock z m ℓ k ↔ z i ≠ 0 ∧ alptjLvl m ℓ (alptjRank z i) = k.val := by
  simp [alptjBlock]

theorem alptjBlock_card {z : Fin N → ℝ} {m ℓ : ℕ} (hz : (univ.filter fun i => z i ≠ 0).card ≤ m)
    (k : Fin (ℓ + 1)) : (alptjBlock z m ℓ k).card ≤ alptjCard m ℓ k := by
  unfold alptjCard
  split_ifs with hk
  · calc (alptjBlock z m ℓ k).card ≤ (Finset.range (m / 2 ^ ℓ)).card := by
          apply Finset.card_le_card_of_injOn (alptjRank z)
          · intro i hi
            rw [Finset.mem_coe, mem_alptjBlock] at hi
            have hr := (alptjRank_lt_card hi.1).trans_le hz
            simpa using alptjLvl_zero hr (hi.2.trans hk)
          · exact (alptjRank_injective z).injOn
      _ = _ := Finset.card_range _
  · calc (alptjBlock z m ℓ k).card ≤ (Finset.Ico (m / 2 ^ k.val) (m / 2 ^ (k.val - 1))).card := by
          apply Finset.card_le_card_of_injOn (alptjRank z)
          · intro i hi
            rw [Finset.mem_coe, mem_alptjBlock] at hi
            have hr := (alptjRank_lt_card hi.1).trans_le hz
            have := alptjLvl_pos hr hi.2 hk
            simp only [Finset.coe_Ico, Set.mem_Ico]
            exact this
          · exact (alptjRank_injective z).injOn
      _ = _ := Nat.card_Ico _ _

theorem alptjBlock_disjoint (z : Fin N → ℝ) (m ℓ : ℕ) :
    Pairwise fun k k' : Fin (ℓ + 1) => Disjoint (alptjBlock z m ℓ k) (alptjBlock z m ℓ k') := by
  intro k k' hkk'
  rw [Finset.disjoint_left]
  intro i hi hi'
  rw [mem_alptjBlock] at hi hi'
  exact hkk' (Fin.ext (hi.2.symm.trans hi'.2))

/-- The block of `i`. -/
noncomputable def alptjBlk (z : Fin N → ℝ) (m ℓ : ℕ) (i : Fin N) : Fin (ℓ + 1) :=
  ⟨alptjLvl m ℓ (alptjRank z i), Nat.lt_succ_of_le (alptjLvl_le _ _ _)⟩

theorem mem_alptjBlock_blk {z : Fin N → ℝ} {m ℓ : ℕ} {i : Fin N} (hi : z i ≠ 0) :
    i ∈ alptjBlock z m ℓ (alptjBlk z m ℓ i) := by
  rw [mem_alptjBlock]; exact ⟨hi, rfl⟩

/-- Sup-norm bound on the blocks `k ≥ 1`: `zᵢ² ≤ 2^{k+1}/m`. -/
theorem sq_le_of_mem_alptjBlock {z : Fin N → ℝ} {m ℓ : ℕ} (hℓ : 2 ^ ℓ ≤ m)
    (hz : (univ.filter fun i => z i ≠ 0).card ≤ m) (hz1 : ∑ i, z i ^ 2 = 1)
    {k : Fin (ℓ + 1)} (hk : k.val ≠ 0) {i : Fin N} (hi : i ∈ alptjBlock z m ℓ k) :
    z i ^ 2 ≤ (2 : ℝ) ^ (k.val + 1) / m := by
  rw [mem_alptjBlock] at hi
  have hr := (alptjRank_lt_card hi.1).trans_le hz
  have h1 := (alptjLvl_pos hr hi.2 hk).1
  set s := m / 2 ^ k.val with hs
  have hkℓ : 2 ^ k.val ≤ m := (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.mp k.2)).trans hℓ
  have hs1 : 1 ≤ s := (Nat.one_le_div_iff (by positivity)).mpr hkℓ
  have hms : m < s * 2 ^ k.val + 2 ^ k.val := Nat.lt_div_mul_add (by positivity)
  have hms' : (m : ℝ) ≤ s * 2 ^ (k.val + 1) := by
    have : m ≤ s * 2 ^ (k.val + 1) := by rw [pow_succ]; nlinarith
    exact_mod_cast this
  have hrank := rank_mul_sq_le z i
  rw [hz1] at hrank
  have hsr : (s : ℝ) ≤ alptjRank z i := by exact_mod_cast h1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero (by omega) : 0 < m)
  rw [le_div_iff₀ hm0]
  have hzz : (s : ℝ) * z i ^ 2 ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hsr (sq_nonneg _)) hrank
  have h2 : (0 : ℝ) ≤ 2 ^ (k.val + 1) := by positivity
  nlinarith [sq_nonneg (z i)]

theorem sum_alptjEps_sq (θ : ℝ) (ℓ : ℕ) :
    ∑ k : Fin (ℓ + 1), alptjEps θ k ^ 2 ≤ 2 / 5 * θ ^ 2 := by
  rw [Fin.sum_univ_succ]
  simp only [alptjEps, Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero, ite_false]
  have hg : ∀ L : ℕ, ∑ j ∈ Finset.range L, (4 : ℝ)⁻¹ ^ (j + 1) = (1 - (4 : ℝ)⁻¹ ^ L) / 3 := by
    intro L
    induction L with
    | zero => simp
    | succ L ih => rw [Finset.sum_range_succ, ih]; ring
  have : ∑ j : Fin ℓ, (θ * (2 : ℝ)⁻¹ ^ (j.val + 1)) ^ 2 = θ ^ 2 * ((1 - (4 : ℝ)⁻¹ ^ ℓ) / 3) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (θ * (2 : ℝ)⁻¹ ^ (j + 1)) ^ 2) ℓ, ← hg,
      Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [mul_pow, ← pow_mul, mul_comm (j + 1) 2, pow_mul]; norm_num
  rw [this]
  have : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ ℓ := by positivity
  nlinarith [sq_nonneg θ]

/-! ## The approximation -/

/-- **Dyadic approximation** (ALPTJ, proof of Thm 5.1, p. 27): every `m`-sparse unit `z` is within
`√(2/5) θ` of a point of `M(θ)` supported in `supp z`. -/
theorem exists_dyadic_approx (net : Finset (Fin N) → ℝ → ℝ → Set (Fin N → ℝ))
    (hnet : ∀ E ε α, 0 < ε → ε ≤ 1 → IsNetFor (net E ε α) E ε α)
    {m ℓ : ℕ} (hℓ : 2 ^ ℓ ≤ m) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (z : Fin N → ℝ)
    (hz : (univ.filter fun i => z i ≠ 0).card ≤ m) (hz1 : ∑ i, z i ^ 2 = 1) :
    ∃ x ∈ alptjM net m ℓ θ, (∀ i, z i = 0 → x i = 0) ∧ ∑ i, (z i - x i) ^ 2 ≤ 2 / 5 * θ ^ 2 := by
  classical
  set E := alptjBlock z m ℓ
  let P : Fin (ℓ + 1) → Fin N → ℝ := fun k i => if i ∈ E k then z i else 0
  have hεpos : ∀ k : Fin (ℓ + 1), 0 < alptjEps θ k := by
    intro k; unfold alptjEps; split_ifs <;> positivity
  have hε1 : ∀ k : Fin (ℓ + 1), alptjEps θ k ≤ 1 := by
    intro k; unfold alptjEps; split_ifs
    · linarith
    · have : (2 : ℝ)⁻¹ ^ k.val ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
  have hzi : ∀ i, z i ^ 2 ≤ 1 := fun i => by
    rw [← hz1]
    exact Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have happ : ∀ k, ∃ y ∈ net (E k) (alptjEps θ k) (alptjAlpha m k),
      (∀ i, i ∉ E k → y i = 0) ∧ Real.sqrt (∑ i, (P k i - y i) ^ 2) ≤ alptjEps θ k := by
    intro k
    apply hnet _ _ _ (hεpos k) (hε1 k)
    · intro i hi; simp [P, hi]
    · rw [← hz1]; apply Finset.sum_le_sum; intro i _
      simp only [P]; split_ifs
      · exact le_rfl
      · simp [sq_nonneg]
    · intro i
      simp only [P]
      split_ifs with hi
      · unfold alptjAlpha
        split_ifs with hk
        · rw [← sq_le_one_iff_abs_le_one]; exact hzi i
        · exact Real.abs_le_sqrt (sq_le_of_mem_alptjBlock hℓ hz hz1 hk hi)
      · simp only [abs_zero]
        unfold alptjAlpha; split_ifs <;> positivity
  choose y hyM hysupp hyd using happ
  set x := ∑ k, y k with hx
  -- coordinatewise description
  have hxi : ∀ i, x i = y (alptjBlk z m ℓ i) i := by
    intro i
    rw [hx, Finset.sum_apply, Finset.sum_eq_single (alptjBlk z m ℓ i)]
    · intro k _ hk
      apply hysupp
      intro hik
      exact hk (Fin.ext ((mem_alptjBlock.mp hik).2.symm))
    · simp
  have hzx : ∀ i, z i - x i = P (alptjBlk z m ℓ i) i - y (alptjBlk z m ℓ i) i := by
    intro i
    rw [hxi]
    by_cases h0 : z i = 0
    · have : i ∉ E (alptjBlk z m ℓ i) := fun h => (mem_alptjBlock.mp h).1 h0
      simp [P, this, h0]
    · simp [P, mem_alptjBlock_blk (ℓ := ℓ) (m := m) h0, E]
  have hd : ∑ i, (z i - x i) ^ 2 ≤ 2 / 5 * θ ^ 2 := by
    calc ∑ i, (z i - x i) ^ 2 ≤ ∑ i, ∑ k, (P k i - y k i) ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          rw [hzx]
          exact Finset.single_le_sum (f := fun k => (P k i - y k i) ^ 2)
            (fun k _ => sq_nonneg _) (Finset.mem_univ _)
      _ = ∑ k, ∑ i, (P k i - y k i) ^ 2 := Finset.sum_comm
      _ ≤ ∑ k : Fin (ℓ + 1), alptjEps θ k ^ 2 := by
          apply Finset.sum_le_sum; intro k _
          have h := hyd k
          have h0 : 0 ≤ ∑ i, (P k i - y k i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have := Real.sq_sqrt h0
          have hs := Real.sqrt_nonneg (∑ i, (P k i - y k i) ^ 2)
          nlinarith
      _ ≤ 2 / 5 * θ ^ 2 := sum_alptjEps_sq θ ℓ
  have hsupp : ∀ i, z i = 0 → x i = 0 := by
    intro i h0
    rw [hxi]; apply hysupp
    intro h; exact (mem_alptjBlock.mp h).1 h0
  refine ⟨x, ⟨E, y, alptjBlock_disjoint z m ℓ, alptjBlock_card hz, hyM, hysupp, rfl, ?_⟩, hsupp, hd⟩
  calc ∑ i, x i ^ 2 ≤ ∑ i, (2 * z i ^ 2 + 2 * (z i - x i) ^ 2) := by
        apply Finset.sum_le_sum; intro i _; nlinarith [sq_nonneg (2 * z i - x i)]
    _ = 2 * ∑ i, z i ^ 2 + 2 * ∑ i, (z i - x i) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 4 := by rw [hz1]; nlinarith


/-! ## The perturbation step -/

/-- `‖∑ uᵢXᵢ‖² ≤ a² ‖u‖²` for `m`-sparse `u`. -/
theorem sparse_sq_le {X : Fin N → Fin n → ℝ} {m : ℕ} {a : ℝ} (hA : AmLe X m a) {u : Fin N → ℝ}
    (hu : (univ.filter fun i => u i ≠ 0).card ≤ m) :
    ∑ k, (∑ i, u i * X i k) ^ 2 ≤ a ^ 2 * ∑ i, u i ^ 2 := by
  set s := ∑ i, u i ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hs0 with h0 | hpos
  · have hu0 : ∀ i, u i = 0 := fun i =>
      pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0.symm i (Finset.mem_univ i))
    have : ∑ k, (∑ i, u i * X i k) ^ 2 = 0 := by simp [hu0]
    rw [this]; positivity
  set r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = s := Real.sq_sqrt hs0
  set v : Fin N → ℝ := fun i => u i / r
  have hv : (univ.filter fun i => v i ≠ 0) = univ.filter fun i => u i ≠ 0 := by
    ext i; simp [v, hr.ne']
  have hv1 : ∑ i, v i ^ 2 = 1 := by
    simp only [v, div_pow, ← Finset.sum_div, ← hs, hr2]; exact div_self hpos.ne'
  have h1 := hA v (hv ▸ hu) hv1
  have h2 : ∑ k, (∑ i, v i * X i k) ^ 2 ≤ a ^ 2 := by
    have h0 : 0 ≤ ∑ k, (∑ i, v i * X i k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have := Real.sq_sqrt h0
    have hq := Real.sqrt_nonneg (∑ k, (∑ i, v i * X i k) ^ 2)
    nlinarith
  have h3 : ∀ k, ∑ i, u i * X i k = r * ∑ i, v i * X i k := by
    intro k; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    simp only [v]; field_simp
  calc ∑ k, (∑ i, u i * X i k) ^ 2 = r ^ 2 * ∑ k, (∑ i, v i * X i k) ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rw [h3]; ring
    _ ≤ r ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = a ^ 2 * s := by rw [hr2]; ring

/-- Weighted Cauchy–Schwarz. -/
theorem sum_mul_mul_sq_le {ι : Type*} (s : Finset ι) (f g w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ s, f i * g i * w i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2 * w i) * ∑ i ∈ s, g i ^ 2 * w i := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => f i * Real.sqrt (w i))
    (fun i => g i * Real.sqrt (w i))
  have e : ∀ i, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw i)
  have e2 : ∀ i, Real.sqrt (w i) * Real.sqrt (w i) = w i := fun i => Real.mul_self_sqrt (hw i)
  simp only [mul_pow, e] at h
  have e3 : ∀ i, f i * Real.sqrt (w i) * (g i * Real.sqrt (w i)) = f i * g i * w i := by
    intro i; linear_combination (f i * g i) * e2 i
  simp only [e3] at h
  exact h

/-- **Perturbation** (ALPTJ p. 28): `|D_z| ≤ |D_x| + 2θ(a² + c²)` when `‖z - x‖² ≤ (2/5)θ²`. -/
theorem absD_le_of_close {X : Fin N → Fin n → ℝ} {m : ℕ} {a c θ : ℝ} (hA : AmLe X m a)
    (hC : ∀ i, ∑ k, X i k ^ 2 ≤ c ^ 2) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {z x : Fin N → ℝ}
    (hz : (univ.filter fun i => z i ≠ 0).card ≤ m) (hz1 : ∑ i, z i ^ 2 = 1)
    (hxz : ∀ i, z i = 0 → x i = 0) (hd : ∑ i, (z i - x i) ^ 2 ≤ 2 / 5 * θ ^ 2) :
    |alptjD X z| ≤ |alptjD X x| + 2 * θ * (a ^ 2 + c ^ 2) := by
  set w : Fin N → ℝ := fun i => z i - x i
  set g : Fin N → ℝ := fun i => ∑ k, X i k ^ 2
  have hg0 : ∀ i, 0 ≤ g i := fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw : (univ.filter fun i => w i ≠ 0).card ≤ m := by
    refine le_trans (Finset.card_le_card ?_) hz
    intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
    intro h h0; exact h (by rw [h0, hxz i h0, sub_zero])
  set Az : Fin n → ℝ := fun k => ∑ i, z i * X i k
  set Aw : Fin n → ℝ := fun k => ∑ i, w i * X i k
  have hAx : ∀ k, ∑ i, x i * X i k = Az k - Aw k := by
    intro k; simp only [Az, Aw, w, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  set ρ2 := ∑ i, w i ^ 2
  have hρ0 : 0 ≤ ρ2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set ρ := Real.sqrt ρ2
  have hρ : ρ ^ 2 = ρ2 := Real.sq_sqrt hρ0
  have hρnn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hAz : ∑ k, Az k ^ 2 ≤ a ^ 2 := by
    have := sparse_sq_le hA hz; rw [hz1, mul_one] at this; exact this
  have hAw : ∑ k, Aw k ^ 2 ≤ a ^ 2 * ρ2 := sparse_sq_le hA hw
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  -- decomposition
  have hdiff : alptjD X z - alptjD X x =
      (2 * ∑ k, Az k * Aw k - ∑ k, Aw k ^ 2) -
        (2 * ∑ i, z i * w i * g i - ∑ i, w i ^ 2 * g i) := by
    have hDz : alptjD X z = ∑ k, Az k ^ 2 - ∑ i, z i ^ 2 * g i := rfl
    have hDx : alptjD X x = ∑ k, (Az k - Aw k) ^ 2 - ∑ i, (z i - w i) ^ 2 * g i := by
      unfold alptjD; simp only [hAx]; congr 1
      apply Finset.sum_congr rfl; intro i _; simp only [w, g, sub_sub_cancel]
    calc alptjD X z - alptjD X x
        = (∑ k, Az k ^ 2 - ∑ k, (Az k - Aw k) ^ 2) -
            (∑ i, z i ^ 2 * g i - ∑ i, (z i - w i) ^ 2 * g i) := by rw [hDz, hDx]; ring
      _ = ∑ k, (Az k ^ 2 - (Az k - Aw k) ^ 2) - ∑ i, (z i ^ 2 * g i - (z i - w i) ^ 2 * g i) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      _ = ∑ k, (2 * (Az k * Aw k) - Aw k ^ 2) - ∑ i, (2 * (z i * w i * g i) - w i ^ 2 * g i) := by
          congr 1
          · exact Finset.sum_congr rfl fun k _ => by ring
          · exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  -- Cauchy–Schwarz bounds
  have hcs1 : |∑ k, Az k * Aw k| ≤ a ^ 2 * ρ := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ Az Aw
    have h' : (∑ k, Az k * Aw k) ^ 2 ≤ (a ^ 2 * ρ) ^ 2 := by
      calc _ ≤ _ := h
        _ ≤ a ^ 2 * (a ^ 2 * ρ2) := mul_le_mul hAz hAw (Finset.sum_nonneg fun _ _ => sq_nonneg _) ha2
        _ = (a ^ 2 * ρ) ^ 2 := by rw [mul_pow, hρ]; ring
    exact abs_le_of_sq_le_sq' h' (by positivity) |> abs_le.mpr
  have hzg : ∑ i, z i ^ 2 * g i ≤ c ^ 2 := by
    calc ∑ i, z i ^ 2 * g i ≤ ∑ i, z i ^ 2 * c ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hC i) (sq_nonneg _)
      _ = c ^ 2 := by rw [← Finset.sum_mul, hz1, one_mul]
  have hwg : ∑ i, w i ^ 2 * g i ≤ c ^ 2 * ρ2 := by
    calc ∑ i, w i ^ 2 * g i ≤ ∑ i, w i ^ 2 * c ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hC i) (sq_nonneg _)
      _ = c ^ 2 * ρ2 := by rw [← Finset.sum_mul, mul_comm]
  have hwg0 : 0 ≤ ∑ i, w i ^ 2 * g i := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hg0 i)
  have hcs2 : |∑ i, z i * w i * g i| ≤ c ^ 2 * ρ := by
    have h := sum_mul_mul_sq_le Finset.univ z w g hg0
    have h' : (∑ i, z i * w i * g i) ^ 2 ≤ (c ^ 2 * ρ) ^ 2 := by
      calc _ ≤ _ := h
        _ ≤ c ^ 2 * (c ^ 2 * ρ2) := mul_le_mul hzg hwg hwg0 hc2
        _ = (c ^ 2 * ρ) ^ 2 := by rw [mul_pow, hρ]; ring
    exact abs_le_of_sq_le_sq' h' (by positivity) |> abs_le.mpr
  have hAw0 : 0 ≤ ∑ k, Aw k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hρθ : ρ ≤ 2 / 3 * θ := by nlinarith
  have key : |alptjD X z - alptjD X x| ≤ (a ^ 2 + c ^ 2) * (2 * ρ + ρ ^ 2) := by
    rw [hdiff]
    have := abs_le.mp hcs1; have := abs_le.mp hcs2
    rw [abs_le]; constructor <;> nlinarith
  have hfin : (a ^ 2 + c ^ 2) * (2 * ρ + ρ ^ 2) ≤ 2 * θ * (a ^ 2 + c ^ 2) := by
    have : 2 * ρ + ρ ^ 2 ≤ 2 * θ := by nlinarith
    nlinarith
  have := abs_sub_abs_le_abs_sub (alptjD X z) (alptjD X x)
  linarith

/-- **L7** (ALPTJ, proof of Thm 5.1, p. 28): if `|D_x| ≤ S` on `M(θ)`, then for every
`m`-sparse unit `z`, `|D_z| ≤ S + 2θ(a² + c²)`, where `a` bounds `A_m` and `c²` bounds `‖Xᵢ‖²`. -/
theorem absD_le_of_net (net : Finset (Fin N) → ℝ → ℝ → Set (Fin N → ℝ))
    (hnet : ∀ E ε α, 0 < ε → ε ≤ 1 → IsNetFor (net E ε α) E ε α)
    {X : Fin N → Fin n → ℝ} {m ℓ : ℕ} (hℓ : 2 ^ ℓ ≤ m) {θ a c S : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hA : AmLe X m a) (hC : ∀ i, ∑ k, X i k ^ 2 ≤ c ^ 2)
    (hM : ∀ x ∈ alptjM net m ℓ θ, |alptjD X x| ≤ S) (z : Fin N → ℝ)
    (hz : (univ.filter fun i => z i ≠ 0).card ≤ m) (hz1 : ∑ i, z i ^ 2 = 1) :
    |alptjD X z| ≤ S + 2 * θ * (a ^ 2 + c ^ 2) := by
  obtain ⟨x, hxM, hxz, hd⟩ := exists_dyadic_approx net hnet hℓ hθ hθ1 z hz hz1
  have := absD_le_of_close hA hC hθ.le hθ1 hz hz1 hxz hd
  linarith [hM x hxM]

/-- **L7, `BmLe` form**: `B_m² ≤ sup_{M(θ)} |D| + 2θ(a² + c²)`. -/
theorem bm_le_of_net (net : Finset (Fin N) → ℝ → ℝ → Set (Fin N → ℝ))
    (hnet : ∀ E ε α, 0 < ε → ε ≤ 1 → IsNetFor (net E ε α) E ε α)
    {X : Fin N → Fin n → ℝ} {m ℓ : ℕ} (hℓ : 2 ^ ℓ ≤ m) {θ a c S : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hS : 0 ≤ S) (hA : AmLe X m a) (hC : ∀ i, ∑ k, X i k ^ 2 ≤ c ^ 2)
    (hM : ∀ x ∈ alptjM net m ℓ θ, |alptjD X x| ≤ S) :
    BmLe X m (Real.sqrt (S + 2 * θ * (a ^ 2 + c ^ 2))) := by
  intro z hz hz1
  rw [Real.sq_sqrt (by positivity)]
  exact absD_le_of_net net hnet hℓ hθ hθ1 hA hC hM z hz hz1

end EllipsoidFitting.TighterWindow
