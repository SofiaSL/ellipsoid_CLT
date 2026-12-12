import tighter.alptj_w3_boot
import tighter.alptj_w3_decomp
import tighter.alptj_w3_levels
import tighter.alptj_w2_cross

/-!
# ALPTJ (5.2), r = 1: `ALPTJNetExists → ALPTJ52` (W3, plan item L8)

ALPTJ, arXiv:0904.4723, proof of Theorem 5.1, pp. 22–28. The assembly is:
* nets `w3Net` (from `ALPTJNetExists`) build `M(θ)`. Their sign-closures `w3NetF` (mesh `ε/2`,
  `≤ (3/(ε/2))^{|E|}` points) make W2's one-sided Lemmas 5.2/5.3 two-sided;
* `w3B k ⊇ {v^{(k)}}` is the finite partner set `M_k(θ)` of the paper, with
  `|w3B k| ≤ exp(7 R_k)` (`w3B_card`);
* on the complement of the bad events of `alptj_lemma52` (one per level `k ≤ ℓ`, `L = 24 K R_k`,
  `R_0 := R_ℓ`) and `alptj_lemma53` (one per level `1 ≤ k ≤ ℓ`), `absD_le_split` gives
  `|D_x| ≤ γ a` on `M(θ)`. Then `bm_of_net_event` (L7 + bootstrap) gives the `BmLe` bound;
* the union bound gives `(1 + 2ℓ) exp(-2K R_ℓ)`.
-/

open MeasureTheory ProbabilityTheory Finset Real

namespace EllipsoidFitting.TighterWindow

variable {n N : ℕ}

/-! ## Nets and their sign-closures -/

/-- The chosen nets `N(E, ε, α)`. -/
noncomputable def w3Net (hN : ALPTJNetExists) (E : Finset (Fin N)) (ε α : ℝ) :
    Finset (Fin N → ℝ) :=
  if h : 0 < ε ∧ ε ≤ 1 ∧ 0 < α then Classical.choose (hN N E ε α h.1 h.2.1 h.2.2) else {0}

theorem w3Net_spec (hN : ALPTJNetExists) {E : Finset (Fin N)} {ε α : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hα : 0 < α) :
    (∀ u ∈ w3Net hN E ε α, (∀ i, i ∉ E → u i = 0) ∧ ∑ i, u i ^ 2 ≤ 1 ∧ ∀ i, |u i| ≤ α) ∧
      ((w3Net hN E ε α).card : ℝ) ≤ (3 / ε) ^ E.card ∧
      ∀ y : Fin N → ℝ, (∀ i, i ∉ E → y i = 0) → ∑ i, y i ^ 2 ≤ 1 → (∀ i, |y i| ≤ α) →
        ∃ u ∈ w3Net hN E ε α, Real.sqrt (∑ i, (y i - u i) ^ 2) ≤ ε := by
  unfold w3Net; rw [dif_pos ⟨hε, hε1, hα⟩]; exact Classical.choose_spec (hN N E ε α hε hε1 hα)

theorem w3Net_isNetFor (hN : ALPTJNetExists) (E : Finset (Fin N)) (ε α : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1) : IsNetFor (↑(w3Net hN E ε α) : Set (Fin N → ℝ)) E ε α := by
  by_cases hα : 0 < α
  · obtain ⟨h1, _, h3⟩ := w3Net_spec hN (E := E) hε hε1 hα
    intro y hy hy1 hya
    obtain ⟨u, hu, hd⟩ := h3 y hy hy1 hya
    exact ⟨u, hu, (h1 u hu).1, hd⟩
  · intro y _ _ hya
    have hy0 : ∀ i, y i = 0 := fun i => by
      have := hya i; have := abs_nonneg (y i); exact abs_eq_zero.mp (by linarith)
    refine ⟨0, ?_, fun _ _ => rfl, ?_⟩
    · unfold w3Net; rw [dif_neg (fun h => hα h.2.2)]; simp
    · simp [hy0, hε.le]

/-- Sign flip on `S`. -/
def w3Flip (S : Finset (Fin N)) (u : Fin N → ℝ) : Fin N → ℝ := fun i => if i ∈ S then -u i else u i

theorem w3Flip_empty (u : Fin N → ℝ) : w3Flip ∅ u = u := by funext i; simp [w3Flip]

theorem w3Flip_sum_in (S : Finset (Fin N)) (u : Fin N → ℝ) {A : Finset (Fin N)} (hA : A ⊆ S)
    (f : Fin N → ℝ) : ∑ i ∈ A, w3Flip S u i * f i = -∑ i ∈ A, u i * f i := by
  rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i hi
  simp [w3Flip, hA hi]

theorem w3Flip_sum_out (S : Finset (Fin N)) (u : Fin N → ℝ) {A : Finset (Fin N)}
    (hA : Disjoint A S) (f : Fin N → ℝ) : ∑ i ∈ A, w3Flip S u i * f i = ∑ i ∈ A, u i * f i := by
  apply Finset.sum_congr rfl; intro i hi
  simp [w3Flip, Finset.disjoint_left.mp hA hi]

/-- Sign-closed nets. -/
noncomputable def w3NetF (hN : ALPTJNetExists) (E : Finset (Fin N)) (ε α : ℝ) :
    Finset (Fin N → ℝ) :=
  ((w3Net hN E ε α) ×ˢ E.powerset).image (fun p => w3Flip p.2 p.1)

theorem w3NetF_card (hN : ALPTJNetExists) (E : Finset (Fin N)) {ε α : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hα : 0 < α) : ((w3NetF hN E ε α).card : ℝ) ≤ (3 / (ε / 2)) ^ E.card := by
  have h1 : (w3NetF hN E ε α).card ≤ (w3Net hN E ε α).card * 2 ^ E.card := by
    unfold w3NetF
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_powerset]
  have h2 := (w3Net_spec hN (E := E) hε hε1 hα).2.1
  calc ((w3NetF hN E ε α).card : ℝ) ≤ (w3Net hN E ε α).card * 2 ^ E.card := by exact_mod_cast h1
    _ ≤ (3 / ε) ^ E.card * 2 ^ E.card := by gcongr
    _ = (3 / (ε / 2)) ^ E.card := by rw [← mul_pow]; congr 1; field_simp

theorem w3NetF_mem (hN : ALPTJNetExists) (E : Finset (Fin N)) {ε α : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hα : 0 < α) : ∀ z ∈ w3NetF hN E ε α,
      (∀ i, i ∉ E → z i = 0) ∧ ∑ i, z i ^ 2 ≤ 1 ∧ ∀ i, |z i| ≤ α := by
  intro z hz
  simp only [w3NetF, Finset.mem_image, Finset.mem_product] at hz
  obtain ⟨⟨u, S⟩, ⟨hu, _⟩, rfl⟩ := hz
  obtain ⟨h1, h2, h3⟩ := (w3Net_spec hN (E := E) hε hε1 hα).1 u hu
  refine ⟨fun i hi => by simp [w3Flip, h1 i hi], ?_, fun i => ?_⟩
  · refine le_trans (le_of_eq ?_) h2
    apply Finset.sum_congr rfl; intro i _; simp only [w3Flip]; split_ifs <;> ring
  · simp only [w3Flip]; split_ifs <;> simp [abs_neg, h3 i]

theorem w3NetF_flip (hN : ALPTJNetExists) {E : Finset (Fin N)} {ε α : ℝ} {u : Fin N → ℝ}
    (hu : u ∈ w3Net hN E ε α) {S : Finset (Fin N)} (hS : S ⊆ E) :
    w3Flip S u ∈ w3NetF hN E ε α :=
  Finset.mem_image.mpr ⟨(u, S), Finset.mem_product.mpr ⟨hu, Finset.mem_powerset.mpr hS⟩, rfl⟩

theorem w3NetF_self (hN : ALPTJNetExists) {E : Finset (Fin N)} {ε α : ℝ} {u : Fin N → ℝ}
    (hu : u ∈ w3Net hN E ε α) : u ∈ w3NetF hN E ε α := by
  have := w3NetF_flip hN hu (Finset.empty_subset E); rwa [w3Flip_empty] at this

/-! ## Level parameters -/

theorem alptjEps_pos {θ : ℝ} (hθ : 0 < θ) (k : ℕ) : 0 < alptjEps θ k := by
  unfold alptjEps; split_ifs <;> positivity

theorem alptjEps_le_one {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (k : ℕ) : alptjEps θ k ≤ 1 := by
  unfold alptjEps; split_ifs
  · linarith
  · have : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith

theorem alptjAlpha_pos {m : ℕ} (hm : 1 ≤ m) (k : ℕ) : 0 < alptjAlpha m k := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  unfold alptjAlpha; split_ifs
  · norm_num
  · exact Real.sqrt_pos.mpr (by positivity)

/-- `L_k = 24 K R_k` (`R_0 := R_ℓ`). -/
noncomputable def w3L (m N ℓ : ℕ) (θ K : ℝ) (k : ℕ) : ℝ :=
  24 * K * alptjR m N θ (if k = 0 then ℓ else k)

/-! ## The partner sets `M_k(θ)` -/

/-- Admissible `(E_t, x_t)` at level `t`. -/
noncomputable def w3Pool (hN : ALPTJNetExists) (m ℓ : ℕ) (θ : ℝ) (t : Fin (ℓ + 1)) :
    Finset (Finset (Fin N) × (Fin N → ℝ)) :=
  (univ.filter (fun E : Finset (Fin N) => E.card ≤ alptjCard m ℓ t)).biUnion
    (fun E => (w3Net hN E (alptjEps θ t) (alptjAlpha m t)).image (fun u => (E, u)))

/-- The partner set `M_k(θ)`: sums over `t ∈ G_k` of admissible level vectors, `m`-sparse, norm `≤ 2`. -/
noncomputable def w3B (hN : ALPTJNetExists) (m ℓ : ℕ) (θ : ℝ) (k : Fin (ℓ + 1)) :
    Finset (Fin N → ℝ) :=
  ((Fintype.piFinset (fun t : Fin (ℓ + 1) =>
      if alptjG k t then w3Pool hN m ℓ θ t else {((∅ : Finset (Fin N)), (0 : Fin N → ℝ))})).image
    (fun T => ∑ t, (T t).2)).filter
    (fun v => (univ.filter fun i => v i ≠ 0).card ≤ m ∧ ∑ i, v i ^ 2 ≤ 2 ^ 2)

theorem w3B_mem (hN : ALPTJNetExists) {m ℓ : ℕ} {θ : ℝ} (E : Fin (ℓ + 1) → Finset (Fin N))
    (y : Fin (ℓ + 1) → Fin N → ℝ) (hE : Pairwise fun k k' => Disjoint (E k) (E k'))
    (hcard : ∀ k, (E k).card ≤ alptjCard m ℓ k)
    (hyM : ∀ k, y k ∈ w3Net hN (E k) (alptjEps θ k) (alptjAlpha m k))
    (hy : ∀ k i, i ∉ E k → y k i = 0) (hx : ∑ i, (∑ k, y k) i ^ 2 ≤ 4) (k : Fin (ℓ + 1)) :
    alptjV y k ∈ w3B hN m ℓ θ k := by
  classical
  have hsingle : ∀ i, ∀ t t', t ≠ t' → y t i = 0 ∨ y t' i = 0 := by
    intro i t t' htt'
    by_cases hi : i ∈ E t
    · right; exact hy t' i (Finset.disjoint_left.mp (hE htt') hi)
    · left; exact hy t i hi
  rw [w3B, Finset.mem_filter]
  refine ⟨Finset.mem_image.mpr ⟨fun t => if alptjG k t then (E t, y t) else (∅, 0), ?_, ?_⟩, ?_, ?_⟩
  · rw [Fintype.mem_piFinset]; intro t
    by_cases h : alptjG k t
    · simp only [h, if_true, w3Pool, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image]
      exact ⟨E t, hcard t, y t, hyM t, rfl⟩
    · simp [h]
  · simp only [alptjV]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro t _
    split_ifs <;> rfl
  · have hsub : univ.filter (fun i => alptjV y k i ≠ 0) ⊆ univ.biUnion E := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      by_contra hno
      push Not at hno
      apply hi
      simp only [alptjV, Finset.sum_apply]
      exact Finset.sum_eq_zero fun t _ => hy t i (hno t)
    calc (univ.filter fun i => alptjV y k i ≠ 0).card ≤ (univ.biUnion E).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ t, (E t).card := Finset.card_biUnion_le
      _ ≤ ∑ t : Fin (ℓ + 1), alptjCard m ℓ t := Finset.sum_le_sum fun t _ => hcard t
      _ = m := sum_alptjCard m ℓ
  · calc ∑ i, alptjV y k i ^ 2 ≤ ∑ i, (∑ t, y t) i ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          simp only [alptjV, Finset.sum_apply]
          exact (sum_sq_of_single (fun t => y t i) (hsingle i) _).1
      _ ≤ 2 ^ 2 := by norm_num; simpa [Finset.sum_apply] using hx

section card

variable {m ℓ : ℕ} {θ : ℝ} (hN : ALPTJNetExists) (hm : 1 ≤ m) (hmN : m ≤ N) (hℓ : 2 ^ ℓ ≤ m)
  (hθ : 0 < θ) (hθ4 : θ < 1 / 4)
include hm hmN hℓ hθ hθ4

theorem w3Pool_card (t : Fin (ℓ + 1)) :
    ((w3Pool (N := N) hN m ℓ θ t).card : ℝ) ≤
      Real.exp (if t.val = 0 then alptjR m N θ ℓ else 2 * alptjR m N θ t) := by
  have hε := alptjEps_pos hθ t.val
  have hε1 := alptjEps_le_one hθ (by linarith) t.val
  have hα := alptjAlpha_pos hm t.val
  have hs := alptjCard_pos hℓ (k := t.val) (Nat.lt_succ_iff.mp t.2)
  have hsN : alptjCard m ℓ t ≤ N := alptjCard_le.trans hmN
  have hx : (1 : ℝ) ≤ 3 / alptjEps θ t := by rw [le_div_iff₀ hε]; linarith
  have h1 : ((w3Pool (N := N) hN m ℓ θ t).card : ℝ) ≤
      ∑ E ∈ (univ : Finset (Finset (Fin N))).filter (fun E => E.card ≤ alptjCard m ℓ t),
        (3 / alptjEps θ t) ^ E.card := by
    have : (w3Pool (N := N) hN m ℓ θ t).card ≤
        ∑ E ∈ (univ : Finset (Finset (Fin N))).filter (fun E => E.card ≤ alptjCard m ℓ t),
          (w3Net hN E (alptjEps θ t) (alptjAlpha m t)).card := by
      unfold w3Pool
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun E _ => Finset.card_image_le)
    refine (Nat.cast_le.mpr this).trans ?_
    push_cast
    exact Finset.sum_le_sum fun E _ => (w3Net_spec hN hε hε1 hα).2.1
  refine (h1.trans (w3_count hs hsN hx)).trans ?_
  split_ifs with h0
  · have : t = 0 := Fin.ext h0
    subst this
    exact w3_pool_level0 hm hmN hℓ hθ hθ4
  · exact w3_pool_level hm hmN hℓ hθ hθ4 (Nat.lt_succ_iff.mp t.2) h0

theorem w3B_card (k : Fin (ℓ + 1)) (hk : k.val ≠ 0) :
    ((w3B (N := N) hN m ℓ θ k).card : ℝ) ≤ Real.exp (7 * alptjR m N θ k) := by
  classical
  set r : Fin (ℓ + 1) → ℝ := fun t => if t.val = 0 then alptjR m N θ ℓ else 2 * alptjR m N θ t
  have hR0 := w3R_nonneg hm hmN hθ hθ4
  have hc1 : (w3B (N := N) hN m ℓ θ k).card ≤ ∏ t : Fin (ℓ + 1),
      (if alptjG k t then w3Pool (N := N) hN m ℓ θ t
        else {((∅ : Finset (Fin N)), (0 : Fin N → ℝ))}).card := by
    unfold w3B
    refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    rw [Fintype.card_piFinset]
  have hc2 : ((w3B (N := N) hN m ℓ θ k).card : ℝ) ≤ ∏ t : Fin (ℓ + 1), Real.exp (if alptjG k t then r t else 0) := by
    refine (Nat.cast_le.mpr hc1).trans ?_
    push_cast
    apply Finset.prod_le_prod₀ (fun t _ => by positivity)
    intro t _
    by_cases h : alptjG k t
    · simp only [h, if_true]; exact w3Pool_card hN hm hmN hℓ hθ hθ4 t
    · simp [h]
  rw [← Real.exp_sum] at hc2
  refine hc2.trans (Real.exp_le_exp.mpr ?_)
  have hpt : ∀ t : Fin (ℓ + 1), (if alptjG k t then r t else 0) ≤
      (if t = 0 then alptjR m N θ ℓ else 0) + 2 * (if k.val < t.val then alptjR m N θ t else 0) := by
    intro t
    by_cases h : alptjG k t
    · rw [if_pos h]
      rcases h.2 with h0 | hlt
      · have : t = 0 := Fin.ext h0
        subst this
        simp only [r, if_true, Fin.val_zero]
        have : ¬ k.val < 0 := by omega
        simp [this]
      · have ht0 : t ≠ 0 := fun h' => by rw [h'] at hlt; simp at hlt
        have ht0' : t.val ≠ 0 := fun h' => ht0 (Fin.ext h')
        simp [r, ht0, ht0', hlt]
    · rw [if_neg h]
      have := hR0 ℓ; have := hR0 t
      split_ifs <;> linarith
  calc ∑ t, (if alptjG k t then r t else 0)
      ≤ ∑ t : Fin (ℓ + 1), ((if t = 0 then alptjR m N θ ℓ else 0) +
          2 * (if k.val < t.val then alptjR m N θ t else 0)) := Finset.sum_le_sum fun t _ => hpt t
    _ = alptjR m N θ ℓ + 2 * ∑ t : Fin (ℓ + 1), (if k.val < t.val then alptjR m N θ t else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ (0 : Fin (ℓ + 1)), ← Finset.mul_sum]
        simp
    _ ≤ alptjR m N θ k + 2 * (3 * alptjR m N θ k) := by
        have h1 := alptjR_anti hm hmN hθ hθ4 (Nat.lt_succ_iff.mp k.2)
        have h2 := alptjR_tail hm hmN hθ hθ4 k.val ℓ
        linarith
    _ = 7 * alptjR m N θ k := by ring

end card

/-! ## Sums over levels -/

theorem sum_fin_ite_eq_Icc (ℓ : ℕ) (g : ℕ → ℝ) :
    ∑ k : Fin (ℓ + 1), (if k.val = 0 then 0 else g k.val) = ∑ k ∈ Finset.Icc 1 ℓ, g k := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Fin.sum_univ_castSucc, Finset.sum_Icc_succ_top (by omega)]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.succ_ne_zero, if_false]
    rw [ih]

theorem sum_fin_split (ℓ : ℕ) (f : Fin (ℓ + 1) → ℝ) :
    ∑ k, f k = f 0 + ∑ k : Fin (ℓ + 1), (if k.val = 0 then 0 else f k) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp

/-! ## The theorem -/

/-- **ALPTJ (5.2), r = 1**, from the existence of the nets `N(E, ε, α)`. -/
theorem alptj52_of_netExists (hN : ALPTJNetExists) : ALPTJ52 := by
  intro n N m ℓ ν _ ψ θ K hm hmN hℓ hθ hθ4 hK hψ c hc
  classical
  -- trivial case n = 0
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : {X : Fin N → Fin 0 → ℝ | (∀ i, Real.sqrt (∑ k, X i k ^ 2) ≤ c) ∧
        ¬ BmLe X m (Real.sqrt (max ((6 * alptjGamma m N ψ θ K ℓ) ^ 2)
          (max (c * (6 * alptjGamma m N ψ θ K ℓ)) (24 * θ * c ^ 2))))} = ∅ := by
      ext X
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro _ z _ _
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero,
        sub_zero, abs_zero]
      positivity
    rw [this, measure_empty]; simp
  have hN0 : 0 < N := by omega
  have hψ0 : 0 < ψ := by
    have h1 : ∑ k : Fin n, (Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ) : Fin n → ℝ) k ^ 2 = 1 := by
      simp [Pi.single_apply]
    exact (hψ ⟨0, hN0⟩ _ h1).1
  have hR0 := w3R_nonneg hm hmN hθ hθ4
  have hRpos : ∀ k, 0 < alptjR m N θ k := by
    intro k
    rw [w3R_eq hm hmN hθ]
    have := w3Lam_ge hm hmN hθ hθ4
    have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    apply mul_pos (by positivity)
    have : (0 : ℝ) ≤ k * Real.log 4 := by positivity
    linarith
  set γ := alptjGamma m N ψ θ K ℓ with hγdef
  set p := Real.exp (-(2 * K * alptjR m N θ ℓ))
  -- abbreviations
  let s : Fin (ℓ + 1) → ℕ := fun k => alptjCard m ℓ k
  let ε : Fin (ℓ + 1) → ℝ := fun k => alptjEps θ k
  let α : Fin (ℓ + 1) → ℝ := fun k => alptjAlpha m k
  let L : Fin (ℓ + 1) → ℝ := fun k => w3L m N ℓ θ K k
  have hε : ∀ k, 0 < ε k := fun k => alptjEps_pos hθ k
  have hε1 : ∀ k, ε k ≤ 1 := fun k => alptjEps_le_one hθ (by linarith) k
  have hε2 : ∀ k, 0 < ε k / 2 := fun k => by have := hε k; positivity
  have hε21 : ∀ k, ε k / 2 ≤ 1 := fun k => by have := hε1 k; linarith
  have hα : ∀ k, 0 < α k := fun k => alptjAlpha_pos hm k
  have hs1 : ∀ k : Fin (ℓ + 1), 1 ≤ s k := fun k => alptjCard_pos hℓ (Nat.lt_succ_iff.mp k.2)
  have hsm : ∀ k : Fin (ℓ + 1), s k ≤ m := fun k => alptjCard_le
  -- bad events
  let Bad4 : Fin (ℓ + 1) → Set (Fin N → Fin n → ℝ) := fun k =>
    {X | ∃ a, AmLe X (s k) a ∧ ∃ F : Finset (Fin N), F.card ≤ s k ∧ ∃ E ⊆ F,
      ∃ z ∈ w3NetF hN F (ε k) (α k),
        ψ * α k * L k * a < ∑ l, (∑ i ∈ E, z i * X i l) * (∑ j ∈ F \ E, z j * X j l)}
  let Bad5 : Fin (ℓ + 1) → Set (Fin N → Fin n → ℝ) := fun k =>
    {X | ∃ a, AmLe X m a ∧ ∃ F : Finset (Fin N), F.card ≤ s k ∧ ∃ x ∈ w3B hN m ℓ θ k,
      ∃ z ∈ w3NetF hN F (ε k) (α k),
        ψ * α k * 2 * L k * a < ∑ l, (∑ i ∈ F, z i * X i l) * (∑ j ∈ Fᶜ, x j * X j l)}
  let Bad5' : Fin (ℓ + 1) → Set (Fin N → Fin n → ℝ) := fun k => {X | k.val ≠ 0 ∧ X ∈ Bad5 k}
  -- probability of each bad event
  have hP4 : ∀ k, Measure.pi ν (Bad4 k) ≤ ENNReal.ofReal p := by
    intro k
    have hL : (s k : ℝ) * 2 * Real.log (12 * Real.exp 1 * N / (s k * (ε k / 2))) ≤ L k := by
      simp only [L, w3L, s, ε]
      by_cases hk0 : k.val = 0
      · have hk : k = 0 := Fin.ext hk0
        subst hk
        simp only [Fin.val_zero, if_true]
        have := w3_l4_level0 hm hmN hℓ hθ hθ4
        have := hR0 ℓ
        nlinarith
      · rw [if_neg hk0]
        have := w3_l4_level hm hmN hℓ hθ hθ4 (Nat.lt_succ_iff.mp k.2) hk0
        have := hR0 k
        nlinarith
    refine (alptj_lemma52 ν (hs1 k) ((hsm k).trans hmN) (hε2 k) (hε21 k) (hα k) hψ0 hψ
      (fun F => w3NetF hN F (ε k) (α k)) (fun F => w3NetF_card hN F (hε k) (hε1 k) (hα k))
      (fun F => w3NetF_mem hN F (hε k) (hε1 k) (hα k)) hL).trans (ENNReal.ofReal_le_ofReal ?_)
    apply Real.exp_le_exp.mpr
    simp only [L, w3L]
    have h1 := alptjR_anti hm hmN hθ hθ4 (k := (if k.val = 0 then ℓ else k.val)) (k' := ℓ)
      (by split_ifs <;> omega)
    have := hR0 ℓ
    nlinarith
  have hP5 : ∀ k, Measure.pi ν (Bad5' k) ≤ (if k.val = 0 then 0 else ENNReal.ofReal p) := by
    intro k
    by_cases hk0 : k.val = 0
    · rw [if_pos hk0]
      have : Bad5' k = ∅ := by
        ext X
        simp only [Bad5', Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h; exact absurd hk0 h
      rw [this, measure_empty]
    rw [if_neg hk0]
    refine (measure_mono (fun X hX => (show k.val ≠ 0 ∧ X ∈ Bad5 k from hX).2)).trans ?_
    have hLpos : 0 < L k := by
      simp only [L, w3L]; have := hRpos (if k.val = 0 then ℓ else k.val); positivity
    refine (alptj_lemma53 ν (m := m) (k := s k) (β := 2) (hs1 k) ((hsm k).trans hmN) hm hmN
      (hε2 k) (hε21 k) (hα k) two_pos hLpos hψ0 hψ
      (fun F => w3NetF hN F (ε k) (α k)) (fun F => w3NetF_card hN F (hε k) (hε1 k) (hα k))
      (fun F => w3NetF_mem hN F (hε k) (hε1 k) (hα k)) (w3B hN m ℓ θ k)
      (fun x hx => (Finset.mem_filter.mp hx).2)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hB := w3B_card hN hm hmN hℓ hθ hθ4 k hk0
    have h5 := w3_l5_level hm hmN hℓ hθ hθ4 (Nat.lt_succ_iff.mp k.2) hk0
    have hLk : L k = 24 * K * alptjR m N θ k := by simp only [L, w3L]; rw [if_neg hk0]
    rw [hLk]
    calc ((w3B hN m ℓ θ k).card : ℝ) * (6 * Real.exp 1 * N / (s k * (ε k / 2))) ^ s k *
          Real.exp (-(24 * K * alptjR m N θ k / 2))
        ≤ Real.exp (7 * alptjR m N θ k) * Real.exp (2 * alptjR m N θ k) *
          Real.exp (-(24 * K * alptjR m N θ k / 2)) := by
          gcongr
          exact pow_nonneg (div_nonneg (by positivity)
            (mul_nonneg (Nat.cast_nonneg _) (hε2 k).le)) _
      _ = Real.exp (9 * alptjR m N θ k - 12 * K * alptjR m N θ k) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ p := by
          apply Real.exp_le_exp.mpr
          have h1 := alptjR_anti hm hmN hθ hθ4 (Nat.lt_succ_iff.mp k.2)
          have := hR0 k; have := hR0 ℓ
          nlinarith
  -- the deterministic inclusion
  have hγ0 : 0 ≤ γ := by
    simp only [hγdef, alptjGamma]
    have : 0 ≤ ∑ k ∈ Finset.Icc 1 ℓ, Real.sqrt ((2 : ℝ) ^ (k + 1) / m) * alptjR m N θ k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (Real.sqrt_nonneg _) (hR0 k)
    have := hR0 ℓ
    have : 0 ≤ K := by linarith
    positivity
  have hincl : {X : Fin N → Fin n → ℝ | (∀ i, Real.sqrt (∑ k, X i k ^ 2) ≤ c) ∧
      ¬ BmLe X m (Real.sqrt (max ((6 * γ) ^ 2) (max (c * (6 * γ)) (24 * θ * c ^ 2))))} ⊆
      (⋃ k, Bad4 k) ∪ ⋃ k, Bad5' k := by
    intro X ⟨hXc, hnB⟩
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hcon
    obtain ⟨h4c, h5c⟩ := hcon
    apply hnB
    refine bm_of_net_event (fun E ε α => (↑(w3Net hN E ε α) : Set (Fin N → ℝ)))
      (fun E ε α hε hε1 => w3Net_isNetFor hN E ε α hε hε1) hℓ hθ hθ4.le hc hγ0 hXc ?_
    intro a hA x hx
    obtain ⟨E, y, hE, hcard, hyM, hy, rfl, hx4⟩ := hx
    have hyM' : ∀ k, y k ∈ w3Net hN (E k) (alptjEps θ k) (alptjAlpha m k) :=
      fun k => Finset.mem_coe.mp (hyM k)
    have key := absD_le_split X E y hE hy (fun k => ψ * α k * L k * a)
      (fun k => ψ * α k * 2 * L k * a) ?h4 ?h5
    case h4 =>
      intro k F hF
      have hAk : AmLe X (s k) a := fun z hz hz1 => hA z (hz.trans (hsm k)) hz1
      have hpos : ¬ (ψ * α k * L k * a <
          ∑ l, (∑ i ∈ F, y k i * X i l) * (∑ j ∈ E k \ F, y k j * X j l)) := fun hlt =>
        h4c k ⟨a, hAk, E k, hcard k, F, hF, y k, w3NetF_self hN (hyM' k), hlt⟩
      have hneg : ¬ (ψ * α k * L k * a <
          ∑ l, (∑ i ∈ F, w3Flip F (y k) i * X i l) * (∑ j ∈ E k \ F, w3Flip F (y k) j * X j l)) :=
        fun hlt => h4c k ⟨a, hAk, E k, hcard k, F, hF, w3Flip F (y k), w3NetF_flip hN (hyM' k) hF, hlt⟩
      have e1 : ∑ l, (∑ i ∈ F, w3Flip F (y k) i * X i l) * (∑ j ∈ E k \ F, w3Flip F (y k) j * X j l) =
          -∑ l, (∑ i ∈ F, y k i * X i l) * (∑ j ∈ E k \ F, y k j * X j l) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro l _
        rw [w3Flip_sum_in F (y k) (subset_refl F) (fun i => X i l),
          w3Flip_sum_out F (y k) Finset.sdiff_disjoint (fun j => X j l)]
        ring
      rw [e1] at hneg
      push Not at hpos hneg
      rw [abs_le]; constructor <;> linarith
    case h5 =>
      intro k hk
      have hv := w3B_mem hN E y hE hcard hyM' hy hx4 k
      have hpos : ¬ (ψ * α k * 2 * L k * a <
          ∑ l, (∑ i ∈ E k, y k i * X i l) * (∑ j ∈ (E k)ᶜ, alptjV y k j * X j l)) := fun hlt =>
        h5c k ⟨hk, a, hA, E k, hcard k, alptjV y k, hv, y k, w3NetF_self hN (hyM' k), hlt⟩
      have hneg : ¬ (ψ * α k * 2 * L k * a <
          ∑ l, (∑ i ∈ E k, w3Flip (E k) (y k) i * X i l) * (∑ j ∈ (E k)ᶜ, alptjV y k j * X j l)) :=
        fun hlt => h5c k ⟨hk, a, hA, E k, hcard k, alptjV y k, hv, w3Flip (E k) (y k),
          w3NetF_flip hN (hyM' k) (subset_refl _), hlt⟩
      have e1 : ∑ l, (∑ i ∈ E k, w3Flip (E k) (y k) i * X i l) *
            (∑ j ∈ (E k)ᶜ, alptjV y k j * X j l) =
          -∑ l, (∑ i ∈ E k, y k i * X i l) * (∑ j ∈ (E k)ᶜ, alptjV y k j * X j l) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro l _
        rw [w3Flip_sum_in (E k) (y k) (subset_refl _) (fun i => X i l)]
        ring
      rw [e1] at hneg
      push Not at hpos hneg
      rw [abs_le]; constructor <;> linarith
    refine key.trans (le_of_eq ?_)
    -- the rate
    have hw : ∀ k : Fin (ℓ + 1), ψ * α k * L k * a = 24 * ψ * K * a *
        (if k.val = 0 then alptjR m N θ ℓ else
          Real.sqrt ((2 : ℝ) ^ (k.val + 1) / m) * alptjR m N θ k) := by
      intro k
      simp only [α, L, w3L, alptjAlpha]
      split_ifs <;> ring
    have hw5 : ∀ k : Fin (ℓ + 1), (if k.val = 0 then 0 else ψ * α k * 2 * L k * a) =
        48 * ψ * K * a * (if k.val = 0 then 0 else
          Real.sqrt ((2 : ℝ) ^ (k.val + 1) / m) * alptjR m N θ k) := by
      intro k
      simp only [α, L, w3L, alptjAlpha]
      split_ifs <;> ring
    simp only [hw, hw5]
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_fin_split ℓ, sum_fin_ite_eq_Icc ℓ
      (fun k => Real.sqrt ((2 : ℝ) ^ (k + 1) / m) * alptjR m N θ k)]
    have e0 : ∀ k : Fin (ℓ + 1), (if k.val = 0 then 0 else
        (if k.val = 0 then alptjR m N θ ℓ else
          Real.sqrt ((2 : ℝ) ^ (k.val + 1) / m) * alptjR m N θ k)) =
        (if k.val = 0 then 0 else Real.sqrt ((2 : ℝ) ^ (k.val + 1) / m) * alptjR m N θ k) := by
      intro k; split_ifs <;> rfl
    simp only [e0, Fin.val_zero, if_true]
    rw [sum_fin_ite_eq_Icc ℓ (fun k => Real.sqrt ((2 : ℝ) ^ (k + 1) / m) * alptjR m N θ k)]
    simp only [hγdef, alptjGamma]
    ring
  -- union bound
  refine (measure_mono hincl).trans ?_
  refine (measure_union_le _ _).trans ?_
  have hU4 : Measure.pi ν (⋃ k, Bad4 k) ≤ ((ℓ + 1 : ℕ) : ENNReal) * ENNReal.ofReal p := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => hP4 k).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hU5 : Measure.pi ν (⋃ k, Bad5' k) ≤ (ℓ : ENNReal) * ENNReal.ofReal p := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => hP5 k).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, if_true, Fin.val_succ, Nat.succ_ne_zero, if_false, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (add_le_add hU4 hU5).trans (le_of_eq ?_)
  rw [← add_mul, show ((ℓ + 1 : ℕ) : ENNReal) + (ℓ : ENNReal) = ((2 * ℓ + 1 : ℕ) : ENNReal) by
    push_cast; ring, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast; ring

end EllipsoidFitting.TighterWindow
