import Mathlib
import tighter.exact_covering_gauss

/-!
# Dual Sudakov packing and the iterated covering of KS Lemma 3.10 (worker A13)

For a continuous gauge `f` on `p × q` matrices (subadditive, even, positively homogeneous) with a
Gaussian median bound `μ{f ≤ M} ≥ 1/2`:

* `sudakov_card`: an `ε`-separated (in `f`) family in a Frobenius ball of radius `r` has at most
  `2 exp(2 M² r² / ε²)` points (dual Sudakov via the Gaussian shift inequality);
* `sudakov_net`: hence an `f`-net of that size inside any subset of the ball;
* `cov_iter` / `cov_of_diam`: if `K` satisfies `‖x - y‖_F² ≤ 2R f(x - y)` on `K` and lies in the
  Frobenius ball of radius `R`, then `K` has an `f`-net at scale `γ` of size
  `2^(k+1) exp(2M² r₀²/γ² + (128/3) M² R²/r₀²)` whenever `R ≤ r₀ 2^k` (iterated dual Sudakov,
  op-cells of radius `r²/(8R)` halving the Frobenius radius).
-/

namespace EllipsoidFitting.TighterWindow

open MeasureTheory Real Finset
open scoped ENNReal

variable {p q : ℕ}

/-- Gauge hypotheses on a function of matrices. -/
def IsCovGauge (f : (Fin p → Fin q → ℝ) → ℝ) : Prop :=
  (∀ x y, f (x + y) ≤ f x + f y) ∧ (∀ x, f (-x) = f x) ∧
    (∀ c : ℝ, 0 ≤ c → ∀ x, f (c • x) = c * f x) ∧ Continuous f

theorem msq_neg (x : Fin p → Fin q → ℝ) : msq (-x) = msq x := by simp [msq]

/-- **Dual Sudakov packing bound.** -/
theorem sudakov_card {f : (Fin p → Fin q → ℝ) → ℝ} (hf : IsCovGauge f) {M r ε : ℝ} (hM : 0 < M)
    (hε : 0 < ε) (hmed : (1 / 2 : ℝ≥0∞) ≤ matGauss p q {y | f y ≤ M})
    (c : Fin p → Fin q → ℝ) (F : Finset (Fin p → Fin q → ℝ))
    (hF : ∀ u ∈ F, msq (u - c) ≤ r ^ 2) (hsep : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ε < f (u - v)) :
    (F.card : ℝ) ≤ 2 * exp (2 * M ^ 2 * r ^ 2 / ε ^ 2) := by
  obtain ⟨hadd, hneg, hsmul, hcont⟩ := hf
  set lam := 2 * M / ε with hlam
  have hlam0 : 0 < lam := by positivity
  set S : Set (Fin p → Fin q → ℝ) := {y | f y ≤ M}
  have hS : MeasurableSet S := (isClosed_le hcont continuous_const).measurableSet
  have hsym : ∀ y ∈ S, -y ∈ S := fun y hy => by
    change f (-y) ≤ M; rw [hneg]; exact hy
  set A : (Fin p → Fin q → ℝ) → Set (Fin p → Fin q → ℝ) :=
    fun u => {y | y + -(lam • (u - c)) ∈ S}
  have hAm : ∀ u, MeasurableSet (A u) := fun u => measurable_add_const _ hS
  have hdisj : (F : Set (Fin p → Fin q → ℝ)).PairwiseDisjoint A := by
    intro u hu v hv huv
    rw [Function.onFun, Set.disjoint_left]
    intro y hyu hyv
    change f (y + -(lam • (u - c))) ≤ M at hyu
    change f (y + -(lam • (v - c))) ≤ M at hyv
    have e : lam • (u - v) = (y + -(lam • (v - c))) + -(y + -(lam • (u - c))) := by
      ext a j; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have h1 := hadd (y + -(lam • (v - c))) (-(y + -(lam • (u - c))))
    rw [← e, hsmul lam hlam0.le, hneg] at h1
    have h2 := hsep u hu v hv huv
    have h3 : lam * ε = 2 * M := by rw [hlam]; field_simp
    nlinarith
  have hlow : ∀ u ∈ F, ENNReal.ofReal (exp (-(lam ^ 2 * r ^ 2) / 2)) * (1 / 2) ≤
      matGauss p q (A u) := by
    intro u hu
    refine le_trans ?_ (matGauss_shift (-(lam • (u - c))) S hS hsym)
    gcongr
    rw [msq_neg, msq_smul]
    have := hF u hu
    have : 0 ≤ lam ^ 2 := sq_nonneg _
    nlinarith
  have hsum : (F.card : ℝ≥0∞) * (ENNReal.ofReal (exp (-(lam ^ 2 * r ^ 2) / 2)) * (1 / 2)) ≤ 1 := by
    calc (F.card : ℝ≥0∞) * (ENNReal.ofReal (exp (-(lam ^ 2 * r ^ 2) / 2)) * (1 / 2))
        = ∑ _u ∈ F, ENNReal.ofReal (exp (-(lam ^ 2 * r ^ 2) / 2)) * (1 / 2) := by simp
      _ ≤ ∑ u ∈ F, matGauss p q (A u) := Finset.sum_le_sum hlow
      _ = matGauss p q (⋃ u ∈ F, A u) := (measure_biUnion_finset hdisj fun u _ => hAm u).symm
      _ ≤ 1 := prob_le_one
  rw [← ENNReal.ofReal_natCast, show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp,
    ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_one] at hsum
  have he : exp (-(lam ^ 2 * r ^ 2) / 2) * exp (2 * M ^ 2 * r ^ 2 / ε ^ 2) = 1 := by
    rw [← exp_add, hlam]
    have : -((2 * M / ε) ^ 2 * r ^ 2) / 2 + 2 * M ^ 2 * r ^ 2 / ε ^ 2 = 0 := by
      field_simp; ring
    rw [this, exp_zero]
  have hE := exp_pos (2 * M ^ 2 * r ^ 2 / ε ^ 2)
  have hc0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  calc (F.card : ℝ) = F.card * (exp (-(lam ^ 2 * r ^ 2) / 2) * exp (2 * M ^ 2 * r ^ 2 / ε ^ 2)) := by
        rw [he, mul_one]
    _ = 2 * (F.card * (exp (-(lam ^ 2 * r ^ 2) / 2) * (1 / 2))) *
        exp (2 * M ^ 2 * r ^ 2 / ε ^ 2) := by ring
    _ ≤ 2 * 1 * exp (2 * M ^ 2 * r ^ 2 / ε ^ 2) := by gcongr
    _ = 2 * exp (2 * M ^ 2 * r ^ 2 / ε ^ 2) := by ring

/-- `f`-separated family inside `T`. -/
def IsGaugeSep (f : (Fin p → Fin q → ℝ) → ℝ) (T : Set (Fin p → Fin q → ℝ)) (ε : ℝ)
    (F : Finset (Fin p → Fin q → ℝ)) : Prop :=
  (↑F ⊆ T) ∧ ∀ u ∈ F, ∀ v ∈ F, u ≠ v → ε < f (u - v)

/-- **Dual Sudakov net.** -/
theorem sudakov_net {f : (Fin p → Fin q → ℝ) → ℝ} (hf : IsCovGauge f) {M r ε : ℝ} (hM : 0 < M)
    (hε : 0 < ε) (hmed : (1 / 2 : ℝ≥0∞) ≤ matGauss p q {y | f y ≤ M})
    (c : Fin p → Fin q → ℝ) (T : Set (Fin p → Fin q → ℝ)) (hT : ∀ x ∈ T, msq (x - c) ≤ r ^ 2) :
    ∃ F : Finset (Fin p → Fin q → ℝ), (↑F ⊆ T) ∧
      (F.card : ℝ) ≤ 2 * exp (2 * M ^ 2 * r ^ 2 / ε ^ 2) ∧ ∀ x ∈ T, ∃ y ∈ F, f (x - y) ≤ ε := by
  classical
  have hneg := hf.2.1
  set B := ⌊2 * exp (2 * M ^ 2 * r ^ 2 / ε ^ 2)⌋₊
  let P : ℕ → Prop := fun k => ∃ F, IsGaugeSep f T ε F ∧ F.card = k
  have hP0 : P 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  have hcard : ∀ F, IsGaugeSep f T ε F →
      (F.card : ℝ) ≤ 2 * exp (2 * M ^ 2 * r ^ 2 / ε ^ 2) := fun F hF =>
    sudakov_card hf hM hε hmed c F (fun u hu => hT u (hF.1 hu)) hF.2
  have hcardB : ∀ F, IsGaugeSep f T ε F → F.card ≤ B := fun F hF => Nat.le_floor (hcard F hF)
  obtain ⟨F, hF, hFk⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le B) hP0
  refine ⟨F, hF.1, hcard F hF, fun x hx => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hxF : x ∉ F := fun h => by
    have := hcon x h
    have h0 : f 0 = 0 := by
      have := hf.2.2.1 0 le_rfl 0; simpa using this
    rw [sub_self, h0] at this; linarith
  have hF' : IsGaugeSep f T ε (insert x F) := by
    refine ⟨?_, fun a ha b hb hab => ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · exact hF.1 hz
    · rcases Finset.mem_insert.mp ha with hax | haF <;>
        rcases Finset.mem_insert.mp hb with hbx | hbF
      · exact absurd (hax.trans hbx.symm) hab
      · rw [hax]; exact hcon b hbF
      · rw [hbx, ← hneg, neg_sub]; exact hcon a haF
      · exact hF.2 a haF b hbF hab
  have := Nat.le_findGreatest (P := P) (hcardB _ hF') ⟨_, hF', rfl⟩
  rw [Finset.card_insert_of_notMem hxF, ← hFk] at this
  omega

/-- `T` has an `f`-net at scale `γ` with at most `n` points. -/
def CovBy (f : (Fin p → Fin q → ℝ) → ℝ) (γ : ℝ) (T : Set (Fin p → Fin q → ℝ)) (n : ℝ) : Prop :=
  ∃ G : Finset (Fin p → Fin q → ℝ), (G.card : ℝ) ≤ n ∧ ∀ x ∈ T, ∃ y ∈ G, f (x - y) ≤ γ

/-- Frobenius ball. -/
def mball (c : Fin p → Fin q → ℝ) (r : ℝ) : Set (Fin p → Fin q → ℝ) := {x | msq (x - c) ≤ r ^ 2}

theorem CovBy.mono {f : (Fin p → Fin q → ℝ) → ℝ} {γ : ℝ} {T : Set (Fin p → Fin q → ℝ)} {n n' : ℝ}
    (h : CovBy f γ T n) (hn : n ≤ n') : CovBy f γ T n' := by
  obtain ⟨G, hG, hc⟩ := h; exact ⟨G, hG.trans hn, hc⟩

theorem cov_final {f : (Fin p → Fin q → ℝ) → ℝ} (hf : IsCovGauge f) {M γ : ℝ} (hM : 0 < M)
    (hγ : 0 < γ) (hmed : (1 / 2 : ℝ≥0∞) ≤ matGauss p q {y | f y ≤ M})
    (K : Set (Fin p → Fin q → ℝ)) (c : Fin p → Fin q → ℝ) (r : ℝ) :
    CovBy f γ (K ∩ mball c r) (2 * exp (2 * M ^ 2 * r ^ 2 / γ ^ 2)) := by
  obtain ⟨F, -, hF, hnet⟩ := sudakov_net hf hM hγ hmed c (K ∩ mball c r) (fun x hx => hx.2)
  exact ⟨F, hF, hnet⟩

theorem cov_step {f : (Fin p → Fin q → ℝ) → ℝ} (hf : IsCovGauge f) {M γ R r n : ℝ} (hM : 0 < M)
    (hR : 0 < R) (hr : 0 < r) (hmed : (1 / 2 : ℝ≥0∞) ≤ matGauss p q {y | f y ≤ M})
    (K : Set (Fin p → Fin q → ℝ)) (hK : ∀ x ∈ K, ∀ y ∈ K, msq (x - y) ≤ 2 * R * f (x - y))
    (h : ∀ c, CovBy f γ (K ∩ mball c (r / 2)) n) (c : Fin p → Fin q → ℝ) :
    CovBy f γ (K ∩ mball c r) (2 * exp (128 * M ^ 2 * R ^ 2 / r ^ 2) * n) := by
  classical
  set ε := r ^ 2 / (8 * R)
  have hε : 0 < ε := by positivity
  obtain ⟨F, hFT, hF, hnet⟩ := sudakov_net hf hM hε hmed c (K ∩ mball c r) (fun x hx => hx.2)
  have he : 2 * M ^ 2 * r ^ 2 / ε ^ 2 = 128 * M ^ 2 * R ^ 2 / r ^ 2 := by
    simp only [ε]; field_simp; ring
  rw [he] at hF
  choose G hGc hGn using h
  have hn : 0 ≤ n := le_trans (Nat.cast_nonneg _) (hGc c)
  refine ⟨F.biUnion G, ?_, fun x hx => ?_⟩
  · calc ((F.biUnion G).card : ℝ) ≤ ∑ y ∈ F, ((G y).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ F, n := Finset.sum_le_sum fun y _ => hGc y
      _ = F.card * n := by simp
      _ ≤ 2 * exp (128 * M ^ 2 * R ^ 2 / r ^ 2) * n := by gcongr
  · obtain ⟨y, hyF, hxy⟩ := hnet x hx
    have hyK : y ∈ K := (hFT hyF).1
    have hd := hK x hx.1 y hyK
    have hx' : x ∈ K ∩ mball y (r / 2) := by
      refine ⟨hx.1, ?_⟩
      change msq (x - y) ≤ (r / 2) ^ 2
      have : 2 * R * f (x - y) ≤ 2 * R * ε := by gcongr
      have e2 : 2 * R * ε = (r / 2) ^ 2 := by simp only [ε]; field_simp; ring
      linarith
    obtain ⟨z, hz, hxz⟩ := hGn y x hx'
    exact ⟨z, Finset.mem_biUnion.mpr ⟨y, hyF, hz⟩, hxz⟩

theorem geom_quarter_sum (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 / 4 : ℝ) ^ (j + 1) = (1 - (1 / 4 : ℝ) ^ k) / 3 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem cov_iter {f : (Fin p → Fin q → ℝ) → ℝ} (hf : IsCovGauge f) {M γ R r0 : ℝ} (hM : 0 < M)
    (hγ : 0 < γ) (hR : 0 < R) (hr0 : 0 < r0) (hmed : (1 / 2 : ℝ≥0∞) ≤ matGauss p q {y | f y ≤ M})
    (K : Set (Fin p → Fin q → ℝ)) (hK : ∀ x ∈ K, ∀ y ∈ K, msq (x - y) ≤ 2 * R * f (x - y))
    (k : ℕ) (c : Fin p → Fin q → ℝ) :
    CovBy f γ (K ∩ mball c (r0 * 2 ^ k)) (2 ^ (k + 1) * exp (2 * M ^ 2 * r0 ^ 2 / γ ^ 2 +
      128 * M ^ 2 * R ^ 2 / r0 ^ 2 * ∑ j ∈ Finset.range k, (1 / 4 : ℝ) ^ (j + 1))) := by
  induction k generalizing c with
  | zero => simpa using cov_final hf hM hγ hmed K c r0
  | succ k ih =>
    have hr : 0 < r0 * 2 ^ (k + 1) := by positivity
    have h := cov_step hf hM hR hr hmed K hK (n := 2 ^ (k + 1) * exp (2 * M ^ 2 * r0 ^ 2 / γ ^ 2 +
      128 * M ^ 2 * R ^ 2 / r0 ^ 2 * ∑ j ∈ Finset.range k, (1 / 4 : ℝ) ^ (j + 1)))
      (fun c => by
        have e : r0 * 2 ^ (k + 1) / 2 = r0 * 2 ^ k := by rw [pow_succ]; ring
        rw [e]; exact ih c) c
    refine h.mono (le_of_eq ?_)
    rw [Finset.sum_range_succ]
    have e1 : 128 * M ^ 2 * R ^ 2 / (r0 * 2 ^ (k + 1)) ^ 2 =
        128 * M ^ 2 * R ^ 2 / r0 ^ 2 * (1 / 4 : ℝ) ^ (k + 1) := by
      rw [mul_pow, ← pow_mul, div_pow, one_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
        mul_comm 2 (k + 1)]
      field_simp
    rw [e1]
    have e2 : exp (128 * M ^ 2 * R ^ 2 / r0 ^ 2 * (1 / 4 : ℝ) ^ (k + 1)) *
        exp (2 * M ^ 2 * r0 ^ 2 / γ ^ 2 + 128 * M ^ 2 * R ^ 2 / r0 ^ 2 *
          ∑ j ∈ Finset.range k, (1 / 4 : ℝ) ^ (j + 1)) =
        exp (2 * M ^ 2 * r0 ^ 2 / γ ^ 2 + 128 * M ^ 2 * R ^ 2 / r0 ^ 2 *
          (∑ j ∈ Finset.range k, (1 / 4 : ℝ) ^ (j + 1) + (1 / 4 : ℝ) ^ (k + 1))) := by
      rw [← exp_add]; congr 1; ring
    calc 2 * exp (128 * M ^ 2 * R ^ 2 / r0 ^ 2 * (1 / 4 : ℝ) ^ (k + 1)) *
          (2 ^ (k + 1) * exp (2 * M ^ 2 * r0 ^ 2 / γ ^ 2 + 128 * M ^ 2 * R ^ 2 / r0 ^ 2 *
            ∑ j ∈ Finset.range k, (1 / 4 : ℝ) ^ (j + 1)))
        = 2 ^ (k + 1 + 1) * (exp (128 * M ^ 2 * R ^ 2 / r0 ^ 2 * (1 / 4 : ℝ) ^ (k + 1)) *
          exp (2 * M ^ 2 * r0 ^ 2 / γ ^ 2 + 128 * M ^ 2 * R ^ 2 / r0 ^ 2 *
            ∑ j ∈ Finset.range k, (1 / 4 : ℝ) ^ (j + 1))) := by ring
      _ = _ := by rw [e2]

/-- **Iterated dual Sudakov covering.** -/
theorem cov_of_diam {f : (Fin p → Fin q → ℝ) → ℝ} (hf : IsCovGauge f) {M γ R r0 : ℝ} (hM : 0 < M)
    (hγ : 0 < γ) (hR : 0 < R) (hr0 : 0 < r0) (hmed : (1 / 2 : ℝ≥0∞) ≤ matGauss p q {y | f y ≤ M})
    (K : Set (Fin p → Fin q → ℝ)) (hK : ∀ x ∈ K, ∀ y ∈ K, msq (x - y) ≤ 2 * R * f (x - y))
    (hK0 : ∀ x ∈ K, msq x ≤ R ^ 2) (k : ℕ) (hk : R ≤ r0 * 2 ^ k) :
    CovBy f γ K (2 ^ (k + 1) * exp (2 * M ^ 2 * r0 ^ 2 / γ ^ 2 +
      128 / 3 * M ^ 2 * R ^ 2 / r0 ^ 2)) := by
  have h := cov_iter hf hM hγ hR hr0 hmed K hK k 0
  have hsub : K ⊆ K ∩ mball 0 (r0 * 2 ^ k) := fun x hx => by
    refine ⟨hx, ?_⟩
    change msq (x - 0) ≤ (r0 * 2 ^ k) ^ 2
    rw [sub_zero]
    exact (hK0 x hx).trans (pow_le_pow_left₀ hR.le hk 2)
  obtain ⟨G, hG, hc⟩ := h
  refine ⟨G, hG.trans ?_, fun x hx => hc x (hsub hx)⟩
  gcongr
  rw [geom_quarter_sum]
  have h4 : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
  have hB : 0 ≤ 128 * M ^ 2 * R ^ 2 / r0 ^ 2 := by positivity
  have : 128 * M ^ 2 * R ^ 2 / r0 ^ 2 * ((1 - (1 / 4 : ℝ) ^ k) / 3) ≤
      128 * M ^ 2 * R ^ 2 / r0 ^ 2 * (1 / 3) := by
    gcongr; linarith
  calc 128 * M ^ 2 * R ^ 2 / r0 ^ 2 * ((1 - (1 / 4 : ℝ) ^ k) / 3)
      ≤ 128 * M ^ 2 * R ^ 2 / r0 ^ 2 * (1 / 3) := this
    _ = 128 / 3 * M ^ 2 * R ^ 2 / r0 ^ 2 := by ring

end EllipsoidFitting.TighterWindow
