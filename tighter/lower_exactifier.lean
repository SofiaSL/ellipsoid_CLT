import Mathlib
import tighter.exactification_conditional
import tighter.rate_asymptotics

/-!
# Decomposition of the KS exactifier hypothesis into KS Section 3 sub-lemmas (worker A03)

**Conditional module.** `KSExactifierHyp m` (A07, KS Theorem 1.9) is *derived* here from four named
hypotheses with the smallest statements used by KS:

* `KSDualityLemma` — KS Lemma 2.2 (finite-dimensional convex duality for minimum-operator-norm
  interpolation; deterministic, standard). Nuclear norms appear only through the dual predicates
  `NucLe M s` (`⟨M, Δ⟩ ≤ s` for all symmetric `Δ` with `‖Δ‖_op ≤ 1`) and `NucGe M s`
  (`‖M‖_* ≥ s`, as an approximate-certificate statement); no nuclear-norm function is defined.
* `KSUpperHyp` — KS Proposition 3.1, eq. (45): `‖L*_X z‖_* ≤ C d ‖z‖₂` for all `z`
  (from ALPTJ, Adamczak–Litvak–Pajor–Tomczak-Jaegermann arXiv:0904.4723, Theorem 3.3 (cited in KS as
  Theorem 3.2), plus norm concentration).
* `KSSparseHyp` — KS Proposition 3.3, eq. (48): `‖L*_X h‖_* ≥ c √d/(log d)⁴ ‖h‖₁` for
  `|supp h| ≤ C₀ d log d` (from KS (44): ALPTJ restricted isometry for `Q_I`, and `‖X_I‖_op`).
* `KSLightTailHyp` — KS Proposition 3.4: the light-tail quotient bound
  `‖L*_X(h + t)‖_* ≥ γ d ‖t‖₂` (from KS Proposition 2.4, Lemmas 3.10, 3.12, 3.14, Corollary 3.13
  and the net union bound of Section 3.5).

Proved here (no hypothesis): the shelling argument of KS Theorem 2.3 (a greedy construction; it
does not need the sorted order), the case analysis of the proof of Theorem 2.3, the deduction of
Theorem 1.9, and the probability assembly `ksExactifierHyp_of_subLemmas`.
-/

open MeasureTheory Filter Topology Matrix
open scoped ENNReal BigOperators

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d m : ℕ}

/-! ### Vectors, supports, light tails -/

/-- `L*_X λ = ∑ᵢ λᵢ Wᵢ`. -/
noncomputable def adjMap (v : Fin m → Fin d → ℝ) (x : Fin m → ℝ) : Mat d :=
  ∑ i, x i • features v i

noncomputable def l1 (x : Fin m → ℝ) : ℝ := ∑ i, |x i|
noncomputable def sqSum (x : Fin m → ℝ) : ℝ := ∑ i, x i ^ 2
noncomputable def l2 (x : Fin m → ℝ) : ℝ := Real.sqrt (sqSum x)

/-- `K`-light: `‖t‖_∞² ≤ ‖t‖₂²/(K d)`. -/
def IsLight (K : ℝ) (d : ℕ) (t : Fin m → ℝ) : Prop := ∀ i, t i ^ 2 ≤ sqSum t / (K * d)

noncomputable def suppCard (x : Fin m → ℝ) : ℕ := (Finset.univ.filter fun i => x i ≠ 0).card

/-- `x` restricted to `I` and to `Iᶜ`. -/
def onI (I : Finset (Fin m)) (x : Fin m → ℝ) : Fin m → ℝ := fun i => if i ∈ I then x i else 0
def offI (I : Finset (Fin m)) (x : Fin m → ℝ) : Fin m → ℝ := fun i => if i ∈ I then 0 else x i

/-- `‖M‖_* ≤ s` in dual form. -/
def NucLe (M : Mat d) (s : ℝ) : Prop := ∀ Δ : Mat d, QFBound Δ 1 → frobInner M Δ ≤ s

/-- `‖M‖_* ≥ s` in dual (approximate certificate) form. -/
def NucGe (M : Mat d) (s : ℝ) : Prop := ∀ s' < s, ∃ Δ : Mat d, QFBound Δ 1 ∧ s' ≤ frobInner M Δ

theorem adjMap_add (v : Fin m → Fin d → ℝ) (x y : Fin m → ℝ) :
    adjMap v (x + y) = adjMap v x + adjMap v y := by
  simp [adjMap, add_smul, Finset.sum_add_distrib]

theorem adjMap_neg (v : Fin m → Fin d → ℝ) (x : Fin m → ℝ) : adjMap v (-x) = -adjMap v x := by
  simp [adjMap, neg_smul, Finset.sum_neg_distrib]

theorem onI_add_offI (I : Finset (Fin m)) (x : Fin m → ℝ) : onI I x + offI I x = x := by
  funext i; simp only [onI, offI, Pi.add_apply]; split_ifs <;> simp

theorem nucGe_add {A B : Mat d} {s r : ℝ} (hA : NucGe A s) (hB : NucLe (-B) r) :
    NucGe (A + B) (s - r) := by
  intro s' hs'
  obtain ⟨Δ, hΔ, h⟩ := hA (s' + r) (by linarith)
  refine ⟨Δ, hΔ, ?_⟩
  have h2 := hB Δ hΔ
  have e : frobInner (-B) Δ = -frobInner B Δ := by
    have := frobInner_smul_left (-1) B Δ
    simpa using this
  rw [frobInner_add_left]
  linarith

theorem le_of_nucGe_nucLe {A : Mat d} {s r : ℝ} (hs : NucGe A s) (hr : NucLe A r) : s ≤ r := by
  by_contra h
  rw [not_le] at h
  obtain ⟨Δ, hΔ, h'⟩ := hs ((r + s) / 2) (by linarith)
  have := hr Δ hΔ
  linarith

theorem sqSum_nonneg (x : Fin m → ℝ) : 0 ≤ sqSum x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem l1_nonneg (x : Fin m → ℝ) : 0 ≤ l1 x := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem l2_nonneg (x : Fin m → ℝ) : 0 ≤ l2 x := Real.sqrt_nonneg _

theorem l2_neg (x : Fin m → ℝ) : l2 (-x) = l2 x := by simp [l2, sqSum]

theorem sqSum_le_l1_sq (x : Fin m → ℝ) : sqSum x ≤ l1 x ^ 2 := by
  unfold sqSum l1
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have : |x i| * |x i| ≤ ∑ j, |x i| * |x j| :=
    Finset.single_le_sum (f := fun j => |x i| * |x j|)
      (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
  calc x i ^ 2 = |x i| * |x i| := by rw [abs_mul_abs_self, sq]
    _ ≤ _ := this

theorem sqSum_onI_add_offI (I : Finset (Fin m)) (x : Fin m → ℝ) :
    sqSum x = sqSum (onI I x) + sqSum (offI I x) := by
  unfold sqSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [onI, offI]; split_ifs <;> simp

theorem sqSum_offI_insert {I : Finset (Fin m)} {i : Fin m} (hi : i ∉ I) (x : Fin m → ℝ) :
    sqSum (offI (insert i I) x) = sqSum (offI I x) - x i ^ 2 := by
  unfold sqSum
  have : ∀ j, (offI (insert i I) x j) ^ 2 = (offI I x j) ^ 2 - if j = i then x i ^ 2 else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [offI, hi]
    · simp [offI, Finset.mem_insert, hj]
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem suppCard_onI_le (I : Finset (Fin m)) (x : Fin m → ℝ) : suppCard (onI I x) ≤ I.card := by
  unfold suppCard
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter] at hi
  by_contra h
  exact hi.2 (by simp [onI, h])

/-! ### Shelling (greedy form of the KS Theorem 2.3 shelling) -/

/-- For every `k`, some `I` with `|I| ≤ k` has a `K`-light tail, or a tail with
`‖t‖₂² ≤ (1 - 1/(Kd))^k ‖λ‖₂²`. -/
theorem greedy_shelling {K : ℝ} (hKd : 1 ≤ K * d) (x : Fin m → ℝ) (k : ℕ) :
    ∃ I : Finset (Fin m), I.card ≤ k ∧
      (IsLight K d (offI I x) ∨ sqSum (offI I x) ≤ (1 - 1 / (K * d)) ^ k * sqSum x) := by
  have hKd0 : 0 < K * d := by linarith
  have hq : 0 ≤ 1 - 1 / (K * d) := by
    rw [sub_nonneg, div_le_one hKd0]; exact hKd
  induction k with
  | zero =>
    refine ⟨∅, by simp, Or.inr ?_⟩
    have : offI (∅ : Finset (Fin m)) x = x := by funext i; simp [offI]
    rw [this]; simp
  | succ k ih =>
    obtain ⟨I, hI, h⟩ := ih
    by_cases hl : IsLight K d (offI I x)
    · exact ⟨I, by omega, Or.inl hl⟩
    rcases h with h | h
    · exact absurd h hl
    simp only [IsLight, not_forall, not_le] at hl
    obtain ⟨i, hi⟩ := hl
    have hiI : i ∉ I := by
      intro hm
      have : offI I x i = 0 := by simp [offI, hm]
      rw [this] at hi
      have : 0 ≤ sqSum (offI I x) / (K * d) := div_nonneg (sqSum_nonneg _) hKd0.le
      norm_num at hi; linarith
    have hxi : offI I x i = x i := by simp [offI, hiI]
    refine ⟨insert i I, (Finset.card_insert_le _ _).trans (by omega), Or.inr ?_⟩
    rw [sqSum_offI_insert hiI, ← hxi]
    have hS := sqSum_nonneg (offI I x)
    have e1 : sqSum (offI I x) - offI I x i ^ 2 ≤ (1 - 1 / (K * d)) * sqSum (offI I x) := by
      have : sqSum (offI I x) / (K * d) = 1 / (K * d) * sqSum (offI I x) := by ring
      nlinarith
    calc sqSum (offI I x) - offI I x i ^ 2 ≤ (1 - 1 / (K * d)) * sqSum (offI I x) := e1
      _ ≤ (1 - 1 / (K * d)) * ((1 - 1 / (K * d)) ^ k * sqSum x) :=
          mul_le_mul_of_nonneg_left h hq
      _ = (1 - 1 / (K * d)) ^ (k + 1) * sqSum x := by ring

/-! ### Named sub-lemma hypotheses -/

/-- **KS Lemma 2.2 (duality), deterministic.** If `⟨λ, y⟩ ≤ T` for all `λ ⊥ 𝟙` with
`‖L*λ‖_* ≤ 1`, then some symmetric `Δ` with `‖Δ‖_op ≤ T` solves `A_W Δ = y`. -/
def KSDualityLemma : Prop :=
  ∀ (d m : ℕ) (v : Fin m → Fin d → ℝ) (y : Fin m → ℝ) (T : ℝ),
    y ∈ LinearMap.range (centeredMap (features v)) → 0 ≤ T →
    (∀ x : Fin m → ℝ, ∑ i, x i = 0 → NucLe (adjMap v x) 1 → ∑ i, x i * y i ≤ T) →
    ∃ Δ : Mat d, centeredMap (features v) Δ = y ∧ QFBound Δ T

/-- KS (45) good event. -/
def UpperGood (C : ℝ) (v : Fin m → Fin d → ℝ) : Prop :=
  ∀ z : Fin m → ℝ, NucLe (adjMap v z) (C * d * l2 z)

/-- KS (48) good event. -/
def SparseGood (c C0 : ℝ) (v : Fin m → Fin d → ℝ) : Prop :=
  ∀ h : Fin m → ℝ, (suppCard h : ℝ) ≤ C0 * d * Real.log d →
    NucGe (adjMap v h) (c * (Real.sqrt d / Real.log d ^ 4) * l1 h)

/-- KS Proposition 3.4 good event. -/
def LightTailGood (K γ C0 : ℝ) (v : Fin m → Fin d → ℝ) : Prop :=
  ∀ I : Finset (Fin m), (I.card : ℝ) ≤ C0 * d * Real.log d →
    ∀ h t : Fin m → ℝ, (∀ i, i ∉ I → h i = 0) → (∀ i, i ∈ I → t i = 0) → IsLight K d t →
      l1 h ≤ (d : ℝ) ^ (2 / 3 : ℝ) * l2 t → NucGe (adjMap v (h + t)) (γ * d * l2 t)

/-- **Hypothesis (KS Proposition 3.1 (45); ALPTJ Theorem 3.3).** -/
def KSUpperHyp (m : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ Tendsto (fun d => stdGaussianSample d (m d) {v | ¬ UpperGood C v}) atTop (𝓝 0)

/-- **Hypothesis (KS Proposition 3.3 (48)).** -/
def KSSparseHyp (m : ℕ → ℕ) : Prop :=
  ∀ C0 : ℝ, 0 < C0 → ∃ c : ℝ, 0 < c ∧
    Tendsto (fun d => stdGaussianSample d (m d) {v | ¬ SparseGood c C0 v}) atTop (𝓝 0)

/-- **Hypothesis (KS Proposition 3.4).** -/
def KSLightTailHyp (m : ℕ → ℕ) : Prop :=
  ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧ ∀ C0 : ℝ, 0 < C0 →
    Tendsto (fun d => stdGaussianSample d (m d) {v | ¬ LightTailGood K γ C0 v}) atTop (𝓝 0)

/-! ### Deterministic core: KS Theorem 2.3 case analysis -/

theorem sum_mul_le_l2_mul_l2 (x y : Fin m → ℝ) : ∑ i, x i * y i ≤ l2 x * l2 y := by
  unfold l2 sqSum
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _))

theorem sum_mul_le_l1_mul {x y : Fin m → ℝ} {B : ℝ} (hB : ∀ i, |y i| ≤ B) :
    ∑ i, x i * y i ≤ l1 x * B := by
  unfold l1
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  calc x i * y i ≤ |x i * y i| := le_abs_self _
    _ = |x i| * |y i| := abs_mul _ _
    _ ≤ |x i| * B := mul_le_mul_of_nonneg_left (hB i) (abs_nonneg _)

/-- **KS Theorem 2.3 + Theorem 1.9 deduction, deterministic.** -/
theorem exact_core (v : Fin m → Fin d → ℝ) {K γ c C a : ℝ} (k : ℕ) (hγ : 0 < γ) (hc : 0 < c)
    (ha : 0 < a) (hC : 0 ≤ C)
    (hup : ∀ z : Fin m → ℝ, NucLe (adjMap v z) (C * d * l2 z))
    (hsp : ∀ h : Fin m → ℝ, suppCard h ≤ k → NucGe (adjMap v h) (c * a * l1 h))
    (hlt : ∀ I : Finset (Fin m), I.card ≤ k → ∀ h t : Fin m → ℝ, (∀ i, i ∉ I → h i = 0) →
      (∀ i, i ∈ I → t i = 0) → IsLight K d t → l1 h ≤ (d : ℝ) ^ (2 / 3 : ℝ) * l2 t →
      NucGe (adjMap v (h + t)) (γ * d * l2 t))
    (hd2 : (2 : ℝ) ≤ d) (hKd : 1 ≤ K * d) (hpow : (1 - 1 / (K * d)) ^ k ≤ 1 / (d : ℝ) ^ 4)
    (h13 : C * (d : ℝ) ^ (1 / 3 : ℝ) ≤ c / 2 * a) (h13' : (d : ℝ) ^ (1 / 3 : ℝ) ≤ a)
    (x : Fin m → ℝ) (hx : NucLe (adjMap v x) 1) (y : Fin m → ℝ) {B : ℝ}
    (hB : ∀ i, |y i| ≤ B) (hB0 : 0 ≤ B) :
    ∑ i, x i * y i ≤ max ((1 + C / γ) / c) (max (1 / γ) (2 / c)) * (B / a + l2 y / d) := by
  set Kc := max ((1 + C / γ) / c) (max (1 / γ) (2 / c))
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨I, hI, hsh⟩ := greedy_shelling hKd x k
  set h := onI I x
  set t := offI I x
  have hht : h + t = x := onI_add_offI I x
  have hh0 : ∀ i, i ∉ I → h i = 0 := fun i hi => by simp [h, onI, hi]
  have ht0 : ∀ i, i ∈ I → t i = 0 := fun i hi => by simp [t, offI, hi]
  have hsupp : suppCard h ≤ k := (suppCard_onI_le I x).trans hI
  have hl1 := l1_nonneg h
  have hl2 := l2_nonneg t
  -- s₂ ≤ 1
  have hs2 : NucGe (adjMap v x) (c * a * l1 h - C * d * l2 t) := by
    rw [← hht, adjMap_add]
    refine nucGe_add (hsp h hsupp) ?_
    rw [← adjMap_neg, ← l2_neg t]
    exact hup (-t)
  have hs2' := le_of_nucGe_nucLe hs2 hx
  -- the two cases
  have hbound : a * l1 h ≤ Kc ∧ d * l2 t ≤ Kc := by
    by_cases hA : IsLight K d t ∧ l1 h ≤ (d : ℝ) ^ (2 / 3 : ℝ) * l2 t
    · have hs1 := le_of_nucGe_nucLe (by rw [← hht]; exact hlt I hI h t hh0 ht0 hA.1 hA.2) hx
      have e1 : d * l2 t ≤ 1 / γ := by
        rw [le_div_iff₀ hγ]; nlinarith
      have e2 : a * l1 h ≤ (1 + C / γ) / c := by
        rw [le_div_iff₀ hc]
        have : C * d * l2 t ≤ C / γ := by
          have := mul_le_mul_of_nonneg_left e1 hC
          calc C * d * l2 t = C * (d * l2 t) := by ring
            _ ≤ C * (1 / γ) := this
            _ = C / γ := by ring
        nlinarith
      exact ⟨e2.trans (le_max_left _ _),
        e1.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    · -- case B: d ‖t‖₂ ≤ d^(1/3) ‖h‖₁
      have hd13 : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 3 : ℝ) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      have hsplit : (d : ℝ) = (d : ℝ) ^ (1 / 3 : ℝ) * (d : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hd0]; norm_num
      have hB' : d * l2 t ≤ (d : ℝ) ^ (1 / 3 : ℝ) * l1 h := by
        rcases not_and_or.mp hA with hnl | hbig
        · -- not light: small tail
          rcases hsh with hl | hsm
          · exact absurd hl hnl
          have hsq := sqSum_onI_add_offI I x
          have hd4 : (16 : ℝ) ≤ (d : ℝ) ^ 4 := by
            have : (2 : ℝ) ^ 4 ≤ (d : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hd2 4
            norm_num at this; linarith
          have hd4p : (0 : ℝ) < (d : ℝ) ^ 4 := by positivity
          have hT : sqSum t ≤ (sqSum h + sqSum t) / (d : ℝ) ^ 4 := by
            have := hsm.trans (mul_le_mul_of_nonneg_right hpow (sqSum_nonneg x))
            rw [hsq] at this
            calc sqSum t ≤ 1 / (d : ℝ) ^ 4 * (sqSum h + sqSum t) := this
              _ = _ := by ring
          have hT2 : (d : ℝ) ^ 2 * sqSum t ≤ sqSum h := by
            rw [le_div_iff₀ hd4p] at hT
            have hSt := sqSum_nonneg t
            have hSh := sqSum_nonneg h
            have hdd : (d : ℝ) ^ 4 = (d : ℝ) ^ 2 * (d : ℝ) ^ 2 := by ring
            have hd2' : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
            nlinarith
          have hl1sq := sqSum_le_l1_sq h
          have key : (d * l2 t) ^ 2 ≤ ((d : ℝ) ^ (1 / 3 : ℝ) * l1 h) ^ 2 := by
            rw [mul_pow, mul_pow, l2, Real.sq_sqrt (sqSum_nonneg _)]
            have : l1 h ^ 2 ≤ ((d : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * l1 h ^ 2 := by
              have : (1 : ℝ) ≤ ((d : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by nlinarith
              nlinarith [sq_nonneg (l1 h)]
            linarith
          exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp key
        · rw [not_le] at hbig
          have e : (d : ℝ) * l2 t = (d : ℝ) ^ (1 / 3 : ℝ) * ((d : ℝ) ^ (2 / 3 : ℝ) * l2 t) := by
            rw [← mul_assoc, ← hsplit]
          rw [e]
          exact mul_le_mul_of_nonneg_left hbig.le (by positivity)
      have hCt : C * d * l2 t ≤ C * (d : ℝ) ^ (1 / 3 : ℝ) * l1 h := by
        have := mul_le_mul_of_nonneg_left hB' hC
        calc C * d * l2 t = C * (d * l2 t) := by ring
          _ ≤ C * ((d : ℝ) ^ (1 / 3 : ℝ) * l1 h) := this
          _ = _ := by ring
      have hah : a * l1 h ≤ 2 / c := by
        rw [le_div_iff₀ hc]
        have : C * (d : ℝ) ^ (1 / 3 : ℝ) * l1 h ≤ c / 2 * a * l1 h :=
          mul_le_mul_of_nonneg_right h13 hl1
        nlinarith
      have hdt : d * l2 t ≤ 2 / c :=
        hB'.trans ((mul_le_mul_of_nonneg_right h13' hl1).trans hah)
      exact ⟨hah.trans ((le_max_right _ _).trans (le_max_right _ _)),
        hdt.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  -- final estimate
  have hsum : ∑ i, x i * y i = ∑ i, h i * y i + ∑ i, t i * y i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul]; congr 1; exact (congrFun hht i).symm
  have e1 := sum_mul_le_l1_mul (x := h) hB
  have e2 := sum_mul_le_l2_mul_l2 t y
  have hBa : 0 ≤ B / a := div_nonneg hB0 ha.le
  have hyd : 0 ≤ l2 y / d := div_nonneg (l2_nonneg y) hd0.le
  have r1 : l1 h * B = (a * l1 h) * (B / a) := by field_simp
  have r2 : l2 t * l2 y = (d * l2 t) * (l2 y / d) := by field_simp
  rw [hsum]
  calc ∑ i, h i * y i + ∑ i, t i * y i ≤ l1 h * B + l2 t * l2 y := add_le_add e1 e2
    _ = (a * l1 h) * (B / a) + (d * l2 t) * (l2 y / d) := by rw [r1, r2]
    _ ≤ Kc * (B / a) + Kc * (l2 y / d) :=
        add_le_add (mul_le_mul_of_nonneg_right hbound.1 hBa)
          (mul_le_mul_of_nonneg_right hbound.2 hyd)
    _ = Kc * (B / a + l2 y / d) := by ring

/-! ### Eventual scalar conditions -/

theorem one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

theorem eventually_log_pow_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, Real.log d ^ 4 ≤ ε * (d : ℝ) ^ (1 / 6 : ℝ) := by
  have h := (tendsto_logScale_rpow_div_rpow (a := 1 / 6) (by norm_num) 4).eventually_le_const hε
  filter_upwards [h, eventually_ge_atTop 1] with d hd hd1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hpos : 0 < (d : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hd0 _
  rw [div_le_iff₀ hpos] at hd
  have hlog : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
  have hle : Real.log d ≤ logScale d := by rw [logScale_eq_one_add hd1]; linarith
  have : Real.log d ^ 4 ≤ logScale d ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ hlog hle 4
  linarith

/-- The eventual scalar conditions of `exact_core` for `k = ⌈4 K d log d⌉₊`,
`a = √d/(log d)⁴`. -/
theorem eventually_exact_conditions {K c C : ℝ} (hK : 0 < K) (hc : 0 < c) (hC : 0 ≤ C) :
    ∀ᶠ d : ℕ in atTop, (2 : ℝ) ≤ d ∧ 1 ≤ K * d ∧ 0 < Real.log d ∧
      ((⌈4 * K * d * Real.log d⌉₊ : ℕ) : ℝ) ≤ 5 * K * d * Real.log d ∧
      (1 - 1 / (K * d)) ^ ⌈4 * K * d * Real.log d⌉₊ ≤ 1 / (d : ℝ) ^ 4 ∧
      C * (d : ℝ) ^ (1 / 3 : ℝ) ≤ c / 2 * (Real.sqrt d / Real.log d ^ 4) ∧
      (d : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt d / Real.log d ^ 4 := by
  have hKe : ∀ᶠ d : ℕ in atTop, (1 / K + 3 : ℝ) ≤ d :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hKe, eventually_log_pow_le (c / (2 * (C + 1))) (by positivity),
    eventually_log_pow_le 1 one_pos] with d hd h1 h2
  have hd3 : (3 : ℝ) ≤ d := by have : 0 < 1 / K := by positivity
                               linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hKd : 1 ≤ K * d := by
    have : 1 / K ≤ d := by linarith
    rw [div_le_iff₀ hK] at this; linarith
  have hlog1 : 1 ≤ Real.log d := one_le_log_of_three_le hd3
  have hlog : 0 < Real.log d := by linarith
  have hKdl : 1 ≤ K * d * Real.log d := by nlinarith
  have hl4 : 0 < Real.log d ^ 4 := by positivity
  have hsq : Real.sqrt d = (d : ℝ) ^ (1 / 3 : ℝ) * (d : ℝ) ^ (1 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd0]; norm_num
  have h13pos : 0 < (d : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hd0 _
  refine ⟨by linarith, hKd, hlog, ?_, ?_, ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * K * d * Real.log d by positivity)
    nlinarith
  · set q := 1 / (K * d)
    set k := ⌈4 * K * d * Real.log d⌉₊
    have hq0 : 0 ≤ 1 - q := by
      rw [sub_nonneg, div_le_one (by linarith)]; exact hKd
    have hk : 4 * K * d * Real.log d ≤ (k : ℝ) := Nat.le_ceil _
    have hqk : 4 * Real.log d ≤ (k : ℝ) * q := by
      have hKd0 : 0 < K * d := by linarith
      rw [show (k : ℝ) * q = k / (K * d) by simp [q, div_eq_mul_inv], le_div_iff₀ hKd0]
      nlinarith
    calc (1 - q) ^ k ≤ Real.exp (-q) ^ k :=
          pow_le_pow_left₀ hq0 (by linarith [Real.add_one_le_exp (-q)]) k
      _ = Real.exp ((k : ℝ) * (-q)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-(4 * Real.log d)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (d : ℝ) ^ 4 := by
          rw [Real.exp_neg, show 4 * Real.log d = ((4 : ℕ) : ℝ) * Real.log d by norm_num,
            Real.exp_nat_mul, Real.exp_log hd0]; simp
  · rw [mul_div_assoc', le_div_iff₀ hl4]
    have : C * (d : ℝ) ^ (1 / 3 : ℝ) * Real.log d ^ 4 ≤
        (C + 1) * (d : ℝ) ^ (1 / 3 : ℝ) * (c / (2 * (C + 1)) * (d : ℝ) ^ (1 / 6 : ℝ)) := by
      have e1 : C * (d : ℝ) ^ (1 / 3 : ℝ) ≤ (C + 1) * (d : ℝ) ^ (1 / 3 : ℝ) := by nlinarith
      exact mul_le_mul e1 h1 hl4.le (by positivity)
    have e2 : (C + 1) * (d : ℝ) ^ (1 / 3 : ℝ) * (c / (2 * (C + 1)) * (d : ℝ) ^ (1 / 6 : ℝ)) =
        c / 2 * Real.sqrt d := by
      rw [hsq]; field_simp
    linarith
  · rw [le_div_iff₀ hl4, hsq]
    have := mul_le_mul_of_nonneg_left h2 h13pos.le
    linarith

/-! ### Probability assembly: `KSExactifierHyp` from the sub-lemmas -/

/-- On the three good events and the eventual scalar conditions, the exactifier bound holds. -/
theorem exactifierBound_of_good {d m : ℕ} (hm : 0 < m) (v : Fin m → Fin d → ℝ)
    (hdual : KSDualityLemma) {K γ c C : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hC : 0 ≤ C)
    (hU : UpperGood C v) (hS : SparseGood c (5 * K) v) (hL : LightTailGood K γ (5 * K) v)
    (hd2 : (2 : ℝ) ≤ d) (hKd : 1 ≤ K * d) (hlog : 0 < Real.log d)
    (hk : ((⌈4 * K * d * Real.log d⌉₊ : ℕ) : ℝ) ≤ 5 * K * d * Real.log d)
    (hpow : (1 - 1 / (K * d)) ^ ⌈4 * K * d * Real.log d⌉₊ ≤ 1 / (d : ℝ) ^ 4)
    (h13 : C * (d : ℝ) ^ (1 / 3 : ℝ) ≤ c / 2 * (Real.sqrt d / Real.log d ^ 4))
    (h13' : (d : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt d / Real.log d ^ 4) :
    ExactifierBound (max ((1 + C / γ) / c) (max (1 / γ) (2 / c))) v := by
  set Kc := max ((1 + C / γ) / c) (max (1 / γ) (2 / c))
  set k := ⌈4 * K * d * Real.log d⌉₊
  set a := Real.sqrt d / Real.log d ^ 4
  have hd0 : (0 : ℝ) < d := by linarith
  have ha : 0 < a := div_pos (Real.sqrt_pos.mpr hd0) (by positivity)
  have hKc : 0 < Kc := lt_of_lt_of_le (div_pos one_pos hγ)
    ((le_max_left _ _).trans (le_max_right _ _))
  intro y hy B hB
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ⟨0, hm⟩)
  have hlogL : Real.log d ≤ logL d := by
    unfold logL; rw [Real.log_mul (Real.exp_pos 1).ne' hd0.ne', Real.log_exp]; linarith
  have hT0 : 0 ≤ Kc * (Real.sqrt (∑ i, y i ^ 2) / d + logL d ^ 4 * B / Real.sqrt d) := by
    apply mul_nonneg hKc.le
    apply add_nonneg (div_nonneg (Real.sqrt_nonneg _) hd0.le)
    exact div_nonneg (mul_nonneg (by positivity) hB0) (Real.sqrt_nonneg _)
  refine hdual d m v y _ hy hT0 fun x _ hx => ?_
  have hsp : ∀ h : Fin m → ℝ, suppCard h ≤ k → NucGe (adjMap v h) (c * a * l1 h) :=
    fun h hh => hS h (le_trans (by exact_mod_cast hh) hk)
  have hlt : ∀ I : Finset (Fin m), I.card ≤ k → ∀ h t : Fin m → ℝ, (∀ i, i ∉ I → h i = 0) →
      (∀ i, i ∈ I → t i = 0) → IsLight K d t → l1 h ≤ (d : ℝ) ^ (2 / 3 : ℝ) * l2 t →
      NucGe (adjMap v (h + t)) (γ * d * l2 t) :=
    fun I hI => hL I (le_trans (by exact_mod_cast hI) hk)
  have core := exact_core v k hγ hc ha hC hU hsp hlt hd2 hKd hpow h13 h13' x hx y hB hB0
  refine core.trans (mul_le_mul_of_nonneg_left ?_ hKc.le)
  have hBa : B / a ≤ logL d ^ 4 * B / Real.sqrt d := by
    have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
    rw [show B / a = Real.log d ^ 4 * B / Real.sqrt d by
      simp only [a]; field_simp]
    apply div_le_div_of_nonneg_right _ hsd.le
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlog.le hlogL 4) hB0
  have hl2 : l2 y / d = Real.sqrt (∑ i, y i ^ 2) / d := rfl
  linarith

/-- **`KSExactifierHyp` from the KS Section 3 sub-lemmas.** -/
theorem ksExactifierHyp_of_subLemmas {m : ℕ → ℕ} (hm : ∀ᶠ d in atTop, 0 < m d)
    (hdual : KSDualityLemma) (hup : KSUpperHyp m) (hsp : KSSparseHyp m)
    (hlt : KSLightTailHyp m) : KSExactifierHyp m := by
  obtain ⟨C, hC, hCt⟩ := hup
  obtain ⟨K, γ, hK, hγ, hLt⟩ := hlt
  obtain ⟨c, hc, hSt⟩ := hsp (5 * K) (by positivity)
  have hLt' := hLt (5 * K) (by positivity)
  refine ⟨max ((1 + C / γ) / c) (max (1 / γ) (2 / c)),
    lt_of_lt_of_le (div_pos one_pos hγ) ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  have hsum := (hCt.add hSt).add hLt'
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hm, eventually_exact_conditions hK hc hC.le] with d hmd hcond
  obtain ⟨hd2, hKd, hlog, hk, hpow, h13, h13'⟩ := hcond
  have hsub : {v : Fin (m d) → Fin d → ℝ |
      ExactifierBound (max ((1 + C / γ) / c) (max (1 / γ) (2 / c))) v}ᶜ ⊆
      ({v | ¬ UpperGood C v} ∪ {v | ¬ SparseGood c (5 * K) v}) ∪
        {v | ¬ LightTailGood K γ (5 * K) v} := by
    intro v hv
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    exact hv (exactifierBound_of_good hmd v hdual hγ hc hC.le hn.1.1 hn.1.2 hn.2 hd2 hKd hlog
      hk hpow h13 h13')
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))

end EllipsoidFitting.TighterWindow
