import tighter.small_ball_hybrid_tail

/-!
# Hybrid small ball: assembly from the expected-supremum bound (worker A10)

`hybridSmallBall_of_expSup`: the named expected-supremum bound `ExpSupBound` (proved separately in
`tighter/small_ball_hybrid_sym.lean` as `Sym.integral_iSup_devFam_le`) implies A08's
`HybridSmallBallHyp (10^14) (1/16384) 2 (1/30000000) 10000`.

Steps: rate bound `hybRate_le`; countable dense subset of the normalized set; per-`N` tail
`Tail.tail_iSup_devFam`; monotone union; the deterministic reduction
`Det.smallBallGoodAbsLOO_of_devZ`; numerics.
-/

open MeasureTheory Matrix Finset Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow.Hybrid

open EllipsoidFitting EllipsoidFitting.TighterWindow

variable {d n : ℕ}

/-- The expected-supremum bound for finite normalized families (a named `Prop`). -/
def ExpSupBound : Prop :=
  ∀ {d n N : ℕ}, 0 < d → 0 < n → ∀ (p : Fin n → Bool) (i : Fin n)
    (R : Fin N → SqMat d) (b : Fin N → ℝ) {τ : ℝ}, 0 ≤ τ → (∀ k, (R k).PosSemidef) →
    (∀ k, (R k).trace ≤ τ) → (∀ k, |b k| ≤ 1) →
    Integrable (fun x => ⨆ κ, devFam p i R b κ x) (Measure.pi fun _ : Fin n => seedLaw d) ∧
    ∫ x, (⨆ κ, devFam p i R b κ x) ∂(Measure.pi fun _ : Fin n => seedLaw d) ≤ hybRate n d τ

/-! ### The rate -/

theorem hybRate_le (hd : 0 < d) (hn : (d : ℝ) ^ 2 / 9 ≤ n) {T : ℝ} (hT : 0 < T) :
    hybRate n d (d / Real.sqrt T) ≤ 6 / d + 7200 / Real.sqrt T := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  set sn := Real.sqrt n
  set sd := Real.sqrt d
  set sT := Real.sqrt T
  have hsn : 0 < sn := Real.sqrt_pos.mpr hn0
  have hsd : 0 < sd := Real.sqrt_pos.mpr (by linarith)
  have hsT : 0 < sT := Real.sqrt_pos.mpr hT
  have hnn : sn * sn = n := Real.mul_self_sqrt hn0.le
  have hdd : sd * sd = d := Real.mul_self_sqrt (by linarith)
  have hdn : (d : ℝ) ≤ 3 * sn := by
    by_contra hc
    push Not at hc
    nlinarith
  unfold hybRate
  rw [Real.sqrt_mul hn0.le]
  have e : 2 / (n : ℝ) * (sn + d / sT * (200 * (sn * sd + d) / sd + 400 * sn)) =
      2 / sn + 400 * (d / (sn * sT)) + 400 * (d * sd / (n * sT)) + 800 * (d / (sn * sT)) := by
    rw [← hnn]
    field_simp
    rw [← hdd]
    ring
  rw [e]
  have t0 : 2 / sn ≤ 6 / d := by
    rw [div_le_div_iff₀ hsn (by linarith)]; linarith
  have t1 : d / (sn * sT) ≤ 3 / sT := by
    rw [div_le_div_iff₀ (by positivity) hsT]; nlinarith
  have t2 : d * sd / (n * sT) ≤ 9 / sT := by
    rw [div_le_div_iff₀ (by positivity) hsT]
    have h1 : (d : ℝ) * sd ≤ (d : ℝ) ^ 2 := by
      have : sd ≤ d := by nlinarith
      nlinarith
    nlinarith
  have : 7200 / sT = 400 * (3 / sT) + 400 * (9 / sT) + 800 * (3 / sT) := by ring
  rw [this]
  linarith

/-! ### Continuity in the parameter and in the rows -/

theorem continuous_frobPair_left (R : SqMat d) : Continuous fun z : SqMat d => frobPair z R := by
  simp only [frobPair_apply]; fun_prop

theorem continuous_devZ (p : Fin n → Bool) (i : Fin n) (R : SqMat d) (c : ℝ) :
    Continuous (Det.devZ p i R c) := by
  have h : Continuous fun Z : Fin n → SqMat d =>
      ∑ j ∈ Finset.univ.erase i, (popRow d (p j) R c - |c - frobPair (Z j) R|) :=
    continuous_finsetSum (Finset.univ.erase i) (f := fun j (Z : Fin n → SqMat d) =>
      popRow d (p j) R c - |c - frobPair (Z j) R|) fun j _ =>
      continuous_const.sub (continuous_const.sub
        ((continuous_frobPair_left R).comp (continuous_apply j))).abs
  exact continuous_const.mul h

theorem continuousOn_devZ (hd : 0 < d) (p : Fin n → Bool) (i : Fin n) (Z : Fin n → SqMat d) :
    ContinuousOn (fun q : SqMat d × ℝ => Det.devZ p i q.1 q.2 Z) {q | q.1.IsHermitian} := by
  have h : ContinuousOn (fun q : SqMat d × ℝ =>
      ∑ j ∈ Finset.univ.erase i, (popRow d (p j) q.1 q.2 - |q.2 - frobPair (Z j) q.1|))
      {q | q.1.IsHermitian} :=
    continuousOn_finsetSum (Finset.univ.erase i) (f := fun j (q : SqMat d × ℝ) =>
      popRow d (p j) q.1 q.2 - |q.2 - frobPair (Z j) q.1|) fun j _ =>
      (Pop.continuousOn_popRow hd (p j)).sub
        ((continuous_snd.sub (((frobPair (Z j)).continuous_of_finiteDimensional).comp
          continuous_fst)).abs.continuousOn)
  exact continuousOn_const.mul h

/-! ### Numerics -/

theorem exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le hx (by linarith [Real.add_one_le_exp x])

theorem lipC_sq_le (hd : 0 < d) (hn : (d : ℝ) ^ 2 / 9 ≤ n) : Tail.lipC n d ^ 2 ≤ 225 / d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hsd1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr hd1
  have hnn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hdd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (by linarith)
  unfold Tail.lipC
  rw [Real.sqrt_mul hn0.le]
  have hL : (2 * (2 * (Real.sqrt n * Real.sqrt d)) + Real.sqrt n) / n ≤
      5 * Real.sqrt d / Real.sqrt n := by
    rw [div_le_div_iff₀ hn0 hsn]
    have e1 : (2 * (2 * (Real.sqrt n * Real.sqrt d)) + Real.sqrt n) * Real.sqrt n =
        4 * (Real.sqrt n * Real.sqrt n) * Real.sqrt d + Real.sqrt n * Real.sqrt n := by ring
    rw [e1, hnn]
    nlinarith
  have h0 : 0 ≤ (2 * (2 * (Real.sqrt n * Real.sqrt d)) + Real.sqrt n) / n := by positivity
  calc ((2 * (2 * (Real.sqrt n * Real.sqrt d)) + Real.sqrt n) / n) ^ 2
      ≤ (5 * Real.sqrt d / Real.sqrt n) ^ 2 := pow_le_pow_left₀ h0 hL 2
    _ = 25 * d / n := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hn0.le]; norm_num
    _ ≤ 225 / d := by
        rw [div_le_div_iff₀ hn0 (by linarith)]; nlinarith

/-! ### The normalized set -/

/-- `{(R, c) | R ⪰ 0, Tr R ≤ τ, frobRidge R + c² ≤ 1}`. -/
def normSetH (d : ℕ) (τ : ℝ) : Set (SqMat d × ℝ) :=
  {q | q.1.PosSemidef ∧ q.1.trace ≤ τ ∧ frobRidge q.1 + q.2 ^ 2 ≤ 1}

theorem abs_le_one_of_normSetH {τ : ℝ} {q : SqMat d × ℝ} (hq : q ∈ normSetH d τ) :
    |q.2| ≤ 1 := by
  have h := hq.2.2
  have := frobRidge_nonneg q.1
  rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_one]
  linarith

/-! ### Assembly -/

set_option maxHeartbeats 1000000 in
theorem hybridLaw_bad_le (hsym : ExpSupBound) (hd : 10000 ≤ d) (hn : (d : ℝ) ^ 2 / 9 ≤ n)
    (p : Fin n → Bool) (i : Fin n) :
    Stretch.hybridLaw d n p {Z | ¬ Stretch.SmallBallGoodAbsLOO (10 ^ 14) (1 / 16384) Z i} ≤
      ENNReal.ofReal (2 * Real.exp (-((1 / 30000000 : ℝ) * d))) := by
  have hd0 : 0 < d := by omega
  have hd1 : (10000 : ℝ) ≤ d := by exact_mod_cast hd
  have hnR : (10000 : ℝ) ≤ n := by nlinarith
  have hn2 : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  set A : ℝ := 10 ^ 14 with hAdef
  have hA : 0 < A := by norm_num
  have hsA : Real.sqrt A = 10 ^ 7 := by
    rw [hAdef, show (10 : ℝ) ^ 14 = (10 ^ 7) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set τ : ℝ := d / Real.sqrt A
  have hτ : 0 ≤ τ := by positivity
  set a : ℝ := 1 / 128
  set U := normSetH d τ
  set P := Measure.pi fun _ : Fin n => seedLaw d
  have : SecondCountableTopology (SqMat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hUH : U ⊆ {q | q.1.IsHermitian} := fun q hq => hq.1.isHermitian
  obtain ⟨U0, hU0c, hU0d⟩ := TopologicalSpace.exists_countable_dense (α := U)
  have hUne : Nonempty U := ⟨⟨(0, 0), PosSemidef.zero, by simp [hτ], by simp [frobRidge]⟩⟩
  obtain ⟨e, he⟩ := hU0c.exists_eq_range hU0d.nonempty
  set BZ : ℕ → Set (Fin n → SqMat d) :=
    fun N => {Z | ∃ k ≤ N, a < Det.devZ p i (e k).1.1 (e k).1.2 Z}
  have hBmono : Monotone BZ := fun N M hNM Z ⟨k, hk, h⟩ => ⟨k, hk.trans hNM, h⟩
  have hBm : ∀ N, MeasurableSet (BZ N) := by
    intro N
    have : BZ N = ⋃ k, ⋃ (_ : k ≤ N), {Z | a < Det.devZ p i (e k).1.1 (e k).1.2 Z} := by
      ext Z; simp [BZ]
    rw [this]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (continuous_devZ p i _ _).measurable
  -- the numerical rate
  have hrate : hybRate n d τ + Real.exp (-((n : ℝ) * d / 2)) + a / 2 ≤ a := by
    have h1 : hybRate n d τ ≤ 6 / d + 7200 / Real.sqrt A := hybRate_le hd0 hn hA
    rw [hsA] at h1
    have h2 : Real.exp (-((n : ℝ) * d / 2)) ≤ 2 / d := by
      refine (exp_neg_le_inv (by positivity)).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
    have h3 : 6 / (d : ℝ) ≤ 6 / 10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd1
    have h4 : 2 / (d : ℝ) ≤ 2 / 10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd1
    simp only [a]
    have : hybRate n d τ ≤ 6 / d + 7200 / 10 ^ 7 := h1
    norm_num at this ⊢
    linarith
  -- per-N bound
  set bound : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((n : ℝ) * d / 2))) +
    ENNReal.ofReal (Real.exp (-(a / 2) ^ 2 / (2 * Tail.lipC n d ^ 2)))
  have hBle : ∀ N, Stretch.hybridLaw d n p (BZ N) ≤ bound := by
    intro N
    let RN : Fin (N + 1) → SqMat d := fun k => (e k).1.1
    let bN : Fin (N + 1) → ℝ := fun k => (e k).1.2
    have hRN : ∀ k, (RN k).PosSemidef := fun k => (e k).2.1
    have hRt : ∀ k, (RN k).trace ≤ τ := fun k => (e k).2.2.1
    have hRb : ∀ k, frobRidge (RN k) + bN k ^ 2 ≤ 1 := fun k => (e k).2.2.2
    have hb1 : ∀ k, |bN k| ≤ 1 := fun k => abs_le_one_of_normSetH (e k).2
    have hE := (hsym hd0 hn0 p i RN bN hτ hRN hRt hb1).2
    have htail := Tail.tail_iSup_devFam hd0 hn0 p i RN bN hRN hRb hE hrate (by norm_num)
    have hrows : Measurable (fun x : Fin n → Seed d => fun j => rowMap d (p j) (x j)) :=
      measurable_pi_iff.mpr fun j => (Laws.measurable_rowMap d (p j)).comp (measurable_pi_apply j)
    rw [Laws.hybridLaw_eq_map, Measure.map_apply hrows (hBm N)]
    refine le_trans (measure_mono ?_) htail
    rintro x ⟨k, hk, hlt⟩
    simp only [Set.mem_ofPred_eq]
    refine lt_of_lt_of_le hlt (le_trans (le_of_eq ?_)
      (le_ciSup (Set.finite_range _).bddAbove (some ⟨k, Nat.lt_succ_of_le hk⟩)))
    rfl
  -- the cover
  have hcover : {Z : Fin n → SqMat d | ¬ Stretch.SmallBallGoodAbsLOO A (1 / 16384) Z i} ⊆
      ⋃ N, BZ N := by
    intro Z hZ
    by_contra hne
    apply hZ
    refine Det.smallBallGoodAbsLOO_of_devZ hd0 hn2 p i hA Z fun R c hR htr hRc => ?_
    by_contra hlt
    push Not at hlt
    have hopen : IsOpen {u : U | a < Det.devZ p i u.1.1 u.1.2 Z} := by
      have hc : Continuous fun u : U => Det.devZ p i u.1.1 u.1.2 Z :=
        ((continuousOn_devZ hd0 p i Z).mono hUH).domRestrict
      exact isOpen_lt continuous_const hc
    obtain ⟨u, hu0, hu⟩ := hU0d.exists_mem_open hopen ⟨⟨(R, c), hR, htr, hRc⟩, hlt⟩
    rw [he] at hu0
    obtain ⟨k, rfl⟩ := hu0
    exact hne (Set.mem_iUnion.mpr ⟨k, k, le_rfl, hu⟩)
  -- final numerics
  have hfin : bound ≤ ENNReal.ofReal (2 * Real.exp (-((1 / 30000000 : ℝ) * d))) := by
    have hq := Real.exp_pos (-((1 / 30000000 : ℝ) * d))
    rw [two_mul, ENNReal.ofReal_add hq.le hq.le]
    refine add_le_add (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    · nlinarith
    · have hL2 := lipC_sq_le hd0 hn
      have hLp : 0 < Tail.lipC n d := by unfold Tail.lipC; positivity
      have hL2p : 0 < Tail.lipC n d ^ 2 := by positivity
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      have : (1 / 30000000 : ℝ) * d * (2 * Tail.lipC n d ^ 2) ≤
          (1 / 30000000 : ℝ) * d * (2 * (225 / d)) := by gcongr
      have e2 : (1 / 30000000 : ℝ) * d * (2 * (225 / d)) = 450 / 30000000 := by
        field_simp; norm_num
      simp only [a]
      norm_num at this e2 ⊢
      linarith
  calc Stretch.hybridLaw d n p {Z | ¬ Stretch.SmallBallGoodAbsLOO A (1 / 16384) Z i}
      ≤ Stretch.hybridLaw d n p (⋃ N, BZ N) := measure_mono hcover
    _ = ⨆ N, Stretch.hybridLaw d n p (BZ N) := hBmono.measure_iUnion
    _ ≤ bound := iSup_le hBle
    _ ≤ _ := hfin

/-- **Hybrid small ball (Lemma B), from the expected-supremum bound.** -/
theorem hybridSmallBallHyp_of_expSup (hsym : ExpSupBound) :
    Stretch.HybridSmallBallHyp (10 ^ 14) (1 / 16384) 2 (1 / 30000000) 10000 := by
  intro d n hd hn p i
  have h := hybridLaw_bad_le hsym hd hn p i
  convert h using 3

end EllipsoidFitting.TighterWindow.Hybrid
