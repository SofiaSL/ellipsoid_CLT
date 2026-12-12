import tighter.small_ball_hybrid_det
import tighter.small_ball_hybrid_lip
import tighter.small_ball_hybrid_laws
import tighter.small_ball_hybrid_conc

/-!
# Hybrid small ball: the tail of the finite-family supremum (worker A10)

`tail_iSup_devFam`: for a finite normalized family `(R k, b k)` (`R k ⪰ 0`,
`frobRidge (R k) + (b k)² ≤ 1`), if the expected supremum is at most `m` and
`m + exp(−nd/2) + a/2 ≤ a`, then
`P(a < sup_κ devFam κ) ≤ exp(−nd/2) + exp(−(a/2)²/(2L²))`, `L = (4√(nd) + √n)/n`.

Proof: Gaussian concentration (`Conc.tail_of_lipschitzOn`) of the flattened supremum, which is
`L`-Lipschitz on the diagonal-energy ball `{diagEnergy ≤ 4nd}` (`Lip.abs_devH_sub_le`), whose
complement has probability `≤ exp(−nd/2)` (`Laws.diagEnergy_tail`).
-/

open MeasureTheory Matrix Finset
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow.Hybrid.Tail

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Hybrid

variable {d n : ℕ}

theorem isSymm_of_posSemidef {R : SqMat d} (hR : R.PosSemidef) : R.IsSymm := by
  have h := hR.isHermitian
  unfold Matrix.IsHermitian at h
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

theorem abs_iSup_sub_iSup_le {ι : Type*} [Finite ι] [Nonempty ι] (f g : ι → ℝ) {M : ℝ}
    (h : ∀ κ, |f κ - g κ| ≤ M) : |(⨆ κ, f κ) - ⨆ κ, g κ| ≤ M := by
  have hf : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  have hg : BddAbove (Set.range g) := (Set.finite_range g).bddAbove
  rw [abs_le]; constructor
  · have : (⨆ κ, g κ) ≤ (⨆ κ, f κ) + M := ciSup_le fun κ => by
      have := (abs_le.mp (h κ)).1
      have := le_ciSup hf κ
      linarith
    linarith
  · have : (⨆ κ, f κ) ≤ (⨆ κ, g κ) + M := ciSup_le fun κ => by
      have := (abs_le.mp (h κ)).2
      have := le_ciSup hg κ
      linarith
    linarith

theorem continuous_rowFun (d : ℕ) (b : Bool) (R : SqMat d) (c : ℝ) :
    Continuous (rowFun d b R c) :=
  (continuous_const.sub (Pop.continuous_frobPair_rowMap d b R)).abs

theorem continuous_devH (p : Fin n → Bool) (i : Fin n) (R : SqMat d) (c : ℝ) :
    Continuous (devH p i R c) := by
  have h : Continuous fun x : Fin n → Seed d =>
      ∑ j ∈ Finset.univ.erase i, (popRow d (p j) R c - rowFun d (p j) R c (x j)) :=
    continuous_finsetSum (Finset.univ.erase i) (f := fun j (x : Fin n → Seed d) =>
      popRow d (p j) R c - rowFun d (p j) R c (x j)) fun j _ =>
      continuous_const.sub ((continuous_rowFun d (p j) R c).comp (continuous_apply j))
  exact continuous_const.mul h

theorem measurable_iSup_devFam {N : ℕ} (p : Fin n → Bool) (i : Fin n) (R : Fin N → SqMat d)
    (b : Fin N → ℝ) : Measurable fun x => ⨆ κ, devFam p i R b κ x := by
  refine Measurable.iSup fun κ => ?_
  rcases κ with _ | k
  · exact measurable_const
  · exact (continuous_devH p i (R k) (b k)).measurable

theorem iSup_devFam_nonneg {N : ℕ} (p : Fin n → Bool) (i : Fin n) (R : Fin N → SqMat d)
    (b : Fin N → ℝ) (x : Fin n → Seed d) : 0 ≤ ⨆ κ, devFam p i R b κ x :=
  le_trans (le_of_eq (by simp [devFam])) (le_ciSup (Set.finite_range _).bddAbove none)

theorem devH_le_one (hd : 0 < d) (p : Fin n → Bool) (i : Fin n) {R : SqMat d}
    (hR : R.PosSemidef) {c : ℝ} (hRc : frobRidge R + c ^ 2 ≤ 1) (x : Fin n → Seed d) :
    devH p i R c x ≤ 1 := by
  unfold devH
  have hpop : ∀ j, popRow d (p j) R c - rowFun d (p j) R c (x j) ≤ 1 := fun j => by
    have h1 := Pop.popRow_upper hd hR.isHermitian (p j) c
    have h2 : Real.sqrt (frobRidge R + c ^ 2) ≤ 1 := Real.sqrt_le_one.mpr hRc
    have h3 : 0 ≤ rowFun d (p j) R c (x j) := abs_nonneg _
    linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : ∑ j ∈ Finset.univ.erase i, (popRow d (p j) R c - rowFun d (p j) R c (x j)) ≤ n := by
    refine (Finset.sum_le_sum fun j _ => hpop j).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  rw [div_mul_eq_mul_div, one_mul, div_le_one hn']
  exact hs

theorem iSup_devFam_le_one (hd : 0 < d) {N : ℕ} (p : Fin n → Bool) (i : Fin n)
    (R : Fin N → SqMat d) (b : Fin N → ℝ) (hR : ∀ k, (R k).PosSemidef)
    (hRb : ∀ k, frobRidge (R k) + b k ^ 2 ≤ 1) (x : Fin n → Seed d) :
    (⨆ κ, devFam p i R b κ x) ≤ 1 := by
  refine ciSup_le fun κ => ?_
  rcases κ with _ | k
  · simp [devFam]
  · exact devH_le_one hd p i (hR k) (hRb k) x

/-- The Lipschitz constant. -/
noncomputable def lipC (n d : ℕ) : ℝ := (2 * (2 * Real.sqrt ((n : ℝ) * d)) + Real.sqrt n) / n

theorem tail_iSup_devFam (hd : 0 < d) (hn : 0 < n) {N : ℕ} (p : Fin n → Bool) (i : Fin n)
    (R : Fin N → SqMat d) (b : Fin N → ℝ) (hR : ∀ k, (R k).PosSemidef)
    (hRb : ∀ k, frobRidge (R k) + b k ^ 2 ≤ 1) {m a : ℝ}
    (hE : ∫ x, (⨆ κ, devFam p i R b κ x) ∂(Measure.pi fun _ : Fin n => seedLaw d) ≤ m)
    (hm : m + Real.exp (-((n : ℝ) * d / 2)) + a / 2 ≤ a) (ha : 0 ≤ a) :
    (Measure.pi fun _ : Fin n => seedLaw d) {x | a < ⨆ κ, devFam p i R b κ x} ≤
      ENNReal.ofReal (Real.exp (-((n : ℝ) * d / 2))) +
        ENNReal.ofReal (Real.exp (-(a / 2) ^ 2 / (2 * lipC n d ^ 2))) := by
  set P := Measure.pi fun _ : Fin n => seedLaw d
  set F0 : (Fin n → Seed d) → ℝ := fun x => ⨆ κ, devFam p i R b κ x
  set Ng := n * (d * d)
  set F : (Fin Ng → ℝ) → ℝ := fun y => F0 (flatSeed d n y)
  have hflat := Laws.map_flatSeed d n
  have hflm := Laws.measurable_flatSeed d n
  have hF0m : Measurable F0 := measurable_iSup_devFam p i R b
  have hFm : Measurable F := hF0m.comp hflm
  set ρ := 2 * Real.sqrt ((n : ℝ) * d)
  have hρ : 0 ≤ ρ := by positivity
  have hρ2 : ρ ^ 2 = 4 * (n : ℝ) * d := by
    simp only [ρ, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n * d)]; ring
  set K : Set (Fin Ng → ℝ) := {y | diagEnergy (flatSeed d n y) ≤ 4 * (n : ℝ) * d}
  have hKm : MeasurableSet K :=
    measurableSet_le ((Laws.measurable_diagEnergy d n).comp hflm) measurable_const
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < lipC n d := by unfold lipC; positivity
  have hlip : ∀ x ∈ K, ∀ y ∈ K, |F x - F y| ≤ lipC n d * Real.sqrt (∑ c, (x c - y c) ^ 2) := by
    intro x hx y hy
    rw [← Laws.sum_sq_flatSeed d n x y]
    refine abs_iSup_sub_iSup_le _ _ fun κ => ?_
    rcases κ with _ | k
    · simp only [devFam, Option.elim, sub_self, abs_zero]; positivity
    · have hx' : diagEnergy (flatSeed d n x) ≤ ρ ^ 2 := by rw [hρ2]; exact hx
      have hy' : diagEnergy (flatSeed d n y) ≤ ρ ^ 2 := by rw [hρ2]; exact hy
      have hRf : frobRidge (R k) ≤ 1 := by nlinarith [hRb k, sq_nonneg (b k)]
      exact Lip.abs_devH_sub_le hd p i (isSymm_of_posSemidef (hR k)) hRf (b k) hρ hx' hy'
  have hconc := Conc.tail_of_lipschitzOn hFm (fun y => iSup_devFam_nonneg p i R b _)
    (fun y => iSup_devFam_le_one hd p i R b hR hRb _) hKm hL hlip (t := a / 2) (by positivity)
  -- expectation
  have hEF : ∫ y, F y ∂stdGaussianPi Ng = ∫ x, F0 x ∂P := by
    show ∫ y, F0 (flatSeed d n y) ∂stdGaussianPi Ng = _
    rw [← integral_map hflm.aemeasurable hF0m.aestronglyMeasurable, hflat]
  -- the complement of the ball
  have hKc : stdGaussianPi Ng Kᶜ ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) * d / 2))) := by
    have hsub : Kᶜ ⊆ flatSeed d n ⁻¹' {x | 4 * (n : ℝ) * d ≤ diagEnergy x} := by
      intro y hy
      simp only [K, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy
      exact hy.le
    refine (measure_mono hsub).trans ?_
    rw [← Measure.map_apply hflm (measurableSet_le measurable_const
      (Laws.measurable_diagEnergy d n)), hflat]
    exact Laws.diagEnergy_tail d n
  have hKcr : (stdGaussianPi Ng).real Kᶜ ≤ Real.exp (-((n : ℝ) * d / 2)) :=
    ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hKc
  -- the event inclusion
  have hsub : flatSeed d n ⁻¹' {x | a < F0 x} ⊆
      {y | (∫ z, F z ∂stdGaussianPi Ng) + (stdGaussianPi Ng).real Kᶜ + a / 2 ≤ F y} := by
    intro y hy
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hy ⊢
    rw [hEF]
    have : (∫ x, F0 x ∂P) + (stdGaussianPi Ng).real Kᶜ + a / 2 ≤ a := by linarith
    exact this.trans hy.le
  have hmeas : MeasurableSet {x | a < F0 x} := measurableSet_lt measurable_const hF0m
  calc P {x | a < ⨆ κ, devFam p i R b κ x} = P {x | a < F0 x} := rfl
    _ = stdGaussianPi Ng (flatSeed d n ⁻¹' {x | a < F0 x}) := by
        rw [← Measure.map_apply hflm hmeas, hflat]
    _ ≤ _ := (measure_mono hsub).trans hconc
    _ ≤ _ := by
        gcongr

end EllipsoidFitting.TighterWindow.Hybrid.Tail
