import tighter.gordon_minmax

/-!
# Gordon's comparison for expectations of min-max (finite index sets)

`minmax X = min_i max_j X_{ij}`. Under the hypotheses of `gordon_comparison`,
`E minmax(B h) ≤ E minmax(A g)` (`gordon_expectation`).
-/

namespace EllipsoidFitting.TighterWindow

open MeasureTheory ProbabilityTheory Real Matrix Filter Topology

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Nonempty I] [Nonempty J]

/-- `min_i max_j X_{ij}`. -/
noncomputable def minmax (X : I × J → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => Finset.univ.sup' Finset.univ_nonempty fun j => X (i, j)

omit [DecidableEq I] [DecidableEq J] in
lemma le_minmax_iff (X : I × J → ℝ) (c : ℝ) : c ≤ minmax X ↔ ∀ i, ∃ j, c ≤ X (i, j) := by
  simp [minmax, Finset.le_inf'_iff, Finset.le_sup'_iff]

omit [DecidableEq I] [DecidableEq J] in
lemma lt_minmax_iff (X : I × J → ℝ) (c : ℝ) : c < minmax X ↔ ∀ i, ∃ j, c < X (i, j) := by
  simp [minmax, Finset.lt_inf'_iff, Finset.lt_sup'_iff]

omit [DecidableEq I] [DecidableEq J] in
lemma continuous_minmax : Continuous (minmax (I := I) (J := J)) := by
  unfold minmax
  exact Continuous.finset_inf'_apply _ fun i _ =>
    Continuous.finset_sup'_apply _ fun j _ => continuous_apply _

omit [DecidableEq I] [DecidableEq J] in
lemma abs_minmax_le (X : I × J → ℝ) : |minmax X| ≤ ∑ p, |X p| := by
  have hb : ∀ p, |X p| ≤ ∑ q, |X q| := fun p =>
    Finset.single_le_sum (f := fun q => |X q|) (fun q _ => abs_nonneg _) (Finset.mem_univ p)
  obtain ⟨i0⟩ := ‹Nonempty I›
  obtain ⟨j0⟩ := ‹Nonempty J›
  rw [abs_le]
  constructor
  · rw [le_minmax_iff]
    exact fun i => ⟨j0, by linarith [neg_abs_le (X (i, j0)), hb (i, j0)]⟩
  · unfold minmax
    refine (Finset.inf'_le _ (Finset.mem_univ i0)).trans (Finset.sup'_le _ _ fun j _ => ?_)
    exact (le_abs_self _).trans (hb _)

omit [DecidableEq I] [DecidableEq J] in
lemma setOf_lt_minmax {α : Type*} (Φ : α → I × J → ℝ) (c : ℝ) :
    {h | c < minmax (Φ h)} = ⋃ r : ℕ, {h | c + 1 / ((r : ℝ) + 1) ≤ minmax (Φ h)} := by
  ext h
  simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · intro H
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt (sub_pos.2 H)
    exact ⟨r, by linarith⟩
  · rintro ⟨r, hr⟩
    have : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
    linarith

omit [DecidableEq I] [DecidableEq J] in
lemma monotone_setOf_minmax {α : Type*} (Φ : α → I × J → ℝ) (c : ℝ) :
    Monotone fun r : ℕ => {h | c + 1 / ((r : ℝ) + 1) ≤ minmax (Φ h)} := by
  intro a b hab h (hh : c + 1 / ((a : ℝ) + 1) ≤ minmax (Φ h))
  show c + 1 / ((b : ℝ) + 1) ≤ minmax (Φ h)
  have : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
  linarith

/-- Gordon's comparison in min-max form. -/
theorem gordon_comparison_le {k l : ℕ} (A : Matrix (I × J) (Fin k) ℝ) (B : Matrix (I × J) (Fin l) ℝ)
    (hdiag : ∀ p, (A * Aᵀ) p p = (B * Bᵀ) p p)
    (hrow : ∀ i j j', (A * Aᵀ) (i, j) (i, j') ≤ (B * Bᵀ) (i, j) (i, j'))
    (hcross : ∀ i i' j j', i ≠ i' → (B * Bᵀ) (i, j) (i', j') ≤ (A * Aᵀ) (i, j) (i', j'))
    (c : ℝ) :
    stdGaussianPi l {h | c ≤ minmax (B *ᵥ h)} ≤ stdGaussianPi k {g | c ≤ minmax (A *ᵥ g)} := by
  have eA : {g : Fin k → ℝ | c ≤ minmax (A *ᵥ g)} =
      {g | ∀ i, ∃ j, (fun _ : I × J => c) (i, j) ≤ (A *ᵥ g) (i, j)} := by
    ext g; exact le_minmax_iff _ _
  have eB : {h : Fin l → ℝ | c ≤ minmax (B *ᵥ h)} =
      {h | ∀ i, ∃ j, (fun _ : I × J => c) (i, j) ≤ (B *ᵥ h) (i, j)} := by
    ext h; exact le_minmax_iff _ _
  have := gordon_comparison A B hdiag hrow hcross (fun _ => c)
  rw [eA, eB]
  exact this

/-- Gordon's comparison with strict thresholds. -/
theorem gordon_comparison_lt {k l : ℕ} (A : Matrix (I × J) (Fin k) ℝ) (B : Matrix (I × J) (Fin l) ℝ)
    (hdiag : ∀ p, (A * Aᵀ) p p = (B * Bᵀ) p p)
    (hrow : ∀ i j j', (A * Aᵀ) (i, j) (i, j') ≤ (B * Bᵀ) (i, j) (i, j'))
    (hcross : ∀ i i' j j', i ≠ i' → (B * Bᵀ) (i, j) (i', j') ≤ (A * Aᵀ) (i, j) (i', j'))
    (c : ℝ) :
    stdGaussianPi l {h | c < minmax (B *ᵥ h)} ≤ stdGaussianPi k {g | c < minmax (A *ᵥ g)} := by
  rw [setOf_lt_minmax (fun h => B *ᵥ h), setOf_lt_minmax (fun g => A *ᵥ g),
    (monotone_setOf_minmax (fun h => B *ᵥ h) c).measure_iUnion,
    (monotone_setOf_minmax (fun g => A *ᵥ g) c).measure_iUnion]
  exact iSup_mono fun r => gordon_comparison_le A B hdiag hrow hcross _

omit [DecidableEq I] [DecidableEq J] in
lemma integrable_minmax_mulVec {m : ℕ} (C : Matrix (I × J) (Fin m) ℝ) :
    Integrable (fun h => minmax (C *ᵥ h)) (stdGaussianPi m) := by
  have hb : Integrable (fun h : Fin m → ℝ => ∑ p, |(C *ᵥ h) p|) (stdGaussianPi m) :=
    integrable_finsetSum _ fun p _ => (by
      simp only [mulVec, dotProduct]
      exact integrable_finsetSum _ fun c _ => (integrable_coord c).const_mul _ :
        Integrable (fun h : Fin m → ℝ => (C *ᵥ h) p) (stdGaussianPi m)).abs
  refine hb.mono' (continuous_minmax.comp (continuous_mulVec' C)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun h => ?_)
  rw [Real.norm_eq_abs]; exact abs_minmax_le _

lemma lintegral_ofReal_eq_meas_lt {m : ℕ} {Z : (Fin m → ℝ) → ℝ} (hZ : Continuous Z) :
    ∫⁻ x, ENNReal.ofReal (Z x) ∂stdGaussianPi m =
      ∫⁻ t in Set.Ioi 0, stdGaussianPi m {x | t < Z x} := by
  have e : ∀ x, ENNReal.ofReal (Z x) = ENNReal.ofReal (max (Z x) 0) := fun x => by
    rcases le_total (Z x) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  simp_rw [e]
  rw [lintegral_eq_lintegral_meas_lt (f := fun x => max (Z x) 0) _
    (Filter.Eventually.of_forall fun x => le_max_right _ _)
    (Continuous.max hZ continuous_const : Continuous fun x => max (Z x) 0).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  congr 1
  ext x
  simp only [Set.mem_setOf_eq, lt_max_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (not_lt.2 ht.le)
  · exact Or.inl

/-- **Gordon's comparison for expected min-max.** -/
theorem gordon_expectation {k l : ℕ} (A : Matrix (I × J) (Fin k) ℝ) (B : Matrix (I × J) (Fin l) ℝ)
    (hdiag : ∀ p, (A * Aᵀ) p p = (B * Bᵀ) p p)
    (hrow : ∀ i j j', (A * Aᵀ) (i, j) (i, j') ≤ (B * Bᵀ) (i, j) (i, j'))
    (hcross : ∀ i i' j j', i ≠ i' → (B * Bᵀ) (i, j) (i', j') ≤ (A * Aᵀ) (i, j) (i', j')) :
    ∫ h, minmax (B *ᵥ h) ∂stdGaussianPi l ≤ ∫ g, minmax (A *ᵥ g) ∂stdGaussianPi k := by
  have hA := integrable_minmax_mulVec (I := I) (J := J) A
  have hB := integrable_minmax_mulVec (I := I) (J := J) B
  have cA : Continuous fun g => minmax (A *ᵥ g) := continuous_minmax.comp (continuous_mulVec' A)
  have cB : Continuous fun h => minmax (B *ᵥ h) := continuous_minmax.comp (continuous_mulVec' B)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hA,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hB]
  have P1 : ∫⁻ h, ENNReal.ofReal (minmax (B *ᵥ h)) ∂stdGaussianPi l ≤
      ∫⁻ g, ENNReal.ofReal (minmax (A *ᵥ g)) ∂stdGaussianPi k := by
    rw [lintegral_ofReal_eq_meas_lt cA, lintegral_ofReal_eq_meas_lt cB]
    exact lintegral_mono fun t => gordon_comparison_lt A B hdiag hrow hcross t
  have hc : ∀ {m : ℕ} (C : Matrix (I × J) (Fin m) ℝ) (t : ℝ),
      stdGaussianPi m {x | t < -minmax (C *ᵥ x)} = 1 - stdGaussianPi m {x | -t ≤ minmax (C *ᵥ x)} := by
    intro m C t
    have hm : MeasurableSet {x : Fin m → ℝ | -t ≤ minmax (C *ᵥ x)} :=
      measurableSet_le measurable_const
        ((continuous_minmax.comp (continuous_mulVec' C) :
          Continuous fun x => minmax (C *ᵥ x)).measurable)
    rw [← prob_compl_eq_one_sub hm]
    congr 1
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
    constructor <;> intro h <;> linarith
  have P2 : ∫⁻ g, ENNReal.ofReal (-minmax (A *ᵥ g)) ∂stdGaussianPi k ≤
      ∫⁻ h, ENNReal.ofReal (-minmax (B *ᵥ h)) ∂stdGaussianPi l := by
    rw [lintegral_ofReal_eq_meas_lt (Z := fun g => -minmax (A *ᵥ g)) cA.neg,
      lintegral_ofReal_eq_meas_lt (Z := fun h => -minmax (B *ᵥ h)) cB.neg]
    refine lintegral_mono fun t => ?_
    rw [hc A t, hc B t]
    exact tsub_le_tsub_left (gordon_comparison_le A B hdiag hrow hcross (-t)) 1
  have f1 := hA.lintegral_lt_top.ne
  have f2 := hB.lintegral_lt_top.ne
  have f3 := hA.neg.lintegral_lt_top.ne
  have f4 := hB.neg.lintegral_lt_top.ne
  exact sub_le_sub (ENNReal.toReal_mono f1 P1) (ENNReal.toReal_mono f4 P2)

end EllipsoidFitting.TighterWindow
