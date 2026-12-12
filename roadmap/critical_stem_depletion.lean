import graph.finite.matching_sparse_count

/-! # Lower bounds for the finite-label backtracking correction

The coefficient lost through occupied labels has a lower bound in terms of
the numbers already used and still requested. To transfer a lower bound
on its first moment to a probability, the second moment must also be bounded.
-/

open MeasureTheory
namespace EllipsoidFitting.Roadmap.Backtrack

/-- A lower bound on the first moment and an upper bound on the second
moment force a fixed probability of exceeding one quarter of the scale. -/
theorem lower_tail_of_two_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hm : Measurable Z) (hi : Integrable Z μ)
    (hi₂ : Integrable (fun x => (Z x)^2) μ) {u A : ℝ} (hu : 0 < u) (hA : 0 < A)
    (h₁ : u/2 ≤ ∫ x, Z x ∂μ) (h₂ : (∫ x, (Z x)^2 ∂μ) ≤ 3*A*u^2) :
    ENNReal.ofReal (1/(48*A)) ≤ μ {x | u/4 < Z x} := by
  let T := {x | u/4 < Z x}
  have hmT : MeasurableSet T := measurableSet_lt measurable_const hm
  have hI : Integrable (T.indicator (fun _ : Ω => 6*A*u)) μ :=
    (integrable_const _).indicator hmT
  have hs : 0 < 24*A*u := by positivity
  have hpoint (x : Ω) :
      Z x ≤ u/4 + (Z x)^2/(24*A*u) + T.indicator (fun _ => 6*A*u) x := by
    by_cases h : x ∈ T
    · rw [Set.indicator_of_mem h]
      have hw : Z x ≤ (Z x)^2/(24*A*u) + 6*A*u := by
        apply (sub_le_iff_le_add).mp
        apply (le_div_iff₀ hs).mpr
        nlinarith only [sq_nonneg (Z x-12*A*u)]
      linarith
    · rw [Set.indicator_of_notMem h]
      have hh : Z x ≤ u/4 := le_of_not_gt h
      linarith only [hh,div_nonneg (sq_nonneg (Z x)) hs.le]
  have hsum := integral_mono hi (((integrable_const (u/4)).add (hi₂.div_const _)).add hI) hpoint
  rw [integral_add' ((integrable_const _).add (hi₂.div_const _)) hI,
    integral_add' (integrable_const _) (hi₂.div_const _),integral_div (24*A*u) (fun x => (Z x)^2),
    integral_indicator_const _ hmT,integral_const, probReal_univ,one_smul,smul_eq_mul] at hsum
  have hsmall : (∫ x, (Z x)^2 ∂μ)/(24*A*u) ≤ u/8 := by
    apply (div_le_iff₀ hs).mpr
    convert h₂ using 1 <;> ring
  have htail : 1/(48*A) ≤ μ.real T := by
    apply (div_le_iff₀ (by positivity : 0 < 48*A)).mpr
    apply le_of_mul_le_mul_right (a := u) _ hu
    nlinarith only [h₁,hsum,hsmall]
  rw [← ofReal_measureReal (μ := μ) (s := T)]
  exact ENNReal.ofReal_le_ofReal htail

/-- When the expected number of contacts with the preoccupied labels is at
most one, half this expected number is a lower bound for the depletion. -/
theorem extension_loss_lower {n a b : ℕ} (hn : 0 < n) (ha : a ≤ n) (hab : a*b ≤ n) :
    (a:ℝ)*b/(2*n) ≤ 1-Graph.finiteExtensionRatio n a b := by
  unfold Graph.finiteExtensionRatio
  let x := (a:ℝ)/n
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hle : x ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast ha)
  have hb : (b:ℝ)*x ≤ 1 := by
    dsimp [x]
    rw [← mul_div_assoc,div_le_one hn',mul_comm]
    exact_mod_cast hab
  have hbase : ((n-a : ℕ):ℝ)/(n:ℝ) = 1-x := by
    rw [Nat.cast_sub ha]
    dsimp [x]
    field_simp
  have hfac : ((n-a).descFactorial b : ℝ)/(n:ℝ)^b ≤ (1-x)^b := by
    rw [← hbase,div_pow]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow (n-a) b) (by positivity)
  have hpos : 0 < 1+(b:ℝ)*x := by positivity
  have hprod : (1-x)^b*(1+(b:ℝ)*x) ≤ 1 := calc
    _ ≤ (1-x)^b*(1+x)^b :=
      mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith : (-2:ℝ)≤ x) b)
        (pow_nonneg (sub_nonneg.mpr hle) _)
    _ = ((1-x)*(1+x))^b := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hle) (by positivity))
      (by nlinarith only [sq_nonneg x])
  have hrat := ((le_div_iff₀ hpos).mpr hprod)
  have halg : (b:ℝ)*x/2 ≤ 1-1/(1+(b:ℝ)*x) := by
    have hh : (b:ℝ)*x * ((b:ℝ)*x) ≤ (b:ℝ)*x :=
      (mul_le_mul_of_nonneg_left hb (mul_nonneg (Nat.cast_nonneg _) hx)).trans_eq (mul_one _)
    field_simp
    nlinarith only [hh]
  have heq : (a:ℝ)*b/(2*n)=(b:ℝ)*x/2 := by dsimp [x]; ring
  rw [heq]
  linarith only [halg,hrat,hfac]

end EllipsoidFitting.Roadmap.Backtrack
