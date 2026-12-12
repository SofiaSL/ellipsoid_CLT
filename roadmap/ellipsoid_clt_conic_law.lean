import roadmap.ellipsoid_clt_section_transform
import roadmap.ellipsoid_clt_crossing
import roadmap.ellipsoid_clt_cone_cut

/-!
# Recovering the conic intrinsic volumes from Gaussian sections

For a cone admitting a strictly positive linear functional, define the tail
at each positive degree as the midpoint of two consecutive probabilities
of a nonzero Gaussian section. Repeatedly applying the one-cut transform
until the cone is trivial identifies the generating polynomial. This proves
both the projection-energy mixture formula and the interlacing inequalities.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.SectionCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (K : SectionCone E)

def mid (j : ℕ) := (K.crossing j + K.crossing (j+1)) / 2

def tail : ℕ → ℝ
  | 0 => 1
  | j+1 => K.mid j

theorem tail_anti : Antitone K.tail := by
  apply antitone_nat_of_succ_le
  intro k
  cases k with
  | zero =>
    rw [tail, tail, mid]
    linarith [K.crossing_le_one 0, K.crossing_le_one 1]
  | succ k =>
    rw [tail, tail, mid, mid]
    linarith [K.crossing_antitone (show k ≤ k+1+1 by omega)]

theorem interlace (k : ℕ) :
    K.tail (k+1) ≤ K.crossing k ∧ K.crossing k ≤ K.tail k := by
  constructor
  · rw [tail, mid]
    linarith [K.crossing_antitone (Nat.le_succ k)]
  · cases k with
    | zero => exact K.crossing_le_one 0
    | succ k =>
      rw [tail, mid]
      linarith [K.crossing_antitone (Nat.le_succ k)]

omit [BorelSpace E] in
theorem mid_nonneg (k : ℕ) : 0 ≤ K.mid k :=
  div_nonneg (add_nonneg (K.crossing_nonneg _) (K.crossing_nonneg _)) (by norm_num)

theorem mid_integrable (k : ℕ) : Integrable (fun a => (K.cut a).mid k) (stdGaussian E) :=
  ((K.integrable_crossing_cut k).add (K.integrable_crossing_cut (k+1))).div_const _

theorem mid_succ (k : ℕ) : K.mid (k+1) = ∫ a, (K.cut a).mid k ∂stdGaussian E := by
  unfold mid
  rw [integral_div, integral_add (K.integrable_crossing_cut k) (K.integrable_crossing_cut (k+1)),
    ← crossing_succ, ← crossing_succ]

private theorem zero_mass (hp : ∃ u : E, ∀ x ∈ K.carrier, x ≠ 0 → 0 < ⟪u,x⟫) :
    (stdGaussian E).real {x | K.energy x = 0} = 1 - K.mid 0 := by
  have h := K.cut_probability hp
  rw [← K.crossing_one, ← K.crossing_zero] at h
  have hm : MeasurableSet {x | K.energy x = 0} :=
    measurableSet_eq_fun K.continuous_energy.measurable measurable_const
  have he : {g | K.energy g ≠ 0} = {g | K.energy g = 0}ᶜ := rfl
  rw [he, probReal_compl_eq_one_sub hm] at h
  rw [mid]
  linarith

private theorem trivial_laplace {c : ℝ} (hp : ∃ u : E, ∀ x ∈ K.carrier, x ≠ 0 → 0 < ⟪u,x⟫)
    (h : K.mid 0 = 0) : K.laplace c = 1 := by
  have hq : ∀ᵐ x ∂stdGaussian E, K.energy x = 0 := by
    rw [ae_iff, ← measureReal_eq_zero_iff]
    have he : {x | ¬K.energy x = 0} = {x | K.energy x = 0}ᶜ := rfl
    rw [he, probReal_compl_eq_one_sub
      (measurableSet_eq_fun K.continuous_energy.measurable measurable_const), K.zero_mass hp, h]
    ring
  unfold laplace
  calc
    _ = ∫ _ : E, (1:ℝ) ∂stdGaussian E := by
      apply integral_congr_ae
      filter_upwards [hq] with x hx
      simp [hx]
    _ = _ := by simp

/-- The recursion terminates whenever the section has zero survival probability. -/
theorem laplace_partial {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hp : ∃ u : E, ∀ x ∈ K.carrier, x ≠ 0 → 0 < ⟪u,x⟫)
    (n : ℕ) (hz : K.mid n = 0) :
    K.laplace ((s⁻¹^2-1)/2) = 1 - (1-s) * ∑ i ∈ Finset.range n, K.mid i * s^i := by
  induction n generalizing K with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero]
    exact K.trivial_laplace hp hz
  | succ n ih =>
    rw [K.mid_succ] at hz
    have ha := (integral_eq_zero_iff_of_nonneg
      (fun a => (K.cut a).mid_nonneg n) (K.mid_integrable n)).mp hz
    have hu (a : E) : ∃ u : E, ∀ x ∈ (K.cut a).carrier, x ≠ 0 → 0 < ⟪u,x⟫ := by
      obtain ⟨u,hu⟩ := hp
      exact ⟨u, fun x hx => hu x hx.1⟩
    have he : (∫ a, (K.cut a).laplace ((s⁻¹^2-1)/2) ∂stdGaussian E) =
        ∫ a, 1 - (1-s) * ∑ i ∈ Finset.range n, (K.cut a).mid i * s^i ∂stdGaussian E := by
      apply integral_congr_ae
      filter_upwards [ha] with a h
      exact ih _ (hu a) h
    have hi (i : ℕ) (_ : i ∈ Finset.range n) :
        Integrable (fun a => (K.cut a).mid i * s^i) (stdGaussian E) :=
      (K.mid_integrable i).mul_const _
    have hm := K.laplace_step hs hs'
    dsimp only at hm
    rw [K.zero_mass hp, he, integral_sub (integrable_const _)
      ((integrable_finsetSum _ hi).const_mul _), integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_finsetSum _ hi] at hm
    simp_rw [integral_mul_const, ← mid_succ] at hm
    rw [hm, Finset.sum_range_succ']
    simp_rw [pow_succ, ← mul_assoc, ← Finset.sum_mul, pow_zero]
    ring

/-- Conic intrinsic volumes realized directly as differences of tail probabilities. -/
def weight (n : ℕ) (i : Fin (n+1)) := K.tail i.val - K.tail (i.val+1)

theorem weight_nonneg (n : ℕ) (i : Fin (n+1)) : 0 ≤ K.weight n i :=
  sub_nonneg.mpr (K.tail_anti (Nat.le_succ _))

variable {n : ℕ}

theorem mid_zero_of_support
    (hd : ∃ L : Submodule ℝ E, Module.finrank ℝ L ≤ n ∧ K.carrier ⊆ L) :
    K.mid n = 0 := by
  have he := K.crossing_eq_zero hd
  have hf := (K.crossing_antitone (Nat.le_succ n)).trans he.le
  rw [mid, he, le_antisymm hf (K.crossing_nonneg _)]
  norm_num

theorem sum_weights
    (hd : ∃ L : Submodule ℝ E, Module.finrank ℝ L ≤ n ∧ K.carrier ⊆ L)
    {k : ℕ} (hk : k ≤ n+1) :
    (∑ i : Fin (n+1), if k ≤ i.val then K.weight n i else 0) = K.tail k := by
  let f : ℕ → ℝ := fun i => K.tail i - K.tail (i+1)
  change (∑ i : Fin (n+1), if k ≤ i.val then f i.val else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => if k ≤ i then f i else 0)]
  have hset : (Finset.range (n+1)).filter (k ≤ ·) = Finset.Ico k (n+1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
  rw [← Finset.sum_filter, hset, Finset.sum_Ico_eq_sub f hk]
  unfold f
  rw [Finset.sum_range_sub', Finset.sum_range_sub', show K.tail (n+1) = 0 from K.mid_zero_of_support hd]
  ring

private theorem polynomial_identity (T : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), (T i - T (i+1)) * s^i =
      T 0 - (1-s) * ∑ i ∈ Finset.range n, T (i+1) * s^i - T (n+1)*s^n := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ' (fun i => T i * s^i),
    Finset.sum_range_succ (fun i => T (i+1) * s^i)]
  simp_rw [pow_succ, ← mul_assoc, ← Finset.sum_mul]
  ring

/-- Master Steiner identity for the projection of a Gaussian onto any
closed convex cone with a strictly positive linear functional. -/
theorem generating_polynomial (hp : ∃ u : E, ∀ x ∈ K.carrier, x ≠ 0 → 0 < ⟪u,x⟫)
    (hd : ∃ L : Submodule ℝ E, Module.finrank ℝ L ≤ n ∧ K.carrier ⊆ L)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    ∑ i : Fin (n+1), K.weight n i * s^i.val = K.laplace ((s⁻¹^2-1)/2) := by
  have hz := K.mid_zero_of_support hd
  unfold weight
  rw [Fin.sum_univ_eq_sum_range (fun i => (K.tail i-K.tail (i+1)) * s^i),
    polynomial_identity, K.laplace_partial hs hs' hp n hz]
  simp only [tail, hz, zero_mul, sub_zero]

end EllipsoidFitting.CriticalCLT.SectionCone
