import roadmap.ellipsoid_clt_haar_energy
import Mathlib.Algebra.Polynomial.Roots

/-!
# Identifying the distribution of the intrinsic degrees

The Laplace transform determines all weights. Its one-sided derivatives at
one give the mean and variance, including the chi-square contribution.
-/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped BigOperators Topology

namespace EllipsoidFitting.CriticalCLT

noncomputable section

/-! ## Intrinsic volumes from the Master Steiner formula -/

/-- Intrinsic volumes indexed by degrees zero through the ambient symmetric dimension. -/
abbrev Degree (d : ℕ) := Fin (d*(d+1)/2 + 1)

/-- Under a standard Gaussian projection, the squared length has a mixture of
chi-square laws, with degree `j` occurring with weight `w j`. Evaluating its Laplace
transform at (s⁻²−1)/2 gives a polynomial on 0< s≤1, which determines all weights. -/
def IsIntrinsicLaw (d : ℕ) (t : ℝ) (w : Degree d → ℝ) : Prop :=
  (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
    ∀ s : ℝ, 0 < s → s ≤ 1 →
      (∑ j, w j * s^j.val) =
        ∫ z, Real.exp (-(s⁻¹^2-1)/2 * energyRV d t z) ∂rowNoiseLaw d

def coneWeights (d : ℕ) (t : ℝ) : Degree d → ℝ := by
  classical
  exact if h : ∃ w, IsIntrinsicLaw d t w then h.choose else fun _ => 0

/-- Matching the Laplace transforms on any nontrivial interval determines the weights. -/
theorem IsIntrinsicLaw.unique {d : ℕ} {t : ℝ} {w v : Degree d → ℝ}
    (hw : IsIntrinsicLaw d t w) (hv : IsIntrinsicLaw d t v) : w = v := by
  let P (a : Degree d → ℝ) := ∑ i, Polynomial.C (a i) * Polynomial.X ^ i.val
  have he : P w = P v := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite (by norm_num : (0:ℝ) < 1)).mono ?_)
    intro s hs
    change Polynomial.eval s (P w) = Polynomial.eval s (P v)
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact (hw.2.2 s hs.1 hs.2.le).trans (hv.2.2 s hs.1 hs.2.le).symm
  funext j
  have hc (a : Degree d → ℝ) : (P a).coeff j.val = a j := by
    simp [P, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ← Fin.ext_iff]
  rw [← hc w, he, hc]

/-- Only nonnegative coefficients are needed for existence. Their sum follows by setting s=1. -/
theorem masterSteiner_weights_of_expansion {d : ℕ} {t : ℝ} (w : Degree d → ℝ)
    (hw : ∀ j, 0 ≤ w j) (h : ∀ s : ℝ, 0 < s → s ≤ 1 →
      (∑ j, w j * s^j.val) =
        ∫ z, Real.exp (-(s⁻¹^2-1)/2 * energyRV d t z) ∂rowNoiseLaw d) :
    ∃! v, IsIntrinsicLaw d t v := by
  have hu : IsIntrinsicLaw d t w :=
    ⟨hw, by simpa using h 1 one_pos le_rfl, h⟩
  exact ⟨w, hu, fun _ hv => hv.unique hu⟩

def intrinsicVariance (d : ℕ) (t : ℝ) : ℝ :=
  ∑ j : Degree d, coneWeights d t j * ((j.val:ℝ)-statDimension d t)^2

/-! ## The first two moments of the chi-square mixture

The Laplace transform `s ↦ ∫ exp (-(s⁻¹² − 1)/2 · E)` of the deformed projection energy
agrees on `(0,1]` with the polynomial `∑ j, w j * s^j`. Comparing the one-sided slopes at
`s = 1` of the transform with the polynomial, then of the energy-weighted transform with the
derivative of the polynomial, identifies the mixture mean and second moment. -/

/-- The exponential factor is at most one on the unit interval. -/
private lemma exp_neg_mul_le_one {E s : ℝ} (hE : 0 ≤ E) (h0 : 0 < s) (h1 : s ≤ 1) :
    Real.exp (-(s⁻¹^2-1)/2 * E) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have hs : 1 ≤ s⁻¹ := (one_le_inv₀ h0).mpr h1
  have hs2 : (1:ℝ) ≤ (s⁻¹)^2 := one_le_pow₀ hs
  have hpos : (0:ℝ) ≤ (s⁻¹)^2 - 1 := by linarith
  nlinarith [mul_nonneg hpos hE]

/-- The exponential of a stretched energy has the energy-weighted exponential as its
derivative at a positive stretch. -/
private lemma hasDerivAt_exp_neg_mul {E s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun u : ℝ => Real.exp (-(u⁻¹^2-1)/2 * E))
      (Real.exp (-(s⁻¹^2-1)/2 * E) * ((s⁻¹)^3 * E)) s := by
  have hinv : HasDerivAt (fun u : ℝ => u⁻¹) (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs
  have hsq : HasDerivAt (fun u : ℝ => (u⁻¹)^2) (-(2 * (s⁻¹)^3)) s := by
    have h := hinv.pow 2
    convert h using 1
    rw [← inv_pow]
    ring
  have hg : HasDerivAt (fun u : ℝ => -(u⁻¹^2-1)/2 * E) ((s⁻¹)^3 * E) s := by
    have h := (hsq.const_mul (-(E / 2))).const_add (E / 2)
    convert h using 1
    · funext u
      ring
    · ring
  exact hg.exp

/-- The derivative of the energy-weighted exponential at a positive stretch. -/
private lemma hasDerivAt_exp_neg_mul_mul {E s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun u : ℝ => Real.exp (-(u⁻¹^2-1)/2 * E) * ((u⁻¹)^3 * E))
      (Real.exp (-(s⁻¹^2-1)/2 * E) *
        (((s⁻¹)^3 * E) * ((s⁻¹)^3 * E) + (-3 * (s⁻¹)^4) * E)) s := by
  have h1 := hasDerivAt_exp_neg_mul (E := E) hs
  have h2 : HasDerivAt (fun u : ℝ => (u⁻¹)^3 * E) ((-3 * (s⁻¹)^4) * E) s := by
    have hinv : HasDerivAt (fun u : ℝ => u⁻¹) (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs
    have h := (hinv.pow 3).mul_const E
    convert h using 1
    rw [← inv_pow]
    ring
  have h := h1.mul h2
  convert h using 1
  ring

/-- The one-sided slope at `1` of the exponential of a stretched energy. -/
private lemma norm_slope_exp_neg_mul_le {E s : ℝ} (hE : 0 ≤ E) (h0 : 1/2 < s) (h1 : s < 1) :
    ‖(Real.exp (-(s⁻¹^2-1)/2 * E) - Real.exp (-(1⁻¹^2-1)/2 * E)) / (s - 1)‖ ≤ 8 * E := by
  have hs0 : 0 < s := by linarith
  have hderiv : ∀ x ∈ Set.Icc s 1,
      HasDerivWithinAt (fun u : ℝ => Real.exp (-(u⁻¹^2-1)/2 * E))
        (Real.exp (-(x⁻¹^2-1)/2 * E) * ((x⁻¹)^3 * E)) (Set.Icc s 1) x := by
    intro x hx
    have hx0 : x ≠ 0 := by
      have : 0 < x := by rcases hx.1 with h | h <;> linarith
      exact this.ne'
    exact (hasDerivAt_exp_neg_mul (E := E) hx0).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ico s 1,
      ‖Real.exp (-(x⁻¹^2-1)/2 * E) * ((x⁻¹)^3 * E)‖ ≤ 8 * E := by
    intro x hx
    have hxs : 0 < x := by rcases hx.1 with h | h <;> linarith
    have hx1 : x ≤ 1 := hx.2.le
    have hxinv : (x⁻¹)^3 ≤ 8 := by
      have h2 : x⁻¹ ≤ 2 := by
        have hxhalf : (1/2:ℝ) ≤ x := by rcases hx.1 with h | h <;> linarith
        rw [inv_le_comm₀ hxs (by norm_num : (0:ℝ) < 2)]
        norm_num
        linarith
      calc (x⁻¹)^3 ≤ 2^3 := pow_le_pow_left₀ (by positivity) h2 3
        _ = 8 := by norm_num
    have hexp : Real.exp (-(x⁻¹^2-1)/2 * E) ≤ 1 := exp_neg_mul_le_one hE hxs hx1
    have hxE : (0:ℝ) ≤ (x⁻¹)^3 * E := by positivity
    have hnn : (0:ℝ) ≤ Real.exp (-(x⁻¹^2-1)/2 * E) * ((x⁻¹)^3 * E) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc Real.exp (-(x⁻¹^2-1)/2 * E) * ((x⁻¹)^3 * E) ≤ 1 * (8 * E) :=
          mul_le_mul hexp (mul_le_mul_of_nonneg_right hxinv hE) hxE (by norm_num)
      _ = 8 * E := by ring
  have hone : (1:ℝ) ∈ Set.Icc s 1 := ⟨h1.le, le_rfl⟩
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1 hone
  have hsub : (0:ℝ) < 1 - s := by linarith
  have heq : (Real.exp (-(s⁻¹^2-1)/2 * E) - Real.exp (-(1⁻¹^2-1)/2 * E)) / (s - 1)
      = (Real.exp (-(1⁻¹^2-1)/2 * E) - Real.exp (-(s⁻¹^2-1)/2 * E)) / (1 - s) := by
    rw [div_eq_div_iff (by linarith : s - 1 ≠ 0) (by linarith : 1 - s ≠ 0)]
    ring
  have hden : ‖(1:ℝ) - s‖ = 1 - s := by rw [Real.norm_eq_abs, abs_of_pos hsub]
  rw [heq, norm_div, hden, div_le_iff₀ hsub]
  exact hmvt

/-- The one-sided slope at `1` of the energy-weighted exponential. -/
private lemma norm_slope_exp_neg_mul_mul_le {E s : ℝ} (hE : 0 ≤ E) (h0 : 1/2 < s) (h1 : s < 1) :
    ‖(Real.exp (-(s⁻¹^2-1)/2 * E) * ((s⁻¹)^3 * E) -
        Real.exp (-(1⁻¹^2-1)/2 * E) * ((1⁻¹)^3 * E)) / (s - 1)‖
      ≤ 64 * E ^ 2 + 48 * E := by
  have hderiv : ∀ x ∈ Set.Icc s 1,
      HasDerivWithinAt (fun u : ℝ => Real.exp (-(u⁻¹^2-1)/2 * E) * ((u⁻¹)^3 * E))
        (Real.exp (-(x⁻¹^2-1)/2 * E) *
          (((x⁻¹)^3 * E) * ((x⁻¹)^3 * E) + (-3 * (x⁻¹)^4) * E)) (Set.Icc s 1) x := by
    intro x hx
    have hx0 : x ≠ 0 := by
      have : 0 < x := by rcases hx.1 with h | h <;> linarith
      exact this.ne'
    exact (hasDerivAt_exp_neg_mul_mul (E := E) hx0).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ico s 1,
      ‖Real.exp (-(x⁻¹^2-1)/2 * E) *
        (((x⁻¹)^3 * E) * ((x⁻¹)^3 * E) + (-3 * (x⁻¹)^4) * E)‖ ≤ 64 * E ^ 2 + 48 * E := by
    intro x hx
    have hxs : 0 < x := by rcases hx.1 with h | h <;> linarith
    have hx1 : x ≤ 1 := hx.2.le
    have h2 : x⁻¹ ≤ 2 := by
      have hxhalf : (1/2:ℝ) ≤ x := by rcases hx.1 with h | h <;> linarith
      rw [inv_le_comm₀ hxs (by norm_num : (0:ℝ) < 2)]
      norm_num
      linarith
    have hxinv3 : (x⁻¹)^3 ≤ 8 := by
      calc (x⁻¹)^3 ≤ 2^3 := pow_le_pow_left₀ (by positivity) h2 3
        _ = 8 := by norm_num
    have hxinv4 : (x⁻¹)^4 ≤ 16 := by
      calc (x⁻¹)^4 ≤ 2^4 := pow_le_pow_left₀ (by positivity) h2 4
        _ = 16 := by norm_num
    have ha : (x⁻¹)^3 * E ≤ 8 * E := mul_le_mul_of_nonneg_right hxinv3 hE
    have ha0 : (0:ℝ) ≤ (x⁻¹)^3 * E := by positivity
    have hb : 3 * (x⁻¹)^4 * E ≤ 48 * E := by
      have h := mul_le_mul_of_nonneg_right hxinv4 hE
      linarith
    have haa : ((x⁻¹)^3 * E) * ((x⁻¹)^3 * E) ≤ 64 * E ^ 2 := by
      have h8 := mul_le_mul ha ha ha0 (by positivity : (0:ℝ) ≤ 8 * E)
      have he : (8 * E) * (8 * E) = 64 * E ^ 2 := by ring
      linarith
    have hAA : (0:ℝ) ≤ ((x⁻¹)^3 * E) * ((x⁻¹)^3 * E) := mul_nonneg ha0 ha0
    have hbr : (0:ℝ) ≤ 3 * (x⁻¹)^4 * E := by positivity
    have habs : |((x⁻¹)^3 * E) * ((x⁻¹)^3 * E) + (-3 * (x⁻¹)^4) * E| ≤
        64 * E ^ 2 + 48 * E := by
      rw [show ((x⁻¹)^3 * E) * ((x⁻¹)^3 * E) + (-3 * (x⁻¹)^4) * E =
        ((x⁻¹)^3 * E) * ((x⁻¹)^3 * E) - 3 * (x⁻¹)^4 * E by ring]
      rw [abs_le]
      constructor <;> linarith
    have hexp : Real.exp (-(x⁻¹^2-1)/2 * E) ≤ 1 := exp_neg_mul_le_one hE hxs hx1
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(x⁻¹^2-1)/2 * E) *
          |((x⁻¹)^3 * E) * ((x⁻¹)^3 * E) + (-3 * (x⁻¹)^4) * E|
        ≤ 1 * (64 * E ^ 2 + 48 * E) := mul_le_mul hexp habs (abs_nonneg _) (by norm_num)
      _ = 64 * E ^ 2 + 48 * E := by ring
  have hone : (1:ℝ) ∈ Set.Icc s 1 := ⟨h1.le, le_rfl⟩
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1 hone
  have hsub : (0:ℝ) < 1 - s := by linarith
  have heq : (Real.exp (-(s⁻¹^2-1)/2 * E) * ((s⁻¹)^3 * E) -
        Real.exp (-(1⁻¹^2-1)/2 * E) * ((1⁻¹)^3 * E)) / (s - 1)
      = (Real.exp (-(1⁻¹^2-1)/2 * E) * ((1⁻¹)^3 * E) -
        Real.exp (-(s⁻¹^2-1)/2 * E) * ((s⁻¹)^3 * E)) / (1 - s) := by
    rw [div_eq_div_iff (by linarith : s - 1 ≠ 0) (by linarith : 1 - s ≠ 0)]
    ring
  have hden : ‖(1:ℝ) - s‖ = 1 - s := by rw [Real.norm_eq_abs, abs_of_pos hsub]
  rw [heq, norm_div, hden, div_le_iff₀ hsub]
  exact hmvt

/-- Centering a finite mixture. -/
private lemma sum_weighted_centered_sq {d : ℕ} (w : Degree d → ℝ) (δ : ℝ) :
    (∑ j : Degree d, w j * ((j.val:ℝ) - δ)^2) =
      (∑ j : Degree d, w j * (j.val:ℝ)^2) - 2*δ*(∑ j : Degree d, w j * (j.val:ℝ)) +
        δ^2 * (∑ j : Degree d, w j) := by
  have hpt : ∀ j : Degree d, w j * ((j.val:ℝ) - δ)^2 =
      (w j * (j.val:ℝ)^2 - (2*δ) * (w j * (j.val:ℝ))) + δ^2 * w j := by
    intro j; ring
  calc (∑ j : Degree d, w j * ((j.val:ℝ) - δ)^2)
      = ∑ j : Degree d, ((w j * (j.val:ℝ)^2 - (2*δ) * (w j * (j.val:ℝ))) + δ^2 * w j) :=
        Finset.sum_congr rfl (fun j _ => hpt j)
    _ = (∑ j : Degree d, (w j * (j.val:ℝ)^2 - (2*δ) * (w j * (j.val:ℝ)))) +
          ∑ j : Degree d, δ^2 * w j := Finset.sum_add_distrib
    _ = ((∑ j : Degree d, w j * (j.val:ℝ)^2) - ∑ j : Degree d, (2*δ) * (w j * (j.val:ℝ))) +
          ∑ j : Degree d, δ^2 * w j := by rw [Finset.sum_sub_distrib]
    _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- Splitting the second moment of a finite mixture into the falling factorial and the mean. -/
private lemma sum_weighted_sq {d : ℕ} (w : Degree d → ℝ) :
    (∑ j : Degree d, w j * (j.val:ℝ)^2) =
      (∑ j : Degree d, w j * ((j.val:ℝ) * ((j.val - 1 : ℕ):ℝ))) +
        (∑ j : Degree d, w j * (j.val:ℝ)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j.val = 0
  · simp [hj]
  · have hc : ((j.val - 1 : ℕ) : ℝ) = (j.val:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j.val), Nat.cast_one]
    rw [hc]; ring

/-- Differentiation of the chi-square mixture gives the mean and the variance:
Var(V) = Var(energy) − 2δ. -/
theorem intrinsic_moment_identities_of_law {d : ℕ} {t : ℝ}
    (h : IsIntrinsicLaw d t (coneWeights d t)) :
    (∑ j : Degree d, (j.val:ℝ) * coneWeights d t j) = statDimension d t ∧
      intrinsicVariance d t = projEnergyVar d t - 2 * statDimension d t := by
  classical
  -- the mixture weights, the deformed energy and its mean
  set w : Degree d → ℝ := coneWeights d t with hw
  set μ : Measure (RowNoise d) := rowNoiseLaw d with hμ
  set E : RowNoise d → ℝ := fun z => energyRV d t z with hEdef
  set δ : ℝ := ∫ z, E z ∂μ with hδ
  have hδstat : δ = statDimension d t := by rw [hδ, hEdef]; rfl
  have hE0 : ∀ z, 0 ≤ E z := fun z => by
    rw [hEdef]
    exact (projectionEnergy_bounds (t / d) (haarMatrix z)).1
  have hEint : Integrable E μ := by
    have hh := (energyRV_memLp d t).integrable (by norm_num)
    simpa only [hEdef, hμ] using hh
  have hE2int : Integrable (fun z => E z ^ 2) μ := by
    have hh := (energyRV_memLp d t).integrable_sq
    simpa only [hEdef, hμ] using hh
  have hEmeas : AEStronglyMeasurable E μ := hEint.aestronglyMeasurable
  -- the Laplace transform of the energy and the polynomial of the mixture
  set F : ℝ → ℝ := fun s => ∫ z, Real.exp (-(s⁻¹^2-1)/2 * E z) ∂μ with hF
  set P : ℝ → ℝ := fun s => ∑ j : Degree d, w j * s ^ j.val with hP
  set Pfun : ℝ → ℝ := fun s => ∑ j : Degree d, w j * ((j.val:ℝ) * s ^ (j.val - 1)) with hPfun
  have hFP : ∀ s : ℝ, 0 < s → s ≤ 1 → F s = P s := by
    intro s h0 h1
    have hh := h.2.2 s h0 h1
    simp only [hF, hP, hμ, hw, hEdef]
    exact hh.symm
  have hexp_int : ∀ s : ℝ, 0 < s → s ≤ 1 →
      Integrable (fun z => Real.exp (-(s⁻¹^2-1)/2 * E z)) μ := by
    intro s h0 h1
    refine Integrable.of_bound ?_ 1 ?_
    · exact Real.continuous_exp.comp_aestronglyMeasurable (hEmeas.const_mul _)
    · filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact exp_neg_mul_le_one (hE0 z) h0 h1
  have hexp3_int : ∀ s : ℝ, 1/2 ≤ s → s ≤ 1 →
      Integrable (fun z => Real.exp (-(s⁻¹^2-1)/2 * E z) * ((s⁻¹)^3 * E z)) μ := by
    intro s h0 h1
    refine Integrable.mono' (hEint.const_mul 8) ?_ ?_
    · exact (Real.continuous_exp.comp_aestronglyMeasurable (hEmeas.const_mul _)).mul
        (hEmeas.const_mul _)
    · filter_upwards with z
      have hs0 : 0 < s := by linarith
      have hspos : (0:ℝ) ≤ s⁻¹ := inv_nonneg.mpr hs0.le
      have hxinv : (s⁻¹)^3 ≤ 8 := by
        have h2 : s⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ hs0 (by norm_num : (0:ℝ) < 2)]
          norm_num
          linarith
        calc (s⁻¹)^3 ≤ 2^3 := pow_le_pow_left₀ hspos h2 3
          _ = 8 := by norm_num
      have hexp : Real.exp (-(s⁻¹^2-1)/2 * E z) ≤ 1 := exp_neg_mul_le_one (hE0 z) hs0 h1
      have hnn : (0:ℝ) ≤ Real.exp (-(s⁻¹^2-1)/2 * E z) * ((s⁻¹)^3 * E z) :=
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (pow_nonneg hspos 3) (hE0 z))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc Real.exp (-(s⁻¹^2-1)/2 * E z) * ((s⁻¹)^3 * E z) ≤ 1 * (8 * E z) :=
            mul_le_mul hexp (mul_le_mul_of_nonneg_right hxinv (hE0 z))
              (mul_nonneg (pow_nonneg hspos 3) (hE0 z)) (by norm_num)
        _ = 8 * E z := by ring
  -- the polynomial and its two endpoint derivatives
  have hPderiv : ∀ s : ℝ, HasDerivAt P (Pfun s) s := by
    intro s
    rw [hP, hPfun]
    have hh := HasDerivAt.sum (u := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
      (hasDerivAt_pow (j.val) s).const_mul (w j))
    rw [show (∑ i : Degree d, fun y : ℝ => w i * y ^ i.val) =
        (fun y : ℝ => ∑ i : Degree d, w i * y ^ i.val) from by funext y; simp] at hh
    simpa only [mul_assoc] using hh
  have hPfun_one : Pfun 1 = ∑ j : Degree d, w j * (j.val:ℝ) := by
    rw [hPfun]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [one_pow, mul_one]
  have hP1 : HasDerivAt P (∑ j : Degree d, w j * (j.val:ℝ)) 1 := by
    have hh := hPderiv 1
    rw [hPfun_one] at hh
    exact hh
  have hP2 : HasDerivAt Pfun (∑ j : Degree d, w j * ((j.val:ℝ) * ((j.val - 1 : ℕ):ℝ))) 1 := by
    rw [hPfun]
    have hh := HasDerivAt.sum (u := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
      ((hasDerivAt_pow (j.val - 1) (1:ℝ)).const_mul ((j.val:ℝ))).const_mul (w j))
    rw [show (∑ i : Degree d, fun y : ℝ => w i * ((i.val:ℝ) * y ^ (i.val - 1))) =
        (fun y : ℝ => ∑ i : Degree d, w i * ((i.val:ℝ) * y ^ (i.val - 1))) from by
      funext y; simp] at hh
    simpa only [one_pow, mul_one, mul_assoc] using hh
  -- the one-sided slopes of the transform, the polynomial and the weighted transform
  have hSlopeF : Tendsto (fun s : ℝ => (F s - F 1) / (s - 1)) (𝓝[<] (1:ℝ)) (𝓝 δ) := by
    have hEq : (fun s : ℝ => (F s - F 1) / (s - 1)) =ᶠ[𝓝[<] (1:ℝ)]
        (fun s => ∫ z, ((Real.exp (-(s⁻¹^2-1)/2 * E z) -
          Real.exp (-(1⁻¹^2-1)/2 * E z)) / (s - 1)) ∂μ) := by
      filter_upwards [Ioo_mem_nhdsLT (show (1/2:ℝ) < 1 by norm_num)] with s hs
      have hs0 : 0 < s := by linarith [hs.1]
      rw [hF, hμ, ← integral_sub (hexp_int s hs0 hs.2.le) (hexp_int 1 one_pos le_rfl),
        ← integral_div]
    have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (l := 𝓝[<] (1:ℝ))
      (F := fun s z => (Real.exp (-(s⁻¹^2-1)/2 * E z) -
        Real.exp (-(1⁻¹^2-1)/2 * E z)) / (s - 1))
      (f := E) (bound := fun z => 8 * E z) ?_ ?_ ?_ ?_
    · have hh := hDCT.congr' hEq.symm
      rwa [hδ]
    · filter_upwards with s
      simp only [div_eq_mul_inv]
      exact ((Real.continuous_exp.comp_aestronglyMeasurable (hEmeas.const_mul _)).sub
        (Real.continuous_exp.comp_aestronglyMeasurable (hEmeas.const_mul _))).mul_const _
    · filter_upwards [Ioo_mem_nhdsLT (show (1/2:ℝ) < 1 by norm_num)] with s hs
      filter_upwards with z
      exact norm_slope_exp_neg_mul_le (hE0 z) hs.1 hs.2
    · exact hEint.const_mul 8
    · apply Eventually.of_forall
      intro z
      have hd' : HasDerivAt (fun u : ℝ => Real.exp (-(u⁻¹^2-1)/2 * E z)) (E z) 1 := by
        have h0 := hasDerivAt_exp_neg_mul (E := E z) (s := 1) (by norm_num : (1:ℝ) ≠ 0)
        convert h0 using 1
        rw [show -(1⁻¹^2-1)/2 * E z = 0 by norm_num, Real.exp_zero, inv_one, one_pow,
          one_mul, one_mul]
      refine ((hasDerivAt_iff_tendsto_slope_left_right.mp hd').1).congr' ?_
      filter_upwards with s
      rw [slope_fun_def_field]
  have hSlopeP : Tendsto (fun s : ℝ => (P s - P 1) / (s - 1)) (𝓝[<] (1:ℝ))
      (𝓝 (∑ j : Degree d, w j * (j.val:ℝ))) := by
    have hh := (hasDerivAt_iff_tendsto_slope_left_right.mp hP1).1
    simpa only [slope_fun_def_field] using hh
  have hS1 : ∫ z, E z ∂μ = ∑ j : Degree d, w j * (j.val:ℝ) := by
    have hEq2 : (fun s : ℝ => (F s - F 1) / (s - 1)) =ᶠ[𝓝[<] (1:ℝ)]
        (fun s => (P s - P 1) / (s - 1)) := by
      filter_upwards [Ioo_mem_nhdsLT (show (1/2:ℝ) < 1 by norm_num)] with s hs
      have hs0 : 0 < s := by linarith [hs.1]
      rw [hFP s hs0 hs.2.le, hFP 1 one_pos le_rfl]
    have h2 : Tendsto (fun s : ℝ => (F s - F 1) / (s - 1)) (𝓝[<] (1:ℝ))
        (𝓝 (∑ j : Degree d, w j * (j.val:ℝ))) := hSlopeP.congr' hEq2.symm
    have hh := tendsto_nhds_unique hSlopeF h2
    rwa [hδ] at hh
  -- the weighted transform equals the derivative of the polynomial on (0,1)
  set Gf : ℝ → ℝ :=
    fun s => ∫ z, Real.exp (-(s⁻¹^2-1)/2 * E z) * ((s⁻¹)^3 * E z) ∂μ with hGf
  have hGderiv : ∀ s ∈ Set.Ioo (0:ℝ) 1, HasDerivAt F (Gf s) s := by
    intro s hs
    obtain ⟨hs0, hs1⟩ := hs
    have ha0 : 0 < s / 2 := by linarith
    have hab : s / 2 < s := by linarith
    have hsb : s < (1 + s) / 2 := by linarith
    have hb1 : (1 + s) / 2 < 1 := by linarith
    obtain ⟨-, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ) (F := fun u (z : RowNoise d) => Real.exp (-(u⁻¹^2-1)/2 * E z))
      (x₀ := s) (s := Set.Ioo (s / 2) ((1 + s) / 2))
      (bound := fun z => ((s / 2)⁻¹)^3 * E z)
      (F' := fun u (z : RowNoise d) => Real.exp (-(u⁻¹^2-1)/2 * E z) * ((u⁻¹)^3 * E z))
      (Ioo_mem_nhds hab hsb)
      (Eventually.of_forall fun x =>
        Real.continuous_exp.comp_aestronglyMeasurable (hEmeas.const_mul _))
      (hexp_int s hs0 hs1.le)
      ((Real.continuous_exp.comp_aestronglyMeasurable (hEmeas.const_mul _)).mul
        (hEmeas.const_mul _))
      (by
        filter_upwards with z
        intro x hx
        have hx0 : 0 < x := lt_trans ha0 hx.1
        have hx1 : x ≤ 1 := by linarith [hx.2]
        have hxp : (0:ℝ) ≤ x⁻¹ := inv_nonneg.mpr hx0.le
        have hinv : x⁻¹ ≤ (s / 2)⁻¹ := by
          simpa only [one_div] using
            one_div_le_one_div_of_le (by linarith : (0:ℝ) < s / 2) (le_of_lt hx.1)
        have hinv3 : (x⁻¹)^3 ≤ ((s / 2)⁻¹)^3 := pow_le_pow_left₀ hxp hinv 3
        have hexp : Real.exp (-(x⁻¹^2-1)/2 * E z) ≤ 1 := exp_neg_mul_le_one (hE0 z) hx0 hx1
        have hnn : (0:ℝ) ≤ Real.exp (-(x⁻¹^2-1)/2 * E z) * ((x⁻¹)^3 * E z) :=
          mul_nonneg (Real.exp_pos _).le (mul_nonneg (pow_nonneg hxp 3) (hE0 z))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        calc Real.exp (-(x⁻¹^2-1)/2 * E z) * ((x⁻¹)^3 * E z)
            ≤ 1 * (((s / 2)⁻¹)^3 * E z) :=
              mul_le_mul hexp (mul_le_mul_of_nonneg_right hinv3 (hE0 z))
                (mul_nonneg (pow_nonneg hxp 3) (hE0 z)) (by norm_num)
          _ = ((s / 2)⁻¹)^3 * E z := by ring)
      (hEint.const_mul _)
      (by
        filter_upwards with z
        intro x hx
        exact hasDerivAt_exp_neg_mul (E := E z) (lt_trans ha0 hx.1).ne')
    simpa only [hF, hGf] using hderiv
  have hGP : ∀ s ∈ Set.Ioo (0:ℝ) 1, Gf s = Pfun s := by
    intro s hs
    have hFs : HasDerivAt F (Gf s) s := hGderiv s hs
    have hopen : Set.Ioo (0:ℝ) 1 ∈ 𝓝 s := Ioo_mem_nhds hs.1 hs.2
    have hFPnear : F =ᶠ[𝓝 s] P := by
      filter_upwards [hopen] with u hu
      exact hFP u hu.1 hu.2.le
    have hPs : HasDerivAt P (Pfun s) s := hPderiv s
    exact hFs.unique (hPs.congr_of_eventuallyEq hFPnear)
  have hGf_one : Gf 1 = ∫ z, E z ∂μ := by
    rw [hGf]
    apply integral_congr_ae
    filter_upwards with z
    rw [show -(1⁻¹^2-1)/2 * E z = 0 by norm_num, Real.exp_zero, inv_one, one_pow, one_mul,
      one_mul]
  have hSlopeG : Tendsto (fun s : ℝ => (Gf s - Gf 1) / (s - 1)) (𝓝[<] (1:ℝ))
      (𝓝 (∫ z, (E z ^ 2 - 3 * E z) ∂μ)) := by
    have hEq : (fun s : ℝ => (Gf s - Gf 1) / (s - 1)) =ᶠ[𝓝[<] (1:ℝ)]
        (fun s => ∫ z, ((Real.exp (-(s⁻¹^2-1)/2 * E z) * ((s⁻¹)^3 * E z) -
          Real.exp (-(1⁻¹^2-1)/2 * E z) * ((1⁻¹)^3 * E z)) / (s - 1)) ∂μ) := by
      filter_upwards [Ioo_mem_nhdsLT (show (1/2:ℝ) < 1 by norm_num)] with s hs
      rw [hGf, ← integral_sub (hexp3_int s hs.1.le hs.2.le)
        (hexp3_int 1 (by norm_num) le_rfl), ← integral_div]
    have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (l := 𝓝[<] (1:ℝ))
      (F := fun s z => (Real.exp (-(s⁻¹^2-1)/2 * E z) * ((s⁻¹)^3 * E z) -
        Real.exp (-(1⁻¹^2-1)/2 * E z) * ((1⁻¹)^3 * E z)) / (s - 1))
      (f := fun z => E z ^ 2 - 3 * E z) (bound := fun z => 64 * E z ^ 2 + 48 * E z) ?_ ?_ ?_ ?_
    · exact hDCT.congr' hEq.symm
    · filter_upwards with s
      simp only [div_eq_mul_inv]
      exact (((Real.continuous_exp.comp_aestronglyMeasurable (hEmeas.const_mul _)).mul
        (hEmeas.const_mul _)).sub ((Real.continuous_exp.comp_aestronglyMeasurable
        (hEmeas.const_mul _)).mul (hEmeas.const_mul _))).mul_const _
    · filter_upwards [Ioo_mem_nhdsLT (show (1/2:ℝ) < 1 by norm_num)] with s hs
      filter_upwards with z
      exact norm_slope_exp_neg_mul_mul_le (hE0 z) hs.1 hs.2
    · exact (hE2int.const_mul 64).add (hEint.const_mul 48)
    · apply Eventually.of_forall
      intro z
      have hd' : HasDerivAt (fun u : ℝ => Real.exp (-(u⁻¹^2-1)/2 * E z) * ((u⁻¹)^3 * E z))
          (E z ^ 2 - 3 * E z) 1 := by
        have h0 := hasDerivAt_exp_neg_mul_mul (E := E z) (s := 1) (by norm_num : (1:ℝ) ≠ 0)
        convert h0 using 1
        rw [show -(1⁻¹^2-1)/2 * E z = 0 by norm_num, Real.exp_zero, inv_one, one_pow]
        ring
      refine ((hasDerivAt_iff_tendsto_slope_left_right.mp hd').1).congr' ?_
      filter_upwards with s
      rw [slope_fun_def_field]
  have hPfun_one_mean : Pfun 1 = ∫ z, E z ∂μ := by
    rw [hPfun_one]
    exact hS1.symm
  have hS2 : ∫ z, (E z ^ 2 - 3 * E z) ∂μ =
      ∑ j : Degree d, w j * ((j.val:ℝ) * ((j.val - 1 : ℕ):ℝ)) := by
    have hGPeq : Gf =ᶠ[𝓝[<] (1:ℝ)] Pfun := by
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with s hs
      exact hGP s hs
    have hSlopePfun : Tendsto (fun s : ℝ => (Pfun s - Pfun 1) / (s - 1)) (𝓝[<] (1:ℝ))
        (𝓝 (∑ j : Degree d, w j * ((j.val:ℝ) * ((j.val - 1 : ℕ):ℝ)))) := by
      have hh := (hasDerivAt_iff_tendsto_slope_left_right.mp hP2).1
      simpa only [slope_fun_def_field] using hh
    have hEq3 : (fun s : ℝ => (Gf s - Gf 1) / (s - 1)) =ᶠ[𝓝[<] (1:ℝ)]
        (fun s => (Pfun s - Pfun 1) / (s - 1)) := by
      filter_upwards [hGPeq] with s hs
      rw [hs, hGf_one, hPfun_one_mean]
    have h2 : Tendsto (fun s : ℝ => (Gf s - Gf 1) / (s - 1)) (𝓝[<] (1:ℝ))
        (𝓝 (∑ j : Degree d, w j * ((j.val:ℝ) * ((j.val - 1 : ℕ):ℝ)))) :=
      hSlopePfun.congr' hEq3.symm
    exact tendsto_nhds_unique hSlopeG h2
  constructor
  · rw [← hδstat, hδ, hS1]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  · have hS0 : (∑ j : Degree d, w j) = 1 := by
      rw [hw]
      exact h.2.1
    have hS1' : (∑ j : Degree d, w j * (j.val:ℝ)) = δ := by
      rw [hδ]
      exact hS1.symm
    have hQ : (∑ j : Degree d, w j * ((j.val:ℝ) * ((j.val - 1 : ℕ):ℝ))) =
        (∫ z, E z ^ 2 ∂μ) - 3 * δ := by
      rw [← hS2, integral_sub hE2int (hEint.const_mul 3), integral_const_mul]
    have hVar : projEnergyVar d t = (∫ z, E z ^ 2 ∂μ) - δ ^ 2 := by
      rw [projEnergyVar]
      change ∫ z, (E z - δ) ^ 2 ∂μ = ∫ z, E z ^ 2 ∂μ - δ ^ 2
      rw [show ∫ z, (E z - δ) ^ 2 ∂μ = ∫ z, (E z ^ 2 - (2*δ) * E z + δ ^ 2) ∂μ from
        integral_congr_ae (Eventually.of_forall fun z => by ring)]
      have h1 : ∫ z, (E z ^ 2 - (2*δ) * E z) ∂μ =
          (∫ z, E z ^ 2 ∂μ) - (2*δ) * ∫ z, E z ∂μ := by
        rw [integral_sub hE2int (hEint.const_mul (2*δ)), integral_const_mul]
      have h2 : ∫ z, (E z ^ 2 - (2*δ) * E z + δ ^ 2) ∂μ =
          (∫ z, (E z ^ 2 - (2*δ) * E z) ∂μ) + δ ^ 2 := by
        have hh := integral_add (μ := μ) (f := fun z => E z ^ 2 - (2*δ) * E z)
          (g := fun _ => δ ^ 2) (hE2int.sub (hEint.const_mul (2*δ)))
          (integrable_const (δ ^ 2))
        rw [integral_const, smul_eq_mul, probReal_univ, one_mul] at hh
        simpa only using hh
      rw [h2, h1, show ∫ z, E z ∂μ = δ from hδ.symm]
      ring
    have hI : intrinsicVariance d t = (∑ j : Degree d, w j * (j.val:ℝ)^2) -
        2*δ*(∑ j : Degree d, w j * (j.val:ℝ)) + δ^2 * (∑ j : Degree d, w j) := by
      rw [intrinsicVariance, ← hw, ← hδstat]
      exact sum_weighted_centered_sq w δ
    rw [hI, sum_weighted_sq w, hS0, hS1', hQ, hVar, ← hδstat]
    ring

theorem intrinsic_variance_limit_of_law (t : ℝ)
    (hLaw : ∀ᶠ d : ℕ in atTop, IsIntrinsicLaw d t (coneWeights d t))
    (he : Tendsto (fun d : ℕ => (statDimension d t - haarCenter d) / (d:ℝ))
      atTop (𝓝 (-kappa*t)) ∧
    Tendsto (fun d : ℕ => projEnergyVar d t / (d:ℝ)^2)
      atTop (𝓝 (sigmaSq + 1/2))) :
    Tendsto (fun d : ℕ => intrinsicVariance d t / (d:ℝ)^2) atTop (𝓝 sigmaSq) := by
  have hsmall : Tendsto (fun d : ℕ => 1/(d:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hdpos := eventually_gt_atTop (0 : ℕ)
  have hdelta : Tendsto (fun d : ℕ => statDimension d t / (d:ℝ)^2) atTop (𝓝 (1/4:ℝ)) := by
    have h := (he.1.mul hsmall).add (hsmall.const_mul (1/4:ℝ))
    have hu := h.add_const (1/4:ℝ)
    norm_num at hu
    apply hu.congr'
    filter_upwards [hdpos] with d hd
    have hne : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    dsimp [haarCenter]
    field_simp
    ring
  have hv := he.2.sub (hdelta.const_mul 2)
  norm_num at hv
  apply hv.congr'
  filter_upwards [hLaw] with d h
  rw [(intrinsic_moment_identities_of_law h).2]
  ring

def intrinsicTail (d : ℕ) (t : ℝ) (j : ℕ) : ℝ :=
  ∑ i : Degree d, if j ≤ i.val then coneWeights d t i else 0

end
end EllipsoidFitting.CriticalCLT
