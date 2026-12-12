import roadmap.ellipsoid_clt_conic_law
import roadmap.ellipsoid_clt_haar_crossing
import roadmap.ellipsoid_clt_goe_limit
import roadmap.ellipsoid_clt_goe_semicircle
import roadmap.ellipsoid_clt_intrinsic

/-!
# Conic reference for the center and width of the ellipsoid CLT

This module splits the deformed Haar calculation into the projection-energy derivative,
the GOE semicircle moments, the GOE variance, the Master Steiner identity, the
intrinsic-volume CLT, and the parity bounds from Crofton's formula. The last theorem
combines these targets at the *integer* sample crossing; the independent Gaussian
contrasts have codimension `m-1`.

Everything uses the Frobenius Euclidean structure on symmetric matrices. In particular
the ambient dimension is `d*(d+1)/2`, even though the raw Gaussian input has `d*d`
independent normal entries. The symbols for the intrinsic volumes are defined by their
Gaussian-projection Laplace transform, including all mass at zero. They have no
unspecified distribution-law parameters.
-/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped BigOperators Topology

namespace EllipsoidFitting.CriticalCLT

noncomputable section

/-! ## Displacement of the projection energy -/

/-- The positive first moment of the semicircle with support [−√2,√2] is
2√2/(3π). Symmetry and uniform integrability give this L² slope. -/
theorem semicircle_projectionSlope :
    Tendsto (fun d : ℕ => ∫ z : RowNoise d,
      (projectionSlope (haarMatrix z)/(d:ℝ)^2 + kappa)^2 ∂rowNoiseLaw d) atTop (𝓝 0) := by
  exact semicircle_projectionSlope_proved

/-- The mean follows from self-duality. The remaining limit concerns the
GOE linear spectral statistic for projection energy. -/
theorem GOE_energy_moments :
    (∀ d : ℕ, statDimension d 0 = haarCenter d) ∧
    Tendsto (fun d : ℕ => projEnergyVar d 0 / (d:ℝ)^2) atTop (𝓝 (sigmaSq + 1/2)) := by
  exact GOE_energy_moments_of_initial initialEnergyCLT

/-- The trace stretch shifts the statistical dimension by −κt in units of d
and leaves the limiting variance unchanged. -/
theorem deformed_energy_moments (t : ℝ) :
    Tendsto (fun d : ℕ => (statDimension d t - haarCenter d) / (d:ℝ))
      atTop (𝓝 (-kappa*t)) ∧
    Tendsto (fun d : ℕ => projEnergyVar d t / (d:ℝ)^2)
      atTop (𝓝 (sigmaSq + 1/2)) := by
  exact deformed_energy_moments_of_limits t semicircle_projectionSlope GOE_energy_moments.2

/-- The explicit weights are differences of consecutive tails of Gaussian
sections. The projection formula identifies them even at degree zero. -/
theorem stretchedCone_law {d : ℕ} {t : ℝ} (ht : 0 < 1+t/(d:ℝ)) :
    IsIntrinsicLaw d t ((stretchedCone (d := d) (t/d) ht).weight (d*(d+1)/2)) := by
  let K := stretchedCone (d := d) (t/d) ht
  have hp := stretchedCone_positive (d := d) (t/d) ht
  have hd := stretchedCone_support (d := d) (t/d) ht
  have he (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
      (∑ j : Degree d, K.weight _ j * s^j.val) =
        ∫ z, Real.exp (-(s⁻¹^2-1)/2 * energyRV d t z) ∂rowNoiseLaw d := by
    rw [K.generating_polynomial hp hd hs hs', SectionCone.laplace]
    have hc := K.continuous_energy
    have hm := initialProbe_preserving d
    rw [← hm.map_eq, integral_map hm.measurable.aemeasurable (by fun_prop)]
    simp only [K, stretchedCone_energy, energyRV, neg_div]
  exact ⟨K.weight_nonneg _, by simpa using he 1 one_pos le_rfl, he⟩

/-- Existence is the conic Master Steiner identity; uniqueness follows by identifying
polynomial coefficients. The fallback branch in `coneWeights` is unreachable here. -/
theorem masterSteiner_weights (d : ℕ) (t : ℝ) (hd : 0 < d) (ht : 0 < 1+t/(d:ℝ)) :
    ∃! w, IsIntrinsicLaw d t w := by
  clear hd
  have h := stretchedCone_law ht
  exact ⟨_, h, fun _ hv => hv.unique h⟩

theorem isIntrinsic_coneWeights (d : ℕ) (t : ℝ) (hd : 0 < d) (ht : 0 < 1+t/(d:ℝ)) :
    IsIntrinsicLaw d t (coneWeights d t) := by
  have h := (masterSteiner_weights d t hd ht).exists
  simpa only [coneWeights, dite_eq_left h] using h.choose_spec

theorem intrinsic_moment_identities {d : ℕ} {t : ℝ} (hd : 0 < d) (ht : 0 < 1+t/(d:ℝ)) :
    (∑ j : Degree d, (j.val:ℝ) * coneWeights d t j) = statDimension d t ∧
      intrinsicVariance d t = projEnergyVar d t - 2 * statDimension d t := by
  exact intrinsic_moment_identities_of_law (isIntrinsic_coneWeights d t hd ht)

theorem intrinsic_variance_limit (t : ℝ) :
    Tendsto (fun d : ℕ => intrinsicVariance d t / (d:ℝ)^2) atTop (𝓝 sigmaSq) := by
  refine intrinsic_variance_limit_of_law t ?_ (deformed_energy_moments t)
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (-t)] with d hd hdt
  have hr : 0 < (d:ℝ) := by exact_mod_cast hd
  have h' : -1 < t/(d:ℝ) := (lt_div_iff₀ hr).2 (by linarith)
  exact isIntrinsic_coneWeights d t hd (by linarith)

/-- Apply the intrinsic-volume CLT for a sequence of real cones. The nondegeneracy
input is Var(V)/δ bounded away from zero. The threshold may vary with dimension. -/
theorem intrinsic_tail_CLT (t : ℝ) {j : ℕ → ℕ} {x : ℝ}
    (hj : Tendsto (fun d : ℕ => (statDimension d t - (j d:ℝ))/(d:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun d => intrinsicTail d t (j d)) atTop (𝓝 (Phi (x/sigma))) := by
  refine intrinsic_tail_CLT_of_initial initialEnergyCLT semicircle_projectionSlope t ?_ hj
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (-t)] with d hd hdt
  have hr : 0 < (d:ℝ) := by exact_mod_cast hd
  have h' : -1 < t/(d:ℝ) := (lt_div_iff₀ hr).2 (by linarith)
  exact isIntrinsic_coneWeights d t hd (by linarith)

theorem intrinsicTail_eq_crossing_tail {d : ℕ} {t : ℝ} (hd : 0 < d)
    (ht : 0 < 1+t/(d:ℝ)) {j : ℕ} (hj : j ≤ d*(d+1)/2+1) :
    intrinsicTail d t j = (stretchedCone (d := d) (t/d) ht).tail j := by
  have hw := (isIntrinsic_coneWeights d t hd ht).unique (stretchedCone_law ht)
  unfold intrinsicTail
  rw [hw]
  exact SectionCone.sum_weights _ (stretchedCone_support _ ht) hj

/-- Conditional rotation in the sample index makes the m−1 Gaussian contrasts iid.
For a Haar section of codimension m−1, twice the parity tail from degree m is
sandwiched between the tails starting at m and m−1. -/
theorem crofton_interlacing {d m : ℕ} (t : ℝ) (hd : 0 < d) (hm : 2 ≤ m)
    (hp : m < d*(d+1)/2) (ht : 0 < 1+t/(d:ℝ)) :
    intrinsicTail d t m ≤ deformedHaarProb d m t ∧
      deformedHaarProb d m t ≤ intrinsicTail d t (m-1) := by
  rw [deformedHaarProb_eq_crossing hm ht,
    intrinsicTail_eq_crossing_tail hd ht (j := m) (by omega),
    intrinsicTail_eq_crossing_tail hd ht (j := m-1) (by omega)]
  have h := (stretchedCone (d := d) (t/d) ht).interlace (m-1)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h

/-- Combine the mean displacement with the revised schedule, including the explicit
correction of one row from projecting off the common measurement level. -/
theorem standardized_intrinsic_cutoffs {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) (t : ℝ) :
    Tendsto (fun d : ℕ => (statDimension d t - (m d:ℝ))/(d:ℝ)) atTop
        (𝓝 (α+kappa-kappa*t)) ∧
    Tendsto (fun d : ℕ => (statDimension d t - ((m d - 1 : ℕ):ℝ))/(d:ℝ)) atTop
        (𝓝 (α+kappa-kappa*t)) := by
  have h1 : Tendsto (fun d : ℕ => (statDimension d t - (m d:ℝ))/(d:ℝ)) atTop
      (𝓝 (α+kappa-kappa*t)) := by
    have h := ((deformed_energy_moments t).1.add hm).add_const kappa
    convert h.congr' _ using 1
    · congr 1; ring
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
      dsimp [center]
      field_simp
      ring
  refine ⟨h1, ?_⟩
  have h := h1.add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [hm.eventually_interior] with d hd
  simp only [Nat.cast_sub (by omega : 1 ≤ m d), Nat.cast_one]
  ring

/-- Deformed Haar profile at the sample schedules centered for the one-leg conjecture. -/
theorem deformed_Haar_fit_limit {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) (t : ℝ) :
    Tendsto (fun d => deformedHaarProb d (m d) t) atTop
      (𝓝 (Phi ((α + kappa - kappa*t)/sigma))) := by
  have h := standardized_intrinsic_cutoffs hm t
  have hl := intrinsic_tail_CLT t h.1
  have hu := intrinsic_tail_CLT t h.2
  have hdt := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (-t)
  have hb : ∀ᶠ d : ℕ in atTop, intrinsicTail d t (m d) ≤ deformedHaarProb d (m d) t ∧
      deformedHaarProb d (m d) t ≤ intrinsicTail d t (m d-1) := by
    filter_upwards [hm.eventually_interior, hdt] with d hd hdt'
    apply crofton_interlacing t hd.1 hd.2.1 hd.2.2
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd.1
    have h' : -1 < t/(d:ℝ) := (lt_div_iff₀ hd').2 (by linarith)
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (hb.mono fun _ h => h.1)
    (hb.mono fun _ h => h.2)

end
end EllipsoidFitting.CriticalCLT
