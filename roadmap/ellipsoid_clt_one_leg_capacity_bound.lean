import roadmap.ellipsoid_clt_global_capacity

/-!
# Spectral floor for the entire normalized one-leg sample

The primary squared radius enters the normalized angular coefficient in the
denominator. Bounding the radius ratio on the same regular event as the
unnormalized comparison allows the Gaussian block estimate to apply.
-/

noncomputable section

open MeasureTheory Matrix Filter Topology EllipsoidFitting.Roadmap

namespace EllipsoidFitting.CriticalCLT

/-- The normalized one-leg shape matrix whose trace equals the dimension
on positive primary radii. -/
def oneLegShape {d : ℕ} (z : RowNoise d) : Mat d :=
  ((d : ℝ) / radiusSq z.1) • affineMeasurement (oneLegRow z)

/-- The average normalized one-leg shape matrix dominates half the identity. -/
def oneLegMeanFloor {d m : ℕ} (z : Fin m → RowNoise d) : Prop :=
  (((m : ℝ)⁻¹ • ∑ i, oneLegShape (z i)) - (2 : ℝ)⁻¹ • (1 : Mat d)).PosSemidef

private def clippedRatio (r s : ℝ) := min 3 (Real.sqrt (2 * s / r))

private theorem oneLegMeanFloor_of_bounds {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (z : Fin m → RowNoise d)
    (hr : ∀ i, 7 / 8 * (d : ℝ) ≤ radiusSq (z i).1 ∧ radiusSq (z i).2.1 ≤ 2 * d)
    (hb : ∀ u : Fin d → ℝ, Roadmap.enorm u = 1 →
      |qf (scaledAngularBlock clippedRatio Finset.univ z) u| ≤ (m : ℝ) / 8) :
    oneLegMeanFloor z := by
  classical
  let G := scaledAngularBlock clippedRatio Finset.univ z
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have he (i : Fin m) : oneLegShape (z i) =
      1 + clippedRatio (radiusSq (z i).1) (radiusSq (z i).2.1) • tracelessGaussian (z i).2.2 := by
    have hp : 0 < radiusSq (z i).1 := by linarith [(hr i).1]
    rw [oneLegShape, (angularShape_formulas hd (z i) hp).2, clippedRatio, min_eq_right]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, (div_le_iff₀ hp).mpr (by linarith [(hr i).1, (hr i).2])⟩
  have hsum : ∑ i, oneLegShape (z i) = (m : ℝ) • (1 : Mat d) + G := by
    simp only [he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    ext a b
    simp [Matrix.one_apply]
  change (((m : ℝ)⁻¹ • ∑ i, oneLegShape (z i)) - (2 : ℝ)⁻¹ • (1 : Mat d)).PosSemidef
  rw [hsum, smul_add, smul_smul, inv_mul_cancel₀ hm'.ne', one_smul]
  apply posSemidef_of_unit_qf_nonneg
  · apply Matrix.IsHermitian.ext
    intro a b
    have hs : G a b = G b a := by
      simp only [G, scaledAngularBlock, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl; intro i _
      congr 1
      simp only [tracelessGaussian, canonicalGaussian, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply]
      by_cases h : a = b
      · subst b; rfl
      · simp [h, Ne.symm h, add_comm]
    simp [Matrix.one_apply, hs, eq_comm (a := a) (b := b)]
  · intro u hu
    have hu' : u ⬝ᵥ u = 1 := by
      have h := sqn_eq u
      simp only [hu, one_pow] at h
      simpa only [dotProduct, Graph.RadialGaussianStein.sqRadius, sq] using h
    have h := (abs_le.mp (hb u hu)).1
    rw [qf_eq_dot_mulVec] at h ⊢
    rw [sub_mulVec, dotProduct_sub, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec,
      one_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hu']
    have hh : -((m : ℝ)/8) * (m : ℝ)⁻¹ ≤ (u ⬝ᵥ (G *ᵥ u)) * (m : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hm'.le)
    field_simp at hh ⊢
    linarith

/-- Explicit exceptional probability for the spectral floor of the entire
normalized sample. -/
theorem oneLegMeanFloor_failure_le {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    (noiseLaw d m).real {z | ¬oneLegMeanFloor z} ≤
      ((2 * ⌈2 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ)^d * (2 * Real.exp (-(m:ℝ)/18432))
        + 3 * (m : ℝ) * Real.exp (-(d : ℝ)/512) := by
  classical
  let E : Set (Fin m → RowNoise d) := {z | ∃ u : Fin d → ℝ, Roadmap.enorm u = 1 ∧
    (m : ℝ)/8 < |qf (scaledAngularBlock clippedRatio Finset.univ z) u|}
  let R : Set (Fin m → RowNoise d) := {z | ∃ i : Fin m, ¬(7 / 8 * (d : ℝ) ≤ radiusSq (z i).1 ∧
    radiusSq (z i).1 ≤ 2 * d ∧ radiusSq (z i).2.1 ≤ 2 * d)}
  have hs : {z : Fin m → RowNoise d | ¬oneLegMeanFloor z} ⊆ E ∪ R := by
    intro z hz
    by_contra h
    have hr (i : Fin m) : 7 / 8 * (d : ℝ) ≤ radiusSq (z i).1 ∧
        radiusSq (z i).1 ≤ 2 * d ∧ radiusSq (z i).2.1 ≤ 2 * d := by
      by_contra hi
      exact h (Or.inr (show z ∈ R from ⟨i, hi⟩))
    exact hz (oneLegMeanFloor_of_bounds hd hm z (fun i => ⟨(hr i).1, (hr i).2.2⟩)
      (fun u hu => le_of_not_gt fun hb => h (Or.inl (show z ∈ E from ⟨u, hu, hb⟩))))
  apply (measureReal_mono (μ := noiseLaw d m) hs (measure_ne_top _ _)).trans
  apply (measureReal_union_le E R).trans
  apply add_le_add _ (irregularRadii_prob_le hd)
  exact scaledAngularBlock_tail clippedRatio (by fun_prop [clippedRatio])
    (fun r s => by rw [clippedRatio, abs_of_nonneg (le_min (by norm_num) (Real.sqrt_nonneg _))]
                   exact min_le_left _ _) hd Finset.univ hm (by simp)

/-- The normalized one-leg mean has a spectral floor with probability tending to one
at each critical offset. -/
theorem oneLegMeanFloor_failure_tendsto_zero {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) :
    Tendsto (fun d => (noiseLaw d (m d)).real {z | ¬oneLegMeanFloor z}) atTop (𝓝 0) := by
  have h := hm.grid_mul_exp_cavity_tendsto (by norm_num : (0:ℝ) < 18432)
  have h' := hm.sq_mul_exp_dimension_tendsto (by norm_num : (0:ℝ) < 512)
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ (by
    simpa only [mul_zero, add_zero] using (h.const_mul 2).add (h'.const_mul 3))
  filter_upwards [hm.eventually_interior] with d hd
  refine (oneLegMeanFloor_failure_le hd.1 (by omega : 0 < m d)).trans ?_
  have h1 : (1:ℝ) ≤ m d := by exact_mod_cast (show 1 ≤ m d by omega)
  have hn : ((m d - 1 : ℕ) : ℝ) ≤ m d := by exact_mod_cast Nat.sub_le (m d) 1
  have hge : Real.exp (-(m d : ℝ) / 18432) ≤ Real.exp (-((m d - 1 : ℕ) : ℝ) / 18432) :=
    Real.exp_le_exp.mpr (by linarith)
  let g := ((2 * ⌈2 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ)^d
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hh : g ≤ (m d : ℝ) * g := le_mul_of_one_le_left hg h1
  have hs : (m d : ℝ) ≤ (m d : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (Nat.cast_nonneg (α := ℝ) (m d))]
  change g * (2 * _) + 3 * _ * _ ≤ 2 * ((m d : ℝ) * g * _) + 3 * ((m d : ℝ)^2 * _)
  calc _ = 2 * (g * Real.exp (-(m d : ℝ) / 18432)) + 3 * ((m d : ℝ) * Real.exp (-(d : ℝ) / 512)) := by ring
       _ ≤ _ := by gcongr

/-- One-leg fitting probability evaluated as the crossing of the global angular
capacity, including the crossing at a zero radial distance. -/
def oneLegAngularRayProb (d m : ℕ) : ℝ :=
  (noiseLaw d m).real {z |
    let w := fun i => (d : ℝ) / radiusSq (z i).1
    weightDistance w ≤ angularRayCapacity (fun i => oneLegShape (z i)) (weightDirection w)}

/-- Losing the spectral floor is the only positive-probability error in passing
from common-level feasibility to the whole-sample angular capacity. -/
theorem oneLegProb_angularRay_error_le {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    |oneLegProb d m - oneLegAngularRayProb d m| ≤
      (noiseLaw d m).real {z | ¬oneLegMeanFloor z} := by
  let μ := noiseLaw d m
  let A : Set (Fin m → RowNoise d) := {z | commonLevel (fun i => oneLegRow (z i))}
  let C : Set (Fin m → RowNoise d) := {z |
    let w := fun i => (d : ℝ) / radiusSq (z i).1
    weightDistance w ≤ angularRayCapacity (fun i => oneLegShape (z i)) (weightDirection w)}
  let E : Set (Fin m → RowNoise d) := {z | ¬oneLegMeanFloor z}
  have hrad : ∀ᵐ z ∂μ, ∀ i, 0 < radiusSq (z i).1 := by
    apply ae_all_iff.mpr
    intro i
    have hp : MeasurePreserving (fun z : Fin m → RowNoise d => (z i).1) μ (standardPointLaw d) :=
      measurePreserving_fst.comp (measurePreserving_eval _ i)
    exact hp.quasiMeasurePreserving.ae (p := fun g : Fin d → ℝ => 0 < radiusSq g)
      (ae_standardPoint_radius_pos hd)
  have he : ∀ᵐ z ∂μ, z ∉ E → (z ∈ A ↔ z ∈ C) := by
    filter_upwards [hrad] with z hz
    intro h
    have hfloor : oneLegMeanFloor z := by simpa [E] using h
    exact rowSample_iff_angularRayCapacity_all_radii hd hm z (fun i => oneLegRow (z i))
      (fun _ => Or.inr rfl) hz (shapeMean_pos_of_floor (by norm_num : (0:ℝ) < 2⁻¹) hfloor)
  have hcover {P Q : Set (Fin m → RowNoise d)} (hp : ∀ᵐ z ∂μ, z ∉ E → z ∈ P → z ∈ Q) :
      μ.real P ≤ μ.real Q + μ.real E := by
    apply (le_trans _ (measureReal_union_le Q E))
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hp] with z hz
    intro hP
    by_cases hE : z ∈ E
    · exact Or.inr hE
    · exact Or.inl (hz hE hP)
  have h₁ := hcover (P := A) (Q := C) (he.mono fun _ h hE => (h hE).mp)
  have h₂ := hcover (P := C) (Q := A) (he.mono fun _ h hE => (h hE).mpr)
  change |μ.real A - μ.real C| ≤ μ.real E
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- The ordinary one-leg fitting probability and its global angular capacity
crossing agree asymptotically at every fixed critical offset. -/
theorem oneLegProb_sub_angularRayProb_tendsto_zero {m : ℕ → ℕ} {α : ℝ}
    (hm : CriticalScale m α) :
    Tendsto (fun d => oneLegProb d (m d) - oneLegAngularRayProb d (m d)) atTop (𝓝 0) := by
  have h := oneLegMeanFloor_failure_tendsto_zero hm
  have hb : ∀ᶠ d in atTop, |oneLegProb d (m d) - oneLegAngularRayProb d (m d)| ≤
      (noiseLaw d (m d)).real {z | ¬oneLegMeanFloor z} := by
    filter_upwards [hm.eventually_interior] with d hd
    exact oneLegProb_angularRay_error_le hd.1 (by omega)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h.neg) h
    (hb.mono fun _ hd => (abs_le.mp hd).1) (hb.mono fun _ hd => (abs_le.mp hd).2)

end EllipsoidFitting.CriticalCLT
