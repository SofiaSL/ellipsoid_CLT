import roadmap.ellipsoid_clt_spectral_moment

/-!
# Expected support comparison for centered spectra

The only probabilistic input in the comparison is a bound on the
exceptional set for the ordered eigenvalues. Neither support function
needs an integrability or regularity assumption.
-/
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow
variable {d m : ℕ}

def support (T : Set (MatE d)) (A : Mat d) := supOnE T (ofMat A)

section
variable {T : Set (MatE d)} (hT : ∀ v ∈ T, ‖v‖ ≤ 1) (hz : 0 ∈ T)
include hT hz
theorem support_bounds (A : Mat d) : 0 ≤ support T A ∧ support T A ≤ ‖ofMat A‖ := by
  refine ⟨by simpa [support] using le_supOnE hT (ofMat A) hz, ?_⟩
  refine csSup_le ⟨_,0,hz,rfl⟩ ?_
  rintro _ ⟨x,hx,rfl⟩
  exact (real_inner_le_norm _ x).trans (mul_le_of_le_one_right (norm_nonneg _) (hT x hx))

theorem support_continuous : Continuous (support T) :=
  (supOnE_lipschitz hT ⟨0,hz⟩).continuous.comp (show Continuous (ofMat (d:=d)) by
    unfold ofMat; fun_prop)

theorem support_convex : ConvexOn ℝ Set.univ (support T) := by
  refine ⟨convex_univ,fun A _ B _ a b ha hb _ => ?_⟩
  refine csSup_le ⟨_,0,hz,rfl⟩ ?_
  rintro _ ⟨x,hx,rfl⟩
  change ⟪a • ofMat A + b • ofMat B,x⟫ ≤ _
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_supOnE hT (ofMat A) hx) ha)
    (mul_le_mul_of_nonneg_left (le_supOnE hT (ofMat B) hx) hb)

theorem support_scale (s : ℝ) (hs : 0 ≤ s) (A : Mat d) :
    support T (s • A) = s * support T A := by
  have aux (t : ℝ) (ht : 0 ≤ t) (B : Mat d) : support T (t • B) ≤ t * support T B := by
    refine csSup_le ⟨_,0,hz,rfl⟩ ?_
    rintro _ ⟨x,hx,rfl⟩
    change ⟪t • ofMat B,x⟫ ≤ _
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (le_supOnE hT (ofMat B) hx) ht
  refine le_antisymm (aux s hs A) ?_
  rcases eq_or_lt_of_le hs with rfl|hs'
  · rw [zero_mul]; exact (support_bounds hT hz _).1
  have h := aux s⁻¹ (by positivity) (s • A)
  rw [inv_smul_smul₀ hs'.ne'] at h
  exact (le_inv_mul_iff₀ hs').mp h

theorem support_moment {q p : ℝ} (hd : 2 ≤ d) (hq : |q| ≤ 1) (hp : |p| ≤ 1) :
    Integrable (fun g => support T (correctedGOE q p g)^2) (stdGaussian (MatE d)) ∧
    (∫ g, support T (correctedGOE q p g)^2 ∂stdGaussian (MatE d)) ≤ 3200*(d:ℝ)^7 := by
  obtain ⟨h,h'⟩ := corrected_moment hd hq hp
  have hle (g : MatE d) := pow_le_pow_left₀ (support_bounds hT hz (correctedGOE q p g)).1
    (support_bounds hT hz _).2 2
  have hi : Integrable (fun g => support T (correctedGOE q p g)^2) (stdGaussian (MatE d)) :=
    h.mono' ((((support_continuous hT hz).measurable.comp (corrected_meas d q p)).pow_const 2
      ).aestronglyMeasurable) (ae_of_all _ fun g => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle g)
  exact ⟨hi,(integral_mono hi h hle).trans h'⟩

theorem support_integrable (w : Fin m → ℝ) (b : ℝ) :
    Integrable (fun v => support T (blockMatrix w b v)) (pilotLawMeasure d m) := by
  refine (block_integrable w b).mono'
    (((support_continuous hT hz).measurable.comp (sample_meas d w b)).aestronglyMeasurable) ?_
  refine ae_of_all _ fun v => ?_
  rw [Real.norm_of_nonneg (support_bounds hT hz _).1]
  exact (support_bounds hT hz _).2

/-- Centered version of the comparison in (7), with the exceptional loss
made explicit. The direction set may depend on an independent pilot. -/
theorem support_comparison (w : Fin m → ℝ) (b : ℝ) {q p : ℝ}
    (hd : 2 ≤ d) (hq : |q| ≤ 1) (hp : |p| ≤ 1)
    {c δ : ℝ} (hpos : 0 < c) (hδ : 0 ≤ δ) (he : δ ≤ c)
    {E : Set (MatE d × (Fin m → Fin d → ℝ))}
    (hgood : ∀ z ∉ E, EdgeBounds (correctedGOE q p z.1) (blockMatrix w b z.2) c δ)
    (hbad : ((stdGaussian (MatE d)).prod (pilotLawMeasure d m)).real E ≤ ((d:ℝ)^10)⁻¹) :
    (1-δ/c)*(∫ g, support T (correctedGOE q p g) ∂stdGaussian (MatE d)) ≤
      (∫ v, support T (blockMatrix w b v) ∂pilotLawMeasure d m) + 3201/(d:ℝ) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  obtain ⟨hx,hx'⟩ := support_moment hT hz hd hq hp
  have h := block_comparison w b q p (support_continuous hT hz)
    (fun A => (support_bounds hT hz A).1) (support_convex hT hz) (support_scale hT hz)
    hx (support_integrable hT hz w b) hpos hδ he (by positivity : 0 < (d:ℝ)^8) hgood
  refine h.trans ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  apply (add_le_add (mul_le_mul_of_nonneg_left hbad (by positivity : 0 ≤ (d:ℝ)^8))
    (div_le_div_of_nonneg_right hx' (by positivity : 0 ≤ (d:ℝ)^8))).trans
  field_simp
  linarith
end
end EllipsoidFitting.CriticalCLT.Spectral
