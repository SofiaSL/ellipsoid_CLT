import Ellipsoid.CLT.spectral_moment

/-! # Expected support comparison for centered spectra -/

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

theorem support_add (A B : Mat d) : support T (A+B) ≤ support T A + support T B := by
  refine csSup_le ⟨_,0,hz,rfl⟩ ?_
  rintro _ ⟨v,hv,rfl⟩
  change ⟪ofMat A + ofMat B,v⟫ ≤ _
  rw [inner_add_left]
  exact add_le_add (le_supOnE hT _ hv) (le_supOnE hT _ hv)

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

theorem support_convex : ConvexOn ℝ Set.univ (support T) := by
  refine ⟨convex_univ,fun A _ B _ a b ha hb _ => ?_⟩
  exact (support_add hT hz _ _).trans_eq (by
    rw [support_scale hT hz a ha,support_scale hT hz b hb]; rfl)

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
  refine (raw_int w b).mono'
    (((support_continuous hT hz).measurable.comp (sample_meas d w b)).aestronglyMeasurable) ?_
  refine ae_of_all _ fun v => ?_
  rw [Real.norm_of_nonneg (support_bounds hT hz _).1]
  exact (support_bounds hT hz _).2.trans (center_norm _)

/-- An inward spectral bound compares mean supports in either orientation.
Only the source law pays its second moment on the exceptional set. The target
needs just an integrable support. The set of directions need not be measurable.
Paper: One comparison for both signs of support, equation (20). -/
theorem support_comparison {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : A → Mat d} {Y : B → Mat d} (hd : 2 ≤ d)
    (hx : Invariant μ X) (hy : Invariant ν Y) (mx : Measurable X) (my : Measurable Y)
    {C : ℝ} (hm : Integrable (fun z => support T (X z)^2) μ ∧
      (∫ z, support T (X z)^2 ∂μ) ≤ C*(d:ℝ)^7)
    (hi : Integrable (fun z => support T (Y z)) ν)
    {c δ : ℝ} (hpos : 0 < c) (hδ : 0 ≤ δ) (he : δ ≤ c)
    {E : Set (A × B)} (hgood : ∀ z ∉ E, EdgeBounds (X z.1) (Y z.2) c δ)
    (hbad : (μ.prod ν).real E ≤ ((d:ℝ)^11)⁻¹) :
    (1-δ/c)*(∫ z, support T (X z) ∂μ) ≤
      (∫ z, support T (Y z) ∂ν) + (C+1)/(d:ℝ)^2 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hf := support_continuous hT hz
  have hix := ((memLp_two_iff_integrable_sq
    (hf.measurable.comp mx).aestronglyMeasurable).mpr hm.1).integrable (by norm_num)
  have h := expected_comparison hf (fun A => (support_bounds hT hz A).1)
    (support_convex hT hz) (support_scale hT hz) (hx.first ν) (hy.second μ)
    (mx.comp measurable_fst) (my.comp measurable_snd)
    (hix.comp_fst ν) (hi.comp_snd μ) (hm.1.comp_fst ν) hpos hδ he
    (by positivity : 0 < (d:ℝ)^9) hgood
  erw [integral_prod _ (hix.comp_fst ν),integral_prod _ (hi.comp_snd μ),
    integral_prod _ (hm.1.comp_fst ν)] at h
  simp only [Function.comp_def,integral_const,probReal_univ,one_smul,add_assoc] at h
  refine h.trans (add_le_add le_rfl ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left hbad (by positivity : 0 ≤ (d:ℝ)^9))
    (div_le_div_of_nonneg_right hm.2 (by positivity : 0 ≤ (d:ℝ)^9))).trans ?_
  field_simp
  linarith
end
end EllipsoidFitting.CriticalCLT.Spectral
