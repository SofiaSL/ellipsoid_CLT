import Ellipsoid.CLT.empirical_goe
import Ellipsoid.CLT.inward_scale

/-! # Inward spectral comparison for signed sample weights -/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow SupportAlignment BlockSampling
namespace Transport
variable {d m : ℕ} {a : ℝ} {w : Fin m → ℝ}

def Coupled (d : ℕ) : Prop :=
  ∀ {a}, ∀ (hs : Scales d a), ∀ {m : ℕ}, m ≤ d^2 → ∀ (s : Finset (Fin m)),
    s.card = lastBlockSize d → ∀ (w : Fin m → ℝ), (∀ i ∉ s, w i = 0) →
    ∀ (hw : ∑ i, w i^2 = 1) (ha : ∀ i, |√d*w i| ≤ 8*a),
    ((stdGaussian (MatE d)).prod (pilotLawMeasure d m)).real
      {z | ¬ Coupling (sampleModel hs hw ha) w z.1 z.2 (rate d) (deviation d w a)} ≤
      3/(d:ℝ)^12

attribute [local irreducible] rate in
private theorem weighted_law (h : Scales d a) (hw : ∑ i, w i^2 = 1) (ha : ∀ i, |√d*w i| ≤ 8*a)
    (v : Fin m → Fin d → ℝ)
    (he : Empirical (sampleSpectrum w v) (transform d w) (rate d) (rate d ^ 4)) :
    Law (sampleModel h hw ha) (sampleSpectrum w v) (rate d) (deviation d w a) :=
  ⟨small_model h hw ha,h.hd,h.hp,fine_deviation h hw ha,by rw [sampleModel_K]; exact he⟩

private theorem rate_eq (d : ℕ) : (log d ^ 6000)⁻¹ = rate d := rfl

attribute [local irreducible] rate in
theorem coupled : ∀ᶠ d : ℕ in atTop, Coupled d := by
  filter_upwards [sampleLaw 6000,goeLaw 6000,goeMoments 6000] with d hs hg hm
  intro a h m hmd s hcard w hsw hw ha
  have h₁ := hs hmd s hcard w hsw hw (fun i => (ha i).trans h.flat)
  simp only [rate_eq] at h₁ hg hm
  let μ := stdGaussian (MatE d)
  let ν := pilotLawMeasure d m
  have hfst : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd (μ.prod ν) ν := measurePreserving_snd
  have h₂ (s : Set (MatE d)) : (μ.prod ν).real (Prod.fst ⁻¹' s) ≤ μ.real s :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hfst.measure_preimage_le s)
  have h₃ (s : Set (Cloud m d)) : (μ.prod ν).real (Prod.snd ⁻¹' s) ≤ ν.real s :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hsnd.measure_preimage_le s)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add ((h₃ _).trans h₁) ((measureReal_union_le _ _).trans
      (add_le_add ((h₂ _).trans hg) ((h₂ _).trans hm)))).trans_eq (by ring)))
  rintro ⟨g,v⟩ hz
  by_contra hn
  apply hz
  have he : Empirical (sampleSpectrum w v) (transform d w) (rate d) (rate d ^ 4) :=
    by_contra fun h => hn (.inl (.inl h))
  have hL := weighted_law h hw ha v he
  refine ⟨hL,zero_law hL (by_contra fun h => hn (.inr (.inl (.inl h)))),?_,
    le_of_not_gt fun h => hn (.inl (.inr h))⟩
  exact ⟨fun i => le_of_not_gt fun h => hn (.inr (.inr (.inl ⟨i,h⟩))),
    le_of_not_gt fun h => hn (.inr (.inr (.inr (.inl h)))),
    le_of_not_gt fun h => hn (.inr (.inr (.inr (.inr (.inl h))))),
    le_of_not_gt fun h => hn (.inr (.inr (.inr (.inr (.inr h)))))⟩

theorem cost (hs : Scales d a) (hw : ∑ i, w i^2 = 1) (ha : ∀ i, |√d*w i| ≤ 8*a)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 10) :
    let δ := b*step (deviation d w a)*scale d
    0 ≤ δ ∧ δ ≤ scale d/32 ∧ δ/(scale d/32) ≤ 1/2 ∧ δ/(scale d/32) ≤
      10^17 * spectralLoss d a w := by
  have h₁ := small_model hs hw ha
  have hd := scale_pos hs.hd
  have h₂ : step (deviation d w a) ≤ 1/1000 := by
    unfold step
    linarith only [pow_le_pow_left₀ h₁.pos.le h₁.tiny 2]
  have h₃ : step (deviation d w a) ≥ 0 := by unfold step; positivity
  refine ⟨by positivity,?_,?_⟩
  · rw [div_eq_mul_one_div (scale d),mul_comm (scale d)]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [mul_le_mul hb' h₂ h₃ (by norm_num : (0:ℝ) ≤ 10)]) hd.le
  · rw [show b*step (deviation d w a)*scale d/(scale d/32) = b*step (deviation d w a)*32
          by field_simp]
    refine ⟨by linarith only [mul_le_mul hb' h₂ h₃ (by norm_num : (0:ℝ) ≤ 10)],?_⟩
    have hx := mul_le_mul_of_nonneg_right hb' h₃
    unfold step at *
    linarith only [deviation_square hs hw ha,hx,sq_nonneg (deviation d w a)]

theorem exceptional {D : ℝ} (hd : 1000 ≤ D) : 3/D^12 + 1/D^12 ≤ (D^11)⁻¹ := by
  have : 0 < D := by linarith
  field_simp
  nlinarith only [hd]

/-- A single spectral coupling controls signed widths at every trace shift.
Paper: Proposition 6.1 (alternative spectral coupling estimate). -/
theorem Coupled.inward (hc : Coupled d) (h : Scales d a) (hm : m ≤ d^2)
    (s : Finset (Fin m)) (hcard : s.card = lastBlockSize d)
    (hsw : ∀ i ∉ s, w i = 0) (hw : ∑ i, w i^2 = 1) (ha : ∀ i, |√d*w i| ≤ 8*a) :
    Inward d w (10^17) a := by
  obtain ⟨h₁,h₂,_,h₃⟩ := cost h hw ha (b:=5) (by norm_num) (by norm_num)
  have hd := scale_pos h.hd
  refine ⟨_,div_nonneg h₁ (by positivity),(div_le_one (by positivity)).mpr h₂,h₃,?_⟩
  intro b T hT hz
  obtain ⟨hq,_,hp⟩ := unit_moments hw ha (h.flat.trans (by norm_num))
  have hd' : 2 ≤ d := le_trans (by norm_num) h.dim
  have hbad := (hc h hm s hcard w hsw hw ha).trans
    ((le_add_of_nonneg_right (by positivity)).trans (exceptional (by exact_mod_cast h.dim)))
  rw [show (3201:ℝ) = 3200+1 by norm_num]
  refine support_comparison hT hz hd' (corrected_invariant d _ _) (shifted_invariant d w b)
    (corrected_meas d _ _) (sample_meas d w b) (support_moment hT hz hd' hq hp)
    (support_integrable hT hz w b) (by positivity) h₁ h₂ ?_ hbad
  intro z hz
  have hu := (not_not.mp hz).edge b
  rw [sampleModel_q,sampleModel_p] at hu
  exact hu

end Transport

theorem inwardEstimate : InwardEstimate := by
  refine ⟨10^17,by norm_num,?_⟩
  filter_upwards [Transport.scales] with a hs
  filter_upwards [hs,Transport.coupled] with d h hc
  exact fun hm s hcard _ => hc.inward h hm s hcard

end EllipsoidFitting.CriticalCLT.Spectral
