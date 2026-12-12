import roadmap.critical_weighted_second

/-! # Restoring the complement of a Gaussian cutoff and the ordinary mean -/

open MeasureTheory
namespace EllipsoidFitting.Roadmap.CriticalGram

/-- A clipped estimate on a common event gives a centered estimate on the
whole probability space. Its exceptional probability is charged only the cap. -/
theorem centered_clipped_of_event {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Ω → ℝ} (qm : Measurable Q) (G : Set Ω) (hG : MeasurableSet G) (D : ℝ) :
    let b := ∫v,Q v ∂μ
    (∫v,min ((Q v-b)^2) (D^2) ∂μ) ≤
      2*(∫v in G,min ((Q v)^2) (D^2) ∂μ)+2*b^2+D^2*μ.real Gᶜ := by
  intro b
  let X := fun v => min ((Q v)^2) (D^2)
  let Y := fun v => min ((Q v-b)^2) (D^2)
  have integrable_clip (F : Ω → ℝ) (hF : Measurable F) : Integrable (fun v => min ((F v)^2) (D^2)) μ := by
    apply (integrable_const (D^2)).mono' ((hF.pow_const 2).min measurable_const).aestronglyMeasurable
    exact ae_of_all _ fun v => by rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]; exact min_le_right .. 
  have iX : Integrable X μ := integrable_clip Q qm
  have iY : Integrable Y μ := integrable_clip _ (qm.sub measurable_const)
  have point v : Y v ≤ 2*X v+2*b^2 := by
    dsimp only [X,Y]
    rcases le_total ((Q v)^2) (D^2) with h|h
    · rw [min_eq_left h]
      apply (min_le_left _ _).trans
      nlinarith only [sq_nonneg (Q v+b)]
    · rw [min_eq_right h]
      apply (min_le_right _ _).trans
      linarith only [sq_nonneg D,sq_nonneg b]
  have good := setIntegral_mono_on iY.integrableOn ((iX.const_mul 2).add (integrable_const (2*b^2))).integrableOn hG (fun v _ => point v)
  change (∫v in G,Y v ∂μ) ≤ ∫v in G, 2*X v+2*b^2 ∂μ at good
  rw [integral_add (iX.integrableOn.const_mul _) (integrable_const _),integral_const_mul] at good
  have c : (∫ _ in G, 2*b^2 ∂μ) ≤ 2*b^2 := by
    apply (integral_mono_measure Measure.restrict_le_self (ae_of_all μ fun _ => by positivity) (integrable_const _)).trans_eq
    simp
  have bad := setIntegral_mono_on (s:=Gᶜ) iY.integrableOn (integrable_const (D^2)).integrableOn hG.compl
    (fun v _ => min_le_right ((Q v-b)^2) (D^2))
  rw [setIntegral_const,smul_eq_mul,mul_comm] at bad
  change (∫v,Y v ∂μ) ≤ 2*(∫v in G,X v ∂μ)+2*b^2+D^2*μ.real Gᶜ
  rw [←integral_add_compl hG iY]
  linarith only [good,c,bad]

end EllipsoidFitting.Roadmap.CriticalGram
