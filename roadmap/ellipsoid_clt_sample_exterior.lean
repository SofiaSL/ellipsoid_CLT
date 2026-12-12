import roadmap.ellipsoid_clt_sample_edge

/-!
# Exterior edge estimates on both sides of a signed spectrum
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
namespace EllipsoidFitting.CriticalCLT.Spectral.Signed
open TighterWindow SupportAlignment
variable {d m : ℕ} {w : Fin m → ℝ} {a t : ℝ}

private theorem objective_eq (hd : 0 < d) (w : Fin m → ℝ) (v : Fin m → Fin d → ℝ)
    {b : Fin d → ℝ} (hb : b ⬝ᵥ b = 1) :
    objective (scaled d w) v b - ∑ i, scaled d w i =
      d * (b ⬝ᵥ (Green.W w v *ᵥ b)) := by
  rw [objective,Green.W_eq,sum_mulVec,dotProduct_sum,Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,sub_mulVec,dotProduct_sub,one_mulVec,hb,
    vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,smul_eq_mul,dotProduct_comm b (v i)]
  have he : scaled d w i = d * Green.coeff d w i := by
    unfold scaled Green.coeff
    field_simp
    rw [sq_sqrt (by positivity),mul_comm]
  rw [he]; ring

private theorem witness (hd : 0 < d) (w : Fin m → ℝ) (v : Fin m → Fin d → ℝ)
    (i : Fin d) : ∃ b : Fin d → ℝ, (∑ j, b j^2) = 1 ∧
      objective (scaled d w) v b - ∑ j, scaled d w j = d * sampleSpectrum w v i := by
  obtain ⟨he,hb⟩ := eigenvalue_eq_quad (sample_sym w 1 v) i
  refine ⟨_,?_,(objective_eq hd w v hb).trans ?_⟩
  · simpa only [dotProduct,← sq] using hb
  · rw [sampleSpectrum,scaledEigen,he,Green.W,smul_mulVec,dotProduct_smul,smul_eq_mul]

private theorem reverse (w : Fin m → ℝ) (v : Fin m → Fin d → ℝ) (b : Fin d → ℝ) :
    objective (scaled d (-w)) v b - ∑ j, scaled d (-w) j =
      -(objective (scaled d w) v b - ∑ j, scaled d w j) := by
  simp only [objective,scaled,Pi.neg_apply,mul_neg,neg_mul,sum_neg_distrib]
  ring

private theorem neg_moments (d : ℕ) (w : Fin m → ℝ) (a : ℝ) :
    cubic (√d) (-w) = -cubic (√d) w ∧ fourth (√d) (-w) = fourth (√d) w ∧
    Transport.deviation d (-w) a = Transport.deviation d w a := by
  have h₁ : cubic (√d) (-w) = -cubic (√d) w := by
    rw [cubic,cubic,← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [Pi.neg_apply]; ring
  have h₂ : fourth (√d) (-w) = fourth (√d) w := by
    rw [fourth,fourth]
    exact sum_congr rfl fun i _ => by rw [Pi.neg_apply]; ring
  exact ⟨h₁,h₂,by simp only [Transport.deviation,Transport.radius,h₁,h₂,abs_neg]⟩

theorem exterior (hs : Transport.Scales d a) (h : Green.Rates d (Transport.rate d) t)
    (hw : ∑ i, w i^2 = 1) (ha : ∀ i, |√d*w i| ≤ 8*a) :
    (pilotLawMeasure d m).real {v | ∃ i, 2+fourth (√d) w+Transport.deviation d w a^2 <
      |sampleSpectrum w v i - cubic (√d) w|} ≤ 1/(d:ℝ)^12 := by
  have hw' : ∑ i, (-w) i^2 = 1 := by simpa only [Pi.neg_apply,neg_sq] using hw
  have ha' (i) : |√d*(-w) i| ≤ 8*a := by rw [Pi.neg_apply,mul_neg,abs_neg]; exact ha i
  have h₁ := shifted_tail hs h hw ha
  have h₂ := shifted_tail hs h hw' ha'
  obtain ⟨h₃,h₄,h₅⟩ := neg_moments d w a
  rw [h₃,h₄,h₅] at h₂
  have hd := h.hd
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    ((measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans ?_))
  · rintro v ⟨i,hi⟩
    obtain ⟨b,hb,hv⟩ := witness hd w v i
    rw [abs_eq_max_neg] at hi
    rcases lt_max_iff.mp hi with hi|hi
    · exact .inl ⟨b,hb,by linarith only [hv,mul_lt_mul_of_pos_left hi hd']⟩
    · exact .inr ⟨b,hb,by linarith only [hv,reverse w v b,mul_lt_mul_of_pos_left hi hd']⟩
  · rw [← add_mul]
    refine (mul_le_mul_of_nonneg_left h.prob (by norm_num : (0:ℝ) ≤ 4+4)).trans ?_
    field_simp
    have hh : 8 ≤ (d:ℝ)^88 := (show (8:ℝ) ≤ d by linarith only [h.large]).trans
      (le_self_pow₀ (by linarith only [h.large]) (by decide))
    linarith only [hh]
end EllipsoidFitting.CriticalCLT.Spectral.Signed
