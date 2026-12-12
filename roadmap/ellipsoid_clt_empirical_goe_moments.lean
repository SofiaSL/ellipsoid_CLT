import roadmap.ellipsoid_clt_empirical_slepian
import roadmap.ellipsoid_clt_empirical_sample
import roadmap.ellipsoid_clt_empirical_moments
import roadmap.ellipsoid_clt_row_traces

/-!
# Edge and moment estimates for the polynomial GOE spectrum
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow Graph.OriginalEstimatesProof
variable {d : ℕ}

private def bottom (d : ℕ) : SectionCone (MatE d) where
  carrier := {0}
  zero_mem := rfl
  closed := isClosed_singleton
  convex := convex_singleton _
  smul_mem := by rintro _ rfl t _; exact smul_zero t

private theorem power (g : MatE d) (n : ℕ) :
    ∑ i, goeSpectrum g i ^ n = (GOE.normalized g ^ n).trace := by
  rw [GOE.normalized,_root_.smul_pow,trace_smul,smul_eq_mul,
    trace_pow_eq_sum_eigenvalues (symPart_isHermitian _),Finset.mul_sum]
  simp only [goeSpectrum,scaledEigen,mul_pow]

private theorem moment_rate {g : MatE d} {η : ℝ} (hd : 0 < d) (hp : 1 ≤ log d)
    (hh : 10000000*log d ≤ η*d) (hg : PurePowers g) (n : ℕ) (hn : n ≤ 3) :
    |(∑ i, goeSpectrum g i ^ n)/d - unitSemicircleMoment n| ≤ η := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [power,div_sub' hD.ne',abs_div,abs_of_pos hD,div_le_iff₀ hD]
  have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 128) hn
  have hv := mul_le_mul_of_nonneg_left hu (by linarith only [hp] : 0 ≤ log d)
  linarith only [hg n,hv,hh,hp]

theorem goeMoments : goeMomentEstimate := by
  intro k
  filter_upwards [Green.rates k,eventually_ge_atTop 1000000,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 32000,
    Separator.eventually_log_gap 10000000 1 k] with d h hd hp hs
  change 32000 ≤ log d at hp
  have hh : 10000000*log d ≤ (log d ^ k)⁻¹ * d := by
    rw [pow_one,one_div,div_le_iff₀ (by have := h.hd; positivity)] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left
      (sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ (by linarith only [h.large]) (by decide)⟩)
      h.pos.le)
  obtain ⟨D,_,hD,hg⟩ := typical_powers (bottom d) hd hp (by
    intro g h
    change g = 0 at h
    subst g
    exact (show (0 : Mat d).IsSymm from Matrix.isSymm_zero))
  have hu : (stdGaussian (MatE d)).real Dᶜ ≤ 1/(d:ℝ)^14 := by
    have hv := h.hd
    exact hD.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith only [h.large]) (by decide)))
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    ((measureReal_union_le _ _).trans ((add_le_add (Green.edge_tail h) hu).trans
      (Green.two_rates h.large)))
  intro g hx
  by_cases h' : g ∈ D
  · have hv := moment_rate h.hd h.loglarge hh (hg g h').2
    have h1 := hv 1 (by decide)
    have h2 := hv 2 (by decide)
    have h3 := hv 3 (by decide)
    have he : unitSemicircleMoment 2 = 1 := by
      simpa using unitSemicircleMoment_even 1
    rw [he] at h2
    rw [unitSemicircleMoment_odd (by decide : Odd 1),sub_zero] at h1
    simp only [pow_one] at h1
    rw [unitSemicircleMoment_odd (by decide : Odd 3),sub_zero] at h3
    rcases hx with hx|hx|hx|hx
    · exact .inl hx
    · exact (h1.not_gt hx).elim
    · exact (h2.not_gt hx).elim
    · exact (h3.not_gt hx).elim
  · exact .inr h'
end EllipsoidFitting.CriticalCLT.Spectral
