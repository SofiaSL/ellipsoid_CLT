import roadmap.ellipsoid_clt_outward_edge
import roadmap.ellipsoid_clt_outward_goal
import roadmap.ellipsoid_clt_sample_exterior

/-!
# Outward spectral comparison for the signed sample
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow SupportAlignment BlockSampling

theorem outwardEstimate : OutwardEstimate := by
  refine ⟨10^17,by norm_num,?_⟩
  filter_upwards [Transport.scales] with a hs
  filter_upwards [hs,Transport.coupled,Green.rates 6000] with d h hc hr
  intro m hm s hcard w hsw hw ha
  obtain ⟨h₁,h₂,h₃⟩ := Transport.cost h hw ha (b:=10) (by norm_num) (by norm_num)
  have hd := Transport.scale_pos h.hd
  let r := Transport.deviation d w a
  let M := Transport.sampleModel h hw ha
  let E := {z : MatE d × Cloud m d | ¬ Transport.Coupling M w z.1 z.2 (Transport.rate d) r}
  let F := {v : Cloud m d | ∃ i, 2+fourth (√d) w+r^2 < |sampleSpectrum w v i - cubic (√d) w|}
  refine ⟨_,_,by positivity,h₁,h₂,h₃,E ∪ (Prod.snd ⁻¹' F),?_,?_⟩
  · intro z hz
    have he : ∀ i, |sampleSpectrum w z.2 i - M.q| ≤ 2+M.p+r^2 := by
      unfold M
      rw [Transport.sampleModel_p,Transport.sampleModel_q]
      exact fun i => le_of_not_gt fun hi => hz (.inr ⟨i,hi⟩)
    have hu : Transport.Coupling M w z.1 z.2 (Transport.rate d) r :=
      by_contra fun hn => hz (.inl hn)
    have hv := hu.reverse he (1-4/(d:ℝ))
    unfold M at hv
    rw [Transport.sampleModel_q,Transport.sampleModel_p] at hv
    exact hv
  · have hp : MeasurePreserving Prod.snd
        ((stdGaussian (MatE d)).prod (pilotLawMeasure d m)) (pilotLawMeasure d m) :=
      measurePreserving_snd
    have hf : ((stdGaussian (MatE d)).prod (pilotLawMeasure d m)).real (Prod.snd ⁻¹' F) ≤
        (pilotLawMeasure d m).real F :=
      ENNReal.toReal_mono (measure_ne_top _ _) (hp.measure_preimage_le F)
    exact (measureReal_union_le _ _).trans ((add_le_add (hc h hm s hcard w hsw hw ha)
      (hf.trans (Signed.exterior h hr hw ha))).trans
        (Transport.exceptional (by exact_mod_cast h.dim)))

end EllipsoidFitting.CriticalCLT.Spectral
