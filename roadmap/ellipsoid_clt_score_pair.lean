import roadmap.ellipsoid_clt_score_reverse
import roadmap.ellipsoid_clt_score_width

/-!
# Both spectral comparisons at once
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Matrix Finset
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral SupportAlignment
variable {d m : ℕ} {a t : ℝ} {w : Fin m → ℝ} {T : Set (MatE d)}

def gaussianWidth (T : Set (MatE d)) (w : Fin m → ℝ) :=
  ∫ g, support T (correctedGOE (cubic (√d) w) (fourth (√d) w) g) ∂stdGaussian (MatE d)
def sampleWidth (T : Set (MatE d)) (w : Fin m → ℝ) :=
  ∫ z, support T (blockMatrix w 1 z) ∂pilotLawMeasure d m
def rawWidth (T : Set (MatE d)) (w : Fin m → ℝ) :=
  ∫ z, support T (sampleMatrix w 1 z) ∂pilotLawMeasure d m

theorem raw_center (hd : 0 < d) (hw : ∑ i, w i^2 = 1)
    (hT : ∀ v ∈ T, ‖v‖ ≤ 1) (hz : 0 ∈ T) :
    |rawWidth T w - sampleWidth T w| ≤ 1 := by
  have hx : Measurable (sampleMatrix (d:=d) w 1) := by
    apply Continuous.measurable; unfold sampleMatrix; fun_prop
  have hc := cost_sample hd hw 1
  exact (support_mean_shift hT hz hd hx (support_integrable hT hz w 1) hc.1).2.trans
    (by simpa using hc.2)

theorem both (h : Transport.Scales d a) (hc : Transport.Coupled d)
    (hr : Green.Rates d (Transport.rate d) t) (hm : m ≤ d^2)
    (hm' : m = lastBlockSize d) (hw : ∑ i, w i^2 = 1) (ha : ∀ i, |√d*w i| ≤ 8*a)
    (hT : ∀ v ∈ T, ‖v‖ ≤ 1) (hz : 0 ∈ T) :
    ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 10^17 * SupportAlignment.loss (2*a) (unitScale d) (√d) w ∧
      0 ≤ y ∧ y ≤ 10^17 * SupportAlignment.loss (2*a) (unitScale d) (√d) w ∧
      (1-x)*gaussianWidth T w ≤ sampleWidth T w + 3201/(d:ℝ) ∧
      (1-y)*sampleWidth T w ≤ gaussianWidth T w + 13 := by
  let r := Transport.deviation d w a
  let M := Transport.sampleModel h hw ha
  let E := {z : MatE d × Cloud d m | ¬ Transport.Coupling M w z.1 z.2 (Transport.rate d) r}
  let F := {v : Cloud d m | ∃ i, 2+fourth (√d) w+r^2 < |sampleSpectrum w v i - cubic (√d) w|}
  let G := E ∪ Prod.snd ⁻¹' F
  have hg : ((stdGaussian (MatE d)).prod (pilotLawMeasure d m)).real G ≤ ((d:ℝ)^10)⁻¹ := by
    have hp : MeasurePreserving Prod.snd
        ((stdGaussian (MatE d)).prod (pilotLawMeasure d m)) (pilotLawMeasure d m) :=
      measurePreserving_snd
    have hf : ((stdGaussian (MatE d)).prod (pilotLawMeasure d m)).real (Prod.snd ⁻¹' F) ≤
        (pilotLawMeasure d m).real F :=
      ENNReal.toReal_mono (measure_ne_top _ _) (hp.measure_preimage_le F)
    have he := hc h hm univ (by simpa using hm') w (by simp) hw ha
    exact (measureReal_union_le _ _).trans ((add_le_add he
      (hf.trans (Signed.exterior h hr hw ha))).trans
        (Transport.exceptional (by exact_mod_cast h.dim)))
  have he (z) (hz : z ∉ G) : Transport.Coupling M w z.1 z.2 (Transport.rate d) r :=
    by_contra fun hn => hz (.inl hn)
  obtain ⟨h₁,h₂,h₃⟩ := Transport.cost h hw ha (b:=5) (by norm_num) (by norm_num)
  obtain ⟨h₄,h₅,h₆⟩ := Transport.cost h hw ha (b:=10) (by norm_num) (by norm_num)
  have hd := Transport.scale_pos h.hd
  have hd' : 2 ≤ d := le_trans (by norm_num) h.dim
  obtain ⟨hq,hp,hp'⟩ := light_moments hw ha
  have hq' := hq.trans (h.flat.trans (by norm_num : (1:ℝ)/8 ≤ 1))
  have hp'' : |fourth (√d) w| ≤ 1 :=
    (abs_of_nonneg hp).le.trans (hp'.trans ((pow_le_pow_left₀ (mul_nonneg
      (by norm_num : (0:ℝ) ≤ 8) h.pos.le) h.flat 2).trans (by norm_num)))
  refine ⟨_,_,div_nonneg h₁ (by positivity),h₃,div_nonneg h₄ (by positivity),h₆,?_,?_⟩
  · refine support_comparison hT hz w 1 hd' hq' hp'' (by positivity) h₁ h₂ ?_ hg
    intro z hz
    have hu := (he z hz).edge 1
    unfold M at hu
    rw [Transport.sampleModel_q,Transport.sampleModel_p] at hu
    exact hu
  · refine support_reverse hm hw hT hz hd' hq' hp'' (by positivity) h₄ h₅ ?_ hg
    intro z hz
    have hh : ∀ i, |sampleSpectrum w z.2 i - M.q| ≤ 2+M.p+r^2 := by
      unfold M
      rw [Transport.sampleModel_p,Transport.sampleModel_q]
      exact fun i => le_of_not_gt fun hi => hz (.inr ⟨i,hi⟩)
    have hu := (he z hz).reverse hh 1
    unfold M at hu
    rw [Transport.sampleModel_q,Transport.sampleModel_p] at hu
    exact hu

end EllipsoidFitting.CriticalCLT.Offset.Score
