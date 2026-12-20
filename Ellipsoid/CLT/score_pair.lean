import Ellipsoid.CLT.score_reverse
import Ellipsoid.CLT.score_width

/-! # Both spectral comparisons at once -/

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
  simpa [rawWidth,sampleWidth] using
    sample_center_error hT hz hd hw 1

private lemma relative_error {x y G B L D : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ L) (hy : y ≤ 1/2) (hy' : y ≤ L) (hg : 0 ≤ G)
    (hl : (1-x)*G ≤ B + 3201/D^2) (hu : (1-y)*B ≤ G + 13/D^2) :
    |B-G| ≤ 2*L*G + 3201/D^2 := by
  have h := mul_nonneg (hx.trans hx') hg
  have he : 0 ≤ (D^2)⁻¹ := by positivity
  simp only [div_eq_mul_inv] at hl hu ⊢
  refine abs_le.mpr ⟨by linarith only [hl,h,mul_le_mul_of_nonneg_right hx' hg],?_⟩
  rcases le_total B G with hB|hB
  · linarith only [hB,h,he]
  linarith only [hu,he,mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hB),
    mul_le_mul_of_nonneg_right hy' hg]

/-- A relative error bound for signed weights on any supported block.
The exterior edge is needed only to control the upper side.
Paper: Proposition 6.1 (spectral comparison for signed weights). -/
theorem signed_width (h : Transport.Scales d a) (hc : Transport.Coupled d)
    (hr : Green.Rates d (Transport.rate d) t) (hm : m ≤ d^2)
    (s : Finset (Fin m)) (hs : s.card = lastBlockSize d) (hsw : ∀ i ∉ s, w i = 0)
    (hw : ∑ i, w i^2 = 1) (ha : ∀ i, |√d*w i| ≤ 8*a)
    (hT : ∀ v ∈ T, ‖v‖ ≤ 1) (hz : 0 ∈ T) :
    |sampleWidth T w - gaussianWidth T w| ≤
      2*(10^17 * spectralLoss d a w)*gaussianWidth T w +
        3201/(d:ℝ)^2 := by
  let r := Transport.deviation d w a
  let M := Transport.sampleModel h hw ha
  let E := {z : MatE d × Cloud d m | ¬ Transport.Coupling M w z.1 z.2 (Transport.rate d) r}
  let F := {v : Cloud d m | ∃ i, 2+fourth (√d) w+r^2 < |sampleSpectrum w v i - cubic (√d) w|}
  let G := E ∪ Prod.snd ⁻¹' F
  have hg : ((stdGaussian (MatE d)).prod (pilotLawMeasure d m)).real G ≤ ((d:ℝ)^11)⁻¹ := by
    have hp : MeasurePreserving Prod.snd
        ((stdGaussian (MatE d)).prod (pilotLawMeasure d m)) (pilotLawMeasure d m) :=
      measurePreserving_snd
    have hf : ((stdGaussian (MatE d)).prod (pilotLawMeasure d m)).real (Prod.snd ⁻¹' F) ≤
        (pilotLawMeasure d m).real F :=
      ENNReal.toReal_mono (measure_ne_top _ _) (hp.measure_preimage_le F)
    have he := hc h hm s hs w hsw hw ha
    exact (measureReal_union_le _ _).trans ((add_le_add he
      (hf.trans (Signed.exterior h hr hw ha))).trans
        (Transport.exceptional (by exact_mod_cast h.dim)))
  obtain ⟨x,hx,_,hx',lower⟩ := hc.inward h hm s hs hsw hw ha
  obtain ⟨h₁,h₂,hy,h₃⟩ := Transport.cost h hw ha (b:=10) (by norm_num) (by norm_num)
  have hd := Transport.scale_pos h.hd
  obtain ⟨hq,_,hp⟩ := unit_moments hw ha (h.flat.trans (by norm_num))
  refine relative_error hx hx' hy h₃ (integral_nonneg fun _ =>
    (support_bounds hT hz _).1) (lower 1 hT hz) ?_
  refine support_reverse hm hw hT hz (le_trans (by norm_num) h.dim)
    hq hp (by positivity) h₁ h₂ ?_ hg
  intro z hz
  have he : Transport.Coupling M w z.1 z.2 (Transport.rate d) r :=
    by_contra fun hn => hz (.inl hn)
  have hh : ∀ i, |sampleSpectrum w z.2 i - M.q| ≤ 2+M.p+r^2 := by
    unfold M
    rw [Transport.sampleModel_p,Transport.sampleModel_q]
    exact fun i => le_of_not_gt fun hi => hz (.inr ⟨i,hi⟩)
  have hu := he.reverse hh 1
  unfold M at hu
  rw [Transport.sampleModel_q,Transport.sampleModel_p] at hu
  exact hu

end EllipsoidFitting.CriticalCLT.Offset.Score
