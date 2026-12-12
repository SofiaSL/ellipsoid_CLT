import roadmap.ellipsoid_clt_support_extension
import roadmap.ellipsoid_clt_support_uniform
import roadmap.ellipsoid_clt_support_reps
import roadmap.ellipsoid_clt_separator_heads

/-!
# Conditioning and counting for uniform support

Freeze exactly the rows where the light weights vanish. The design
event is charged only once. A union over fine-grid pairs controls
light fluctuations, and the heavy displacement uses one test for
each multiset of bin averages.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Matrix Filter Finset
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow Separator
open private redraw_preserving from roadmap.ellipsoid_clt_separator_heads

variable {d m : ℕ} {s : Finset (Fin m)} {T : Set (MatE d)}
    {w z : Fin m → ℝ} {R D t : ℝ}

private def shortfall (T : Set (MatE d)) (s : Finset (Fin m))
    (w z : Fin m → ℝ) (c t : ℝ) :=
  {v : Fin m → Fin d → ℝ | designGood s v ∧
    support T (sampleMatrix (w+z) c v) + (t+3) < meanShift T w c (sampleMatrix z c v)}

private theorem shortfall_meas (hT : ∀ B ∈ T, ‖B‖ ≤ 1) (hz : 0 ∈ T) (c : ℝ) :
    MeasurableSet (shortfall T s w z c t) := by
  unfold shortfall
  rw [Set.ofPred_and]
  apply (designGood_closed s).measurableSet.inter
  apply measurableSet_lt (((support_continuous hT hz).measurable.comp
      (raw_meas d (w+z) c)).add measurable_const)
  have h : Measurable (fun p : (Fin m → Fin d → ℝ) × (Fin m → Fin d → ℝ) =>
      support T (sampleMatrix z c p.1 + sampleMatrix w c p.2)) :=
    (support_continuous hT hz).measurable.comp
      (((raw_meas d z c).comp measurable_fst).add ((raw_meas d w c).comp measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

private theorem shortfall_tail (hT : ∀ B ∈ T, ‖B‖ ≤ 1) (hz : 0 ∈ T)
    (hd : 0 < d) (hb : ∀ B ∈ T, ‖B‖ ≤ R)
    (hw : ∀ i, |w i| ≤ 1/√d) (hws : ∀ i ∉ s, w i = 0)
    (hdis : ∀ i, w i = 0 ∨ z i = 0) (c : ℝ) (ht : 0 ≤ t)
    (hL : 0 < slopeBound s R d) (hL' : slopeBound s R d ≤ 1)
    (hD : 0 < D) (hn : ((m*d:ℕ):ℝ) * ((m*d:ℕ)+2) ≤ D)
    (hp : 9^d * exp (-(s.card:ℝ)) ≤ 1/D) :
    (pilotLawMeasure d m).real (shortfall T s w z c t) ≤
      exp (-t^2/(2*(slopeBound s R d)^2)) := by
  let H := univ.filter (fun i => w i = 0)
  let μ := pilotLawMeasure d m
  let τ (p : (Fin m → Fin d → ℝ) × (Fin m → Fin d → ℝ)) := redraw H p.1 p.2
  have hτ : MeasurePreserving τ (μ.prod μ) μ := redraw_preserving H
  have hs := shortfall_meas (s:=s) (w:=w) (z:=z) (t:=t) hT hz c
  have he := hs.preimage hτ.measurable
  rw [measureReal_def,← hτ.measure_preimage hs.nullMeasurableSet,Measure.prod_apply he,
    ← integral_toReal (measurable_measure_prodMk_left he).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
  let p := exp (-t^2/(2*(slopeBound s R d)^2))
  calc
    _ ≤ ∫ _ : Fin m → Fin d → ℝ, p ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => ENNReal.toReal_nonneg) (integrable_const p)
      filter_upwards with v
      refine le_trans (measureReal_mono (μ:=μ) ?_ (measure_ne_top _ _))
        (shift_tail hT hz hd hb hw hws c (sampleMatrix z c v) ht hL hL' hD hn hp)
      rintro x ⟨hx,hf⟩
      have hw' : sampleMatrix w c (redraw H v x) = sampleMatrix w c x := by
        unfold sampleMatrix
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : w i = 0 <;> simp [hi,H,redraw]
      have hz' : sampleMatrix z c (redraw H v x) = sampleMatrix z c v := by
        unfold sampleMatrix
        refine sum_congr rfl fun i _ => ?_
        rcases hdis i with hi|hi <;> simp [hi,H,redraw]
      have hm : mask w (redraw H v x) = mask w x := by
        funext i
        by_cases hi : w i = 0 <;> simp [hi,mask,H,redraw]
      have ha := sample_linear w z c 1 1 (redraw H v x)
      simp only [one_smul,hw',hz',add_comm (sampleMatrix w c x)] at ha
      refine ⟨?_,?_⟩
      · unfold activeDesign
        rw [← hm]
        exact designGood.masked hx _
      · change support T (sampleMatrix (w+z) c (redraw H v x)) + (t+3) <
          meanShift T w c (sampleMatrix z c (redraw H v x)) at hf
        rw [ha,hz'] at hf
        exact hf.le
    _ = _ := by simp [p]

theorem uniform_tail (hT : ∀ B ∈ T, ‖B‖ ≤ 1) (hz : 0 ∈ T)
    (hd : 0 < d) (hp : 8 ≤ log d) (hR : R ≤ (log d ^ 3500)⁻¹) (hb : ∀ B ∈ T, ‖B‖ ≤ R)
    (a : ℝ) (N : ℕ) (B : Finset ℝ) (ht : 0 ≤ t)
    (ht' : t+3 ≤ √s.card / log d ^ 1500)
    (hL : 0 < slopeBound s R d)
    (hL' : slopeBound s R d ≤ 1)
    (hD : 0 < D) (hn : ((m*d:ℕ):ℝ) * ((m*d:ℕ)+2) ≤ D)
    (hdesign : 9^d * exp (-(s.card:ℝ)) ≤ 1/D) :
    (pilotLawMeasure d m).real {v | ¬ UniformGain T s a N B v} ≤
      9^d * exp (-(s.card:ℝ)) +
      (((m:ℝ)+1)*(2*(m*N:ℝ)+1))^B.card * (m*(2*exp (-(log d ^ 3000)))) +
      ((2*(N:ℝ)+1)^s.card)^2 * exp (-t^2/(2*(slopeBound s R d)^2)) := by
  classical
  let μ := pilotLawMeasure d m
  let c := 1-4/(d:ℝ)
  obtain ⟨P,hP,hrep⟩ := meanReps m B a N
  let F := gridPoints s (grid a N)
  let L := (F ×ˢ F).filter (fun p => (∀ i, p.1 i = 0 ∨ p.2 i = 0) ∧ (∀ i, |p.1 i| ≤ 1/√d))
  let E (p : (Fin m → ℝ) × (Fin m → ℝ)) := shortfall T s p.1 p.2 c t
  let q := exp (-t^2/(2*(slopeBound s R d)^2))
  have hLcard : (L.card:ℝ) ≤ ((2*(N:ℝ)+1)^s.card)^2 := by
    have hu : L.card ≤ ((2*N+1)^s.card)^2 := by
      refine (card_filter_le _ _).trans ?_
      rw [card_product,← sq]
      exact Nat.pow_le_pow_left
        ((gridPoints_card _ _).trans (Nat.pow_le_pow_left (grid_card _ _) _)) _
    exact_mod_cast hu
  have hlight : μ.real (⋃ p ∈ L, E p) ≤ ((2*(N:ℝ)+1)^s.card)^2 * q := by
    refine (measureReal_biUnion_finset_le L E).trans ?_
    have he (p) (h : p ∈ L) : μ.real (E p) ≤ q := by
      obtain ⟨hp',hdis,hw⟩ := mem_filter.mp h
      have hws := (mem_gridPoints.mp (mem_product.mp hp').1).2
      have hk := shortfall_tail (s:=s) (w:=p.1) (z:=p.2) (t:=t) (D:=D) (R:=R) hT hz hd hb hw hws hdis
      exact hk c ht hL hL' hD hn hdesign
    refine (sum_le_sum he).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hLcard (exp_pos _).le
  have hP' : (P.card:ℝ) ≤ (((m:ℝ)+1)*(2*(m*N:ℝ)+1))^B.card := by exact_mod_cast hP
  have hsub : {v | ¬ UniformGain T s a N B v} ⊆
      ({v | ¬ designGood s v} ∪ {v | ¬ HeavyGood T P c v}) ∪ (⋃ p ∈ L, E p) := by
    intro v hv
    by_contra h
    have hx : designGood s v := by_contra fun hn => h (.inl (.inl hn))
    have hh : HeavyGood T P c v := by_contra fun hn => h (.inl (.inr hn))
    apply hv
    intro w hw z hz' hdis hsmall b hbin
    have hw' : ∀ i, w i ∈ grid a N := by
      intro i
      by_cases hi : i ∈ s
      · exact (mem_gridPoints.mp hw).1 i hi
      rw [(mem_gridPoints.mp hw).2 i hi]
      exact zero_grid _ _
    obtain ⟨u,hu,σ,hσ⟩ := hrep b w hbin hw'
    have hpair : (w,z) ∈ L := mem_filter.mpr ⟨mem_product.mpr ⟨hw,hz'⟩,hdis,hsmall⟩
    have h1 : meanShift T w c (sampleMatrix z c v) ≤
        support T (sampleMatrix (w+z) c v) + (t+3) :=
      le_of_not_gt fun hgt => h (.inr (Set.mem_iUnion₂.mpr ⟨(w,z),hpair,hx,hgt⟩))
    have h2 : meanShift T (binMean b w) c (sampleMatrix z c v) ≤
        meanShift T w c (sampleMatrix z c v) := binMean_le hT hz _ _
    rw [hσ] at h2
    unfold meanShift at h2
    rw [offset_reindex hT hz u c _ σ] at h2
    have h3 := (hh u hu z).trans (h2.trans h1)
    have h4 := offset_reindex hT hz u c 0 σ
    simp only [zero_add] at h4
    rw [hσ,show (1-4/(d:ℝ)) = c from rfl,h4]
    exact sub_le_iff_le_add.mpr (h3.trans (add_le_add le_rfl ht'))
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add (design_tail hd s) ?_)) hlight))
  exact (heavy_tail hd hp hT hz (fun B h => (hb B h).trans hR) P).trans (mul_le_mul_of_nonneg_right hP' (by positivity))

end EllipsoidFitting.CriticalCLT.Spectral
