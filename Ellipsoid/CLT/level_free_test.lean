import Ellipsoid.CLT.level_free_step
import Ellipsoid.CLT.level_probe_average
import Ellipsoid.CLT.level_full_loss

/-! # Joint test for uncapped probes -/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral
open PilotWidth (inverseWidth probeRadius cutoffTime lengthWindow length_of_close radialAverage
  probeDeviation)
open PilotWidth.Shift (D)
open private PilotWidth.dim_bound from Ellipsoid.CLT.row_tail
variable {d m j : ℕ} {a r B : ℝ} {v : Fin m → Fin d → ℝ} {K C : SectionCone (MatE d)}
  {g : MatE d}

/-- The witness belongs to the capped subcone. -/
structure Sample (K : SectionCone (MatE d)) (g : MatE d) : Prop where
  hermitian : (toMat (K.proj g)).IsHermitian
  directional : DirectionalPowers K g
  powers : PurePowers g
  length : g ∈ lengthWindow K
  near : ∃ w : MatE d, Offset.CappedUnit w ∧ w ∈ K ∧
    ‖unitProj K g - w‖ ≤ log d^36*inverseWidth K

theorem test {P : MatE d → Prop} (h : Widths (cone a v j) K r) (hd : 1000000 ≤ d)
    (hs : ∀ x ∈ K, (toMat x).PosSemidef) {F : Set (MatE d)} (hF : MeasurableSet F)
    (hf : (stdGaussian (MatE d)).real Fᶜ ≤ 1/(d:ℝ)^18)
    (hp : ∀ g ∈ F, |‖K.proj g‖-√K.dimension| ≤ log d+10 → PurePowers g →
      DirectionalPowers K g → P g) :
    ∃ E : Set (MatE d), MeasurableSet E ∧ (stdGaussian (MatE d)).real Eᶜ ≤ 6/(d:ℝ)^18 ∧
      ∀ g ∈ E, Sample K g ∧ P g := by
  have hd' : 1 ≤ d := by omega
  let C := cone a v j
  obtain ⟨S,hS,hb,hg⟩ := length_exception C hd' h.reg.large
  obtain ⟨T,hT,ht,hh⟩ := length_exception K hd' h.reg.large
  obtain ⟨A,hA,ha,ha'⟩ := typical_powers K hd (by linarith only [h.reg.large])
    (fun x hx => isHermitian_iff_isSymm.mp (hs x hx).isHermitian)
  refine ⟨(S ∪ T)ᶜ ∩ (A ∩ F),(hS.union hT).compl.inter (hA.inter hF),?_,?_⟩
  · rw [compl_inter,compl_compl,compl_inter]
    exact (measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add hb ht))
      ((measureReal_union_le _ _).trans (add_le_add ha hf))).trans_eq (by ring))
  rintro g ⟨hn,h1,h2⟩
  have hc := hg g (fun hx => hn (.inl hx))
  have hk := hh g (fun hx => hn (.inr hx))
  obtain ⟨hu,hw⟩ := ha' _ h1
  refine ⟨⟨(hs _ (K.proj_mem _)).isHermitian,hu,hw,
    length_of_close h.reg.dim (by linarith only [h.reg.large]) h.wide.width hk,
    unitProj C g,?_,h.sub _ (unitProj_mem C _),(h.unshifted hc hk).2⟩,hp _ h2 hk hw hu⟩
  exact Offset.capped_unit (by omega) ((mem_prefixCone (history a v) j _).mp (unitProj_mem C _))
    (unitProj_norm C _ (by rw [C.energy_eq];exact (pow_pos (h.capped_pos hc) 2).ne'))

theorem test_rough (h : Widths (cone a v j) K r) (hd : 1000000 ≤ d)
    (hs : ∀ x ∈ K, (toMat x).PosSemidef) :
    ∃ E : Set (MatE d), MeasurableSet E ∧ (stdGaussian (MatE d)).real Eᶜ ≤ 6/(d:ℝ)^18 ∧
      ∀ g ∈ E, Sample K g := by
  obtain ⟨E,hE,he,hh⟩ := test (P:=fun _ => True) h hd hs MeasurableSet.univ
    (by simp) (fun _ _ _ _ _ => trivial)
  exact ⟨E,hE,he,fun g hg => (hh g hg).1⟩

theorem test_refined (h : Widths (cone a v j) K r) (hd : 1000000 ≤ d)
    (hs : ∀ x ∈ K, (toMat x).PosSemidef) (hb : TypicalWindow a K B) :
    ∃ E : Set (MatE d), MeasurableSet E ∧ (stdGaussian (MatE d)).real Eᶜ ≤ 6/(d:ℝ)^18 ∧
      ∀ g ∈ E, Sample K g ∧ ‖scalarGap a K g‖ ≤ Real.exp 2 * (B/d) * (2*log d) := by
  obtain ⟨F,hF,hf,hp⟩ := hb
  obtain ⟨E,hE,he,hg⟩ := test h hd hs hF hf hp
  refine ⟨E,hE,he,fun g hx => ?_⟩
  obtain ⟨hg,ht⟩ := hg g hx
  exact ⟨hg,ht ⟨h.wide.width,by linarith only [h.reg.large],by omega,hg.length,
    isHermitian_iff_isSymm.mp hg.hermitian,hg.directional.1⟩⟩

theorem deviation_mean (h : Widths C K r) (hd : 1000000 ≤ d)
    (hs : ∀ x ∈ K, (toMat x).PosSemidef)
    {E : Set (MatE d)} (hE : MeasurableSet E) (he : (stdGaussian (MatE d)).real Eᶜ ≤ 6/(d:ℝ)^18)
    (hh : ∀ g ∈ E, Sample K g) :
    IntegrableOn (probeDeviation K) E (stdGaussian (MatE d)) ∧
    |∫ g in E, probeDeviation K g ∂stdGaussian (MatE d)| ≤ log d^10 / K.dimension := by
  have h6 : 6 ≤ (d:ℝ) := by exact_mod_cast (by omega : 6 ≤ d)
  have hD := h.reg.pos
  have hδ : (d:ℝ) ≤ K.dimension :=
    (le_mul_of_one_le_right hD.le (one_le_pow₀ h.reg.log1)).trans h.wide.width
  have ht : (stdGaussian (MatE d)).real Eᶜ ≤ 1/(d:ℝ)^12 := by
    refine he.trans ?_
    field_simp
    exact h6.trans (le_self_pow₀ h.reg.dim (by decide))
  obtain ⟨hi,hr⟩ := radialAverage (by omega) (by linarith only [h.reg.large]) hs hδ
    (u:=0) (by simp) E hE ht (fun g hg => (hh g hg).length)
  simp only [Complex.ofReal_zero,zero_div,zero_mul,mul_zero,Complex.exp_zero,one_mul,
    sub_zero] at hi hr
  refine ⟨?_,?_⟩
  · exact hi.re
  rwa [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs] at hr

theorem increment_integrable (a : ℝ) (K : SectionCone (MatE d)) :
    Integrable (increment a K) (standardPointLaw d) := by
  have ht : UpperSemicontinuous (fun p : (Fin d → ℝ) × MatE d =>
      (K.cut (rowVector a p.1)).energy p.2) := by
    simp only [SectionCone.energy_cut]
    refine upperSemicontinuous_ciInf (f:=fun t (p : (Fin d → ℝ) × MatE d) =>
      K.energy (p.2+t • rowVector a p.1)) (fun p => ?_) (fun t => ?_)
    · refine ⟨0,?_⟩
      rintro _ ⟨_,rfl⟩
      exact K.energy_nonneg _
    have hr := continuous_rowVector (d:=d) a
    exact (K.continuous_energy.comp (show Continuous (fun p : (Fin d → ℝ) × MatE d =>
        p.2+t • rowVector a p.1) by fun_prop)).upperSemicontinuous
  have hm : Measurable (fun g => (K.cut (rowVector a g)).dimension) :=
    (ht.measurable.stronglyMeasurable.integral_prod_right' (ν:=stdGaussian (MatE d))).measurable
  refine Integrable.of_bound ((hm.sub_const _).add_const _).aestronglyMeasurable
    ((d:ℝ)^2+1) (.of_forall fun g => ?_)
  obtain ⟨h0,h1,_,h3⟩ := loss_bounds a K (T:=0) le_rfl g
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [sq_nonneg (d:ℝ)]

theorem increment_le (a : ℝ) (K : SectionCone (MatE d)) :
    (∫ g, increment a K g ∂standardPointLaw d) ≤
      1 - 2*∫ g, pairedMean a K (cutoffTime K) g ∂stdGaussian (MatE d) := by
  have ht := PilotWidth.Shift.cutoff_nonneg K
  have he := integral_mono (increment_integrable a K)
    ((integrable_const (μ:=standardPointLaw d) (1:ℝ)).sub
      ((loss_integrable a K ht).const_mul 2)) (fun g => show increment a K g ≤ 1-2*loss a K (cutoffTime K) g by
        linarith only [(loss_bounds a K ht g).2.1])
  simp only [Pi.sub_apply] at he
  rw [integral_sub (integrable_const _) ((loss_integrable a K ht).const_mul 2),
    integral_const_mul,integral_const,probReal_univ,one_smul,mean_loss_eq a K ht] at he
  exact he

end EllipsoidFitting.CriticalCLT.Level.Free
