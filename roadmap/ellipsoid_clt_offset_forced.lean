import roadmap.ellipsoid_clt_offset_general
import roadmap.ellipsoid_clt_offset_diameter
import roadmap.ellipsoid_clt_row_shift
import roadmap.ellipsoid_clt_separator_probe
import roadmap.ellipsoid_clt_gaussian_path

/-!
# Transferring Gaussian probe estimates to the capped sections

For a fixed first probe the candidate set may be arbitrary. If an
independent probe has small support over that set with probability
at least one half, Lipschitz concentration bounds its Gaussian width.
The escape estimate and two applications of Markov's inequality then
give conditional control for all prefix sections.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow
open private unit_row prefix_measure from roadmap.ellipsoid_clt_offset_diameter
open private Separator.conditional_markov from roadmap.ellipsoid_clt_separator_probe
open private PilotWidth.op_cap from roadmap.ellipsoid_clt_row_shift
open private support_le from roadmap.ellipsoid_clt_trace_width
open private large_log log_eventually from roadmap.ellipsoid_clt_offset_pilot

variable {d j m : ℕ} {S : Set (MatE d)} {r : ℝ}

/-! ## Gaussian width from a probability of one half -/

private theorem width_quantile (hS : S.Nonempty) (hn : ∀ x ∈ S, ‖x‖ = 1)
    {E : Set (MatE d)} (hp : (stdGaussian (MatE d)).real E < 1/2)
    (h : ∀ y ∉ E, ∀ x ∈ S, ⟪y,x⟫ ≤ r) :
    (∫ y, directionSupport S y ∂stdGaussian (MatE d)) ≤ r+20 := by
  have hb : ∀ x ∈ S, ‖x‖ ≤ 2 := fun x hx => by rw [hn _ hx];norm_num
  let F := fun g => directionSupport S g / 2
  have hf : LipschitzWith 1 F := by
    refine LipschitzWith.of_le_add fun x y => ?_
    have hp := (directionSupport_lipschitz hS hb).dist_le_mul x y
    rw [Real.dist_eq] at hp
    have hh := (le_abs_self _).trans hp
    norm_num [F] at hh ⊢
    linarith
  let B := {y | 10 ≤ |F y - ∫ x, F x ∂stdGaussian (MatE d)|}
  have ht : (stdGaussian (MatE d)).real B ≤ 1/2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num),ofReal_measureReal]
    refine (concentration_matE hf (show (0:ℝ) ≤ 10 by norm_num)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    have hu : (4:ℝ) ≤ 2*10^2/(π^2*1^2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [pi_sq_lt_ten]
    linarith only [hu,Real.add_one_le_exp (2*10^2/(π^2*1^2))]
  by_contra! hu
  have he : univ ⊆ E ∪ B := by
    intro y _
    by_cases hy : y ∈ E
    · exact Or.inl hy
    right
    unfold B F
    rw [mem_ofPred_eq,integral_div]
    exact (show 10 ≤ - (directionSupport S y/2 -
      (∫ x, directionSupport S x ∂stdGaussian (MatE d))/2) by
        linarith only [hu,support_le hS (h y hy)]).trans (neg_le_abs _)
  have hm := (measureReal_mono he (measure_ne_top (stdGaussian (MatE d)) _)).trans
    (measureReal_union_le _ _)
  rw [probReal_univ] at hm
  linarith only [hm,hp,ht]

def CappedUnit (x : MatE d) : Prop :=
  ‖x‖ = 1 ∧ (toMat x).PosSemidef ∧ ‖toMat x‖ ≤ 10/√d

theorem capped_unit (hd : 0 < d) {v : Cloud d m} {x : MatE d}
    (hx : InSectionCone v j (toMat x)) (hn : ‖x‖ = 1) : CappedUnit x := by
  refine ⟨hn,hx.1,?_⟩
  have ht := trace_sq_le_frob (toMat x)
  rw [← norm_sq_ofMat,ofMat_toMat,hn,one_pow,mul_one] at ht
  have hu := Real.le_sqrt_of_sq_le ht
  have ho := (PilotWidth.op_cap hx.1 hx.2.1).trans
    (mul_le_mul_of_nonneg_left hu (by norm_num))
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < √(d:ℝ))
  rw [← mul_assoc,mul_comm (√d) _,mul_assoc,← sq,Real.sq_sqrt (by positivity)]
  linarith

/-- The violation may be any closed condition on the probe and the candidate. -/
def Violation (j m : ℕ) (P : Set (MatE d × MatE d)) :=
  {z : Cloud d m × MatE d | ∃ x, ‖x‖ = 1 ∧ InSectionCone z.1 j (toMat x) ∧ (z.2,x) ∈ P}

theorem violation_meas (j m : ℕ) {P : Set (MatE d × MatE d)} (hp : IsClosed P) :
    MeasurableSet (Violation j m P) := by
  let S := {z : (Cloud d m × MatE d) × MatE d |
    ‖z.2‖ = 1 ∧ InSectionCone z.1.1 j (toMat z.2) ∧ (z.1.2,z.2) ∈ P}
  have ht := continuous_toMat (d:=d)
  have hs : IsClosed S := by
    simp only [S,InSectionCone,ofPred_and,ofPred_forall]
    refine (isClosed_eq continuous_snd.norm continuous_const).inter
      ((IsClosed.inter (isClosed_setOfPred_posSemidef.preimage (ht.comp continuous_snd))
        ((isClosed_setOfPred_posSemidef.preimage (by fun_prop)).inter
          (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq ?_ (by fun_prop)))).inter
            (hp.preimage (by fun_prop)))
    have hc : Continuous (fun z : (Cloud d m × MatE d) × MatE d => z.1.1 i) := by fun_prop
    exact hc.dotProduct ((ht.comp continuous_snd).matrix_mulVec hc)
  have he : Violation j m P = Prod.fst '' S := by
    ext z
    constructor
    · rintro ⟨x,h⟩
      exact ⟨(z,x),h,rfl⟩
    · rintro ⟨⟨y,x⟩,h,rfl⟩; exact ⟨x,h⟩
  rw [he]
  obtain ⟨C,hC,e⟩ := (isSigmaCompact_univ.of_isClosed_subset hs (subset_univ _)).image continuous_fst
  rw [← e]
  exact MeasurableSet.iUnion fun n => (hC n).measurableSet

private theorem unlikely_section {E : Set (MatE d × MatE d)} (hE : MeasurableSet E) :
    (stdGaussian (MatE d)).real {g | 1/2 ≤ (stdGaussian (MatE d)).real (Prod.mk g ⁻¹' E)} ≤
      2*(GaussianPath.pairLaw (MatE d)).real E := by
  let μ := stdGaussian (MatE d)
  have hi : Integrable (fun v => μ.real (Prod.mk v ⁻¹' E)) μ := Integrable.of_bound
    (measurable_measure_prodMk_left hE).ennreal_toReal.aestronglyMeasurable 1
    (.of_forall fun _ => by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have ht := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => measureReal_nonneg) hi (1/2)
  have he : (∫ v, μ.real (Prod.mk v ⁻¹' E) ∂μ) = (μ.prod μ).real E := by
    rw [measureReal_def, Measure.prod_apply hE, ← integral_toReal
      (measurable_measure_prodMk_left hE).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
    rfl
  rw [he] at ht
  unfold μ at ht
  unfold GaussianPath.pairLaw
  linarith only [ht]

private theorem margin :
    ∀ᶠ d : ℕ in atTop, d / log (d:ℝ)^1101 + 20 ≤ d / log (d:ℝ)^1100 := by
  filter_upwards [large_log 21,log_eventually 1101] with d hL hD
  have hp : 0 < log d := by linarith
  have h1 : 1 ≤ d / log (d:ℝ)^1101 := (one_le_div (by positivity)).mpr hD
  have h2 : log d * (d / log (d:ℝ)^1101) = d / log (d:ℝ)^1100 := by
    rw [pow_succ (log d) 1100];field_simp
  linarith only [h1,h2,mul_le_mul_of_nonneg_right hL (by linarith : 0 ≤ d / log (d:ℝ)^1101)]

private theorem absorb :
    ∀ᶠ d : ℕ in atTop, 2*(200*exp (-((d:ℝ)/12500))) + 3*exp (-(d:ℝ)/16) ≤
      exp (-((d:ℝ)/50000))*exp (-((d:ℝ)/50000)) := by
  filter_upwards [eventually_ge_atTop (11000000:ℕ)] with d hd
  have hD : (11000000:ℝ) ≤ d := by exact_mod_cast hd
  have hu : exp (-(d:ℝ)/16) ≤ exp (-((d:ℝ)/12500)) := by
    rw [Real.exp_le_exp];linarith
  have hb : (403:ℝ) ≤ exp ((d:ℝ)/25000) := by linarith only [Real.add_one_le_exp ((d:ℝ)/25000),hD]
  calc
    _ ≤ 403 * exp (-((d:ℝ)/12500)) := by linarith only [hu]
    _ ≤ exp ((d:ℝ)/25000)*exp (-((d:ℝ)/12500)) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by rw [← Real.exp_add,← Real.exp_add];congr 1;ring

/-- Width transfer for any closed violation and an exceptional event
in the two independent Gaussian probes. -/
theorem forced :
    ∀ᶠ d : ℕ in atTop, ∀ (j m : ℕ), j ≤ m →
    (d:ℝ)^2 / log (d:ℝ)^200 ≤ j → (j:ℝ) ≤ (d:ℝ)^2 →
    ∀ P E : Set (MatE d × MatE d), IsClosed P → MeasurableSet E →
    (GaussianPath.pairLaw (MatE d)).real E ≤ 200*exp (-((d:ℝ)/12500)) →
    (∀ (g y : MatE d), (g,y) ∉ E → ∀ x, CappedUnit x → (g,x) ∈ P →
      ⟪y,x⟫ ≤ √j - d / log (d:ℝ)^1100) →
    (pilotLawMeasure d m).real
      {v | exp (-((d:ℝ)/50000)) ≤ (stdGaussian (MatE d)).real (Prod.mk v ⁻¹' Violation j m P)} ≤
        exp (-((d:ℝ)/50000)) := by
  filter_upwards [escape,margin,absorb,eventually_gt_atTop (0:ℕ)] with d he hr hb hd
  intro j m hj hlo hhi P E hP hE htail h
  let μ := stdGaussian (MatE d)
  let A := {g | μ.real (Prod.mk g ⁻¹' E) < 1/2}
  have hm : MeasurableSet A := measurableSet_lt
    (measurable_measure_prodMk_left hE).ennreal_toReal measurable_const
  have hu : μ.real Aᶜ ≤ 2*(200*exp (-((d:ℝ)/12500))) := by
    have hh : Aᶜ = {g | 1/2 ≤ μ.real (Prod.mk g ⁻¹' E)} := by ext; simp [A]
    rw [hh]
    exact (unlikely_section hE).trans (mul_le_mul_of_nonneg_left htail (by norm_num))
  refine le_of_mul_le_mul_left ?_ (Real.exp_pos (-((d:ℝ)/50000)))
  refine (Separator.conditional_markov (pilotLawMeasure d m) μ (violation_meas j m hP)
    hm (show 0 ≤ 3*exp (-(d:ℝ)/16) by positivity) ?_ _).trans
    ((add_le_add hu le_rfl).trans hb)
  intro g hg
  let S := {x | CappedUnit x ∧ (g,x) ∈ P}
  by_cases hs : S.Nonempty
  · have hw := width_quantile hs (fun _ hx => hx.1.1) hg
      (fun y hy x hx => h g y hy x hx.1 hx.2)
    have hwidth : (∫ y, directionSupport S y ∂μ) ≤ √j - d / log (d:ℝ)^1101 := by
      unfold μ; linarith only [hw,hr]
    have hv := he j hlo hhi S (fun x hx => ⟨hx.1.1,hx.1.2.1.isHermitian,hx.1.2.2⟩) hwidth
    refine le_trans ?_ ((prefix_measure hj _).trans hv)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro v ⟨x,hx,hc,hg⟩
    refine ⟨x,⟨capped_unit hd hc hx,hg⟩,fun i => ?_⟩
    exact unit_row hd (NearPilot.section le_rfl hc) (by rwa [ofMat_toMat]) (Fin.castLE hj i) i.isLt
  · have ht : (fun v : Cloud d m => (v,g)) ⁻¹' Violation j m P = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro v ⟨x,hx,hc,hg⟩
      exact hs ⟨x,capped_unit hd hc hx,hg⟩
    rw [ht,measureReal_empty];positivity

end EllipsoidFitting.CriticalCLT.Offset
