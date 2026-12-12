import roadmap.ellipsoid_clt_level_transfer
import roadmap.ellipsoid_clt_late_estimate

/-!
# Geometric exclusion at an arbitrary fixed level

Unit directions in a rescaled history have centered row evaluations
at most the absolute level divided by the square root of dimension.
The escape estimate permits the larger logarithmic threshold, so the
same exceptional sets suffice without a density comparison of histories.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow Offset
open private Offset.log_eventually Offset.large_log from roadmap.ellipsoid_clt_offset_pilot
open private Offset.remainder_net from roadmap.ellipsoid_clt_offset_frame
open private Offset.escape_finite Offset.spare_width Offset.norm_failure
  from roadmap.ellipsoid_clt_offset_general
open private Offset.width_quantile Offset.margin Offset.absorb Offset.unlikely_section
  from roadmap.ellipsoid_clt_offset_forced
open private Offset.prefix_measure from roadmap.ellipsoid_clt_offset_diameter
open private Separator.conditional_markov from roadmap.ellipsoid_clt_separator_probe
variable {d j m : ℕ} {a : ℝ}

theorem centered_row (hd : 4 < (d:ℝ)) (ha : a < d) (hl : |a| ≤ log d)
    {v : Offset.Cloud d m} {x : MatE d} (hc : InSectionCone (history a v) j (toMat x))
    (hn : ‖x‖ = 1) (i : Fin m) (hi : i.val < j) :
    |frobInner (rankOneRow (v i)) (toMat x)| ≤ log d / √d := by
  have hD : 0 < (d:ℝ) := by linarith
  have he := ((mem_cone hd ha v j x).mp ((mem_prefixCone _ _ _).mpr hc)).2.2 i hi
  have h1 : (√(2:ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
  have ht := GOE.trace_frob_bound (toMat x)
  rw [ofMat_toMat,hn,mul_one] at ht
  rw [rankOne_evaluation,he,show (1-a/d)*(toMat x).trace-(toMat x).trace =
    -(a/d*(toMat x).trace) by ring,abs_mul,abs_neg,abs_of_nonneg
      (by positivity : (0:ℝ) ≤ (√(2:ℝ))⁻¹)]
  apply (mul_le_of_le_one_left (abs_nonneg _) h1).trans
  rw [abs_mul,abs_div,abs_of_pos hD]
  refine (mul_le_mul (div_le_div_of_nonneg_right hl hD.le) ht (abs_nonneg _)
    (div_nonneg ((abs_nonneg _).trans hl) hD.le)).trans_eq ?_
  field_simp
  rw [sq_sqrt hD.le]

private theorem level_net (hd : 1 ≤ d) (hl : 64 ≤ log d)
    (hη : log d^120003 ≤ (d:ℝ)) {v : Offset.Cloud d j} (hv : NormGood v)
    (B U : MatE d) (hb : ‖B-U‖ ≤ ε d)
    (h : ∀ i, |frobInner (rankOneRow (v i)) (toMat B)| ≤ log d / √d) :
    trueLoss 0 v U ≤ j*(η d^6/16) := by
  refine le_trans (b := ∑ _ : Fin j, η d^6/16) (Finset.sum_le_sum fun i _ => ?_) (by simp)
  have hp := perturbation hd (v i) (hv i) B U hb
  rw [feature_inner,feature_inner] at hp
  rw [zero_add]
  have he : |frobInner (rankOneRow (v i)) (toMat U)| ≤ 2*log d / √d := by
    have hr := div_le_div_of_nonneg_right (show 3 ≤ log d by linarith) (sqrt_nonneg (d:ℝ))
    rw [show 2*log d / √d = log d / √d + log d / √d by ring]
    rw [abs_le]
    constructor <;> linarith only [hr,(abs_le.mp (h i)).1,(abs_le.mp (h i)).2,
      (abs_le.mp hp).1,(abs_le.mp hp).2]
  have hu := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,div_pow,Real.sq_sqrt (by positivity)] at hu
  refine (loss_le_sq _).trans (hu.trans ?_)
  have hL : 0 < log d := by linarith
  rw [η,inv_pow,← pow_mul]
  field_simp
  rw [show 20000*6 = 120000 by decide, mul_assoc ((2:ℝ)^2),← pow_add]
  rw [show (120003:ℕ) = (2+120000)+1 by decide,pow_succ'] at hη
  linarith only [hη,mul_le_mul_of_nonneg_right hl (show 0 ≤ log d ^ (2+120000) by positivity)]

attribute [local irreducible] η ζ cap invTemp

theorem level_escape :
    ∀ᶠ d : ℕ in atTop, ∀ j : ℕ,
      (d:ℝ)^2 / log (d:ℝ)^200 ≤ j → (j:ℝ) ≤ (d:ℝ)^2 →
      ∀ S : Set (MatE d),
      (∀ B ∈ S, ‖B‖ = 1 ∧ (toMat B).IsHermitian ∧ ‖toMat B‖ ≤ 10 / √d) →
      (∫ g, directionSupport S g ∂stdGaussian (MatE d)) ≤ √j - d / log (d:ℝ)^1101 →
      (pilotLawMeasure d j).real {v | ∃ B ∈ S,
        ∀ i, |frobInner (rankOneRow (v i)) (toMat B)| ≤ log d / √d} ≤
        3*exp (-(d:ℝ)/16) := by
  filter_upwards [Offset.escape_finite,Offset.large_log 5776,Offset.log_eventually 120003,
    Offset.log_eventually 2,eventually_ge_atTop (5:ℕ)] with d hf hL hp hp' hd
  have hd' : 1 ≤ d := by omega
  have hl : 1 ≤ log (d:ℝ) := by linarith only [hL]
  have hlog : 0 < log (d:ℝ) := by linarith only [hL]
  intro j hlo hhi S hn hw
  by_cases hS : S.Nonempty
  · obtain ⟨s,hs,hs',hc,hnet⟩ := Offset.remainder_net hd S hS
      (fun B hB => by rw [(hn B hB).1]; norm_num)
    have hcap : 10 / √d ≤ cap d := by
      rw [cap]
      exact div_le_div_of_nonneg_right ((by linarith only [hL] : 10 ≤ log (d:ℝ)).trans
        (le_self_pow₀ hl (by decide))) (by positivity)
    have hh := hf j hlo hhi S (s : Set (MatE d)) hs'.to_set hs (by simpa using hc)
      (fun B hB => ⟨(hn B hB).1,(hn B hB).2.1,(hn B hB).2.2.trans hcap⟩)
      (hw.trans (sub_le_sub_left (Offset.spare_width hl) _))
    refine le_trans ?_ (Offset.norm_failure hd' (by linarith only [hL]) hp' hhi)
    refine le_trans ?_ (add_le_add le_rfl hh)
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    rintro v ⟨B,hB,h⟩
    by_cases hv : NormGood v
    · obtain ⟨U,hU,he⟩ := hnet B hB
      exact Or.inr ⟨U,hU,level_net hd' (by linarith only [hL]) hp hv B U he h⟩
    exact Or.inl hv
  rw [Set.not_nonempty_iff_eq_empty.mp hS]
  simp only [Set.notMem_empty,false_and,exists_false,Set.ofPred_false,measureReal_empty]
  positivity

theorem forced (a : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (j m : ℕ), j ≤ m →
    (d:ℝ)^2 / log (d:ℝ)^200 ≤ j → (j:ℝ) ≤ (d:ℝ)^2 →
    ∀ P E : Set (MatE d × MatE d), IsClosed P → MeasurableSet E →
    (GaussianPath.pairLaw (MatE d)).real E ≤ 200*exp (-((d:ℝ)/12500)) →
    (∀ (g y : MatE d), (g,y) ∉ E → ∀ x, CappedUnit x → (g,x) ∈ P →
      ⟪y,x⟫ ≤ √j - d / log (d:ℝ)^1100) →
    (pilotLawMeasure d m).real
      {v | exp (-((d:ℝ)/50000)) ≤ (stdGaussian (MatE d)).real (Prod.mk (history a v) ⁻¹' Violation j m P)} ≤
        exp (-((d:ℝ)/50000)) := by
  filter_upwards [level_escape,Offset.margin,Offset.absorb,eventually_gt_atTop (4:ℕ),
    Offset.large_log |a|,tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop a)]
    with d he hr hb hd' hl ha
  have hd : 0 < d := by omega
  have hD : 4 < (d:ℝ) := by exact_mod_cast hd'
  intro j m hj hlo hhi P E hP hE htail h
  let μ := stdGaussian (MatE d)
  let A := {g | μ.real (Prod.mk g ⁻¹' E) < 1/2}
  have hm : MeasurableSet A := measurableSet_lt
    (measurable_measure_prodMk_left hE).ennreal_toReal measurable_const
  have hu : μ.real Aᶜ ≤ 2*(200*exp (-((d:ℝ)/12500))) := by
    have hh : Aᶜ = {g | 1/2 ≤ μ.real (Prod.mk g ⁻¹' E)} := by ext; simp [A]
    rw [hh]
    exact (Offset.unlikely_section hE).trans (mul_le_mul_of_nonneg_left htail (by norm_num))
  refine le_of_mul_le_mul_left ?_ (Real.exp_pos (-((d:ℝ)/50000)))
  have hM : Measurable (fun p : Offset.Cloud d m × MatE d => (history a p.1,p.2)) := by
    unfold history;fun_prop
  have hM' := (violation_meas j m hP).preimage hM
  refine (Separator.conditional_markov (pilotLawMeasure d m) μ hM'
    hm (show 0 ≤ 3*exp (-(d:ℝ)/16) by positivity) ?_ _).trans
    ((add_le_add hu le_rfl).trans hb)
  intro g hg
  let S := {x | CappedUnit x ∧ (g,x) ∈ P}
  by_cases hs : S.Nonempty
  · have hw := Offset.width_quantile hs (fun _ hx => hx.1.1) hg
      (fun y hy x hx => h g y hy x hx.1 hx.2)
    have hwidth : (∫ y, directionSupport S y ∂μ) ≤ √j - d / log (d:ℝ)^1101 := by
      unfold μ; linarith only [hw,hr]
    have hv := he j hlo hhi S (fun x hx => ⟨hx.1.1,hx.1.2.1.isHermitian,hx.1.2.2⟩) hwidth
    refine le_trans ?_ ((Offset.prefix_measure hj _).trans hv)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro v ⟨x,hx,hc,hg⟩
    refine ⟨x,⟨capped_unit hd hc hx,hg⟩,fun i => ?_⟩
    exact centered_row hD ha hl hc hx (Fin.castLE hj i) i.isLt
  · have ht : (fun v : Offset.Cloud d m => (v,g)) ⁻¹' ((fun p => (history a p.1,p.2)) ⁻¹' Violation j m P) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro v ⟨x,hx,hc,hg⟩
      exact hs ⟨x,capped_unit hd hc hx,hg⟩
    rw [ht,measureReal_empty];positivity

end EllipsoidFitting.CriticalCLT.Level
