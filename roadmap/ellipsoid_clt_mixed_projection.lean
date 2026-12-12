import roadmap.ellipsoid_clt_mixed_geometry
import roadmap.ellipsoid_clt_support_probe

/-!
# Simultaneous mixed moments at the statistical width

The width band and the ordinary Gaussian length estimate imply the support
hypothesis of the forced moment estimate. A single exceptional pilot event
suffices for the full middle range of prefixes.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.GOE.Mixed
open TighterWindow Resolvent PilotWidth Spectral
open private Offset.large_log Offset.log_eventually from roadmap.ellipsoid_clt_offset_pilot
open private Offset.large_sqrt from roadmap.ellipsoid_clt_offset_net

variable {d j m : ℕ} {g : MatE d} {v : Offset.Cloud d m}

theorem failure_meas (j : ℕ) (v : Offset.Cloud d m) : MeasurableSet (failure j v) :=
  (Offset.violation_meas _ _ (exceptional_closed d _ _)).preimage (by fun_prop)

private theorem tail_rate :
    ∀ᶠ d : ℕ in atTop, (d:ℝ)^2*exp (-((d:ℝ)/50000)) ≤ 1/(d:ℝ)^18 := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((20:ℕ):ℝ)
    ((50000:ℝ)⁻¹) (by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he : Tendsto (fun d : ℕ => (d:ℝ)^20 * exp (-((d:ℝ)/50000))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.rpow_natCast, div_eq_mul_inv, mul_comm] using h
  filter_upwards [eventually_gt_atTop (0:ℕ),he.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))]
    with d hd hh
  rw [le_div_iff₀ (by positivity),mul_right_comm,← pow_add]
  exact le_of_lt hh

theorem failure_tail :
    ∀ᶠ d : ℕ in atTop, ∀ {j m : ℕ} (v : Offset.Cloud d m), v ∉ rare d m j →
      (stdGaussian (MatE d)).real (failure j v) ≤ 1/(d:ℝ)^18 := by
  filter_upwards [tail_rate,eventually_gt_atTop (0:ℕ)] with d h hd
  intro j m v hv
  exact (le_of_not_ge hv).trans ((le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by exact_mod_cast hd : 1 ≤ (d:ℝ)))).trans h)

set_option maxRecDepth 16384 in
theorem simultaneous (m : ℕ → ℕ) :
    ∀ᶠ d : ℕ in atTop,
      (pilotLawMeasure d (m d)).real
        {v | ∃ j ≤ m d, Middle d j ∧ v ∈ rare d (m d) j} ≤ 1/(d:ℝ)^18 := by
  filter_upwards [tail_rate,forced_words,Offset.large_log 1,eventually_gt_atTop (0:ℕ)]
    with d ht hf hl hd
  classical
  let s := (Finset.range (d^2)).filter fun j => j ≤ m d ∧ Middle d j
  have hs : (s.card:ℝ) ≤ (d:ℝ)^2 := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hu (j : ℕ) (hj : j ∈ s) := hf j (m d) (Finset.mem_filter.mp hj).2.1
    (Finset.mem_filter.mp hj).2.2
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le s (rare d (m d))).trans ((Finset.sum_le_sum hu).trans ?_))
  · rintro v ⟨j,hj,hm,hv⟩
    have hh : (j:ℝ) < (d:ℝ)^2 := by
      have hp : 0 < log d := by linarith
      linarith only [hm.2,show 0 < (d:ℝ)^2/log (d:ℝ)^200 by positivity,
        sq_nonneg (d:ℝ)]
    exact Set.mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by exact_mod_cast hh),hj,hm⟩,hv⟩
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans ht

set_option maxRecDepth 16384 in
private theorem scalar_width {D L W u a : ℝ} (hD : 1 ≤ D) (hL : 20 ≤ L)
    (hLD : L^801 ≤ √D) (ha : (L^100)⁻¹ ≤ a) (hw : 0 ≤ W)
    (hgap : |W^2-(D*a/2)^2-D/4| ≤ D*L^70) (hu : |u-W| ≤ L+10) :
    D*a/2-L^300*√D ≤ u ∧ 0 < u ∧ |u/D-a/2| ≤ (L^500)⁻¹ ∧
    D/(4*L^100) ≤ W ∧ u ≤ 2*W := by
  have h : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hd : 0 < D := by linarith
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hR : 1 ≤ √D := Real.one_le_sqrt.mpr hD
  have h0 := one_le_pow₀ (n:=70) h

  have h2 : 8*D*L^70 ≤ (L^300*√D)^2 := by
    rw [mul_pow,← pow_mul,Real.sq_sqrt hd.le,mul_assoc,mul_comm (L^600)]
    have hx : 8*L^70 ≤ L^600 := by
      refine (mul_le_mul_of_nonneg_right (show (8:ℝ) ≤ L by linarith) (by positivity)).trans ?_
      rw [← pow_succ'];exact pow_le_pow_right₀ h (by decide)
    linarith only [mul_le_mul_of_nonneg_left hx hd.le]
  have h3 : L+10 ≤ L^300 * √D / 4 := by
    have h4 : L^2 ≤ L^300 * √D := (pow_le_pow_right₀ h (by decide)).trans
      (le_mul_of_one_le_right (by positivity) hR)
    nlinarith only [h4,hL]
  have h4 : L^300*√D ≤ (L^500)⁻¹*D := by
    rw [inv_mul_eq_div,le_div_iff₀ (by positivity),mul_right_comm,← pow_add]
    exact (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ h (by decide)).trans hLD)
      (by positivity)).trans_eq (Real.mul_self_sqrt hd.le)
  have h5 : L^300*√D ≤ D/(4*L^100) := by
    rw [le_div_iff₀ (by positivity),mul_right_comm]
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity : 0 ≤ √D)).trans_eq (Real.mul_self_sqrt hd.le)
    rw [mul_left_comm,← pow_add]
    refine (mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ L by linarith) (by positivity)).trans ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ h (by decide)).trans hLD
  have he : |W-D*a/2| ≤ L^300*√D/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    rw [abs_le] at hgap
    have ht := mul_le_mul_of_nonneg_left h0 hd.le
    rcases le_total W (D*a/2) with h|h
    · nlinarith only [h2,hgap,ht,hd,mul_le_mul_of_nonneg_left h hw]
    · nlinarith only [h2,hgap,ht,hd,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ D*a/2)]
  have hx : 4*(D/(4*L^100)) ≤ D*a := by
    rw [show 4*(D/(4*L^100)) = D*(L^100)⁻¹ by field_simp]
    exact mul_le_mul_of_nonneg_left ha hd.le
  rw [abs_le] at he hu
  have hb : 0 < D/(4*L^100) := by positivity
  refine ⟨by linarith only [he,hu,h3,hL],by linarith only [he,hu,h3,hx,h5,hb],
    ?_,by linarith only [he,hx,h5,hb],by linarith only [he,hu,h3,hx,h5,hb]⟩
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hd,div_le_iff₀ hd]
  constructor <;> linarith only [he,hu,h3,hL,h4]

set_option maxRecDepth 16384 in
theorem scale_control :
    ∀ᶠ d : ℕ in atTop, ∀ {m j : ℕ}, Middle d j →
    ∀ v : Offset.Cloud d m, |offset j v| ≤ band d → ∀ g : MatE d,
    let K := prefixCone v j
    |‖K.proj g‖-√K.dimension| ≤ log d+10 →
    supportThreshold d (first d j) ≤ ‖K.proj g‖ ∧ 0 < ‖K.proj g‖ ∧
    |probeRadius K g-first d j/2| ≤ (log (d:ℝ)^500)⁻¹ ∧
    ∀ t ∈ Ioc (0:ℝ) (cutoffTime K), t ≤ log d ^ 102 ∧ t*probeRadius K g ≤ log d ^ 2 := by
  filter_upwards [Offset.large_log 20,Offset.large_sqrt 801,eventually_gt_atTop (0:ℕ)]
    with d hl hL hd
  intro m j hj v hv g K hg
  have hp : 0 < log d := by linarith
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hD' : 0 < (d:ℝ) := by positivity
  obtain ⟨ha,hb,hab,hal,hbj,_⟩ := coefficients hd hp hj
  have hδ : 0 ≤ K.dimension := integral_nonneg K.energy_nonneg
  have hcenter : ((d:ℝ)*first d j/2)^2 = (d:ℝ)^2/4-j := by
    rw [first,show (d:ℝ)*(2*√((d:ℝ)^2/4-j)/d)/2 = √((d:ℝ)^2/4-j) by field_simp,
      Real.sq_sqrt (by linarith only [hj.2,show 0 ≤ (d:ℝ)^2/log (d:ℝ)^200 by positivity])]
  have he : |(√K.dimension)^2 - ((d:ℝ)*first d j/2)^2 - d/4| ≤ (d:ℝ)*log d^70 := by
    rw [Real.sq_sqrt hδ,hcenter,show K.dimension-((d:ℝ)^2/4-j)-d/4 = offset j v by
      unfold offset haarCenter K; ring]
    exact hv
  obtain ⟨h1,h2,h3,h4,h5⟩ := scalar_width hD hl hL hal (sqrt_nonneg _) he hg
  refine ⟨h1,h2,h3,?_⟩
  intro t ht
  have hw : 0 < √K.dimension := lt_of_lt_of_le (by positivity) h4
  have hu : t*√K.dimension ≤ log d * d := by
    have h := ht.2
    rw [cutoffTime,le_div_iff₀ (by positivity),← mul_div_assoc,div_le_iff₀ hD'] at h
    exact h
  constructor
  · apply le_of_mul_le_mul_right _ hw
    refine hu.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ log d ^ 102))
    field_simp
    linarith only [hl]
  · rw [probeRadius,← mul_div_assoc,div_le_iff₀ hD']
    refine (mul_le_mul_of_nonneg_left h5 ht.1.le).trans ?_
    have he' : 2*log d ≤ log d ^ 2 := by nlinarith only [hl]
    linarith only [hu,mul_le_mul_of_nonneg_right he' hD'.le]

set_option maxRecDepth 16384 in
theorem projection_words
    (hf : g ∉ failure j v) (hn : 0 < ‖(prefixCone v j).proj g‖)
    (hs : supportThreshold d (first d j) ≤ ‖(prefixCone v j).proj g‖) :
    ∀ i ≤ 10, |value (shape i) (normalized g) (scaled (unitProj (prefixCone v j) g)) -
      reference (first d j) (-second d j) i| < (log (d:ℝ)^500)⁻¹ := by
  let K := prefixCone v j
  have he : K.energy g ≠ 0 := by rw [K.energy_eq];exact (pow_pos hn _).ne'
  have hx : ⟪g,unitProj K g⟫ = ‖K.proj g‖ := by
    rw [unitProj,real_inner_smul_right,K.inner_proj]
    change 0 < ‖K.proj g‖ at hn
    field_simp
  exact (outside_failure hf ((mem_prefixCone v j _).mp (unitProj_mem K g))
    (unitProj_norm K g he) (hs.trans_eq hx.symm)).2

end EllipsoidFitting.CriticalCLT.GOE.Mixed
