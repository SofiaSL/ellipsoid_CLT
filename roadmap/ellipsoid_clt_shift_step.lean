import roadmap.ellipsoid_clt_shift_scalar
import roadmap.ellipsoid_clt_shift_initial
import roadmap.ellipsoid_clt_shift_recurrence

/-!
# One row of the shifted process

Integrating the reciprocal-velocity comparison on the simultaneous
power event gives the conditional drift estimate. The same event
controls the mean energy required in the second-moment bound.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral RowVariation
open private Offset.large_log from roadmap.ellipsoid_clt_offset_pilot
variable {d m l : ℕ} {K : SectionCone (MatE d)} {v : Fin m → Fin d → ℝ}
  {q r : ℝ} {p : Pair d}

private theorem norm_cost {a x y : ℝ} (ha : 1 ≤ a) (_hx : 0 ≤ x) (_hy : 0 ≤ y) :
    (x+(y+72*a))^2 + 4*a^2 ≤ 100000*a^2*(1+x^4+y^4) := by
  have hx' : x^2 ≤ 1+x^4 := by nlinarith only [sq_nonneg (x^2-1),sq_nonneg x]
  have hy' : y^2 ≤ 1+y^4 := by nlinarith only [sq_nonneg (y^2-1),sq_nonneg y]
  have ha' : 1 ≤ a^2 := one_le_pow₀ ha
  have hx'' := le_mul_of_one_le_left (show 0 ≤ x^4 by positivity) ha'
  have hy'' := le_mul_of_one_le_left (show 0 ≤ y^4 by positivity) ha'
  nlinarith only [hx',hy',ha',hx'',hy'',sq_nonneg (x-y),sq_nonneg (x-72*a),
    sq_nonneg (y-72*a),sq_nonneg (x^2),sq_nonneg (y^2)]

private theorem bad_energy (h : Regime d (log d) K.dimension r)
    (hq : q ∈ Icc (0:ℝ) 1) (p : Pair d) (i s : Bool) :
    K.energy (probe i s q p) + 4*r ≤ envelope p := by
  have hw : |weight d s| ≤ 1 := by
    rw [abs_weight];exact inv_le_one_of_one_le₀ (one_le_pow₀ h.log1)
  have he : ‖probe i s q p‖ ≤ ‖p.1‖+(‖p.2‖+72*d) := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg hq.1]
    refine add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) hq.2).trans ?_)
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) hw).trans (clipped_bound i _))
  exact (add_le_add ((K.energy_le _).trans (pow_le_pow_left₀ (norm_nonneg _) he 2))
    (mul_le_mul_of_nonneg_left h.upper (by norm_num))).trans
      (norm_cost h.dim (norm_nonneg _) (norm_nonneg _))

private theorem bad_remainder (h : Regime d (log d) K.dimension r)
    (hq : q ∈ Icc (0:ℝ) 1) (p : Pair d) (i s : Bool) :
    0 ≤ (1+q^2/r)*(K.energy (probe i s (prev r q) p)-r*(1+(prev r q)^2)) +
      d*log (d:ℝ)^90/r + q^2/log (d:ℝ)^60 - 1/d + 4*r := by
  have hr := h.rpos
  have hr1 := h.dim.trans h.rdim
  have hd := h.pos
  have hl := h.log0
  have hm : 1+q^2/r ≤ 2 := by
    linarith only [(div_le_self (sq_nonneg q) hr1).trans (pow_le_one₀ hq.1 hq.2)]
  have hu := (prev_control hr1 hq).1
  have hu' : 1+(prev r q)^2 ≤ 2 := by linarith only [pow_le_one₀ hu.1 hu.2 (n:=2)]
  have hb : (1+q^2/r)*(r*(1+(prev r q)^2)) ≤ 4*r :=
    (mul_le_mul hm (mul_le_mul_of_nonneg_left hu' hr.le) (by positivity) (by norm_num)).trans_eq
      (by ring)
  have hc : 1/(d:ℝ) ≤ d*log d^90/r := by
    apply le_trans (b:=(d:ℝ)/r)
    · field_simp;exact h.upper
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hd.le (one_le_pow₀ h.log1)) hr.le
  have he := mul_nonneg (show 0 ≤ 1+q^2/r by positivity)
    (K.energy_nonneg (probe i s (prev r q) p))
  linarith only [hb,hc,he,show 0 ≤ q^2/log (d:ℝ)^60 by positivity]

private theorem joint_bound (hd : 4 ≤ d) (h : Regime d (log d) (prefixCone v l).dimension r)
    (hq : q ∈ Icc (0:ℝ) 1) (S : Set (Pair d)) (ht : ∀ p ∉ S, Typical (prefixCone v l) q p)
    (i s : Bool) (p : Pair d) :
    let K := prefixCone v l
    K.energy (probe i s q p) ≤ 18*r + S.indicator envelope p ∧
    K.energy (probe i s q p) - proxy K i s q p - (r-1)*(1+q^2) ≤
      (1+q^2/r)*(K.energy (probe i s (prev r q) p)-r*(1+(prev r q)^2)) +
        d*log (d:ℝ)^90/r + q^2/log (d:ℝ)^60 - 1/d + S.indicator envelope p := by
  intro K
  by_cases hp : p ∈ S
  · rw [indicator_of_mem hp]
    have hn := mul_nonneg (sub_nonneg.mpr (h.dim.trans h.rdim))
      (show 0 ≤ 1+q^2 by positivity)
    constructor
    · linarith only [bad_energy h hq p i s,h.rpos]
    linarith only [hn,bad_energy h hq p i s,bad_remainder h hq p i s,proxy_nonneg K i s q p]
  rw [indicator_of_notMem hp,add_zero,add_zero]
  exact typical_ineq hd h (ht p hp) hq i s

private theorem second_cost {a L δ U : ℝ} (h : Regime a L δ r) (hu : U ≤ 19*r) :
    4*((L/(√δ/a))^2*(1+8/a)/a^2)*U ≤ L^5 := by
  have ha := h.pos
  have hr := h.rpos
  have hl := h.log0
  have hδ := h.dpos
  have h8 : 1+8/a ≤ 9 := by linarith [div_le_self (by norm_num : (0:ℝ) ≤ 8) h.dim]
  apply (mul_le_mul_of_nonneg_left hu (by positivity)).trans
  refine le_trans (b:=4*((L/(√δ/a))^2*9/a^2)*(19*(2*δ))) ?_ ?_
  · have hh : r ≤ 2*δ := by linarith only [h.between.1]
    gcongr
  rw [div_pow,div_pow,sq_sqrt hδ.le]
  field_simp
  exact (by linarith only [h.large] : 4*9*19*2 ≤ L).trans (le_self_pow₀ h.log1 (by decide))


private theorem integrate_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y Z F : Ω → ℝ} {a b c e d f r : ℝ}
    (hx : Integrable X μ) (hy : Integrable Y μ) (hz : Integrable Z μ) (hf : Integrable F μ)
    (hs : (∫ p, F p ∂μ) ≤ f) (hr : f ≤ r)
    (hb : ∀ p, X p ≤ 18*r + F p ∧
      X p - Y p - a ≤ b*(Z p - c) + d + e - f + F p) :
    (∫ p, X p ∂μ) ≤ 19*r ∧
    (∫ p, X p ∂μ) - (∫ p, Y p ∂μ) - a ≤ b*((∫ p, Z p ∂μ)-c) + d + e := by
  have ha := integrable_const (μ:=μ) a
  have hc := integrable_const (μ:=μ) c
  have hd := integrable_const (μ:=μ) d
  have he := integrable_const (μ:=μ) e
  have hfr := integrable_const (μ:=μ) f
  have point_sub {A B : Ω → ℝ} (hA : Integrable A μ) (hB : Integrable B μ) :
      Integrable (fun t => A t - B t) μ := hA.sub hB
  have hi := (point_sub hz hc).const_mul b
  have hj := hi.fun_add hd
  have hk := hj.fun_add he
  constructor
  · have h := integral_mono hx ((integrable_const (18*r)).fun_add hf) (fun p => (hb p).1)
    rw [integral_add (integrable_const _) hf,integral_const,probReal_univ,one_smul] at h
    linarith only [h,hs,hr]
  have h := integral_mono (point_sub (point_sub hx hy) ha) ((point_sub hk hfr).fun_add hf)
    (fun p => (hb p).2)
  rw [integral_sub (point_sub hx hy) ha,integral_sub hx hy,integral_add (point_sub hk hfr) hf,
    integral_sub hk hfr,integral_add hj he,integral_add hi hd,integral_const_mul,
    integral_sub hz hc] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  linarith only [h,hs]

/-- The shifted mean obeys the transport comparison with a summable error.
Paper: Successive sections, equations (12) and (13). -/
theorem step : Step := by
  filter_upwards [eventually_ge_atTop 1000000,Offset.large_log (10^20)] with d hd hl
  intro m l v hr hb i s q hq K r
  have hd' : 0 < d := by omega
  have h := regime (by omega) hl hr hb
  have hs : ∀ x ∈ K, (toMat x).IsHermitian :=
    fun x hx => ((mem_prefixCone v l x).mp hx).1.isHermitian
  obtain ⟨S,hS,hB,ht⟩ := typical K q hd hl (fun x hx => isHermitian_iff_isSymm.mp (hs x hx))
  obtain ⟨hi,hJ⟩ := mean_loss K i s q hd' hs
  have hu : 1/(d:ℝ) ≤ r :=
    (one_div_le_one_div_of_le zero_lt_one h.dim).trans
      ((div_one (1:ℝ)).le.trans (h.dim.trans h.rdim))
  obtain ⟨hU,hb'⟩ := integrate_bounds (energy_int K i s q) hi
    (energy_int K i s (prev r q)) ((envelope_int d).indicator hS)
    (envelope_small hd' hl hS hB) hu (joint_bound (by omega) h hq S ht i s)
  obtain ⟨hj,hs'⟩ := loss_second K i s q hd' hs
  rw [hJ]
  exact ⟨cut_bound K i s q,hj,hs'.trans (second_cost h hU),hb'⟩

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
