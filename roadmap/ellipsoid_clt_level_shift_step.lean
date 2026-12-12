import roadmap.ellipsoid_clt_level_velocity
import roadmap.ellipsoid_clt_level_shift_average

/-!
# Fixed-level transport of shifted widths

The cone is an ordinary prefix after deterministic rescaling. The
directional support control and scalar tangent are therefore common
to all levels. Only the signed pair and row variance change.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Level.Shift
open TighterWindow Spectral
open PilotWidth (cutoffTime segmentScale probeRadius)
open PilotWidth.Shift (Regime Typical Pair probe previous prev near_support envelope regime
  typical envelope_int envelope_small energy_int velocity)
open private Offset.large_log from roadmap.ellipsoid_clt_offset_pilot
open private PilotWidth.dim_bound from roadmap.ellipsoid_clt_row_tail
open private PilotWidth.segment_scale_ge PilotWidth.segment_tail PilotWidth.segment_scale_sq
  from roadmap.ellipsoid_clt_row_typical
open private PilotWidth.Shift.radius_times PilotWidth.Shift.paired_cost
  from roadmap.ellipsoid_clt_shift_segment
open private PilotWidth.Shift.transport PilotWidth.Shift.absorb_cost
  from roadmap.ellipsoid_clt_shift_scalar
open private PilotWidth.Shift.bad_energy PilotWidth.Shift.bad_remainder
  PilotWidth.Shift.integrate_bounds from roadmap.ellipsoid_clt_shift_step

variable {d m l : ℕ} {v : Fin m → Fin d → ℝ} {q r θ : ℝ} {p : Pair d}

private theorem proxy_low (ha : |θ|+4 ≤ log d) (v : Fin m → Fin d → ℝ) (l : ℕ) (i s : Bool) (q : ℝ) (p : Pair d)
    (hd : 4 ≤ d) (hp : 64000 ≤ log d) (hl : (d:ℝ)*log d^126 ≤ (prefixCone v l).dimension)
    (hg : DirectionalPowers (prefixCone v l) p.1) (hpw : PurePowers p.1) :
    let K := prefixCone v l
    let z := probe i s q p
    0 < ‖K.proj z‖ → ‖K.proj z‖ ≤ 3*√K.dimension →
    ‖K.proj z‖*√K.dimension ≤ 10*⟪p.1,K.proj z⟫ →
    K.energy z / ⟪p.1,K.proj z⟫ - (d:ℝ)*log d^42/K.dimension ≤ proxy θ K i s q p := by
  intro K z hn hR hv
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hL : 0 < log d := by linarith
  have hδ : 0 < K.dimension := lt_of_lt_of_le (by positivity) hl
  have hu := PilotWidth.dim_bound K
  have hT : 0 < cutoffTime K := by unfold cutoffTime;positivity
  have hp' : 32000 ≤ log d := by linarith
  have htail := (PilotWidth.segment_tail (by positivity) hp').trans
    (PilotWidth.segment_scale_ge K (by positivity) (by linarith) hδ hu)
  obtain ⟨hr,hv',hu',hl',he⟩ := PilotWidth.Shift.radius_times (by positivity) hL hδ hn hR hv
  have h := paired_segment_prefix θ v l z p.1 hd ha hp hl hn hg hpw hv'
  have hc := PilotWidth.Shift.paired_cost hp' hr hv' hT hu' hl' htail
  rw [PilotWidth.segment_scale_sq K hδ] at hc
  rw [← he,proxy]
  dsimp only at h
  change 2 * (_ + _) ≤ _ at hc
  have hx : log d^2 * (log d^40*((d:ℝ)/K.dimension)) = (d:ℝ)*log d^42/K.dimension := by ring
  rw [hx] at hc
  rw [← PilotWidth.segment_scale_sq K hδ] at hc
  have aux {a b c e : ℝ} (ha : |a-b*(1/2)| ≤ c) (hb : 2*c ≤ e) : b-e ≤ 2*a := by
    linarith [(abs_le.mp ha).1]
  exact aux h hc

private theorem typical_ineq (ha : |θ|+4 ≤ log d) (hd : 4 ≤ d) (h : Regime d (log d) (prefixCone v l).dimension r)
    (ht : Typical (prefixCone v l) q p) (hq : q ∈ Icc (0:ℝ) 1) (i s : Bool) :
    let K := prefixCone v l
    K.energy (probe i s q p) ≤ 18*r ∧
    K.energy (probe i s q p) - proxy θ K i s q p - (r-1)*(1+q^2) ≤
      (1+q^2/r)*(K.energy (probe i s (prev r q) p)-r*(1+(prev r q)^2)) +
        d*log (d:ℝ)^90/r + q^2/log (d:ℝ)^60 - 1/d := by
  intro K
  obtain ⟨hn,hv⟩ := near_support hd h.large h.width ht hq i s
  obtain ⟨h1,h2,h3,h4,h5⟩ := h.velocity hq hn hv
  have h6 := proxy_low ha v l i s q p hd (by linarith only [h.large]) h.width ht.1 ht.2.1 h1 h2 h3
  rw [K.energy_eq] at h6
  have h7 := PilotWidth.Shift.transport (h.dim.trans h.rdim) hq h4 h5 (previous K i s p q r)
  have h8 := div_le_div_of_nonneg_right (h.deviation hn hq) h.rpos.le
  rw [K.energy_eq]
  exact ⟨h5,by linarith only [h6,h7,h8,PilotWidth.Shift.absorb_cost h q]⟩

private theorem joint_bound (ha : |θ|+4 ≤ log d) (hd : 4 ≤ d) (h : Regime d (log d) (prefixCone v l).dimension r)
    (hq : q ∈ Icc (0:ℝ) 1) (S : Set (Pair d)) (ht : ∀ p ∉ S, Typical (prefixCone v l) q p)
    (i s : Bool) (p : Pair d) :
    let K := prefixCone v l
    K.energy (probe i s q p) ≤ 18*r + S.indicator envelope p ∧
    K.energy (probe i s q p) - proxy θ K i s q p - (r-1)*(1+q^2) ≤
      (1+q^2/r)*(K.energy (probe i s (prev r q) p)-r*(1+(prev r q)^2)) +
        d*log (d:ℝ)^90/r + q^2/log (d:ℝ)^60 - 1/d + S.indicator envelope p := by
  intro K
  by_cases hp : p ∈ S
  · rw [indicator_of_mem hp]
    have hn := mul_nonneg (sub_nonneg.mpr (h.dim.trans h.rdim))
      (show 0 ≤ 1+q^2 by positivity)
    constructor
    · linarith only [PilotWidth.Shift.bad_energy h hq p i s,h.rpos]
    linarith only [hn,PilotWidth.Shift.bad_energy h hq p i s,PilotWidth.Shift.bad_remainder h hq p i s,proxy_nonneg θ K i s q p]
  rw [indicator_of_notMem hp,add_zero,add_zero]
  exact typical_ineq ha hd h (ht p hp) hq i s

private theorem second_cost {a L δ U : ℝ} (h : Regime a L δ r) (hu : U ≤ 19*r) (haθ : θ^2 ≤ a) :
    4*((L/(√δ/a))^2*(1+θ^2/(2*a))/a^2)*U ≤ L^5 := by
  have ha := h.pos
  have hr := h.rpos
  have hl := h.log0
  have hδ := h.dpos
  have h8 : 1+θ^2/(2*a) ≤ 9 := by
    have hx : θ^2/(2*a) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  apply (mul_le_mul_of_nonneg_left hu (by positivity)).trans
  refine le_trans (b:=4*((L/(√δ/a))^2*9/a^2)*(19*(2*δ))) ?_ ?_
  · have hh : r ≤ 2*δ := by linarith only [h.between.1]
    gcongr
  rw [div_pow,div_pow,sq_sqrt hδ.le]
  field_simp
  exact (by linarith only [h.large] : 4*9*19*2 ≤ L).trans (le_self_pow₀ h.log1 (by decide))


/-- The shifted mean obeys the transport comparison with a summable error.
Paper: Successive sections, equations (12) and (13). -/
theorem step (θ : ℝ) : Step θ := by
  filter_upwards [Offset.large_log (|θ|+4),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (θ^2)),eventually_ge_atTop 1000000,Offset.large_log (10^20)] with d ha haθ hd hl
  intro m l v hr hb i s q hq K r
  have hd' : 0 < d := by omega
  have h := regime (by omega) hl hr hb
  have hs : ∀ x ∈ K, (toMat x).IsHermitian :=
    fun x hx => ((mem_prefixCone (history θ v) l x).mp hx).1.isHermitian
  obtain ⟨S,hS,hB,ht⟩ := typical K q hd hl (fun x hx => isHermitian_iff_isSymm.mp (hs x hx))
  obtain ⟨hi,hJ⟩ := mean_loss θ K i s q hd' hs
  have hu : 1/(d:ℝ) ≤ r :=
    (one_div_le_one_div_of_le zero_lt_one h.dim).trans
      ((div_one (1:ℝ)).le.trans (h.dim.trans h.rdim))
  obtain ⟨hU,hb'⟩ := PilotWidth.Shift.integrate_bounds (energy_int K i s q) hi
    (energy_int K i s (prev r q)) ((envelope_int d).indicator hS)
    (envelope_small hd' hl hS hB) hu (joint_bound ha (by omega) h hq S ht i s)
  obtain ⟨hj,hs'⟩ := loss_second θ K i s q hd' hs
  rw [hJ]
  exact ⟨cut_bound θ K i s q,hj,hs'.trans (second_cost h hU haθ),hb'⟩

end EllipsoidFitting.CriticalCLT.Level.Shift
