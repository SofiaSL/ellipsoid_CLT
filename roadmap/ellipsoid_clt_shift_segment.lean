import roadmap.ellipsoid_clt_shift_average

/-!
# Lower bound for the shifted signed pair

Under the ordinary simultaneous power tests the Fourier control applies
also at the projection of the shifted probe. Positivity and a lower bound
on the velocity are established separately.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral RowVariation
open private PilotWidth.dim_bound from roadmap.ellipsoid_clt_row_tail
open private PilotWidth.cutoff_size PilotWidth.segment_scale_ge PilotWidth.segment_tail
  PilotWidth.segment_scale_sq from roadmap.ellipsoid_clt_row_typical
variable {d m : ℕ} {K : SectionCone (MatE d)}

private theorem shifted_segment (v : Fin m → Fin d → ℝ) (l : ℕ)
    (hd : 4 ≤ d) (hp : 32000 ≤ log d) (hl : (d:ℝ)*log d^126 ≤ (prefixCone v l).dimension)
    {x z : MatE d} (hn : 0 < ‖(prefixCone v l).proj z‖)
    (hg : DirectionalPowers (prefixCone v l) x) (hpw : PurePowers x) :
    Segment (prefixCone v l) z x (cutoffTime (prefixCone v l)) (log d)
      (segmentScale (prefixCone v l)) := by
  let C := prefixCone v l
  let w := ‖C.proj z‖⁻¹ • C.proj z
  let X := endpointMatrix C z
  have hD : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hL : 0 < log d := by linarith
  have hδ : 0 < C.dimension := lt_of_lt_of_le (by positivity) hl
  have hw : w ∈ coneDirections C := by
    refine ⟨C.smul_mem _ (C.proj_mem z) _ (by positivity),?_⟩
    rw [show w = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  have hX : X = (d:ℝ) • toMat w := by
    change _ = (d:ℝ) • ‖C.proj z‖⁻¹ • toMat (C.proj z)
    rw [smul_smul,← div_eq_mul_inv]
    rfl
  have hs : X.IsHermitian :=
    (((mem_prefixCone v l _).mp (C.proj_mem z)).1.isHermitian).smul (IsSelfAdjoint.all _)
  have h := scaled_direction hd hp hl hg hpw hw hX hs (prefix_endpoint_op v l z hn)
  refine ⟨hn,prefix_endpoint_op v l z hn,fun t ht => ?_⟩
  exact ⟨h.segment (tilt_bound h.hd (by norm_num : (1:ℝ)^2 = 1) hδ ht.1.le ht.2)
      (by norm_num),h.segment (tilt_bound h.hd (by norm_num : (-1:ℝ)^2 = 1) hδ ht.1.le ht.2)
      (by norm_num)⟩

private theorem paired_cost {R V T L e : ℝ} (hL : 32000 ≤ L)
    (hR : 0 < R) (hV : 0 < V) (hT : 0 < T) (hu : R*T ≤ 3*L) (hl : L ≤ 10*(V*T))
    (ht : exp (-(L^2/32000)) ≤ e^2) :
    2*(exp 2*(62*e^2)*(R*T) + (R/V)*(2*exp (-(V*T)^2/2)/(V*T)^2)) ≤ L^2*e^2 := by
  have h1 : 1 ≤ V*T := by linarith
  have h2 : exp (-(V*T)^2/2) ≤ e^2 := by
    apply le_trans _ ht
    rw [exp_le_exp]
    nlinarith only [pow_le_pow_left₀ (show 0 ≤ L by linarith) hl 2,sq_nonneg (V*T)]
  have h3 : 2*exp (-(V*T)^2/2)/(V*T)^2 ≤ 2*e^2 :=
    (div_le_self (by positivity) (one_le_pow₀ h1)).trans (by linarith)
  have h4 : R/V ≤ 30 :=
    (div_le_iff₀ hV).mpr (le_of_mul_le_mul_right (by linarith) hT)
  have h5 : exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [exp_one_lt_d9,exp_pos 1]
  have h6 : 2*(exp 2*(62*e^2)*(R*T) + (R/V)*(2*exp (-(V*T)^2/2)/(V*T)^2)) ≤
      2*(9*(62*e^2)*(3*L) + 30*(2*e^2)) := by gcongr
  refine h6.trans ?_
  rw [show 2*(9*(62*e^2)*(3*L) + 30*(2*e^2)) = (3348*L+120)*e^2 by ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg e)

private theorem radius_times {x z : MatE d} (hd : 0 < (d:ℝ)) (hp : 0 < log d)
    (hδ : 0 < K.dimension) (hn : 0 < ‖K.proj z‖) (hR : ‖K.proj z‖ ≤ 3*√K.dimension)
    (hv : ‖K.proj z‖*√K.dimension ≤ 10*⟪x,K.proj z⟫) :
    0 < probeRadius K z ∧ 0 < velocity K z x ∧
    probeRadius K z * cutoffTime K ≤ 3*log d ∧ log d ≤ 10*(velocity K z x * cutoffTime K) ∧
    probeRadius K z / velocity K z x = K.energy z / ⟪x,K.proj z⟫ := by
  have hb : 0 < ⟪x,K.proj z⟫ := by
    linarith only [hv,show 0 < ‖K.proj z‖*√K.dimension by positivity]
  unfold probeRadius velocity cutoffTime
  refine ⟨by positivity,by positivity,?_,?_,?_⟩
  · field_simp
    linarith only [hR]
  · field_simp
    linarith only [hv]
  rw [K.energy_eq]
  field_simp

theorem proxy_low (v : Fin m → Fin d → ℝ) (l : ℕ) (i s : Bool) (q : ℝ) (p : Pair d)
    (hd : 4 ≤ d) (hp : 32000 ≤ log d) (hl : (d:ℝ)*log d^126 ≤ (prefixCone v l).dimension)
    (hg : DirectionalPowers (prefixCone v l) p.1) (hpw : PurePowers p.1) :
    let K := prefixCone v l
    let z := probe i s q p
    0 < ‖K.proj z‖ → ‖K.proj z‖ ≤ 3*√K.dimension →
    ‖K.proj z‖*√K.dimension ≤ 10*⟪p.1,K.proj z⟫ →
    K.energy z / ⟪p.1,K.proj z⟫ - (d:ℝ)*log d^42/K.dimension ≤ proxy K i s q p := by
  intro K z hn hR hv
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hL : 0 < log d := by linarith
  have hδ : 0 < K.dimension := lt_of_lt_of_le (by positivity) hl
  have hu := PilotWidth.dim_bound K
  obtain ⟨hdp,hT,ht,_⟩ := PilotWidth.cutoff_size hD (by linarith) hl hu
  have htail := (PilotWidth.segment_tail (by positivity) hp).trans
    (PilotWidth.segment_scale_ge K (by positivity) (by linarith) hδ hu)
  obtain ⟨hr,hv',hu',hl',he⟩ := radius_times (by positivity) hL hδ hn hR hv
  have hs := isHermitian_iff_isSymm.mp ((mem_prefixCone v l _).mp (K.proj_mem z)).1.isHermitian
  have h := paired_segment K (by omega) z p.1 hs hL.le hdp hT ht htail
    (shifted_segment v l hd hp hl hn hg hpw) hv'
  have hc := paired_cost hp hr hv' hT hu' hl' htail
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

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
