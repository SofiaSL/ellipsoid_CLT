import roadmap.ellipsoid_clt_level_free_scalar

/-!
# Shifted transport for the uncapped cone

The capped projection at the unperturbed probe supplies a nearby
direction for applying the signed pair estimate.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral
open Level.Shift (paired)
open PilotWidth (cutoffTime inverseWidth probeRadius)
open PilotWidth.Shift (Regime D Typical Pair prev velocity ordinary law ordinary_preserving
  envelope envelope_int envelope_small)

def PairEstimate (a : ℝ) : Prop :=
  ∀ {d : ℕ} (K : SectionCone (MatE d)) (z x w : MatE d) (e : ℝ),
    4 ≤ d → |a|+4 ≤ log d → 10^20 ≤ log d →
    (d:ℝ)*log d^890 ≤ K.dimension → 0 < ‖K.proj z‖ →
    (toMat (K.proj z)).IsHermitian → DirectionalPowers K x → PurePowers x →
    0 < velocity K z x → Offset.CappedUnit w → w ∈ K →
    ‖unitProj K z - w‖ ≤ e → e ≤ (log d^38)⁻¹ →
    let R := probeRadius K z
    let V := velocity K z x
    let T := cutoffTime K
    |(∫ t in Ioc 0 T, paired a K z x t) - (R/V)*(1/2)| ≤
      log d^40*((inverseWidth K)^2 + e^4)*(R*T)+(R/V)*(2*Real.exp (-(V*T)^2/2)/(V*T)^2)

open private Offset.large_log from roadmap.ellipsoid_clt_offset_pilot
open private PilotWidth.dim_bound from roadmap.ellipsoid_clt_row_tail
open private PilotWidth.segment_tail from roadmap.ellipsoid_clt_row_typical
open private PilotWidth.Shift.radius_times from roadmap.ellipsoid_clt_shift_segment
open private PilotWidth.Shift.transport from roadmap.ellipsoid_clt_shift_scalar
open private PilotWidth.Shift.norm_cost PilotWidth.Shift.integrate_bounds from roadmap.ellipsoid_clt_shift_step
open private Level.Shift.second_cost from roadmap.ellipsoid_clt_level_shift_step
open private Level.Free.segment_cost Level.Free.deviation from roadmap.ellipsoid_clt_level_free_scalar

variable {d m l : ℕ} {v : Fin m → Fin d → ℝ} {q r θ : ℝ} {p : Pair d}
  {K C : SectionCone (MatE d)}

private theorem proxy_low (hp : PairEstimate θ) (ha : |θ|+4 ≤ log d) (hd : 4 ≤ d)
    (h : Widths (cone θ v l) K r) (hs : ∀ x ∈ K, (toMat x).IsHermitian)
    (ht : Typical K q p) (hq : q ∈ Icc (0:ℝ) 1)
    (hc : |‖(cone θ v l).proj (ordinary q p)‖-√(cone θ v l).dimension| ≤ log d+10) (i s : Bool) :
    let z := probe i s q p
    0 < ‖K.proj z‖ → ‖K.proj z‖ ≤ 3*√K.dimension →
    ‖K.proj z‖*√K.dimension ≤ 10*⟪p.1,K.proj z⟫ →
    K.energy z / ⟪p.1,K.proj z⟫ - ((d:ℝ)*log d^44/K.dimension + 48*q^2/log d^115) ≤
      proxy θ K i s q p := by
  intro z hn hR hv
  let C := cone θ v l
  let w := unitProj C (ordinary q p)
  have hw : Offset.CappedUnit w :=
    Offset.capped_unit (by omega) ((mem_prefixCone (history θ v) l _).mp (unitProj_mem C _))
      (unitProj_norm C _ (by rw [C.energy_eq];exact (pow_pos (h.capped_pos hc) 2).ne'))
  have hδ := h.dpos
  have hD := h.reg.pos
  have hL := h.reg.log0
  have hT : 0 < cutoffTime K := by unfold cutoffTime;positivity
  have htail := PilotWidth.segment_tail hD (by linarith only [h.reg.large])
  obtain ⟨hr,hv',hu',hl',he⟩ := PilotWidth.Shift.radius_times hD hL hδ hn hR hv
  have hb := hp K z p.1 w (spread K q) hd ha h.reg.large h.high hn (hs _ (K.proj_mem _))
    ht.1 ht.2.1 hv' hw (h.sub _ (unitProj_mem C _)) (h.shifted hd ht hq hc i s).2
    (h.spread_small hq)
  have hk := Level.Free.segment_cost h.reg h.high (PilotWidth.dim_bound K) hq.1 hr hv' hT hu' hl' htail
  rw [← he,proxy]
  have aux {a b c e : ℝ} (ha : |a-b*(1/2)| ≤ c) (hb : 2*c ≤ e) : b-e ≤ 2*a := by
    linarith [(abs_le.mp ha).1]
  exact aux hb hk

private theorem typical_ineq (hp : PairEstimate θ) (ha : |θ|+4 ≤ log d) (hd : 4 ≤ d)
    (h : Widths (cone θ v l) K r) (hs : ∀ x ∈ K, (toMat x).IsHermitian)
    (ht : Typical K q p) (hq : q ∈ Icc (0:ℝ) 1)
    (hc : |‖(cone θ v l).proj (ordinary q p)‖-√(cone θ v l).dimension| ≤ log d+10) (i s : Bool) :
    K.energy (probe i s q p) ≤ 18*r ∧
    K.energy (probe i s q p) - proxy θ K i s q p - (r-1)*(1+q^2) ≤
      (1+q^2/r)*(K.energy (probe i s (prev r q) p)-r*(1+(prev r q)^2)) +
        d*log (d:ℝ)^90/r + q^2/log (d:ℝ)^112 - 1/d := by
  obtain ⟨hn,hv⟩ := near_support hd h.reg.large h.wide.width ht hq i s
  have he : √K.dimension/log d^79 ≤ √K.dimension/log d^31 :=
    div_le_div_of_nonneg_left (sqrt_nonneg _) (by have := h.reg.log0;positivity)
      (pow_le_pow_right₀ h.reg.log1 (by decide))
  have hh := hq.1
  obtain ⟨h1,h2,h3,h4,_⟩ := h.wide.velocity hq (hn.trans (by gcongr)) (hv.trans (by gcongr))
  have h5 : ‖K.proj (probe i s q p)‖^2 ≤ 18*r := by
    apply (pow_le_pow_left₀ h1.le h2 2).trans
    rw [mul_pow,sq_sqrt h.dpos.le]
    linarith only [h.between.2]
  have h6 := proxy_low hp ha hd h hs ht hq hc i s h1 h2 h3
  rw [K.energy_eq] at h6
  have hb : |K.dimension-r| ≤ 2*(d*log (d:ℝ)^70) := by
    rw [abs_le]
    constructor <;> linarith only [h.distance,h.order,(abs_le.mp h.reg.band).1,(abs_le.mp h.reg.band).2]
  have h7 := PilotWidth.Shift.transport (h.reg.dim.trans h.reg.rdim) hq h4 h5 (previous K i s p q r)
  have h8 := div_le_div_of_nonneg_right (Level.Free.deviation h.reg h.dpos hb h.between.2 hn hq) h.reg.rpos.le
  rw [K.energy_eq]
  exact ⟨h5,by linarith only [h6,h7,h8,absorb_cost h.reg h.between.1 q]⟩

open PilotWidth.Shift (prev_control clipped_bound)
private theorem bad_energy (K : SectionCone (MatE d)) {b : ℝ} (h : Regime d (log d) b r)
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
      (PilotWidth.Shift.norm_cost h.dim (norm_nonneg _) (norm_nonneg _))

private theorem bad_remainder (K : SectionCone (MatE d)) {b : ℝ} (h : Regime d (log d) b r)
    (hq : q ∈ Icc (0:ℝ) 1) (p : Pair d) (i s : Bool) :
    0 ≤ (1+q^2/r)*(K.energy (probe i s (prev r q) p)-r*(1+(prev r q)^2)) +
      d*log (d:ℝ)^90/r + q^2/log (d:ℝ)^112 - 1/d + 4*r := by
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
  linarith only [hb,hc,he,show 0 ≤ q^2/log (d:ℝ)^112 by positivity]

private theorem joint_bound (hp : PairEstimate θ) (ha : |θ|+4 ≤ log d) (hd : 4 ≤ d)
    (h : Widths (cone θ v l) K r) (hs : ∀ x ∈ K, (toMat x).IsHermitian)
    (hq : q ∈ Icc (0:ℝ) 1) (S : Set (Pair d)) (ht : ∀ p ∉ S, Typical K q p ∧
      |‖(cone θ v l).proj (ordinary q p)‖-√(cone θ v l).dimension| ≤ log d+10)
    (i s : Bool) (p : Pair d) :
    K.energy (probe i s q p) ≤ 18*r + S.indicator envelope p ∧
    K.energy (probe i s q p) - proxy θ K i s q p - (r-1)*(1+q^2) ≤
      (1+q^2/r)*(K.energy (probe i s (prev r q) p)-r*(1+(prev r q)^2)) +
        d*log (d:ℝ)^90/r + q^2/log (d:ℝ)^112 - 1/d + S.indicator envelope p := by
  by_cases hb : p ∈ S
  · rw [indicator_of_mem hb]
    have hn := mul_nonneg (sub_nonneg.mpr (h.reg.dim.trans h.reg.rdim))
      (show 0 ≤ 1+q^2 by positivity)
    constructor
    · linarith only [bad_energy K h.reg hq p i s,h.reg.rpos]
    linarith only [hn,bad_energy K h.reg hq p i s,bad_remainder K h.reg hq p i s,
      proxy_nonneg θ K i s q p]
  rw [indicator_of_notMem hb,add_zero,add_zero]
  exact typical_ineq hp ha hd h hs (ht p hb).1 hq (ht p hb).2 i s

theorem length_exception (K : SectionCone (MatE d)) (hd : 1 ≤ d) (hl : 10^20 ≤ log d) :
    ∃ B : Set (MatE d), MeasurableSet B ∧ (stdGaussian (MatE d)).real B ≤ 2/(d:ℝ)^18 ∧
      ∀ x ∉ B, |‖K.proj x‖-√K.dimension| ≤ log d+10 := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  refine ⟨{x | log d + 10 ≤ |‖K.proj x‖-√K.dimension|},measurableSet_le measurable_const
    ((K.continuous_proj.norm.sub continuous_const).abs.measurable),?_,
    fun _ hx => (lt_of_not_ge hx).le⟩
  apply (K.projection_length_tail (PilotWidth.Shift.log_nonneg d)).trans
  rw [div_eq_mul_one_div (2:ℝ) ((d:ℝ)^18)]
  refine mul_le_mul_of_nonneg_left ((PilotWidth.Late.log_tail (D:=(d:ℝ)) (by positivity)
    (by linarith only [hl])).trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hd' (by decide)))) (by norm_num)

private theorem typical (K C : SectionCone (MatE d)) (q : ℝ) (hd : 1000000 ≤ d)
    (hl : 10^20 ≤ log d) (hk : ∀ v ∈ K, (toMat v).IsSymm) :
    ∃ S : Set (Pair d), MeasurableSet S ∧ (law d).real S ≤ 10/(d:ℝ)^18 ∧
      ∀ p ∉ S, Typical K q p ∧ |‖C.proj (ordinary q p)‖-√C.dimension| ≤ log d+10 := by
  obtain ⟨A,hA,ha,h⟩ := typical_powers K hd (by linarith) hk
  obtain ⟨B,hB,hb,h'⟩ := length_exception K (by omega) hl
  obtain ⟨E,hE,he,h''⟩ := length_exception C (by omega) hl
  let F : Set (Pair d) := (Prod.fst ⁻¹' Aᶜ) ∪ (Prod.snd ⁻¹' Aᶜ)
  let G : Set (Pair d) := (Prod.snd ⁻¹' B) ∪ (ordinary q ⁻¹' B)
  refine ⟨(F ∪ G) ∪ (ordinary q ⁻¹' E),?_,?_,?_⟩
  · exact (((hA.compl.preimage measurable_fst).union (hA.compl.preimage measurable_snd)).union
      ((hB.preimage measurable_snd).union (hB.preimage (ordinary_preserving q).measurable))).union
      (hE.preimage (ordinary_preserving q).measurable)
  · apply (measureReal_union_le _ _).trans
    apply (add_le_add (measureReal_union_le _ _) le_rfl).trans
    unfold F G
    refine (add_le_add (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _))
      le_rfl).trans ?_
    rw [measurePreserving_fst.measureReal_preimage hA.compl.nullMeasurableSet,
      measurePreserving_snd.measureReal_preimage hA.compl.nullMeasurableSet,
      measurePreserving_snd.measureReal_preimage hB.nullMeasurableSet,
      (ordinary_preserving q).measureReal_preimage hB.nullMeasurableSet,
      (ordinary_preserving q).measureReal_preimage hE.nullMeasurableSet]
    apply (add_le_add (add_le_add (add_le_add ha ha) (add_le_add hb hb)) he).trans
    simp only [div_eq_mul_inv]
    linarith only [show 0 ≤ ((d:ℝ)^18)⁻¹ by positivity]
  intro p hp
  have h1 := h p.1 (notMem_compl_iff.mp fun hx => hp (.inl (.inl (.inl hx))))
  have h2 := h p.2 (notMem_compl_iff.mp fun hx => hp (.inl (.inl (.inr hx))))
  exact ⟨⟨h1.1,h1.2,h2.1,h2.2,h' _ (fun hx => hp (.inl (.inr (.inl hx)))),
    h' _ (fun hx => hp (.inl (.inr (.inr hx))))⟩,h'' _ (fun hx => hp (.inr hx))⟩

/-- Conditional drift and second moment for the uncapped shifted energy.
Paper: Removing the operator cap, equations (U5) and (U9). -/
theorem step_of_pair {θ : ℝ} (hp : PairEstimate θ) : Step θ := by
  filter_upwards [Offset.large_log (|θ|+4),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (θ^2)),eventually_ge_atTop 1000000,Offset.large_log (10^20)] with d ha haθ hd hl
  intro m l v hr hb i s q hq K r
  have hd' : 0 < d := by omega
  have hd'' : 4 < (d:ℝ) := by exact_mod_cast (by omega : 4 < d)
  have ha' : θ < d := by linarith only [ha,le_abs_self θ,log_le_self (show 0 ≤ (d:ℝ) by positivity)]
  have h := widths hd'' ha' hl hr hb
  have hs : ∀ x ∈ K, (toMat x).IsHermitian :=
    fun x hx => ((mem_free_inner θ v l x).mp hx).1.isHermitian
  obtain ⟨S,hS,hB,ht⟩ := typical K (cone θ v l) q hd hl (fun x hx => isHermitian_iff_isSymm.mp (hs x hx))
  obtain ⟨hi,hJ⟩ := mean_loss θ K i s q hd' hs
  have hu : 1/(d:ℝ) ≤ r :=
    (one_div_le_one_div_of_le zero_lt_one h.reg.dim).trans
      ((div_one (1:ℝ)).le.trans (h.reg.dim.trans h.reg.rdim))
  obtain ⟨hU,hb'⟩ := PilotWidth.Shift.integrate_bounds (energy_int K i s q) hi
    (energy_int K i s (prev r q)) ((envelope_int d).indicator hS)
    (envelope_small hd' hl hS hB) hu (joint_bound hp ha (by omega) h hs hq S ht i s)
  obtain ⟨hj,hs'⟩ := loss_second θ K i s q hd' hs
  rw [hJ]
  exact ⟨cut_bound θ K i s q,hj,hs'.trans (Level.Shift.second_cost h.wide
    (hU.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))) haθ),hb'⟩

end EllipsoidFitting.CriticalCLT.Level.Free
