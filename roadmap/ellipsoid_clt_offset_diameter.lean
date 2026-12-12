import roadmap.ellipsoid_clt_offset_union
import roadmap.ellipsoid_clt_last_block
import model.monotone

/-!
# Uniform diameter for pilot levels and every subsequent section

The measurement tolerance is homogeneous and closed under addition.
This makes the trace estimate applicable to the normalized midpoint
even when the two original levels differ. The resulting estimate
applies to every later prefix on the same sample.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow
open private large_log from roadmap.ellipsoid_clt_offset_pilot
open private pi_map_comp_injective from model.monotone

variable {d j n : ℕ} {m : ℕ → ℕ} {α : ℝ} {v : Cloud d n} {X Y : Mat d}
attribute [local irreducible] ζ

/-- Allow a possibly different level on each pilot row. -/
def NearPilot (v : Cloud d n) (j : ℕ) (X : Mat d) : Prop :=
  X.PosSemidef ∧ ∀ i : Fin n, i.val < j →
    |frobInner (rankOneRow (v i)) X| ≤ 10/(d:ℝ)*X.trace

theorem NearPilot.add (hX : NearPilot v j X) (hY : NearPilot v j Y) :
    NearPilot v j (X+Y) := by
  refine ⟨hX.1.add hY.1,fun i hi => ?_⟩
  rw [frobInner_add_right,Matrix.trace_add,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (hX.2 i hi) (hY.2 i hi))

theorem NearPilot.smul (hX : NearPilot v j X) {r : ℝ} (hr : 0 ≤ r) :
    NearPilot v j (r • X) := by
  refine ⟨hX.1.smul hr,fun i hi => ?_⟩
  rw [frobInner_comm,frobInner_smul_left,frobInner_comm,abs_mul,abs_of_nonneg hr,
    Matrix.trace_smul,smul_eq_mul,mul_left_comm (10/(d:ℝ))]
  exact mul_le_mul_of_nonneg_left (hX.2 i hi) hr

theorem NearPilot.level (hX : X.PosSemidef) {l : ℕ} (hj : j ≤ l) {a : ℝ}
    (ha : a ∈ Set.Icc (3:ℝ) 5)
    (he : ∀ i : Fin n, i.val < l → v i ⬝ᵥ (X *ᵥ v i) = (1-a/d)*X.trace) :
    NearPilot v j X := by
  refine ⟨hX,fun i hi => ?_⟩
  have h0 : 0 ≤ a := by linarith [ha.1]
  have h1 : (√(2:ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
  rw [rankOne_evaluation,he i (hi.trans_le hj),
    show (1-a/d)*X.trace-X.trace = -(a/d*X.trace) by ring,
    abs_mul,abs_neg,abs_of_nonneg (by positivity : (0:ℝ) ≤ (√(2:ℝ))⁻¹),
    abs_of_nonneg (mul_nonneg (by positivity) hX.trace_nonneg)]
  refine (mul_le_of_le_one_left (mul_nonneg (by positivity) hX.trace_nonneg) h1).trans ?_
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith [ha.2]) (by positivity)) hX.trace_nonneg

theorem NearPilot.section {l : ℕ} (hj : j ≤ l) (hX : InSectionCone v l X) : NearPilot v j X :=
  NearPilot.level hX.1 hj (a := 4) ⟨by norm_num,by norm_num⟩ hX.2.2

theorem NearPilot.slice {x : ℝ} (hx : |x| ≤ 1) (hX : InPilotSlice v x X) :
    NearPilot v (pilotCount d n) X := by
  have hu := abs_le.mp hx
  exact NearPilot.level hX.1 le_rfl (a := 4+x) ⟨by linarith,by linarith⟩
    fun i hi => by rw [hX.2.1,mul_one,hX.2.2 i hi]

private lemma unit_row (hd : 0 < d) (hX : NearPilot v j X) (hn : ‖ofMat X‖ = 1)
    (i : Fin n) (hi : i.val < j) :
    |frobInner (rankOneRow (v i)) X| ≤ 10 / √d := by
  have h := directionTrace_sq_le hd (ofMat X)
  rw [directionTrace_eq,toMat_ofMat,hn] at h
  have ht := (div_le_iff₀ (by positivity : 0 < √(d:ℝ))).mp
    ((le_abs_self _).trans (abs_le_of_sq_le_sq h zero_le_one))
  refine (hX.2 i hi).trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_)
  field_simp
  rw [Real.sq_sqrt (by positivity)]

/-- Trace localization for every unit near-fit. -/
def Localized (v : Cloud d n) (j : ℕ) : Prop :=
  ∀ X : Mat d, NearPilot v j X → ‖ofMat X‖ = 1 →
    |directionTrace (ofMat X) - traceCenter d| < ζ d

theorem localized_of_prefix (hd : 0 < d) (hj : j ≤ n)
    (hv : v ∘ Fin.castLE hj ∉ badTrace d j) : Localized v j := by
  intro X hX hn
  by_contra! hh
  exact hv ⟨X,hX.1,hn,hh,fun i => unit_row hd hX hn (Fin.castLE hj i) i.isLt⟩

private theorem prefix_measure (hj : j ≤ n) (S : Set (Cloud d j)) :
    (pilotLawMeasure d n).real {v | v ∘ Fin.castLE hj ∈ S} ≤ (pilotLawMeasure d j).real S := by
  let e (v : Cloud d n) := v ∘ Fin.castLE hj
  have h : MeasurePreserving e (pilotLawMeasure d n) (pilotLawMeasure d j) :=
    ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
      pi_map_comp_injective (standardPointLaw d) _ (Fin.castLE_injective hj)⟩
  let T := toMeasurable (pilotLawMeasure d j) S
  have hT := measurableSet_toMeasurable (pilotLawMeasure d j) S
  have hu : {v : Cloud d n | v ∘ Fin.castLE hj ∈ S} ⊆ e ⁻¹' T :=
    fun _ hv => subset_toMeasurable (pilotLawMeasure d j) S hv
  refine (measureReal_mono hu (measure_ne_top _ _)).trans_eq ?_
  rw [Measure.real,h.measure_preimage hT.nullMeasurableSet]
  exact congrArg ENNReal.toReal (measure_toMeasurable S)

theorem pilot_localized (hm : CriticalScale m α) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ¬ Localized v (pilotCount d (m d))}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ (pilot_badTrace hm)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
  have hj : pilotCount d (m d) ≤ m d := Nat.sub_le _ _
  refine le_trans ?_ (prefix_measure hj _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro v hv
  exact Classical.byContradiction fun h => hv (localized_of_prefix hd hj h)

/-! ## Unit sections -/

private theorem ofMat_scale (a : ℝ) (X : Mat d) : ofMat (a • X) = a • ofMat X := rfl

theorem Localized.window (hv : Localized v j) (hX : NearPilot v j X) :
    (traceCenter d - ζ d)*‖ofMat X‖ ≤ directionTrace (ofMat X) ∧
      directionTrace (ofMat X) ≤ (traceCenter d + ζ d)*‖ofMat X‖ := by
  by_cases h0 : ofMat X = 0
  · simp [h0,directionTrace]
  have hn := norm_pos_iff.mpr h0
  have hu : ‖ofMat (‖ofMat X‖⁻¹ • X)‖ = 1 := by
    rw [ofMat_scale,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  have h := abs_lt.mp (hv _ (hX.smul (inv_nonneg.mpr hn.le)) hu)
  rw [ofMat_scale,directionTrace,real_inner_smul_right,← directionTrace,
    ← div_eq_inv_mul] at h
  exact ⟨(le_div_iff₀ hn).mp (by linarith),(div_le_iff₀ hn).mp (by linarith)⟩

theorem Localized.unit_pair (hv : Localized v j) (ht : 0 < traceCenter d) (hz : 0 ≤ ζ d)
    (hX : NearPilot v j X) (hY : NearPilot v j Y)
    (hx : ‖ofMat X‖ = 1) (hy : ‖ofMat Y‖ = 1) :
    ‖ofMat X-ofMat Y‖^2 ≤ 16*ζ d/traceCenter d := by
  have h1 := (hv.window hX).1
  have h2 := (hv.window hY).1
  rw [hx,mul_one] at h1
  rw [hy,mul_one] at h2
  exact trace_diameter ht hz hx hy h1 h2 (hv.window (hX.add hY)).2

private theorem center_lower : ∀ᶠ d : ℕ in atTop, 1/4 ≤ traceCenter d := by
  refine traceCenter_limit.eventually (le_mem_nhds ?_)
  rw [lt_div_iff₀ (by positivity)]
  have hs := Real.one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 2)
  linarith only [hs,Real.pi_lt_four]

def diam (d : ℕ) := (log (d:ℝ)^3500)⁻¹
attribute [local irreducible] diam

private theorem diameter_budget (hL : 64 ≤ log (d:ℝ)) (ht : 1/4 ≤ traceCenter d) :
    16*ζ d/traceCenter d ≤ (diam d)^2 := by
  have h : 1 ≤ log (d:ℝ) := by linarith
  have hl : 0 < log (d:ℝ) := by linarith
  have h0 : 0 < traceCenter d := by linarith
  rw [ζ,diam]
  field_simp
  have he : 64 ≤ log (d:ℝ)^1000 := hL.trans (le_self_pow₀ h (by decide))
  nlinarith only [he,ht]

def SmallDiameter (v : Cloud d n) (j : ℕ) : Prop :=
  ∀ X Y : Mat d, NearPilot v j X → NearPilot v j Y →
    ‖ofMat X‖ = 1 → ‖ofMat Y‖ = 1 → ‖ofMat X-ofMat Y‖ ≤ diam d

theorem Localized.smallDiameter (hv : Localized v j) (hL : 64 ≤ log (d:ℝ))
    (ht : 1/4 ≤ traceCenter d) : SmallDiameter v j := by
  have hl : 0 < log (d:ℝ) := by linarith
  intro X Y hX hY hx hy
  exact (sq_le_sq₀ (norm_nonneg _) (by unfold diam; positivity)).mp
    ((hv.unit_pair (by linarith only [ht]) (by unfold ζ; positivity) hX hY hx hy).trans
      (diameter_budget hL ht))

theorem pilot_diameter (hm : CriticalScale m α) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ¬ SmallDiameter v (pilotCount d (m d))}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ (pilot_localized hm)
  filter_upwards [large_log 64,center_lower] with d hL ht
  refine measureReal_mono ?_ (measure_ne_top _ _)
  exact fun _ hv hl => hv (Localized.smallDiameter hl hL ht)

/-- Simultaneously control every pair of levels between three and five,
including different levels and lengths of the two prefixes.
Paper: From three fixed levels to an unrestricted upper bound, (S2), diameter. -/
theorem levels_diameter (hm : CriticalScale m α) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ∃ l ≥ pilotCount d (m d), ∃ k ≥ pilotCount d (m d),
        ∃ a ∈ Icc (3:ℝ) 5, ∃ b ∈ Icc (3:ℝ) 5,
        ∃ X Y : Mat d, X.PosSemidef ∧ Y.PosSemidef ∧ ‖ofMat X‖ = 1 ∧ ‖ofMat Y‖ = 1 ∧
          (∀ i : Fin (m d), i.val < l → v i ⬝ᵥ (X *ᵥ v i) = (1-a/d)*X.trace) ∧
          (∀ i : Fin (m d), i.val < k → v i ⬝ᵥ (Y *ᵥ v i) = (1-b/d)*Y.trace) ∧
          diam d < ‖ofMat X-ofMat Y‖}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ (pilot_diameter hm)
  filter_upwards with d
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro v ⟨l,hl,k,hk,a,ha,b,hb,X,Y,hX,hY,hx,hy,h1,h2,h⟩ hv
  exact h.not_ge (hv X Y (NearPilot.level hX hl ha h1) (NearPilot.level hY hk hb h2) hx hy)

/-- Uniform diameter bound for the capped cone over all subsequent prefixes.
Paper: Diameter of the capped cone of homogeneous fits, diameter bound. -/
theorem sections_diameter (hm : CriticalScale m α) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ∃ l ≥ pilotCount d (m d), ∃ X Y : Mat d,
        InSectionCone v l X ∧ InSectionCone v l Y ∧
        ‖ofMat X‖ = 1 ∧ ‖ofMat Y‖ = 1 ∧ diam d < ‖ofMat X-ofMat Y‖}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ (pilot_diameter hm)
  filter_upwards with d
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro v ⟨l,hl,X,Y,hX,hY,hx,hy,h⟩ hv
  exact h.not_ge (hv X Y (NearPilot.section hl hX) (NearPilot.section hl hY) hx hy)

/-! ## Trace-normalized slices -/

private lemma ray_error {x y : MatE d} {a b : ℝ} (ha : 1/8 ≤ a) (hb : 1/8 ≤ b)
    (h : |a-b| ≤ ‖x-y‖) (hy : ‖y‖ = 1) :
    ‖a⁻¹ • x - b⁻¹ • y‖ ≤ 72 * ‖x-y‖ := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have h1 : a⁻¹ ≤ 8 := by rw [inv_le_iff_one_le_mul₀ ha']; linarith
  have h2 : |a⁻¹-b⁻¹| ≤ 64*‖x-y‖ := by
    rw [show a⁻¹-b⁻¹ = (b-a)/(a*b) by field_simp,abs_div,abs_sub_comm,
      abs_of_nonneg (by positivity : 0 ≤ a*b),div_le_iff₀ (by positivity)]
    have h3 : 1 ≤ 64*(a*b) := by nlinarith
    linarith only [h,mul_le_mul_of_nonneg_right h3 (norm_nonneg (x-y))]
  rw [show a⁻¹ • x - b⁻¹ • y = a⁻¹ • (x-y) + (a⁻¹-b⁻¹) • y by
    rw [smul_sub,sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,hy,mul_one,Real.norm_of_nonneg (by positivity : 0 ≤ a⁻¹),
    Real.norm_eq_abs]
  linarith only [h2,mul_le_mul_of_nonneg_right h1 (norm_nonneg (x-y))]

private lemma ray_normalization (hd : 0 < d) (hX : NearPilot v j X) (ht : X.trace = 1) :
    ∃ U : Mat d, NearPilot v j U ∧ ‖ofMat U‖ = 1 ∧
      (directionTrace (ofMat U))⁻¹ • ofMat U = (√(d:ℝ)) • ofMat X := by
  have hx : ofMat X ≠ 0 := by
    intro h
    have hu : X = 0 := by rw [← toMat_ofMat X,h]; rfl
    simp [hu] at ht
  have hn := norm_pos_iff.mpr hx
  refine ⟨_,hX.smul (inv_nonneg.mpr hn.le),?_,?_⟩
  · rw [ofMat_scale,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  rw [directionTrace_eq,toMat_ofMat,Matrix.trace_smul,smul_eq_mul,ht,mul_one,
    ofMat_scale,smul_smul]
  congr 1
  field_simp

private lemma trace_lower (hL : 64 ≤ log (d:ℝ)) (ht : 1/4 ≤ traceCenter d)
    (hv : Localized v j) (hX : NearPilot v j X) (hn : ‖ofMat X‖ = 1) :
    1/8 ≤ directionTrace (ofMat X) := by
  have h : 1 ≤ log (d:ℝ) := by linarith
  have hz : ζ d ≤ 1/8 := by
    rw [ζ,inv_le_iff_one_le_mul₀ (by positivity)]
    linarith only [hL,le_self_pow₀ h (by decide : (8000:ℕ) ≠ 0)]
  have hu := (hv.window hX).1
  rw [hn,mul_one] at hu
  linarith only [ht,hz,hu]

theorem Localized.trace_pair (hv : Localized v j) (hd : 0 < d) (hL : 64 ≤ log (d:ℝ))
    (ht : 1/4 ≤ traceCenter d) (hX : NearPilot v j X) (hY : NearPilot v j Y)
    (hx : X.trace = 1) (hy : Y.trace = 1) :
    √(d:ℝ) * ‖ofMat X-ofMat Y‖ ≤ 72*diam d := by
  obtain ⟨U,hU,hu,heu⟩ := ray_normalization hd hX hx
  obtain ⟨W,hW,hw,hew⟩ := ray_normalization hd hY hy
  have h := abs_le_of_sq_le_sq (directionTrace_sq_le hd (ofMat U-ofMat W)) (norm_nonneg _)
  rw [directionTrace,inner_sub_right] at h
  have he := ray_error (trace_lower hL ht hv hU hu) (trace_lower hL ht hv hW hw) h hw
  rw [heu,hew,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)] at he
  exact he.trans (mul_le_mul_of_nonneg_left (hv.smallDiameter hL ht U W hU hW hu hw)
    (by norm_num))

/-- The pilot trace-one slices at all three test levels share a
common diameter bound, even for data-dependent test levels. -/
theorem slices_diameter (hm : CriticalScale m α) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ ∃ X Y : Mat d,
        InPilotSlice v a X ∧ InPilotSlice v b Y ∧
          72*diam d < √(d:ℝ) * ‖ofMat X-ofMat Y‖}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ (pilot_localized hm)
  filter_upwards [large_log 64,center_lower,eventually_gt_atTop (0:ℕ)] with d hL ht hd
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro v ⟨a,b,ha,hb,X,Y,hX,hY,h⟩ hv
  exact h.not_ge (Localized.trace_pair hv hd hL ht (NearPilot.slice ha hX)
    (NearPilot.slice hb hY) hX.2.1 hY.2.1)

end EllipsoidFitting.CriticalCLT.Offset
