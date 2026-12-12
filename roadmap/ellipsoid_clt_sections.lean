import roadmap.ellipsoid_clt_pilot
import roadmap.ellipsoid_clt_threshold
import roadmap.ellipsoid_clt_transfer

/-!
# Bounds from successive rank-one sections

This file proves the reductions in Sections 8–9 of the counterexample manuscript,
conditional on the pilot law and successful completion on a surplus. The same
two inputs make sharpness equivalent to a separate estimate on unrestricted fits
with a deficit. The last section tests the historical comparison against the lower
bound. The one-leg limit is an explicit hypothesis only for the signed comparison.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace EllipsoidFitting.CriticalCLT

/-! ## Proposed center for the actual Gaussian sample -/

/-- Proposed displacement per dimension for true rank-one measurements.
The one-leg reference coefficient is `kappa`.
Paper: From three fixed levels to an unrestricted upper bound, Section 4. -/
def kappaT : ℝ := 352 / (225 * Real.pi ^ 2)

theorem kappaT_eq : kappaT = 22 * kappa / 25 := by
  unfold kappaT kappa
  ring

/-- Gain in the sample count per dimension over the one-leg reference. -/
def sectionShift : ℝ := 3 * kappa / 25

theorem sectionShift_eq : sectionShift = kappa - kappaT := by
  rw [sectionShift, kappaT_eq]
  ring

/-- Center of the lower profile and candidate center of the unrestricted CLT. -/
def sectionCenter (d : ℕ) : ℝ := haarCenter d - kappaT * d

theorem sectionCenter_expanded (d : ℕ) :
    sectionCenter d = (d : ℝ)^2 / 4 + (1/4 - kappaT) * d := by
  unfold sectionCenter haarCenter
  ring

theorem sectionCenter_eq (d : ℕ) : sectionCenter d = center d + sectionShift * d := by
  rw [sectionCenter, center, sectionShift_eq]
  ring

/-- Keep the horizontal coordinate relative to the one-leg center. -/
def sectionProfile (α : ℝ) : ℝ := profile (α + sectionShift)

theorem profile_lt_sectionProfile (α : ℝ) : profile α < sectionProfile α := by
  have hs : 0 < sectionShift := div_pos (mul_pos (by norm_num) kappa_pos) (by norm_num)
  exact strictMono_profile (lt_add_of_pos_right _ hs)

theorem continuous_sectionProfile : Continuous sectionProfile :=
  continuous_Phi.comp ((continuous_id.add continuous_const).div_const sigma)

/-- The same schedule in coordinates relative to the lower profile. -/
theorem sectionScale_iff {m : ℕ → ℕ} {β : ℝ} :
    Tendsto (fun d : ℕ => (sectionCenter d - (m d : ℝ)) / d) atTop (𝓝 β) ↔
      CriticalScale m (β - sectionShift) := by
  have he : ∀ᶠ d : ℕ in atTop,
      (sectionCenter d - (m d : ℝ)) / d = (center d - (m d : ℝ)) / d + sectionShift := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
    rw [sectionCenter_eq]
    have hp : (0 : ℝ) < d := by exact_mod_cast hd
    field_simp
    ring
  constructor
  · intro h
    apply (h.sub_const sectionShift).congr'
    filter_upwards [he] with d hd
    simp [hd]
  · intro h
    have ht := h.add_const sectionShift
    rw [sub_add_cancel] at ht
    exact ht.congr' (he.mono fun _ hd => hd.symm)

/-! ## Probability estimates for the last block -/

/-- Probability of a pilot statistical dimension of at least r + εd. -/
def surplusProb (d m : ℕ) (ε : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin m => standardPointLaw d).real (pilotSurplus d m ε)

/-- Failure of the restricted problem on a surplus, measured jointly. -/
def completionError (d m : ℕ) (ε : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin m => standardPointLaw d).real
    (pilotSurplus d m ε \ {v | CappedFit v})

/-- Success of the unrestricted problem on a deficit. -/
def deficitFitProb (d m : ℕ) (ε : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin m => standardPointLaw d).real
    ({v | HasEllipsoidFit v} \ pilotSurplus d m (-ε))

/-- Tail formulation of the proposed intermediate Gaussian law, with integer r.
Paper: Successive sections, equation (2). -/
def PilotLaw (m : ℕ → ℕ) (α : ℝ) : Prop :=
  ∀ ε : ℝ, Tendsto (fun d => surplusProb d (m d) ε) atTop (𝓝 (sectionProfile (α - ε)))

/-- The final block admits a capped witness given a fixed positive surplus,
up to a joint error of vanishing probability.
Paper: Successive sections, Section 8. -/
def PilotCompletion (m : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun d => completionError d (m d) ε) atTop (𝓝 0)

/-- Independent sharpness question. Can unrestricted witnesses fit despite a
fixed positive deficit in the capped pilot cone? -/
def PilotExclusion (m : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun d => deficitFitProb d (m d) ε) atTop (𝓝 0)

/-- The manuscript's lower bound in eventual form.
Paper: Successive sections, equation (1). -/
def SectionLowerBound (m : ℕ → ℕ) (α : ℝ) : Prop :=
  ∀ b < sectionProfile α, ∀ᶠ d in atTop, b < actualProb d (m d)

/-- The matching upper bound concerns the full fitting event. -/
def SectionUpperBound (m : ℕ → ℕ) (α : ℝ) : Prop :=
  ∀ b : ℝ, sectionProfile α < b → ∀ᶠ d in atTop, actualProb d (m d) < b

/-- The candidate exact profile for unrestricted samples. -/
def ShiftedFitProfile : Prop := ∀ m α, CriticalScale m α →
  Tendsto (fun d => actualProb d (m d)) atTop (𝓝 (sectionProfile α))

/-- A completed surplus and an unrestricted fit on a deficit are disjoint.
Both contribute to the true probability. Splitting at the deficit threshold
also provides a finite upper bound. -/
theorem pilot_bounds {d m : ℕ} (hd : 4 < d) {η ε : ℝ} (hη : 0 < η) (hε : 0 ≤ ε) :
    surplusProb d m η - completionError d m η + deficitFitProb d m ε ≤ actualProb d m ∧
    actualProb d m ≤ surplusProb d m (-ε) + deficitFitProb d m ε := by
  let μ := Measure.pi fun _ : Fin m => standardPointLaw d
  let A := {v : Fin m → Fin d → ℝ | HasEllipsoidFit v}
  let C := {v : Fin m → Fin d → ℝ | CappedFit v}
  have hprob : actualProb d m = μ.real A := by
    unfold actualProb
    rw [fitProb_eq_std (by omega : 0 < d) m]
    rfl
  have hsum : μ.real (A ∩ pilotSurplus d m (-ε)) + deficitFitProb d m ε = actualProb d m :=
    (measureReal_inter_add_sdiff (measurableSet_pilotSurplus d m (-ε))).trans hprob.symm
  have hc : μ.real (pilotSurplus d m η ∩ C) + completionError d m η = surplusProb d m η :=
    measureReal_inter_add_sdiff (measurableSet_cappedFit d m)
  have hsub : pilotSurplus d m η ∩ C ⊆ A ∩ pilotSurplus d m (-ε) := by
    rintro v ⟨hv, hfit⟩
    refine ⟨CappedFit.hasEllipsoidFit hfit hd, ?_⟩
    change (lastBlockSize d : ℝ) + η * d ≤ pilotDimension v at hv
    change (lastBlockSize d : ℝ) + -ε * d ≤ pilotDimension v
    apply le_trans _ hv
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith : -ε ≤ η) (Nat.cast_nonneg _))
  have hl := measureReal_mono (μ := μ) hsub
  have hu : μ.real (A ∩ pilotSurplus d m (-ε)) ≤ surplusProb d m (-ε) :=
    measureReal_mono Set.inter_subset_right
  constructor <;> linarith

variable {m : ℕ → ℕ} {α : ℝ}

private theorem small_surplus {b : ℝ} (hb : b < sectionProfile α) :
    ∃ η : ℝ, 0 < η ∧ b < sectionProfile (α - η) := by
  have hc : Continuous (fun η : ℝ => sectionProfile (α - η)) :=
    continuous_sectionProfile.comp (continuous_const.sub continuous_id)
  have he : ∀ᶠ η in 𝓝[>] (0 : ℝ), b < sectionProfile (α - η) :=
    hc.continuousAt.continuousWithinAt.tendsto.eventually_const_lt (by simpa using hb)
  have side : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  exact (side.and he).exists

/-- The two paper inputs determine the entire probability of fitting when the
pilot dimension is at least the size of the last block. Every excess over the
lower profile comes from unrestricted fits below that threshold. -/
theorem actualProb_sub_deficit_tendsto (hLaw : PilotLaw m α) (hC : PilotCompletion m) :
    Tendsto (fun d => actualProb d (m d) - deficitFitProb d (m d) 0)
      atTop (𝓝 (sectionProfile α)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨η, hη, hb'⟩ := small_surplus hb
    have h := (hLaw η).sub (hC η hη)
    rw [sub_zero] at h
    filter_upwards [h.eventually_const_lt hb', eventually_gt_atTop (4 : ℕ)] with d hlt hd
    exact hlt.trans_le (le_sub_iff_add_le.mpr (pilot_bounds hd hη le_rfl).1)
  · intro b hb
    have h := hLaw (-0)
    rw [neg_zero, sub_zero] at h
    filter_upwards [h.eventually_lt_const hb, eventually_gt_atTop (4 : ℕ)] with d hlt hd
    have hu := (pilot_bounds (m := m d) hd zero_lt_one (le_refl 0)).2
    rw [neg_zero] at hu
    exact (sub_le_iff_le_add.mpr hu).trans_lt hlt

/-- A different limiting curve can be sought by evaluating a single joint
probability. No assumption of sharpness or Gaussianity of that curve is needed. -/
theorem actualProb_limit_iff_deficit_limit (hLaw : PilotLaw m α) (hC : PilotCompletion m) (p : ℝ) :
    Tendsto (fun d => actualProb d (m d)) atTop (𝓝 p) ↔
    Tendsto (fun d => deficitFitProb d (m d) 0) atTop (𝓝 (p - sectionProfile α)) := by
  have h := actualProb_sub_deficit_tendsto hLaw hC
  constructor
  · intro ht
    simpa only [sub_sub_cancel] using ht.sub h
  · intro ht
    have hsum := ht.add h
    rw [sub_add_cancel] at hsum
    apply hsum.congr
    intro d
    ring

/-- A lower bound for true fitting uses only completion and the pilot law.
Paper: Successive sections, Section 8. -/
theorem sectionLowerBound_of_pilot (hLaw : PilotLaw m α) (hC : PilotCompletion m) :
    SectionLowerBound m α := by
  intro b hb
  filter_upwards [(actualProb_sub_deficit_tendsto hLaw hC).eventually_const_lt hb] with d hlt
  exact hlt.trans_le (sub_le_self _ (show 0 ≤ deficitFitProb d (m d) 0 from measureReal_nonneg))

/-- The deficit estimate supplies the upper half without a completion assumption. -/
theorem sectionUpperBound_of_pilot (hLaw : PilotLaw m α) (hE : PilotExclusion m) :
    SectionUpperBound m α := by
  intro b hb
  have hc : Continuous (fun ε : ℝ => sectionProfile (α - -ε)) :=
    continuous_sectionProfile.comp (continuous_const.sub continuous_id.neg)
  have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), sectionProfile (α - -ε) < b :=
    hc.continuousAt.continuousWithinAt.tendsto.eventually_lt_const (by simpa using hb)
  have side : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hb'⟩ := (side.and he).exists
  have ht := (hLaw (-ε)).add (hE ε hε)
  rw [add_zero] at ht
  filter_upwards [ht.eventually_lt_const hb', eventually_gt_atTop (4 : ℕ)] with d hlt hd
  exact (pilot_bounds hd hε hε.le).2.trans_lt hlt

/-- With the two inputs from the lower-bound argument, the proposed limit holds
exactly when unrestricted fitting on every fixed deficit becomes negligible. -/
theorem section_limit_iff_pilotExclusion (hLaw : PilotLaw m α) (hC : PilotCompletion m) :
    Tendsto (fun d => actualProb d (m d)) atTop (𝓝 (sectionProfile α)) ↔ PilotExclusion m := by
  refine ⟨?_, fun hE => tendsto_order.2
    ⟨sectionLowerBound_of_pilot hLaw hC, sectionUpperBound_of_pilot hLaw hE⟩⟩
  intro ht ε hε
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun _ =>
    hb.trans_le (show 0 ≤ deficitFitProb _ _ _ from measureReal_nonneg), ?_⟩
  intro b hb
  obtain ⟨η, hη, hclose⟩ := small_surplus (sub_lt_self (sectionProfile α) hb)
  have h := ht.sub ((hLaw η).sub (hC η hη))
  have hlt : sectionProfile α - (sectionProfile (α - η) - 0) < b := by linarith
  filter_upwards [h.eventually_lt_const hlt, eventually_gt_atTop (4 : ℕ)] with d hbd hd
  linarith [(pilot_bounds (m := m d) hd hη hε.le).1]

/-! ## Consequences for the historical profile and signed response -/

private theorem actual_le_one (d m : ℕ) : actualProb d m ≤ 1 := by
  simpa [actualProb] using ENNReal.toReal_mono ENNReal.one_ne_top (fitProb_le_one d m)

/-- Literal limit inferior formulation of the lower bound. -/
theorem SectionLowerBound.le_liminf (hl : SectionLowerBound m α) :
    sectionProfile α ≤ liminf (fun d => actualProb d (m d)) atTop :=
  (le_liminf_iff (isCoboundedUnder_ge_of_le _ fun d => actual_le_one d (m d))
    (isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun _ =>
      ENNReal.toReal_nonneg))).mpr hl

/-- A single lower bound rules out the old profile without any surrogate input. -/
theorem not_actualFitProfile_of_sectionLowerBound (hm : CriticalScale m α)
    (hl : SectionLowerBound m α) : ¬ ActualFitProfile := by
  intro h
  exact (profile_lt_sectionProfile α).not_ge (hl.le_liminf.trans_eq (h m α hm).liminf_eq)

/-- The old threshold CLT is ruled out by the same lower bound. -/
theorem not_reference_CLT_of_sectionLowerBound (hm : CriticalScale m α)
    (hl : SectionLowerBound m α) :
    ¬ TendstoInDistribution standardizedThreshold atTop id
      (fun d => gaussianSample d (symDim d)) (gaussianReal 0 1) :=
  fun h => not_actualFitProfile_of_sectionLowerBound hm hl (fitProfile_iff_threshold_clt.mpr h)

/-- The signed response inherits a strictly positive lower bound once the
one-leg probability is known at this offset.
Paper: Successive sections, Section 9. -/
theorem signedResponse_liminf_ge (hm : CriticalScale m α) (hl : SectionLowerBound m α)
    (hproxy : Tendsto (fun d => oneLegProb d (m d)) atTop (𝓝 (profile α))) :
    sectionProfile α - profile α ≤ liminf (fun d => signedResponse d (m d)) atTop := by
  have ht : Tendsto (fun d => actualProb d (m d) - signedResponse d (m d))
      atTop (𝓝 (profile α)) := by
    have h := (comparison_remainder_tendsto_zero hm).add hproxy
    rw [zero_add] at h
    apply h.congr
    intro d
    unfold signedResponse
    ring
  have hu : ∀ᶠ d in atTop, signedResponse d (m d) ≤ 1 - (profile α - 1) := by
    filter_upwards [ht.eventually_const_lt (sub_lt_self _ zero_lt_one)] with d hd
    linarith [actual_le_one d (m d)]
  have hb : ∀ b < sectionProfile α - profile α, ∀ᶠ d in atTop, b < signedResponse d (m d) := by
    intro b hb
    obtain ⟨c, hc, hc'⟩ := exists_between (show b + profile α < sectionProfile α by linarith)
    filter_upwards [hl c hc', ht.eventually_lt_const (show profile α < c - b by linarith)]
      with d h1 h2
    linarith
  exact (le_liminf_iff (isCoboundedUnder_ge_of_eventually_le _ hu)
    (isBoundedUnder_of_eventually_ge (a := 0)
      ((hb 0 (sub_pos.mpr (profile_lt_sectionProfile α))).mono fun _ h => h.le))).mpr hb

/-- The same deficit event accounts for all of the signed sum beyond the
predicted positive gap. This also applies when that event has no limiting probability. -/
theorem signedResponse_sub_deficit_tendsto (hm : CriticalScale m α) (hLaw : PilotLaw m α)
    (hC : PilotCompletion m)
    (hproxy : Tendsto (fun d => oneLegProb d (m d)) atTop (𝓝 (profile α))) :
    Tendsto (fun d => signedResponse d (m d) - deficitFitProb d (m d) 0)
      atTop (𝓝 (sectionProfile α - profile α)) := by
  have h := ((actualProb_sub_deficit_tendsto hLaw hC).sub hproxy).sub
    (comparison_remainder_tendsto_zero hm)
  rw [sub_zero] at h
  apply h.congr
  intro d
  unfold signedResponse
  ring

/-- The signed conjecture fails under the two pilot inputs and the surrogate law. -/
theorem not_signed_balance_of_pilot (hm : CriticalScale m α) (hLaw : PilotLaw m α)
    (hC : PilotCompletion m)
    (hproxy : Tendsto (fun d => oneLegProb d (m d)) atTop (𝓝 (profile α))) :
    ¬ SignedAngularGhostBalance m := by
  intro hbal
  unfold SignedAngularGhostBalance at hbal
  have h := signedResponse_liminf_ge hm (sectionLowerBound_of_pilot hLaw hC) hproxy
  exact (sub_pos.mpr (profile_lt_sectionProfile α)).not_ge (h.trans_eq hbal.liminf_eq)

/-- The rounded one-leg center is a concrete critical schedule. -/
theorem floor_center_criticalScale : CriticalScale (fun d => ⌊center d⌋₊) 0 := by
  unfold CriticalScale
  have hsmall : Tendsto (fun d : ℕ => 1 / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
  · filter_upwards [crossingIndex_bounds 0] with d h
    have hc : 0 ≤ center d := by simpa using h.1
    exact div_nonneg (sub_nonneg.mpr (Nat.floor_le hc)) (Nat.cast_nonneg _)
  · filter_upwards with d
    exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (center d)]) (Nat.cast_nonneg _)

/-- The central test with its symbolic positive gap. The numerical approximation
in the manuscript is not needed for the strict inequality. -/
theorem floor_center_signed_gap
    (hLaw : PilotLaw (fun d => ⌊center d⌋₊) 0)
    (hC : PilotCompletion (fun d => ⌊center d⌋₊))
    (hproxy : Tendsto (fun d => oneLegProb d ⌊center d⌋₊) atTop (𝓝 (1/2))) :
    0 < Phi (sectionShift / sigma) - 1/2 ∧
    Phi (sectionShift / sigma) - 1/2 ≤ liminf (fun d => signedResponse d ⌊center d⌋₊) atTop := by
  have hp : profile 0 = 1/2 := by
    have h := Phi_reflected 0
    rw [neg_zero] at h
    simp only [profile, zero_div]
    linarith
  have hs : sectionProfile 0 = Phi (sectionShift / sigma) := by simp [sectionProfile, profile]
  rw [← hp] at hproxy
  rw [← hp, ← hs]
  exact ⟨sub_pos.mpr (profile_lt_sectionProfile 0),
    signedResponse_liminf_ge floor_center_criticalScale (sectionLowerBound_of_pilot hLaw hC) hproxy⟩

end EllipsoidFitting.CriticalCLT
