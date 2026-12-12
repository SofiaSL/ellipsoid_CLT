import roadmap.ellipsoid_clt_reference

/-!
# Residual estimates with a random pilot

Resampling the last rows of a product Gaussian cloud leaves its distribution
unchanged. The reference matrix depends on the untouched rows alone, so the
deterministic block bound applies conditionally without a net over matrices.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Matrix Filter Set
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.SupportAlignment
variable {d m : ℕ}
open private proj_value from roadmap.ellipsoid_clt_reference

open BlockSampling

private def refresh (p : (Fin m → Fin d → ℝ) × (Fin m → Fin d → ℝ)) (i : Fin m) :=
  if i ∈ block d m then p.2 i else p.1 i

private theorem refresh_preserving (d m : ℕ) :
    MeasurePreserving refresh ((pilotLawMeasure d m).prod (pilotLawMeasure d m))
      (pilotLawMeasure d m) := by
  let f := fun i (p : (Fin d → ℝ) × (Fin d → ℝ)) => if i ∈ block d m then p.2 else p.1
  have hp (i : Fin m) : MeasurePreserving (f i)
      ((standardPointLaw d).prod (standardPointLaw d)) (standardPointLaw d) := by
    by_cases h : i ∈ block d m
    · simpa [f,h] using (measurePreserving_snd (μ := standardPointLaw d) (ν := standardPointLaw d))
    · simpa [f,h] using (measurePreserving_fst (μ := standardPointLaw d) (ν := standardPointLaw d))
  exact (measurePreserving_pi _ _ hp).comp
    ((measurePreserving_arrowProdEquivProdArrow _ _ (Fin m)
      (fun _ => standardPointLaw d) (fun _ => standardPointLaw d)).symm _)

private theorem refreshed_reference (v w : Fin m → Fin d → ℝ) :
    reference (refresh (v,w)) = reference v := by
  refine reference_congr fun i hi => ?_
  simp [refresh, block,hi.not_ge]

/-! ## Conditioning on the pilot -/

def ReferenceFailure (d m : ℕ) (ε : ℝ) :=
  {v : Fin m → Fin d → ℝ | v ∈ pilotSurplus d m ε ∧
    ¬Typical (block d m) (ratio d) (log d) (fun i => residual (reference v) (v i))}

private theorem typical_measurable (s : Finset (Fin m)) (L p : ℝ) :
    MeasurableSet {z | Typical s L p z} := by
  simp only [Typical, Set.ofPred_and, Set.ofPred_forall]
  refine (measurableSet_le (by fun_prop) measurable_const).inter
    ((measurableSet_le (by fun_prop) measurable_const).inter
    ((measurableSet_le (by fun_prop) measurable_const).inter
    ((MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le ?_ measurable_const))))
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i).abs)
    (by fun_prop) measurable_const

private theorem measurable_failure (d m : ℕ) (ε : ℝ) :
    MeasurableSet (ReferenceFailure d m ε) := by
  have h : Measurable (fun v : Fin m → Fin d → ℝ =>
      fun i => residual (reference v) (v i)) := by
    have hr := measurable_reference m d
    refine Measurable.of_eval fun i => ?_
    have hc : Continuous (fun p : Mat d × (Fin d → ℝ) => residual p.1 p.2) := by
      unfold residual Matrix.mulVec dotProduct
      fun_prop
    have hi : Measurable (fun v : Fin m → Fin d → ℝ => v i) := measurable_pi_apply i
    have hg := hc.measurable.comp (hr.prodMk hi)
    simp only [Function.comp_def] at hg
    exact hg
  exact (measurableSet_pilotSurplus d m ε).inter
    ((typical_measurable (block d m) (ratio d) (log d)).preimage h).compl

private theorem typical_congr {z z' : Fin m → ℝ} {s : Finset (Fin m)} {L p : ℝ}
    (he : ∀ i ∈ s, z i = z' i) (hz : Typical s L p z) : Typical s L p z' := by
  have hf (f : ℝ → ℝ) : ∑ i ∈ s, f (z' i) = ∑ i ∈ s, f (z i) :=
    Finset.sum_congr rfl fun i hi => congrArg f (he i hi).symm
  unfold Typical
  rw [hf (fun x => x^2), hf (fun x => x^3), hf (fun x => x^4), hf (excess (log L))]
  exact ⟨hz.1, hz.2.1, hz.2.2.1, fun i hi => he i hi ▸ hz.2.2.2.1 i hi,hz.2.2.2.2⟩

private theorem section_failure (v : Fin m → Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (hr : 0 < (block d m).card) (hl : 2 ≤ ratio d) (hL : 8 ≤ log (ratio d))
    (hp : 8 ≤ log d) (hu : 20*log d ≤ √d) (hu' : 160*ratio d ≤ √d) :
    (pilotLawMeasure d m).real {w | refresh (v,w) ∈ ReferenceFailure d m ε} ≤
      risk (block d m).card (ratio d) d := by
  by_cases h : 0 < pilotDimension v
  · refine le_trans (measureReal_mono ?_) ((reference_cap h).typical hd _ hr hl hL hp hu hu')
    rintro w ⟨_,hb⟩ ht
    apply hb
    rw [refreshed_reference]
    exact typical_congr (fun i hi => by simp [refresh,hi]) ht
  have he : {w | refresh (v,w) ∈ ReferenceFailure d m ε} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro w ⟨hs,_⟩
    have hp : pilotDimension (refresh (v,w)) = pilotDimension v := by
      have he (H : Mat d) : pilotEnergy (refresh (v,w)) H = pilotEnergy v H :=
        proj_value (l := pilotCount d m) (fun i hi => by simp [refresh,block,hi.not_ge]) H
      simp only [pilotDimension, he]
    exact h (hp ▸ (lt_of_lt_of_le (by positivity : 0 < (lastBlockSize d:ℝ)+ε*d) hs))
  rw [he, measureReal_empty]
  have : 0 < ratio d := by linarith
  unfold risk; positivity

open private Separator.block_card from roadmap.ellipsoid_clt_separator_budget

theorem reference_failure_bound {ε : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (hr : 0 < lastBlockSize d) (hm : lastBlockSize d ≤ m)
    (hl : 2 ≤ ratio d) (hL : 8 ≤ log (ratio d))
    (hp : 8 ≤ log d) (hu : 20*log d ≤ √d) (hu' : 160*ratio d ≤ √d) :
    (pilotLawMeasure d m).real (ReferenceFailure d m ε) ≤ risk (lastBlockSize d) (ratio d) d := by
  let μ := pilotLawMeasure d m
  let E := refresh ⁻¹' ReferenceFailure d m ε
  have he := measurable_failure d m ε
  have hE : MeasurableSet E := he.preimage (refresh_preserving d m).measurable
  rw [← (refresh_preserving d m).measureReal_preimage he.nullMeasurableSet]
  change (μ.prod μ).real E ≤ _
  have hi : Integrable (E.indicator (1 : ((Fin m → Fin d → ℝ) × (Fin m → Fin d → ℝ)) → ℝ)) (μ.prod μ) := (integrable_const _).indicator hE
  rw [← integral_indicator_one hE, integral_prod _ hi]
  have hc := Separator.block_card hr hm
  let c := risk (lastBlockSize d) (ratio d) d
  refine le_trans (integral_mono hi.integral_prod_left (integrable_const c) ?_) (by simp [c])
  intro v
  have hv : (∫ w, E.indicator 1 (v,w) ∂μ) = μ.real (Prod.mk v ⁻¹' E) :=
    integral_indicator_one (hE.preimage (measurable_const.prodMk measurable_id))
  apply hv.le.trans
  have hs := section_failure v hε hd (hc.symm ▸ hr) hl hL hp hu hu'
  rw [hc] at hs
  exact hs

private lemma risk_bound {L D r : ℝ} (hl : 1 ≤ L) (hd : 1 ≤ D)
    (he : r = L*D) (hu : L^4 ≤ D) :
    risk r L D ≤ (8^4+12^6+16^8+2+(8^4+2))/L := by
  have hl' : 0 < L := by linarith
  have hd' : 0 < D := by linarith
  rw [add_div _ (8^4+2), add_div _ 2,risk,he]
  refine add_le_add (add_le_add ?_ ?_) (le_refl _)
  · field_simp
    exact hu
  · have h : L^2 ≤ D^7 := (pow_le_pow_right₀ hl (by decide : 2 ≤ 4)).trans
      (hu.trans (le_self_pow₀ hd (by decide : (7:ℕ) ≠ 0)))
    field_simp
    exact h

private lemma cutoff_square (p D L : ℝ) (n : ℕ) (_hp : 0 ≤ p)
    (hl : 0 ≤ L) (hu : L ≤ p^n) (ht : p^(n*2) ≤ √D) (hd : 0 ≤ D) : L^4 ≤ D := by
  rw [pow_mul] at ht
  have hs := (pow_le_pow_left₀ hl hu 2).trans ht
  rw [show (4:ℕ)=2*2 by decide,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) hs 2).trans (sq_sqrt hd).le

set_option maxRecDepth 4096 in
theorem ratio_fourth : ∀ᶠ d : ℕ in atTop, ratio d ^ 4 ≤ (d:ℝ) := by
  filter_upwards [(Separator.log_pow_div_sqrt (1000*2)).eventually_le_const zero_lt_one,
    eventually_gt_atTop (0:ℕ)] with d h hd
  have hD : (0:ℝ) < d := by positivity
  have hp := Real.log_natCast_nonneg d
  apply cutoff_square (log d) d _ 1000 hp (by unfold ratio; positivity)
  · rw [ratio, div_le_iff₀ hD, mul_comm]
    exact Nat.floor_le (mul_nonneg hD.le (pow_nonneg hp _))
  · exact div_le_one (by positivity : 0 < √d) |>.mp h
  · exact hD.le

theorem reference_typical {n : ℕ → ℕ} {α ε : ℝ} (hn : CriticalScale n α) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real (ReferenceFailure d (n d) ε))
      atTop (𝓝 0) := by
  have ht : Tendsto ratio atTop atTop := block_ratio
  have hlim := (tendsto_const_nhds (x := (8^4+12^6+16^8+2+(8^4+2):ℝ))).div_atTop ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [ht.eventually_ge_atTop 160, (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 8,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 8,
    (Separator.log_pow_div_sqrt 1).eventually_le_const (by norm_num : (0:ℝ)< 1/20),
    hn.eventually_lastBlockSize_le, eventually_ge_atTop (1:ℕ),ratio_fourth]
    with d hl hL hp hu hm hd hr
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : 0 < d := hd
  have hr' : 0 < lastBlockSize d := by
    have h : 0 < ratio d := by linarith
    rw [ratio,lt_div_iff₀ (by positivity : (0:ℝ) < d),zero_mul] at h
    exact_mod_cast h
  have h₁ : 20*log d ≤ √d := by
    rw [pow_one, div_le_div_iff₀ (by positivity) (by norm_num)] at hu
    linarith
  have h₂ : 160*ratio d ≤ √d := by
    apply le_trans _ (Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact hr :
      (ratio d ^ 2)^2 ≤ (d:ℝ)))
    nlinarith
  have he : (lastBlockSize d:ℝ) = ratio d * d := (div_mul_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)).symm
  exact (reference_failure_bound hε hd₀ hr' hm (by linarith) hL hp h₁ h₂).trans
    (risk_bound (by linarith) hd' he hr)

end EllipsoidFitting.CriticalCLT.SupportAlignment
