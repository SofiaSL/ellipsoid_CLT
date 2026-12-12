import roadmap.ellipsoid_clt_row_comparison
import roadmap.ellipsoid_clt_mixed_polynomial
import roadmap.ellipsoid_clt_late_estimate

/-!
# Uniform comparison in the three pilot regimes

During the initial segment, crude estimates of the quartic Fourier
polynomial suffice. The middle and late segments use the simultaneous
mixed moment bounds. A union over the exceptional histories then
bounds the probability of exceeding the summed error allowance.
-/

noncomputable section
open Real Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open TighterWindow Spectral RowVariation

variable {d : ℕ} {K : SectionCone (MatE d)} {m : ℕ → ℕ} {α : ℝ}

open private RowVariation.line_bound from roadmap.ellipsoid_clt_row_profile
open private Offset.log_eventually from roadmap.ellipsoid_clt_offset_pilot

/-! ## The initial segment -/

private theorem early_size {D p η : ℝ} (hp : 64000 ≤ p) (h : D*η^2 ≤ 16) :
    2*(p^6*η)^2*D + 1000*(2*p)^6 ≤ p^14 := by
  have hp' : 1 ≤ p := by linarith
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*p^12 by positivity)
  have h2 := pow_le_pow_right₀ hp' (show 6 ≤ (12:ℕ) by decide)
  have h3 : 64032*p^12 ≤ p^14 := by
    rw [show (14:ℕ) = 2+12 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right
      ((show (64032:ℝ) ≤ 64000^2 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) hp 2)) (by positivity)
  linarith only [h1,h2,h3]

private theorem initial_gap {x : MatE d} (h : SampleData K x)
    (hw : (d:ℝ)^2/16 ≤ K.dimension) : GapBound K x (log d^14) := by
  intro t ht u hu
  obtain ⟨v,hv⟩ := h.test
  obtain ⟨hδ,_,_,_,_,hr⟩ := h.parameters
  have hd : 0 < (d:ℝ) := by exact_mod_cast hv.hd
  have hp := h.large
  have hz : ‖line u‖ ≤ 2*log d := (RowVariation.line_bound _).trans (by linarith)
  have ht' := tilt_bound hv.hd (σ:=1) (by norm_num) hδ ht.1.le ht.2
  rw [one_mul] at ht'
  have h1 := hv.correction_bound ht' hz
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ hd] at h1
  have hs : |t*probeRadius K x| ≤ 2*log d := by
    have h0 : 0 ≤ probeRadius K x := by unfold probeRadius;positivity
    rw [abs_of_nonneg (mul_nonneg ht.1.le h0),mul_comm]
    exact (mul_le_mul_of_nonneg_left ht.2 h0).trans hr
  have h2 := limitPoly_bound (by linarith) hz hs
  have h3 : (d:ℝ)*(inverseWidth K)^2 ≤ 16 := by
    rw [inverseWidth,sq_sqrt (by positivity)]
    field_simp
    linarith only [hw]
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans (early_size hp h3))

theorem early_polynomial {n l : ℕ} (v : Fin n → Fin d → ℝ)
    (hd : 4 ≤ d) (hp : 64000 ≤ log d)
    (hl : (d:ℝ)*log d^126 ≤ (prefixCone v l).dimension)
    (hw : (d:ℝ)^2/16 ≤ (prefixCone v l).dimension) :
    TypicalGap (prefixCone v l) (log d^14) := by
  refine ⟨univ,MeasurableSet.univ,by simp,?_⟩
  intro x _ hx h1 h2
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  exact initial_gap (sample_of_powers v l hd hp hl
    (length_of_close hd' (by linarith) hl hx) h2 h1) hw

private theorem early_lower {l n : ℕ} {δ : ℝ} (hd : 0 < (d:ℝ)) (hp : 16 ≤ log d)
    (hn : 3/16 < (n:ℝ)/(d:ℝ)^2) (hl : l < earlyCount d)
    (hw : ((n-l:ℕ):ℝ)/2 ≤ δ) (hln : l ≤ n) :
    (d:ℝ)^2/16 ≤ δ := by
  rw [Nat.cast_sub hln] at hw
  rw [lt_div_iff₀ (by positivity)] at hn
  have hp' : 0 < log d := by linarith
  have h1 : (l:ℝ) ≤ (d:ℝ)^2/16 := by
    refine (Nat.cast_le.mpr hl.le).trans ((Nat.floor_le (by positivity)).trans ?_)
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (hp.trans (le_self_pow₀ (by linarith) (by decide)))
  linarith only [h1,hw,hn]

set_option maxRecDepth 4096 in
private theorem middle_lower {l : ℕ} (hd : 2 ≤ (d:ℝ)) (hp : 2 ≤ log d)
    (hL : log d^100 ≤ d) (hl : earlyCount d ≤ l) :
    (d:ℝ)^2/log d^200 ≤ l := by
  have hp' : 0 < log d := by linarith
  have hd' : 0 < (d:ℝ) := by linarith
  have h1 : 2 ≤ (d:ℝ)^2/log d^100 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hd,hL]
  have h2 : 2*((d:ℝ)^2/log d^200) ≤ (d:ℝ)^2/log d^100 := by
    field_simp
    exact hp.trans (le_self_pow₀ (by linarith) (by decide))
  have h3 : (d:ℝ)^2/log d^100 < (earlyCount d:ℝ) + 1 := by
    unfold earlyCount
    exact Nat.lt_floor_add_one _
  linarith only [h1,h2,h3,show (earlyCount d:ℝ) ≤ l by exact_mod_cast hl]

/-! ## Charging each range to the allowance -/

private theorem allowance_le {l : ℕ} {ε δ B : ℝ} (hd : 0 < (d:ℝ)) (hp : 1 ≤ log d)
    (hδ : 0 < δ) (hε : 0 < ε) (he : 1/log d ≤ ε/2)
    (hb : (l < earlyCount d ∧ B = log d^14) ∨ B = 1/log d^3 ∨
      B = (d:ℝ)^2/(log d^18*δ)) :
    log d^2*B/(d:ℝ)^2 + ε/2/(d:ℝ)^2 + log d^61/d*(√((d:ℝ)/δ))^3 ≤
      allowance d l δ ε := by
  have hp' : 0 < log d := by linarith
  have h₁ : 0 ≤ 1/(log d^15*δ) := by positivity
  have h₃ : 0 ≤ (if l < earlyCount d then log d^16/(d:ℝ)^2 else 0) := by split <;> positivity
  unfold allowance
  apply add_le_add_left
  rcases hb with ⟨hl,rfl⟩|rfl|rfl
  · rw [ite_eq_left hl,← pow_add]
    apply le_add_of_le_of_nonneg _ h₁
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · rw [show log d^2*(1/log d^3) = 1/log d by field_simp]
    rw [← add_div]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le h₃
      (div_le_div_of_nonneg_right (by linarith only [he]) (by positivity))) h₁
  have h₄ : log d^2*((d:ℝ)^2/(log d^18*δ))/(d:ℝ)^2 ≤ 1/(log d^15*δ) := by
    field_simp
    exact hp
  rw [add_comm]
  exact add_le_add (le_add_of_nonneg_of_le h₃
    (div_le_div_of_nonneg_right (by linarith) (by positivity))) h₄

private theorem charge {l n : ℕ} {v : Fin n → Fin d → ℝ} {u ε : ℝ}
    (hd : 4 ≤ d) (hp : 64000 ≤ log d) (hL : log d^100 ≤ d)
    (hε : 0 < ε) (he : 1/log d ≤ ε/2)
    (hn : 3/16 < (n:ℝ)/(d:ℝ)^2) (hln : l ≤ n)
    (hw : ((n-l:ℕ):ℝ)/2 ≤ (prefixCone v l).dimension)
    (hl : (d:ℝ)*log d^126 ≤ (prefixCone v l).dimension)
    (hm : GOE.Mixed.Middle d l → TypicalGap (prefixCone v l) (1/log d^3))
    (ht : Late.start d ≤ l → TypicalGap (prefixCone v l)
      ((d:ℝ)^2/(log d^18*(prefixCone v l).dimension)))
    (hc : ∀ B : ℝ, 0 ≤ B → TypicalGap (prefixCone v l) B →
      let K := prefixCone v l
      ‖comparisonError K u‖ ≤ log d^2*B/(d:ℝ)^2 + ε/2/(d:ℝ)^2 +
        log d^61/d*(inverseWidth K)^3) :
    ‖comparisonError (prefixCone v l) u‖ ≤ allowance d l (prefixCone v l).dimension ε := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
  have hD : 0 < (d:ℝ) := by linarith
  have hp' : 0 < log d := by linarith
  have hδ : 0 < (prefixCone v l).dimension := lt_of_lt_of_le (by positivity) hl
  have ha := @allowance_le d l ε (prefixCone v l).dimension
  by_cases hj : l < earlyCount d
  · have hw' := early_lower hD (by linarith) hn hj hw hln
    exact (hc _ (by positivity) (early_polynomial v hd hp hl hw')).trans
      (ha hD (by linarith) hδ hε he (Or.inl ⟨hj,rfl⟩))
  by_cases hj' : Late.start d ≤ l
  · exact (hc _ (by positivity) (ht hj')).trans
      (ha hD (by linarith) hδ hε he (Or.inr (Or.inr rfl)))
  have hm' : GOE.Mixed.Middle d l :=
    ⟨middle_lower hd' (by linarith) hL (le_of_not_gt hj),le_of_not_ge hj'⟩
  exact (hc _ (by positivity) (hm hm')).trans
    (ha hD (by linarith) hδ hε he (Or.inr (Or.inl rfl)))

/-! ## Simultaneous comparison -/

set_option maxRecDepth 4096 in
/-- The two mixed tests in the narrow pilot imply the local comparison.
Paper: Successive sections, Section 6, equations (15)–(17). -/
theorem localComparison (hm : CriticalScale m α)
    (hx : Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ∃ j ≤ pilotCount d (m d), Late.start d ≤ (j:ℝ) ∧
        ¬ MixedBound (prefixCone v j) (log d^23)⁻¹}) atTop (𝓝 0)) :
    LocalComparison m := by
  intro u ε hε
  have ht : Tendsto (fun d : ℕ => 1/(d:ℝ)^18) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : (18:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have h := (ht.add ht).add hx
  rw [zero_add,zero_add] at h
  have he : Tendsto (fun d : ℕ => 1/log d) atTop (𝓝 0) := tendsto_const_nhds.div_atTop log_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [comparison_bound hm u (ε/2) (half_pos hε),width_lower hm,
    he.eventually_lt_const (half_pos hε),log_atTop.eventually_ge_atTop 64000,
    Offset.log_eventually 100,eventually_ge_atTop 4,
    hm.sampleCount_div_sq.eventually_const_lt (show (3:ℝ)/16 < 1/4 by norm_num),
    hm.sampleCount_div_sq.eventually_lt_const (show (1:ℝ)/4 < 1 by norm_num),
    GOE.Mixed.middle_polynomial,Late.late_polynomial,
    GOE.Mixed.simultaneous m,Late.simultaneous m]
    with d hc hw he hp hL hd hn hn' hm' ht' h₁ h₂
  refine le_trans ?_ (add_le_add (add_le_add h₁ h₂) le_rfl)
  refine le_trans ?_ (add_le_add (measureReal_union_le _ _) le_rfl)
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  rintro v ⟨l,hl,hv,hb⟩
  have hln := hl.trans_le (Nat.sub_le _ _)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hl' : l < d^2 := by
    have hn'' := (div_lt_iff₀ (by positivity : 0 < (d:ℝ)^2)).mp hn'
    rw [one_mul] at hn''
    exact hln.trans (by exact_mod_cast hn'')
  by_contra ha
  obtain ⟨hw₁,hw₂⟩ := hw l hl v hv
  apply not_le_of_gt hb
  refine charge hd hp hL hε he.le hn hln.le hw₁ hw₂ ?_ ?_ (hc l hl v hv)
  · intro hj
    exact hm' hj v (fun hr => ha (Or.inl (Or.inl ⟨l,hln.le,hj,hr⟩))) hv
  intro hj
  exact ht' hj v (fun hr => ha (Or.inl (Or.inr ⟨l,hln.le,hj,hl',hr⟩))) hv hw₂
    (Classical.byContradiction fun hmixed => ha (Or.inr ⟨l,hl.le,hj,hmixed⟩))

end EllipsoidFitting.CriticalCLT.PilotWidth
