import roadmap.ellipsoid_clt_level_free_iteration

/-!
# Uniform angular estimates at the unrestricted real level
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral PilotWidth
open PilotWidth.Shift (Pair law D prev amp mult clock prev_control D_step D_lower D_upper
  D_mono eligible base_eligible prev_eligible cutoff_nonneg conditional_mgf clock_one clock_step
  clock_bound amp_one amp_bound late_eligible clipped regression_bound regression_error factor_one
  normalized_error slope Regime sign terminal_range)
variable {d m l : ℕ} {q c θ : ℝ}

open private Offset.log_eventually Offset.large_log from roadmap.ellipsoid_clt_offset_pilot

def exceed (θ : ℝ) (d m l : ℕ) (i s : Bool) :=
  {v : PilotWidth.Shift.Cloud d m | v ∈ held θ d m l ∧
    D d l/log d^108 < U (free θ v l) i s 1 - 2*D d l}

set_option maxRecDepth 4096 in

lemma terminal_tail (hd : 0 < d) (hL : 100 ≤ log d) (hp : log d^240 ≤ (d:ℝ))
    (hb : Base θ d) (hrow : Row θ d) (i s : Bool)
    (hr : (d:ℝ)*log d^900 ≤ D d l) (hm : l ≤ m) (hlog : log ((m:ℝ)+1) ≤ 3*log d)
    (hl : Late.start d ≤ (l:ℝ)) :
    (pilotLawMeasure d m).real (exceed θ d m l i s) ≤ 1/(d:ℝ)^5 := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hv : 0 < log d := by linarith
  let c := 1/((d:ℝ)*log d)
  have hc : 0 ≤ c := by unfold c;positivity
  have hc' : c*amp 1 ≤ 1/(d:ℝ) := by unfold c;field_simp;exact amp_bound hL
  have hi := iterate hd hL hb hrow i s hr hm (show (1:ℝ) ∈ Icc 0 1 by simp)
    (late_eligible hd' hL hp hl) hc hc'
  have h := mul_meas_ge_le_integral_of_nonneg
    (.of_forall (fun v => exp_nonneg (θ:=θ) l i s 1 c v)) (weight_int (θ:=θ) (m:=m) (d:=d) l i s 1 hc) ((d:ℝ)^5)
  rw [le_div_iff₀' (by positivity)]
  apply le_trans _ (h.trans hi)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro v ⟨hv',hbad⟩
  change (d:ℝ)^5 ≤ W θ l i s 1 c v
  rw [W,indicator_of_mem hv',← Real.exp_log (by positivity : 0 < (d:ℝ)^5),
    Real.log_pow,exp_le_exp]
  push_cast
  apply (allowance hL hd' hr).2.2.2.trans
  apply mul_le_mul_of_nonneg_left _ hc
  rw [surplus,one_pow]
  have hbud := budget_bound hd' hL hm hlog hr
  rw [mul_comm (2:ℝ) (log d^108),← div_div] at hbud ⊢;linarith only [hbud,hbad]

set_option maxRecDepth 4096 in
lemma union_bound (h4 : 4 < (d:ℝ)) (ha : θ < d) (hd : 0 < d) (hL : 10^20 ≤ log d) (hp : log d^240 ≤ (d:ℝ))
    (hb : Base θ d) (hrow : Row θ d) (hr : (d:ℝ)*log d^900 ≤ D d (pilotCount d m))
    (hm : (m:ℝ) ≤ (d:ℝ)^2) (hlog : log ((m:ℝ)+1) ≤ 3*log d) :
    (pilotLawMeasure d m).real
    {v | ∃ j ≤ pilotCount d m, Late.start d ≤ (j:ℝ) ∧
      (∀ k ≤ j, Band θ v k) ∧
      ¬(MixedBound (free θ v j) (log d^23)⁻¹ ∧
        ∀ i s, U (free θ v j) i s 1 - 2*D d j ≤ D d j/log d^108)} ≤
    8/(d:ℝ)^3 := by
  classical
  let I := (Finset.range (m+1)).filter fun j => j ≤ pilotCount d m ∧ Late.start d ≤ (j:ℝ)
  let S := I ×ˢ (Finset.univ : Finset (Bool × Bool))
  let E (p : ℕ × Bool × Bool) := exceed θ d m p.1 p.2.1 p.2.2
  have hu (p : ℕ × Bool × Bool) (h : p ∈ S) :
      (pilotLawMeasure d m).real (E p) ≤ 1/(d:ℝ)^5 := by
    obtain ⟨hj,hl,hs⟩ := Finset.mem_filter.mp (Finset.mem_product.mp h).1
    exact terminal_tail hd (by linarith only [hL]) hp hb hrow _ _ (hr.trans (D_mono hl))
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hlog hs
  have hc : (S.card:ℝ) ≤ 8*(d:ℝ)^2 := by
    have hi : (I.card:ℝ) ≤ (m:ℝ)+1 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    simp only [S,Finset.card_product,Finset.card_univ,Fintype.card_prod,Fintype.card_bool]
    push_cast
    linarith [one_le_pow₀ (by exact_mod_cast hd : 1 ≤ (d:ℝ)) (n:=2)]
  have he := (measureReal_biUnion_finset_le (μ:=pilotLawMeasure d m) S E).trans (Finset.sum_le_sum hu)
  rw [Finset.sum_const,nsmul_eq_mul] at he
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (he.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by field_simp)))
  rintro v ⟨j,hj,hs,h,hv⟩
  have hm' : j ≤ m := hj.trans (Nat.sub_le _ _)
  have hn : ¬∀ i s, U (free θ v j) i s 1 - 2*D d j ≤ D d j/log d^108 :=
    fun ht => hv ⟨terminal h4 ha hL v (hr.trans (D_mono hj)) (h j le_rfl) ht,ht⟩
  push Not at hn
  obtain ⟨i,s,hbad⟩ := hn
  exact Set.mem_iUnion₂.mpr ⟨(j,i,s), Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simpa using hm'),hj,hs⟩,
      Finset.mem_univ _⟩, fun k hk => h k (by omega),hbad⟩


/-- Simultaneous angular and shifted energy tests up to the last prefix on
which both dimension bounds hold. -/
theorem simultaneous {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) (h : Step θ) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | ∃ j ≤ pilotCount d (m d), Late.start d ≤ (j:ℝ) ∧ (∀ k ≤ j, Band θ v k) ∧
        ¬(MixedBound (free θ v j) (log d^23)⁻¹ ∧
          ∀ i s, U (free θ v j) i s 1 - 2*D d j ≤ D d j/log d^108)}) atTop (𝓝 0) := by
  have he : Tendsto (fun d : ℕ => 8/(d:ℝ)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ he
  have hrow : ∀ᶠ d in atTop, Row θ d := h
  filter_upwards [initial θ,hrow,terminal_range hm,eventually_small_sample hm,Offset.large_log (10^20),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop θ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop 4),Offset.log_eventually 240,
    eventually_gt_atTop (0:ℕ)] with d h1 h2 hr hn hl ha h4 hp hd
  exact union_bound h4 ha hd hl hp h1 h2 hr.1 hn.1 hn.2

end EllipsoidFitting.CriticalCLT.Level.Free
