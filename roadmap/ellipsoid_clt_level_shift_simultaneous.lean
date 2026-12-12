import roadmap.ellipsoid_clt_level_shift_iteration
import roadmap.ellipsoid_clt_level_shift_step

/-! # Angular bounds on good histories at a fixed real level -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.Level.Shift
open TighterWindow Spectral PilotWidth
open PilotWidth.Shift hiding Row Step J J_nonneg J_integrable one_step weight_int resample
  initial_mgf iterate terminal_tail union_bound MixedEstimate mixedEstimate histories
variable {d m l : ℕ} {q c θ : ℝ}

open private Offset.log_eventually Offset.large_log from roadmap.ellipsoid_clt_offset_pilot
open private PilotWidth.Shift.allowance from roadmap.ellipsoid_clt_shift_terminal_tail

def exceed (θ : ℝ) (d m l : ℕ) (i s : Bool) :=
  history θ ⁻¹' overshoot d m l i s

lemma terminal_tail (h4 : 4 < (d:ℝ)) (ha : θ < d) (hd : 0 < d) (hL : 100 ≤ log d) (hp : log d^240 ≤ (d:ℝ))
    (hb : Base d) (hrow : Row θ d) (i s : Bool)
    (hr : (d:ℝ)*log d^900 ≤ D d l) (hm : l ≤ m) (hlog : log ((m:ℝ)+1) ≤ 3*log d)
    (hl : Late.start d ≤ (l:ℝ)) :
    (pilotLawMeasure d m).real (exceed θ d m l i s) ≤ 1/(d:ℝ)^5 := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hv : 0 < log d := by linarith
  let c := 1/((d:ℝ)*log d)
  have hc : 0 ≤ c := by unfold c;positivity
  have hc' : c*amp 1 ≤ 1/(d:ℝ) := by unfold c;field_simp;exact amp_bound hL
  have hi := iterate h4 ha hd hL hb hrow i s hr hm (show (1:ℝ) ∈ Icc 0 1 by simp)
    (late_eligible hd' hL hp hl) hc hc'
  have h := mul_meas_ge_le_integral_of_nonneg
    (.of_forall (fun v => exp_nonneg l i s 1 c (history θ v))) (weight_int (θ:=θ) (m:=m) (d:=d) l i s 1 hc) ((d:ℝ)^5)
  rw [le_div_iff₀' (by positivity)]
  apply le_trans _ (h.trans hi)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro v ⟨hv',hbad⟩
  change (d:ℝ)^5 ≤ weightExp l i s 1 c (history θ v)
  rw [weightExp,indicator_of_mem hv',← Real.exp_log (by positivity : 0 < (d:ℝ)^5),
    Real.log_pow,exp_le_exp]
  push_cast
  apply (PilotWidth.Shift.allowance hL hd' hr).2.2.2.trans
  apply mul_le_mul_of_nonneg_left _ hc
  rw [surplus,one_pow]
  have hbud := budget_bound hd' hL hm hlog hr
  rw [mul_comm (2:ℝ) (log d^56),← div_div] at hbud ⊢;linarith only [hbud,hbad]

lemma union_bound (h4 : 4 < (d:ℝ)) (ha : θ < d) (hd : 0 < d) (hL : 100 ≤ log d) (hp : log d^240 ≤ (d:ℝ))
    (hb : Base d) (hrow : Row θ d) (ht : Ends d) (hr : (d:ℝ)*log d^900 ≤ D d (pilotCount d m))
    (hm : (m:ℝ) ≤ (d:ℝ)^2) (hlog : log ((m:ℝ)+1) ≤ 3*log d) :
    (pilotLawMeasure d m).real
    {v | ∃ j ≤ pilotCount d m, Late.start d ≤ (j:ℝ) ∧
      ¬ MixedBound (cone θ v j) (log d^23)⁻¹} ≤
    (pilotLawMeasure d m).real (history θ ⁻¹' (held d m (pilotCount d m+1))ᶜ) + 8/(d:ℝ)^3 := by
  classical
  let I := (Finset.range (m+1)).filter fun j => j ≤ pilotCount d m ∧ Late.start d ≤ (j:ℝ)
  let S := I ×ˢ (Finset.univ : Finset (Bool × Bool))
  let E (p : ℕ × Bool × Bool) := exceed θ d m p.1 p.2.1 p.2.2
  have hu (p : ℕ × Bool × Bool) (h : p ∈ S) :
      (pilotLawMeasure d m).real (E p) ≤ 1/(d:ℝ)^5 := by
    obtain ⟨hj,hl,hs⟩ := Finset.mem_filter.mp (Finset.mem_product.mp h).1
    exact terminal_tail h4 ha hd hL hp hb hrow _ _ (hr.trans (D_mono hl))
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hlog hs
  have hc : (S.card:ℝ) ≤ 8*(d:ℝ)^2 := by
    have hi : (I.card:ℝ) ≤ (m:ℝ)+1 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    simp only [S,Finset.card_product,Finset.card_univ,Fintype.card_prod,Fintype.card_bool]
    push_cast
    linarith [one_le_pow₀ (by exact_mod_cast hd : 1 ≤ (d:ℝ)) (n:=2)]
  have he := (measureReal_biUnion_finset_le (μ:=pilotLawMeasure d m) S E).trans (Finset.sum_le_sum hu)
  rw [Finset.sum_const,nsmul_eq_mul] at he
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (he.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_))))
  · rintro v ⟨j,hj,hs,hv⟩
    by_cases h : history θ v ∈ held d m (pilotCount d m+1)
    · right
      have hm' : j ≤ m := hj.trans (Nat.sub_le _ _)
      have hn := mt (ht j (history θ v) (hr.trans (D_mono hj)) (h j (by omega))) hv
      push Not at hn
      obtain ⟨i,s,hbad⟩ := hn
      exact Set.mem_iUnion₂.mpr ⟨(j,i,s), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simpa using hm'),hj,hs⟩,
          Finset.mem_univ _⟩, fun k hk => h k (by omega),hbad⟩
    · exact Or.inl h
  · field_simp

variable {n : ℕ → ℕ} {α : ℝ}

def BandEstimate (θ : ℝ) (n : ℕ → ℕ) : Prop :=
  Tendsto (fun d => (pilotLawMeasure d (n d)).real
    (history θ ⁻¹' (held d (n d) (pilotCount d (n d)+1))ᶜ)) atTop (𝓝 0)

def MixedEstimate (θ : ℝ) (n : ℕ → ℕ) : Prop :=
  Tendsto (fun d => (pilotLawMeasure d (n d)).real
    {v | ∃ j ≤ pilotCount d (n d), Late.start d ≤ (j:ℝ) ∧
      ¬ MixedBound (cone θ v j) (log d^23)⁻¹}) atTop (𝓝 0)

theorem mixedEstimate (hm : CriticalScale n α) (hw : BandEstimate θ n) :
    MixedEstimate θ n := by
  have he : Tendsto (fun d : ℕ => 8/(d:ℝ)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have hu := (show Tendsto _ _ _ from hw).add he
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun d => measureReal_nonneg) ?_
  have hb' : ∀ᶠ d in atTop, Base d := initial
  have hrow' : ∀ᶠ d in atTop, Row θ d := Level.Shift.step θ
  have ht' : ∀ᶠ d in atTop, Ends d := terminal
  filter_upwards [hb',hrow',ht',terminal_range hm,eventually_small_sample hm,Offset.large_log 100,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop θ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop 4),Offset.log_eventually 240,eventually_gt_atTop (0:ℕ)] with d h1 h2 h3 hr hn hl ha h4 hp hd
  exact union_bound h4 ha hd hl hp h1 h2 h3 hr.1 hn.1 hn.2

end EllipsoidFitting.CriticalCLT.Level.Shift
