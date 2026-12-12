import roadmap.ellipsoid_clt_shift_band
import roadmap.ellipsoid_clt_shift_terminal_tail
import roadmap.ellipsoid_clt_support_bridge
import roadmap.ellipsoid_clt_row_local

/-!
# Simultaneous mixed moment estimates for the pilot
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral RowVariation
variable {d m l : ℕ} {q a b : ℝ}

open private Offset.log_eventually Offset.large_log from roadmap.ellipsoid_clt_offset_pilot

def MixedEstimate (n : ℕ → ℕ) : Prop :=
  Tendsto (fun d => (pilotLawMeasure d (n d)).real
    {v | ∃ j ≤ pilotCount d (n d), Late.start d ≤ (j:ℝ) ∧
      ¬ MixedBound (prefixCone v j) (log d^23)⁻¹}) atTop (𝓝 0)

def Ends (d : ℕ) := ∀ {m : ℕ} (l : ℕ) (v : Cloud d m),
    (d:ℝ)*log d^900 ≤ D d l → |offset l v| ≤ band d →
    (∀ i s, U (prefixCone v l) i s 1 - 2*D d l ≤ D d l/log (d:ℝ)^56) →
    MixedBound (prefixCone v l) (log (d:ℝ)^23)⁻¹

lemma union_bound (hd : 0 < d) (hL : 100 ≤ log d) (hp : log d^240 ≤ (d:ℝ))
    (hb : Base d) (hrow : Row d) (ht : Ends d) (hr : (d:ℝ)*log d^900 ≤ D d (pilotCount d m))
    (hm : (m:ℝ) ≤ (d:ℝ)^2) (hlog : log ((m:ℝ)+1) ≤ 3*log d) :
    (pilotLawMeasure d m).real
    {v | ∃ j ≤ pilotCount d m, Late.start d ≤ (j:ℝ) ∧
      ¬ MixedBound (prefixCone v j) (log d^23)⁻¹} ≤
    (pilotLawMeasure d m).real (held d m (pilotCount d m+1))ᶜ + 8/(d:ℝ)^3 := by
  classical
  let I := (Finset.range (m+1)).filter fun j => j ≤ pilotCount d m ∧ Late.start d ≤ (j:ℝ)
  let S := I ×ˢ (Finset.univ : Finset (Bool × Bool))
  let E (p : ℕ × Bool × Bool) := overshoot d m p.1 p.2.1 p.2.2
  have hu (p : ℕ × Bool × Bool) (h : p ∈ S) :
      (pilotLawMeasure d m).real (E p) ≤ 1/(d:ℝ)^5 := by
    obtain ⟨hj,hl,hs⟩ := Finset.mem_filter.mp (Finset.mem_product.mp h).1
    exact terminal_tail hd hL hp hb hrow _ _ (hr.trans (D_mono hl))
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
    by_cases h : v ∈ held d m (pilotCount d m+1)
    · right
      have hm' : j ≤ m := hj.trans (Nat.sub_le _ _)
      have hn := mt (ht j v (hr.trans (D_mono hj)) (h j (by omega))) hv
      push Not at hn
      obtain ⟨i,s,hbad⟩ := hn
      exact Set.mem_iUnion₂.mpr ⟨(j,i,s), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simpa using hm'),hj,hs⟩,
          Finset.mem_univ _⟩, fun k hk => h k (by omega),hbad⟩
    · exact Or.inl h
  · field_simp

variable {n : ℕ → ℕ} {α : ℝ}

theorem mixedEstimate (hm : CriticalScale n α) (hb : Initial) (hrow : Step) (ht : Terminal) :
    MixedEstimate n := by
  have he : Tendsto (fun d : ℕ => 8/(d:ℝ)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have hu := (all_held hm).add he
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun d => measureReal_nonneg) ?_
  have hb' : ∀ᶠ d in atTop, Base d := hb
  have hrow' : ∀ᶠ d in atTop, Row d := hrow
  have ht' : ∀ᶠ d in atTop, Ends d := ht
  filter_upwards [hb',hrow',ht',terminal_range hm,eventually_small_sample hm,Offset.large_log 100,
    Offset.log_eventually 240,eventually_gt_atTop (0:ℕ)] with d h1 h2 h3 hr hn hl hp hd
  exact union_bound hd hl hp h1 h2 h3 hr.1 hn.1 hn.2

theorem pilot_mixed (hm : CriticalScale n α) (hx : MixedEstimate n) :
    PilotMixedEstimate n := by
  intro ε _ a ha
  have hl : Tendsto (fun d : ℕ => (log d^23)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : (23:ℕ) ≠ 0)).comp log_atTop).inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
    (.of_forall fun d => measureReal_nonneg) ?_
  filter_upwards [terminal_range hm,hl.eventually_lt_const ha] with d hd h
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro v ⟨_,hv⟩
  refine ⟨_,le_rfl,hd.2,fun hb => hv ?_⟩
  have hw := mul_le_mul_of_nonneg_right h.le (sqrt_nonneg (pilot v).dimension)
  exact ⟨hb.1.trans hw,hb.2.trans hw⟩

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
