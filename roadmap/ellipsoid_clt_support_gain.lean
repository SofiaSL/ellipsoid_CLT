import roadmap.ellipsoid_clt_response

/-!
# Uniform pairing and the remaining support estimate

A single reference matrix works for every regular weight on the same
high-probability event. The residual pairing then reduces completion to
the lower bound for the increase in support away from this reference.
-/

noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace EllipsoidFitting.CriticalCLT
namespace SupportAlignment
open BlockSampling

lemma rate_zero (C : ℝ) : Tendsto (pairingRate C) atTop (𝓝 0) := by
  have h₁ := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have h₂ := (tendsto_const_nhds (x := (11:ℝ))).div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have h₃ := (tendsto_const_nhds (x := (3:ℝ))).div_atTop
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  have h₄ := (tendsto_const_nhds (x := C)).div_atTop Real.tendsto_sqrt_atTop
  unfold pairingRate; simpa [ Function.comp_def] using h₁.add (((h₂.add h₃).add h₄).const_mul 4)

open private Separator.ratio_lower from roadmap.ellipsoid_clt_separator_margin

private lemma scales_aux {p a L : ℝ} (hp : 2 ≤ p) (ha : 0 < a)
    (hp' : 3/(2*a) ≤ p) (hl : p^202 ≤ L) :
    p ≤ √L ∧ 3*p ≤ 2*a*√L := by
  have hsq : p^2 ≤ √L := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ p) (by decide : 2*2 ≤ 202)).trans hl
  refine ⟨by nlinarith,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hsq (by positivity))
  have h := (div_le_iff₀ (by positivity : 0 < 2*a)).mp hp'
  linarith [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ p)]

private lemma cube_ratio {D p L : ℝ} (n : ℕ) (hd : 0 < D) (hp : 0 ≤ p)
    (hl : L = (⌊D*p^n⌋₊:ℝ)/D) (h : p^(n*3)/√D ≤ 1) : L^3 ≤ √D := by
  have hL : 0 ≤ L := by rw [hl]; positivity
  have hu : L ≤ p^n := by
    rw [hl,div_le_iff₀ hd,mul_comm]
    exact Nat.floor_le (by positivity)
  apply (pow_le_pow_left₀ hL hu 3).trans
  rw [← pow_mul]
  exact (div_le_one (by positivity)).mp h

set_option maxRecDepth 4096 in
theorem scales {C ε a : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ d in atTop, Scales d C a ε := by
  have hL : Tendsto ratio atTop atTop := block_ratio
  have hp := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop (0:ℕ), hp.eventually_ge_atTop 2, hp.eventually_ge_atTop (3/(2*a)),
    hL.eventually_ge_atTop 2, (Real.tendsto_log_atTop.comp hL).eventually_ge_atTop 8,
    (Real.tendsto_sqrt_atTop.comp hL).eventually_ge_atTop 8,
    (Separator.log_pow_div_sqrt (1000*3)).eventually_le_const zero_lt_one,
    ((rate_zero C).comp hL).eventually_le_const (show 0 < ε/24 by positivity)]
      with d hd hp hp' hl hlog hs hu hr
  have hct : 0 < lastBlockSize d := by
    have h : 0 < ratio d := by linarith
    rw [ratio, lt_div_iff₀ (by positivity : (0:ℝ)<d), zero_mul] at h
    exact_mod_cast h
  obtain ⟨h₁,h₂⟩ := scales_aux hp ha hp' (Separator.ratio_lower hd hp)
  refine ⟨hd,hct,hl,hlog,hs,?_,h₁,h₂,hr⟩
  exact cube_ratio 1000 (by positivity) (Real.log_natCast_nonneg d) rfl hu

variable {n : ℕ → ℕ} {α : ℝ}

/-- Simultaneous pairing and signed moments for every regular weight, for the
canonical matrix chosen before the final block.
Paper: Completing a narrow pilot cone, Section 5, equation (10). -/
theorem pairing_limit (hn : CriticalScale n α) {C ε a : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | v ∈ pilotSurplus d (n d) ε ∧
        ∃ w, RegularWeight d C a w ∧ ¬Aligned v w a ε}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (reference_typical hn hε) (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hn.eventually_lastBlockSize_le, scales (C := C) ha hε] with d hm hs
  refine measureReal_mono ?_
  rintro v ⟨hv,w,hw,hb⟩
  have hd : 0 < d := hs.dim
  have hdim : 0 < pilotDimension v :=
    lt_of_lt_of_le (by positivity : 0 < (lastBlockSize d:ℝ) + ε*d) hv
  exact ⟨hv,fun ht => hb (aligned hC ha hs hm hdim ht hw)⟩

/-- Increase of the support relative to the canonical pilot reference.
Paper: Completing a narrow pilot cone, Section 4, equation (9). -/
def Gain {m d : ℕ} (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) (ε K a : ℝ) : Prop :=
  let h := (d:ℝ)/lastBlockSize d
  ∃ X, InSectionCone v (pilotCount d m) X ∧
    √(pilotDimension v / lastBlockSize d) *
        (1 - K * loss (2*a) h (√d) (lightDirection d a w)) - ε*h/24 ≤
      (response v w X - response v w (reference v)) / pairingScale d a w

theorem flat_of_gain {m d : ℕ} {v : Fin m → Fin d → ℝ} {w : Fin m → ℝ} {a ε K : ℝ}
    (hp : Aligned v w a ε) (hg : Gain v w ε K a) :
    FlatBounds v w ε (16*(8^4+1)) K (2*a) := by
  obtain ⟨hS,hx,hy,hfx,hfy,hc,hf,he⟩ := hp
  obtain ⟨X,hX,hl⟩ := hg
  exact ⟨direction (zVec v),lightDirection d a w,pairingScale d a w,reference v,X,
    hS,hx,hy,hfx,hfy,hc,hf,hX,he,hl⟩

end SupportAlignment

open SupportAlignment

def SupportGainEstimate (n : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, 0 < C → ∃ K : ℝ, 0 < K ∧
    ∀ᶠ a in 𝓝[>] (0:ℝ), Tendsto (fun d =>
      (pilotLawMeasure d (n d)).real {v | v ∈ pilotSurplus d (n d) ε ∧
        ∃ w, RegularWeight d C a w ∧ ¬Gain v w ε K a}) atTop (𝓝 0)

theorem pilotSupport_of_gain {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α)
    (hg : SupportGainEstimate n) : PilotSupport n := by
  intro ε hε C hC
  obtain ⟨K,hK,he⟩ := hg ε hε C hC
  let M : ℝ := 16*(8^4+1)
  have hsmall : ∀ᶠ a in 𝓝[>] (0 : ℝ), 2*(2*a) ≤ 1 ∧ K*(40*(2*a)*M) ≤ min (1/8) (ε/12) := by
    have h₁ : Continuous (fun a : ℝ => 2*(2*a)) := by fun_prop
    have h₂ : Continuous (fun a : ℝ => K*(40*(2*a)*M)) := by fun_prop
    apply eventually_nhdsWithin_of_eventually_nhds
    exact ((h₁.tendsto 0).eventually_le_const (by norm_num)).and
      ((h₂.tendsto 0).eventually_le_const (by simp; positivity))
  obtain ⟨a,ha,⟨ha1,ha2⟩,hl⟩ := ((eventually_mem_nhdsWithin).and (hsmall.and he)).exists
  change 0 < a at ha
  have hlim := (pairing_limit hn hC ha hε).add hl
  rw [zero_add] at hlim
  refine ⟨a,ha,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => measureReal_nonneg) ?_⟩
  have ht : Tendsto (fun d : ℕ => (d:ℝ) / lastBlockSize d) atTop (𝓝 0) := by
    simpa [Pi.inv_def] using block_ratio.inv_tendsto_atTop
  have ht' := ht.const_mul ε
  rw [mul_zero] at ht'
  filter_upwards [ht.eventually_le_const (by positivity : 0 < 2*a),
    ht'.eventually_le_const zero_lt_one,block_ratio.eventually_gt_atTop 0] with d hd hd' hr
  have hpos : 0 < ε*((d:ℝ) / lastBlockSize d) :=
    mul_pos hε (by simpa using inv_pos.mpr hr)
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  rintro v ⟨hv,w,hw,hb⟩
  by_cases hp : Aligned v w a ε
  · right
    exact ⟨hv,w,hw,fun h => hb (support_of_flat (by norm_num : 1 ≤ M) hK ha1 ha2
      hd hpos hd' hv (flat_of_gain hp h))⟩
  exact Or.inl ⟨hv,w,hw,hp⟩

end EllipsoidFitting.CriticalCLT
