import roadmap.ellipsoid_clt_score_identity

/-!
# Converting a support estimate into two-sided trace-one score bounds
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral
open private Offset.slice_calibration Offset.center_eventually from roadmap.ellipsoid_clt_offset_directional
variable {d m n : ℕ} {x ε B : ℝ}

structure Scales (d : ℕ) (ε : ℝ) : Prop extends Large d where
  eps : 0 < ε
  small : ε ≤ 1
  precise : 1/log d ≤ ε
  center : 2/5 ≤ traceCenter d
  center' : |traceCenter d| ≤ 2

theorem scales (he : 0 < ε) (he' : ε ≤ 1) : ∀ᶠ d : ℕ in atTop, Scales d ε := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hh := traceCenter_limit.eventually_le_const (show 4*√2/(3*π) < 2 by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [pi_gt_three,show √2 ≤ 2 by exact sqrt_le_iff.mpr (by norm_num)])
  filter_upwards [large,Offset.center_eventually,hh,hl.eventually_ge_atTop (1/ε)]
    with d h hc hc' hε
  change 1/ε ≤ log d at hε
  exact ⟨h,he,he',(div_le_iff₀ h.pos).mpr (by linarith only [(div_le_iff₀ he).mp hε]),
    hc,by rw [abs_of_pos (by linarith : 0 < traceCenter d)]; exact hc'⟩

attribute [local irreducible] ζ slack radius

theorem Scales.slack_small (h : Scales d ε) : slack d ≤ ε*d := by
  rw [mul_comm]
  exact h.toLarge.slack_log.trans ((mul_le_mul_of_nonneg_left h.precise
    (Nat.cast_nonneg _)).trans' (by rw [mul_one_div]))

theorem Scales.enough (h : Scales d ε) (hb : B ≤ 2*log d) :
    4*(ε*d) + d*B/2 < (lastBlockSize d:ℝ) := by
  have hd := h.hd
  have hp := h.pos
  have hg : 16 * log d ≤ log d ^ 1000 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [h.big,le_self_pow₀ h.one (show (999:ℕ) ≠ 0 by decide)]) hp.le
  have hh : 4*ε + B/2 < 8*log d := by linarith only [h.small,hb,h.big]
  linarith only [mul_lt_mul_of_pos_left hh (by positivity : (0:ℝ)<d),h.lower,
    mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) d)]

variable {v v' : Cloud d n} {z : Cloud d m} {e : Fin m → Fin n}

private theorem calibrated (h : Scales d ε) (hv : Localized v (pilotCount d n))
    (hx : |x| ≤ 1) {X : Mat d} (hX : InPilotSlice v x X)
    (hB : 0 ≤ B) (hb : B ≤ 2*log d) :
    0 ≤ traceCenter d * sliceSize X ∧ traceCenter d * sliceSize X ≤ 2 ∧
    |traceCenter d * sliceSize X * B - B| ≤ ε := by
  have hp := h.pos
  have hh := (Offset.slice_calibration h.hd (by linarith only [h.big]) h.center hv hx hX).2
  have hz : 3*ζ d ≤ 1 := by
    rw [ζ,← div_eq_mul_inv,div_le_one (by positivity)]
    linarith only [h.big,le_self_pow₀ h.one (show (8000:ℕ) ≠ 0 by decide)]
  refine ⟨by linarith only [hz,(abs_le.mp hh).1],by linarith only [hz,(abs_le.mp hh).2],?_⟩
  rw [show traceCenter d * sliceSize X * B-B = (traceCenter d * sliceSize X-1)*B by ring,
    abs_mul,abs_of_nonneg hB]
  refine (mul_le_mul hh hb hB ((abs_nonneg _).trans hh)).trans (le_trans ?_ h.precise)
  rw [ζ]
  field_simp
  linarith only [h.big,le_self_pow₀ h.one (show (7998:ℕ) ≠ 0 by decide)]

private theorem bound_upper {a r u D : ℝ} (hd : 0 < D) (he : 0 < ε)
    (ha : 0 ≤ a) (ha' : a ≤ 2) (hb : |a*B-B| ≤ ε) (hr : |r| ≤ ε)
    (hu : u ≤ -(D*B/2)+3*(ε*D)) : a*(2*u/D)+r ≤ -B+20*ε := by
  have h1 : 2*u/D ≤ -B+6*ε := (div_le_iff₀ hd).mpr (by linarith only [hu])
  linarith only [mul_le_mul_of_nonneg_left h1 ha,mul_le_mul_of_nonneg_right ha' he.le,
    (abs_le.mp hb).1,(abs_le.mp hr).2,he]

private theorem bound_lower {a r u D : ℝ} (hd : 0 < D) (he : 0 < ε)
    (ha : 0 ≤ a) (ha' : a ≤ 2) (hb : |a*B-B| ≤ ε) (hr : |r| ≤ ε)
    (hu : -(D*B/2)-4*(ε*D) ≤ u) : -B-20*ε ≤ a*(2*u/D)+r := by
  have h1 : -B-8*ε ≤ 2*u/D := (le_div_iff₀ hd).mpr (by linarith only [hu])
  linarith only [mul_le_mul_of_nonneg_left h1 ha,mul_le_mul_of_nonneg_right ha' he.le,
    (abs_le.mp hb).2,(abs_le.mp hr).1,he]

def Bounds (v : Cloud d n) (w : Fin n → ℝ) (x B ε : ℝ) :=
  (∀ X, InPilotSlice v x X → sliceScore v w x X ≤ -B+20*ε) ∧
  ∃ X, InPilotSlice v x X ∧ -B-20*ε ≤ sliceScore v w x X

theorem score_bounds (h : Scales d ε) (hm : m = lastBlockSize d)
    (hr : Reference (base v)) (hv : Localized v (pilotCount d n))
    (he : ∀ i, v' (e i) = z i) (hx : |x| ≤ 1)
    (hvv : ∀ X, InPilotSlice v' x X ↔ InPilotSlice v x X)
    (hB : 0 ≤ B) (hb : B ≤ 2*log d) (ht : |tested (base v) z-m| ≤ slack d)
    {W : ℝ} (hw : |√(lastBlockSize d)*W - (lastBlockSize d - d*B/2)| ≤ ε*d)
    (hs : |dependent (translated v x) (base v) z-√(lastBlockSize d)*W| ≤ ε*d) :
    Bounds v' (weights (base v) z e) x B ε := by
  let A := probe (base v) z
  let V := dependent (translated v x) (base v) z
  have hd := h.hd
  have hε := h.eps
  have hT : ∀ U ∈ translated v x, ‖U‖ ≤ 1 :=
    fun U hU => (translated_small h.toLarge hr hv h.center hx U hU).trans h.r1
  have hc := (correction_le h.toLarge hm (base v) z ht h.center' hx).trans h.precise
  have hz := abs_le.mp (ht.trans h.slack_small)
  rw [show (m:ℝ) = lastBlockSize d by exact_mod_cast hm] at hz
  change |V-_| ≤ _ at hs
  constructor
  · intro X hX
    rw [score_eq hd (base v) z e v' he x hX.2.1]
    obtain ⟨h₁,h₂,h₃⟩ := calibrated h hv hx ((hvv X).mp hX) hB hb
    have hval : value (base v) z X ≤ V := le_supOnE hT A (.inr ⟨X,(hvv X).mp hX,rfl⟩)
    refine bound_upper (by positivity) hε h₁ h₂ h₃ hc ?_
    linarith only [hval,hz.1,(abs_le.mp hs).2,(abs_le.mp hw).2]
  · have hp : ε*d < V := by linarith only [h.enough hb,show 0 < ε*d by positivity,(abs_le.mp hs).1,(abs_le.mp hw).1]
    have hl : V - ε*d < supOnE (translated v x) A := sub_lt_self _ (by positivity)
    rw [supOnE,lt_csSup_iff (supOnE_bdd hT A) ⟨_,0,zero_mem v x,rfl⟩] at hl
    obtain ⟨_,⟨U,hU,rfl⟩,hu⟩ := hl
    rcases hU with rfl|⟨X,hX,rfl⟩
    · simp only [inner_zero_right] at hu
      linarith only [hu,hp]
    obtain ⟨h₁,h₂,h₃⟩ := calibrated h hv hx hX hB hb
    refine ⟨X,(hvv X).mpr hX,?_⟩
    rw [score_eq hd (base v) z e v' he x hX.2.1]
    refine bound_lower (by positivity) hε h₁ h₂ h₃ hc ?_
    change V-ε*d < value (base v) z X at hu
    linarith only [hu,hz.2,(abs_le.mp hs).1,(abs_le.mp hw).1]

end EllipsoidFitting.CriticalCLT.Offset.Score
