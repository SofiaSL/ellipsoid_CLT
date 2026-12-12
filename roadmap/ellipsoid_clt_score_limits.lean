import roadmap.ellipsoid_clt_score_reduction
import roadmap.ellipsoid_clt_joint_limits
import roadmap.ellipsoid_clt_level_free_simultaneous
import roadmap.ellipsoid_clt_level_probe_shifted

/-!
# The free-level estimates from the coupled dimension processes

The deterministic offset between levels is the number of pilot rows
times the difference of their one-row drifts. Dividing by the ambient
dimension leaves the quadratic penalty. The cap gap and the error in
the coupled process enter additively.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral CriticalCLT.Level
open PilotWidth.Shift (D terminal_range)
variable {d n : ℕ} {m : ℕ → ℕ} {α x ε η : ℝ}

private def levelPenalty (d n : ℕ) (x : ℝ) :=
  -(pilotCount d n:ℝ)*(Joint.bias (4+x) d - Joint.bias 4 d) / d

private lemma price_limit (hm : CriticalScale m α) (x : ℝ) :
    Tendsto (fun d => levelPenalty d (m d) x) atTop (𝓝 (kappa/4*x^2)) := by
  have hp := hm.pilotCount_div_sq.mul_const
    (2*(CriticalCLT.Level.drift (4+x)-CriticalCLT.Level.drift 4))
  have he : (1:ℝ)/4*(2*(CriticalCLT.Level.drift (4+x)-CriticalCLT.Level.drift 4)) = kappa/4*x^2 := by
    have ha := AngularCoefficient.correction_eq (4+x)
    have hb := AngularCoefficient.correction_eq 4
    unfold AngularCoefficient.correction at ha hb
    unfold CriticalCLT.Level.drift
    linarith only [ha,hb]
  rw [he] at hp
  apply hp.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
  unfold levelPenalty Joint.bias
  field_simp
  ring

private lemma history_four (hd : 4 < (d:ℝ)) (v : Cloud d n) : history 4 v = v := by
  have hh : 0 < 1-4/(d:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr hd)
  funext i
  rw [history,CriticalCLT.Level.scale,div_self hh.ne',sqrt_one,one_smul]

private lemma location_identity (hd : 4 < (d:ℝ)) (v : Cloud d n) (x : ℝ) :
    let j := pilotCount d n
    ((lastBlockSize d:ℝ) - (free (4+x) v j).dimension)/d - levelDeficit v x =
      levelPenalty d n x - kappa/4*x^2 - Joint.changeAt (4+x) j v / d - Free.gap (4+x) v j / d := by
  intro j
  rw [levelDeficit,pilotSurplusRV,← pilot_dim,Joint.changeAt,history_four hd]
  unfold Free.gap cone PilotWidth.offset pilot levelPenalty j
  ring

private lemma location (hd : 4 < (d:ℝ)) (ha : 4+x < d) (v : Cloud d n)
    (hη : 3*η ≤ ε) (hp : |levelPenalty d n x - kappa/4*x^2| ≤ η)
    (ht : |Joint.changeAt (4+x) (pilotCount d n) v| ≤ η*d)
    (hu : Free.gap (4+x) v (pilotCount d n) ≤ η*d) :
    |((lastBlockSize d:ℝ)-(sectionAt v x).dimension)/d - levelDeficit v x| ≤ ε := by
  have hd' : 0 < (d:ℝ) := by linarith
  have ht' : |Joint.changeAt (4+x) (pilotCount d n) v / d| ≤ η := by
    rw [abs_div,abs_of_pos hd',div_le_iff₀ hd'];exact ht
  have hu' : |Free.gap (4+x) v (pilotCount d n) / d| ≤ η := by
    rw [abs_div,abs_of_pos hd',abs_of_nonneg (Free.gap_nonneg hd ha _ _),div_le_iff₀ hd']
    exact hu
  rw [sectionAt,location_identity hd]
  rw [abs_le]
  constructor <;> linarith only [hη,(abs_le.mp hp).1,(abs_le.mp hp).2,(abs_le.mp ht').1,
    (abs_le.mp ht').2,(abs_le.mp hu').1,(abs_le.mp hu').2]

private lemma dimension_band {v : Cloud d n} (hd : 4 < (d:ℝ)) (ha : 4+x < d)
    (hb : Free.Band (4+x) v (pilotCount d n)) :
    |(sectionAt v x).dimension-D d (pilotCount d n)| ≤ 2*d*log d^70 := by
  have hh : |(cone (4+x) v (pilotCount d n)).dimension-D d (pilotCount d n)| ≤ d*log d^70 := hb.1
  have hg : |(sectionAt v x).dimension-(cone (4+x) v (pilotCount d n)).dimension| ≤ d*log d^70 :=
    (abs_of_nonneg (Free.gap_nonneg hd ha v _)).le.trans hb.2
  exact (abs_sub_le _ _ _).trans ((add_le_add hg hh).trans_eq (by ring))

/-- Coupled dimension estimates imply both corrected width tests and
the required location at every fixed level. -/
theorem freeEstimate (hm : CriticalScale m α)
    (h : ∀ a ∈ Icc (3:ℝ) 5, Shift.BandEstimate a m ∧ Joint.Transport a m ∧ Joint.Uncap a m) :
    FreeEstimate m := by
  intro x hx ε he
  let η := min (ε/3) 1
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  have hη' : η ≤ 1 := min_le_right _ _
  have hε : 3*η ≤ ε := by linarith only [show η ≤ ε/3 from min_le_left _ _]
  have hx' : 4+x ∈ Icc (3:ℝ) 5 := by constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2]
  obtain ⟨hb,ht,hu⟩ := h (4+x) hx'
  have hw := Free.simultaneous hm (Free.step_of_pair (Free.pairEstimate (4+x)))
  unfold Shift.BandEstimate at hb
  have hs := hb.add ((ht η hη hη').add ((hu η hη hη').add hw))
  simp only [add_zero] at hs
  have hp := ((price_limit hm x).sub_const (kappa/4*x^2)).abs
  rw [sub_self,abs_zero] at hp
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hs
  filter_upwards [hp.eventually_le_const hη,terminal_range hm,large] with d hp hr hd
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add le_rfl
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))))
  refine measureReal_mono (fun v hv => ?_) (measure_ne_top _ _)
  by_contra h'
  let j := pilotCount d (m d)
  have hd' : 10000 ≤ (d:ℝ) := by exact_mod_cast hd.dim
  have h4 : 4 < (d:ℝ) := by linarith
  have ha : 4+x < d := hx'.2.trans_lt (by linarith)
  have hB : history (4+x) v ∈ PilotWidth.Shift.held d (m d) (j+1) :=
    Classical.byContradiction fun hh => h' (.inl hh)
  have hT : |Joint.changeAt (4+x) j v| ≤ η*d := le_of_not_gt fun hh => h' (.inr (.inl hh))
  have hU (k) (hk : k ≤ j) : Free.gap (4+x) v k ≤ η*d :=
    le_of_not_gt fun hh => h' (.inr (.inr (.inl ⟨k,hk,hh⟩)))
  have hF (k) (hk : k ≤ j) : Free.Band (4+x) v k := by
    refine ⟨hB k (by omega),(hU k hk).trans ?_⟩
    rw [PilotWidth.band,mul_comm η]
    exact mul_le_mul_of_nonneg_left (hη'.trans (one_le_pow₀ hd.one)) (by positivity)
  apply hv
  refine ⟨?_,dimension_band h4 ha (hF j le_rfl),location h4 ha v hε hp hT (hU j le_rfl)⟩
  by_contra hn
  exact h' (.inr (.inr (.inr ⟨j,le_rfl,hr.2,hF,fun hh => hn hh.2⟩)))

end EllipsoidFitting.CriticalCLT.Offset.Score
