import roadmap.ellipsoid_clt_joint_variance
import roadmap.ellipsoid_clt_level_probe_band

/-! # Stopped second moment of the centered dimension difference -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open TighterWindow Spectral GOE.Mixed
open PilotWidth (pairLaw ProbePair)
variable {d j m : ℕ} {a b : ℝ}

open PilotWidth (offset band cutoffTime inverseWidth)
open PilotWidth.Shift (D D_mono Regime regime)
variable {l : ℕ}

variable {K M : SectionCone (MatE d)}

private lemma spread_lp (a : ℝ) (K M : SectionCone (MatE d)) (c : ℝ) :
    MemLp (fun g => spread a K M g - c) 2 (standardPointLaw d) :=
  ((inc_lp a K).sub (inc_lp 4 M)).sub (memLp_const c)

private lemma center_second {c : ℝ} (a : ℝ) (K M : SectionCone (MatE d)) :
    (∫ g, (spread a K M g - c)^2 ∂standardPointLaw d) ≤
      2*((∫ g, spread a K M g ^ 2 ∂standardPointLaw d) + c^2) := by
  have hi : Integrable (fun g => spread a K M g ^2) (standardPointLaw d) :=
    ((inc_lp a K).sub (inc_lp 4 M)).integrable_sq
  have hj := integrable_const (μ:=standardPointLaw d) (c^2)
  refine (integral_mono (spread_lp a K M c).integrable_sq
    ((hi.fun_add hj).const_mul 2) (fun g => ?_)).trans_eq ?_
  · change (spread a K M g - c)^2 ≤ 2*(spread a K M g ^2+c^2)
    nlinarith [sq_nonneg (spread a K M g+c)]
  rw [integral_const_mul,integral_add hi hj,integral_const,probReal_univ,one_smul]

private lemma center_mean (h1 : |Mean a K - bias a d| ≤ 100 * rate d j l)
    (h2 : |Mean 4 M - bias 4 d| ≤ 100 * rate d j l) :
    |∫ g, spread a K M g - (bias a d - bias 4 d) ∂standardPointLaw d| ≤ 200*rate d j l := by
  have hi := (inc_lp a K).integrable (by norm_num)
  have hj := (inc_lp 4 M).integrable (by norm_num)
  unfold spread
  rw [integral_sub (hi.sub' hj) (integrable_const _),integral_const,probReal_univ,
    one_smul,integral_sub hi hj]
  unfold Mean at h1 h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

private lemma comparison (hd : 4 < (d:ℝ)) (ha : a < d) (v : Offset.Cloud d m) (i : Fin m)
    (hu : |changeAt a i.val v| ≤ d)
    (h1 : |Mean a (cone a v i.val) - bias a d| ≤ 100 * rate d j i.val)
    (h2 : |Mean 4 (cone 4 v i.val) - bias 4 d| ≤ 100 * rate d j i.val)
    (h3 : (bias a d - bias 4 d)^2 ≤ 4*(d*rate d j i.val))
    (h4 : (∫ g, spread a (cone a v i.val) (cone 4 v i.val) g ^ 2 ∂standardPointLaw d)
      ≤ 400*(d*rate d j i.val)) :
    Process.drift (fun l v => (changeAt a l v)^2) i v ≤ 2000 * (d*rate d j i.val) := by
  let X := fun g => spread a (cone a v i.val) (cone 4 v i.val) g - (bias a d - bias 4 d)
  have hi : MemLp X 2 (standardPointLaw d) := spread_lp _ _ _ _
  have hm : |∫ g, X g ∂standardPointLaw d| ≤ 200*rate d j i.val := center_mean h1 h2
  have hs : (∫ g, X g ^ 2 ∂standardPointLaw d) ≤ 808*(d*rate d j i.val) := by
    apply (center_second _ _ _).trans
    linarith only [h3,h4]
  have he (g) : (changeAt a (i.val+1) (Function.update v i g))^2 -
      (changeAt a i.val v)^2 = 2*changeAt a i.val v * X g + X g ^ 2 := by
    have hx : changeAt a (i.val+1) (Function.update v i g) = changeAt a i.val v + X g := by
      unfold changeAt X spread
      rw [← level_increment hd ha,← level_increment hd hd]
      push_cast
      ring
    rw [hx]
    ring
  unfold Process.drift
  simp_rw [he]
  rw [integral_add ((hi.integrable (by norm_num)).const_mul _) hi.integrable_sq,
    integral_const_mul]
  have ht := mul_le_mul hu hm (abs_nonneg _) (Nat.cast_nonneg _)
  rw [← abs_mul] at ht
  linarith only [hs,(le_abs_self _).trans ht,ht,abs_nonneg
    (changeAt a i.val v * ∫ g, X g ∂standardPointLaw d)]

theorem coupling (ha : a ∈ Icc (3:ℝ) 5) :
    ∀ᶠ d : ℕ in atTop, ∀ {m j : ℕ} (v : Offset.Cloud d m) (i : Fin m),
      Stage d j i.val → Regular a v i.val → Regular 4 v i.val →
      (Middle d i.val → v ∉ Joint.rare d m i.val) → |changeAt a i.val v| ≤ d →
      Process.drift (fun l v => (changeAt a l v)^2) i v ≤ 2000 * (d*rate d j i.val) := by
  have hc := capControl a
  have hf := capControl 4
  unfold CapControl at hc hf
  filter_upwards [hc,hf,spread_second ha,bias_bound a,bias_bound 4,eventually_ge_atTop 6]
    with d h1 h2 h3 h4 h5 hd
  intro m j v i h hu hv hm ht
  have hd' : 5 < (d:ℝ) := by exact_mod_cast (by omega : 5 < d)
  exact comparison (by linarith) (ha.2.trans_lt hd') v i ht (h1 v h hu)
    (h2 v h hv) (h.constant_sq h4 h5) (h3 v h hu hv hm)

end EllipsoidFitting.CriticalCLT.Level.Joint
