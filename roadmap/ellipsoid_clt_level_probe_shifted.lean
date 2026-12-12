import roadmap.ellipsoid_clt_level_probe_signed
import roadmap.ellipsoid_clt_level_probe_near
import roadmap.ellipsoid_clt_level_free_step

/-!
# Uncapped signed drift at a shifted probe

Integrating the two signed bounds cancels the odd correction. The
remaining estimate is uniform on the shifted interval and requires
only a nearby capped unit vector.
-/

noncomputable section
open Real Matrix Set
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral
open RowVariation (line leading varianceGap)

variable {d : ℕ} {K : SectionCone (MatE d)} {g v : MatE d} {X : Mat d}
variable {η b r t s a T : ℝ} {z : ℂ}

open MeasureTheory PilotWidth
open Level.Shift (paired paired_drift)
open PilotWidth.Shift (velocity)
open scoped RealInnerProductSpace

/-! ## Signed pair over the search interval -/

theorem paired_segment (a : ℝ) (K : SectionCone (MatE d)) (z x : MatE d)
    (ha : |a|+4 ≤ log d) (hp : 64000 ≤ log d) (hdp : log d^2 ≤ d)
    (hT : 0 < cutoffTime K) (hδ : 0 < K.dimension) (hn : 0 < ‖K.proj z‖)
    {w : MatE d} (h : Direction K x w (endpointMatrix K z) (inverseWidth K) b r t)
    (ht : t^3 = b^2*r)
    (hv : 0 < velocity K z x) :
    let r := probeRadius K z
    let V := velocity K z x
    let T := cutoffTime K
    |(∫ t in Ioc 0 T, paired a K z x t) - (r/V)*(1/2)| ≤
      Real.exp 2 * (2000*log d^18*b^2)*(r*T) + (r/V)*(2*Real.exp (-(V*T)^2/2)/(V*T)^2) := by
  intro R V T
  let X := endpointMatrix K z
  let G := symPart (toMat x)
  let P := fun (s u : ℝ) =>
    if |u| ≤ log d then leading s u * firstCorrection a X G (s/V) (line u) else 0
  have hD := h.dim
  have hk : (toMat (K.proj z)).IsSymm := by
    have hi : toMat (K.proj z) = R • X := by
      unfold X endpointMatrix R probeRadius
      rw [smul_smul,show ‖K.proj z‖ / (d:ℝ) * (d / ‖K.proj z‖) = 1 by field_simp,one_smul]
    rw [hi]
    exact (isHermitian_iff_isSymm.mp h.hermitian).smul _
  have hb (s) (hs : s ∈ Ioc (0:ℝ) (V*T)) :
      s/V ∈ Ioc (0:ℝ) T ∧ s/V*frobInner X G/(d:ℝ)^2 = s := by
    refine ⟨⟨div_pos hs.1 hv,(div_le_iff₀ hv).mpr (by rw [mul_comm];exact hs.2)⟩,?_⟩
    have he : frobInner X G = V*(d:ℝ)^2 := by
      unfold X G V PilotWidth.Shift.velocity
      rw [endpointMatrix,frobInner_smul_left,frobInner_comm,frobInner_symPart _ hk,
        ← inner_ofMat,ofMat_toMat]
      field_simp
    rw [he]
    have : 0 < V := hv
    field_simp
  apply paired_drift a K h.hd z x hn hT hv P
  · intro s hs u
    obtain ⟨hu,hv⟩ := hb s hs
    have hc := signed_segment h ht ha (by norm_num : (1:ℝ)^2=1) hs.1.le (endpoint_norm K z hn)
      hv hp hdp (tilt_bound h.hd (by norm_num) hδ hu.1.le hu.2) u
    simp only [one_mul,Complex.ofReal_one] at hc
    exact hc
  intro s hs u
  obtain ⟨hu,hv⟩ := hb s hs
  have hc := signed_segment h ht ha (by norm_num : (-1:ℝ)^2=1) hs.1.le (endpoint_norm K z hn)
    hv hp hdp (tilt_bound h.hd (by norm_num) hδ hu.1.le hu.2) u
  simp only [neg_one_mul,Complex.ofReal_neg,Complex.ofReal_one,firstCorrection_neg,mul_neg] at hc
  unfold P
  split_ifs at hc ⊢ <;> simpa only [sub_eq_add_neg,neg_zero,V,X,G,inverseWidth] using hc


private theorem coarse_shift {p η e : ℝ} (hp : 10^20 ≤ p) :
    Real.exp 2 * (2000*p^18*(η+e^2)^2) ≤ p^40*(η^2+e^4) := by
  have hp' : 1 ≤ p := by linarith
  have he : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add,← sq]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le (show Real.exp 1 ≤ 3 by
      linarith [Real.exp_one_lt_d9]) 2).trans (by norm_num)
  have h1 : (η+e^2)^2 ≤ 2*(η^2+e^4) := by linarith only [sq_nonneg (η-e^2)]
  have h2 : 36000*p^18 ≤ p^40 := by
    refine (mul_le_mul_of_nonneg_right (show (36000:ℝ) ≤ p by linarith)
      (show 0 ≤ p^18 by positivity)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hp' (by decide)
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ p^18*(η+e^2)^2 by positivity),
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ p^18 by positivity),
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ η^2+e^4 by positivity)]

/-- A projection at a shifted argument incurs fourth-order error in
the distance from a capped direction. The operators may be uncapped.
Paper: Uncapping, (U9). -/
theorem pairEstimate (a : ℝ) : PairEstimate a := by
  intro d K z x w e hd ha hp hl hn hk hg hpg hv hw _ he he'
  obtain ⟨t,h,ht⟩ := nearby hd hp hl hk hg hpg hw he he'
  have hD := h.dim
  have hL := h.ppos
  have hδ : 0 < K.dimension := lt_of_lt_of_le (by positivity) hl
  have hT : 0 < cutoffTime K := by unfold cutoffTime;positivity
  have hR : 0 < probeRadius K z := by unfold probeRadius;positivity
  exact (paired_segment a K z x ha (by linarith) (log_sq_le h.toProbeScale)
    hT hδ hn h ht hv).trans (add_le_add (mul_le_mul_of_nonneg_right (coarse_shift hp)
      (mul_pos hR hT).le) le_rfl)


end EllipsoidFitting.CriticalCLT.Level.Free
