import roadmap.ellipsoid_clt_level_even
import roadmap.ellipsoid_clt_level_pair

/-!
# Translated projection velocity at a fixed level

The signed transform estimate supplies a first-order approximation
for a probe chosen at a shifted argument as well. The odd correction
cancels before integrating over the fresh row.
-/

noncomputable section
open Real Matrix Set MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow Spectral PilotWidth
open RowVariation (line leading varianceGap)

variable {d m : ℕ} {K : SectionCone (MatE d)} {g v : MatE d} {X : Mat d}
variable {η a T s : ℝ} {z : ℂ}

/-! ## The leading signed approximation -/

theorem firstCorrection_neg (a : ℝ) (X G : Mat d) (T : ℝ) (z : ℂ) :
    firstCorrection a X G (-T) (-z) = -firstCorrection a X G T z := by
  have h : RowVariation.argument X G (-T) (-z) = -RowVariation.argument X G T z := by
    unfold RowVariation.argument
    rw [Complex.ofReal_neg,neg_smul,neg_smul,neg_sub_neg,← neg_sub,smul_neg]
  simp only [firstCorrection_eq,RowVariation.firstCorrection_neg,logCorrection,h,
    linearTerm,RowVariation.tau,trace_neg]
  ring

theorem correction_bound (h : DirectionData K g v X η)
    (ha : |a|+4 ≤ log d) (ht : |tilt d T| ≤ log d*η) (hz : ‖z‖ ≤ 2*log d) :
    ‖evenCorrection a X (symPart (toMat g)) T z/d‖ ≤ 4*(log d^6*η)^2 := by
  have h1 := logCorrection_bound h ha ht hz
  have h2 := (h.angular_small ht hz).1
  rw [evenCorrection_eq h.hd]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul,norm_div _ (2:ℂ),norm_pow,Complex.norm_ofNat]
  linarith only [h.correction_bound ht hz,mul_le_mul h2 h1 (norm_nonneg _)
    ((norm_nonneg _).trans h2),pow_le_pow_left₀ (norm_nonneg _) h1 2,sq_nonneg (log d^6*η)]

private theorem coarse_size (h : ProbeScale d (log d) η) :
    Real.exp 2*(1000*(log d^6*η)^3) + Real.exp 2*(5*(log d^6*η)^2) ≤
      Real.exp 2*(62*(log d^20*η)^2) := by
  have hh : 1000*(log d^6*η)^2 ≤ (log d^20*η)^2 := by
    rw [mul_pow,mul_pow,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← pow_mul,← pow_mul]
    refine (mul_le_mul_of_nonneg_right (by linarith only [h.large] : 1000 ≤ log d)
      (show 0 ≤ log d^(6*2) by positivity)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ h.hp (by decide)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 2).le
  linarith only [hh,mul_le_mul_of_nonneg_right h.small_six (sq_nonneg (log d^6*η)),
    sq_nonneg (log d^6*η)]

theorem signed_segment (h : DirectionData K g v X η) (ha : |a|+4 ≤ log d)
    {σ : ℝ} (hσ : σ^2 = 1) (hs : 0 ≤ s)
    (hx : ‖ofMat X‖ = d) (hv : T*frobInner X (symPart (toMat g))/(d:ℝ)^2 = s)
    (hp : 64000 ≤ log d) (hdp : log d^2 ≤ d) (ht : |tilt d (σ*T)| ≤ log d*η)
    (u : ℝ) :
    let G := symPart (toMat g)
    let z := (σ:ℂ)*line u
    let e := log d^20*η
    ‖rowTilt a X G (σ*T) z - (leading s u +
      (if |u| ≤ log d then leading s u*firstCorrection a X G (σ*T) z else 0))‖ ≤
      Real.exp 2*(62*e^2) := by
  intro G z e
  have hw := even_segment h ha hσ hs hx hv hp hdp ht u
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hw ?_).trans (coarse_size h.toProbeScale))
  split_ifs with hu
  · have h1 : ‖((T^2/2*varianceGap G:ℝ):ℂ)‖ ≤ (log d^6*η)^2 := by
      have h2 := h.variance_small ht
      rw [mul_pow σ,hσ,one_mul] at h2
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact h2
    have h2 := correction_bound h ha ht (signed_bound hp hσ hu)
    have he (b c f L : ℂ) : L*(1+b+c+f)-(L+L*f) = L*(b+c) := by ring
    rw [he,norm_mul]
    exact mul_le_mul (leading_bound hs _) ((norm_add_le _ _).trans
      (by change ‖((T^2/2*varianceGap G:ℝ):ℂ)‖ + ‖evenCorrection a X G (σ*T) z/d‖ ≤ _
          exact (add_le_add h1 h2).trans_eq (by ring))) (norm_nonneg _) (by positivity)
  rw [add_zero,zero_sub,norm_neg,RowVariation.leading_norm]
  have he' : 0 ≤ log d^6*η := mul_nonneg (by positivity) h.pos.le
  have hu' : log d^2 ≤ u^2 := by
    simpa using pow_le_pow_left₀ h.ppos.le (not_le.mp hu).le 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (h.toProbeScale.tail hp |>.trans ?_) (Real.exp_pos 2).le)
  · rw [← Real.exp_add,Real.exp_le_exp]
    linarith [sq_nonneg (log d)]
  linarith only [mul_le_mul_of_nonneg_right h.small_six (sq_nonneg (log d^6*η)),
    sq_nonneg (log d^6*η)]

/-! ## Shifted probe -/

namespace Shift
open PilotWidth.Shift (velocity)

theorem paired_segment (a : ℝ) (K : SectionCone (MatE d)) (z x : MatE d)
    (ha : |a|+4 ≤ log d) (hp : 64000 ≤ log d) (hdp : log d^2 ≤ d)
    (hT : 0 < cutoffTime K) (hδ : 0 < K.dimension) (hn : 0 < ‖K.proj z‖)
    {w : MatE d} (h : DirectionData K x w (endpointMatrix K z) (inverseWidth K))
    (hv : 0 < velocity K z x) :
    let r := probeRadius K z
    let V := velocity K z x
    let T := cutoffTime K
    let e := segmentScale K
    |(∫ t in Ioc 0 T, paired a K z x t) - (r/V)*(1/2)| ≤
      Real.exp 2 * (62*e^2)*(r*T) + (r/V)*(2*Real.exp (-(V*T)^2/2)/(V*T)^2) := by
  intro r V T e
  let X := endpointMatrix K z
  let G := symPart (toMat x)
  let P := fun (s u : ℝ) =>
    if |u| ≤ log d then leading s u * firstCorrection a X G (s/V) (line u) else 0
  have hD := h.dim
  have hk : (toMat (K.proj z)).IsSymm := by
    have hi : toMat (K.proj z) = r • X := by
      unfold X endpointMatrix r probeRadius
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
    have hc := signed_segment h ha (by norm_num : (1:ℝ)^2=1) hs.1.le (endpoint_norm K z hn)
      hv hp hdp (tilt_bound h.hd (by norm_num) hδ hu.1.le hu.2) u
    simp only [one_mul,Complex.ofReal_one] at hc
    exact hc
  intro s hs u
  obtain ⟨hu,hv⟩ := hb s hs
  have hc := signed_segment h ha (by norm_num : (-1:ℝ)^2=1) hs.1.le (endpoint_norm K z hn)
    hv hp hdp (tilt_bound h.hd (by norm_num) hδ hu.1.le hu.2) u
  simp only [neg_one_mul,Complex.ofReal_neg,Complex.ofReal_one,firstCorrection_neg,mul_neg] at hc
  unfold P
  split_ifs at hc ⊢ <;> simpa only [sub_eq_add_neg,neg_zero,e,segmentScale,V,X,G,inverseWidth] using hc

open private PilotWidth.dim_bound from roadmap.ellipsoid_clt_row_tail
open private PilotWidth.cutoff_size from roadmap.ellipsoid_clt_row_typical

theorem paired_segment_prefix (a : ℝ) (v : Fin m → Fin d → ℝ) (l : ℕ) (z x : MatE d)
    (hd : 4 ≤ d) (ha : |a|+4 ≤ log d) (hp : 64000 ≤ log d)
    (hl : (d:ℝ)*log d^126 ≤ (prefixCone v l).dimension)
    (hn : 0 < ‖(prefixCone v l).proj z‖) (hg : DirectionalPowers (prefixCone v l) x)
    (hpw : PurePowers x) (hv : 0 < velocity (prefixCone v l) z x) :
    let C := prefixCone v l
    let r := probeRadius C z
    let V := velocity C z x
    let T := cutoffTime C
    let e := segmentScale C
    |(∫ t in Ioc 0 T, paired a C z x t) - (r/V)*(1/2)| ≤
      Real.exp 2 * (62*e^2)*(r*T) + (r/V)*(2*Real.exp (-(V*T)^2/2)/(V*T)^2) := by
  let C := prefixCone v l
  let w := ‖C.proj z‖⁻¹ • C.proj z
  let X := endpointMatrix C z
  have hD : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hL : 0 < log d := by linarith
  have hδ : 0 < C.dimension := lt_of_lt_of_le (by positivity) hl
  have hw : w ∈ coneDirections C := by
    refine ⟨C.smul_mem _ (C.proj_mem z) _ (by positivity),?_⟩
    rw [show w = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  have hX : X = (d:ℝ) • toMat w := by
    change _ = (d:ℝ) • ‖C.proj z‖⁻¹ • toMat (C.proj z)
    rw [smul_smul,← div_eq_mul_inv]
    rfl
  have hs : X.IsHermitian :=
    (((mem_prefixCone v l _).mp (C.proj_mem z)).1.isHermitian).smul (IsSelfAdjoint.all _)
  have h := scaled_direction hd (by linarith) hl hg hpw hw hX hs (prefix_endpoint_op v l z hn)
  obtain ⟨hdp,hT,_,_⟩ := PilotWidth.cutoff_size
    (by exact_mod_cast (show 1 ≤ d by omega) : 1 ≤ (d:ℝ))
    (by linarith) hl (PilotWidth.dim_bound C)
  exact paired_segment a C z x ha hp hdp hT hδ hn h hv

end Shift
end EllipsoidFitting.CriticalCLT.Level
