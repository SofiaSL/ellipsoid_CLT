import roadmap.ellipsoid_clt_row_covariance

/-!
# Deterministic central and endpoint tests on an entire tilt segment

The Gaussian power estimates on the probe and the operator cap on a
unit cone direction imply the transform bounds at all relevant tilts.
The proof is uniform over the choice of direction. It applies to the
ordinary and shifted projection problems alike.
-/

noncomputable section
open Real Matrix Set
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow RowVariation

variable {d : ℕ} {K : SectionCone (MatE d)} {g v : MatE d} {X : Mat d} {η T : ℝ} {z : ℂ}

/-! ## Directional data and positive definiteness -/

structure DirectionData (K : SectionCone (MatE d)) (g v : MatE d) (X : Mat d) (η : ℝ) : Prop
    extends ProbeScale d (log d) η where
  width : η*(√K.dimension+2*log d+1) ≤ 4*√d
  log_bound : η*log d ≤ √d
  powers : DirectionalPowers K g
  pure : PurePowers g
  direction : v ∈ coneDirections K
  normalized : X = (d:ℝ) • toMat v
  hermitian : X.IsHermitian
  cap : ‖X‖ ≤ 10*√d

theorem posDef_close {A : Mat d} (ha : A.IsHermitian) (hn : ‖1-A‖ ≤ 1/2) : A.PosDef := by
  apply ha.posDef_iff_eigenvalues_pos.mpr
  intro i
  obtain ⟨_,hv⟩ := eigenvalue_eq_quad ha i
  have hh := Graph.CompressedLiftGram.dotProduct_mulVec_self_le_l2_opNorm (1-A) ⇑(ha.eigenvectorBasis i)
  simp only [Matrix.sub_mulVec,Matrix.one_mulVec,ha.mulVec_eigenvectorBasis,
    sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,hv] at hh
  nlinarith only [hh,pow_le_pow_left₀ (norm_nonneg _) hn 2,sq_nonneg (ha.eigenvalues i)]

namespace DirectionData

variable (h : DirectionData K g v X η)
include h

theorem probe (ht : |tilt d T| ≤ log d*η) (hz : ‖z‖ ≤ 2*log d) :
    ProbeData (complexProbe g) (complexTest v z) (tilt d T) (log d) η :=
  ⟨h.toProbeScale,probeHermitian _,probe_norm h.powers.1,
    complexTest_norm h.hd h.normalized h.hermitian h.cap hz,ht,h.pure.defect,
    test_defect h.hd h.pos h.width h.log_bound h.powers h.pure h.direction hz⟩

theorem precision_eq (T : ℝ) (z : ℂ) :
    1 - precision (realPrecision X (symPart (toMat g)) T z) (imagPrecision X z) =
      probeShift (complexProbe g) (tilt d T) + complexTest v z := by
  rw [argument_precision h.hd,precision_argument h.hd h.normalized,precisionShift_tilt,probeShift]
  abel

theorem real_bound (ht : |tilt d T| ≤ log d*η) (hz : ‖z‖ ≤ 2*log d) :
    ‖1-realPrecision X (symPart (toMat g)) T z‖ ≤ 1/2 ∧
      (realPrecision X (symPart (toMat g)) T z).PosDef := by
  have ha : (realPrecision X (symPart (toMat g)) T z).IsHermitian :=
    (isHermitian_one.smul (IsSelfAdjoint.all _)).sub
      (((h.hermitian.smul (IsSelfAdjoint.all _)).sub
        ((symPart_isHermitian _).smul (IsSelfAdjoint.all _))).smul (IsSelfAdjoint.all _))
  have hb : ‖(z.re:ℂ)‖ ≤ 2*log d := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans hz
  have hu := ((h.probe ht hb).total_bound.trans h.radius.le)
  rw [← h.precision_eq,precision,imagPrecision,Complex.ofReal_im,mul_zero,
    zero_smul,map_zero,smul_zero,add_zero,← map_one Complex.ofRealHom.mapMatrix,← map_sub,
    realPrecision,Complex.ofReal_re,← realPrecision,coe_norm_matrix (isHermitian_one.sub ha)] at hu
  exact ⟨hu,posDef_close ha hu⟩

/-! ## Central transform estimate -/

private theorem center_error (ht : |tilt d T| ≤ log d*η) (hz : ‖z‖ ≤ 2*log d) :
    let G := symPart (toMat g)
    let A := argument X G T z
    let Y := complexTest v z
    |T^2/2*varianceGap G| +
      ‖(quarticLog A T + radialShift d T) - angularJ A T - firstCorrection X G T z‖ +
      (1200000000*log d^3*η^2 + 40000000000*log d^4*η^2 +
        16*((d:ℝ)*(50*log d*η)^3*‖Y‖^2))/2 ≤ (log d^20*η)^2 := by
  dsimp only
  rw [firstCorrection,add_sub_right_comm,add_sub_right_comm,fourthPart_eq h.hd,
    precision_argument h.hd h.normalized,precisionShift_tilt]
  exact (add_le_add (add_le_add (varianceGap_bound h.hd h.hp h.pure T)
    ((norm_add_le _ _).trans (add_le_add le_rfl (radialShift_bound h.dimension T)))) le_rfl).trans
    (h.probe ht hz).total_error

theorem center (ht : |tilt d T| ≤ log d*η) (hz : ‖z‖ ≤ 2*log d) :
    CenterData X (symPart (toMat g)) T z (log d) (log d^20*η) := by
  have hb := h.probe ht hz
  let M := probeShift (complexProbe g) (tilt d T) + complexTest v z
  refine ⟨(h.real_bound ht hz).2,?_,neumann M,(tilt d T:ℂ) • complexProbe g,complexTest v z,
    50*log d*η,1200000000*log d^3*η^2,40000000000*log d^4*η^2,?_,?_,
    hb.traces (precision_argument h.hd h.normalized _ _ _) (precisionShift_tilt _),
    h.center_error ht hz⟩
  · rw [firstCorrection,cubicPart_eq h.hd,precision_argument h.hd h.normalized,precisionShift_tilt]
    exact hb.cubic_bound
  · have he := h.precision_eq T z
    rw [← show 1-M = precision (realPrecision X (symPart (toMat g)) T z) (imagPrecision X z) by
      unfold M
      rw [← he,sub_sub_cancel]]
    exact mul_neg_geom_series _ (hb.total_bound.trans_lt (h.radius.trans (by norm_num)))
  exact scalar_bounds_of_trace h.toProbeScale hb.inverse_bound hb.inverse_mean
    ((scale_tilt h.hd T).trans ht)

/-! ## The tilted endpoint and both signs of the segment -/

omit h in
private theorem endpoint_of_center {G : Mat d} {p e w : ℝ} (hp : 4 ≤ p) (he : e ≤ 1/3)
    (he' : 0 ≤ e) (hc : CenterData X G T w p e) :
    EndpointBounds X G T w p := by
  obtain ⟨hp',hu,_,H,Y,r,a,b,_,_,ht,hb⟩ := hc
  refine ⟨hp',H,Y,r,a,b,ht,?_⟩
  let A := argument X G T w
  let P := firstCorrection X G T w
  have hq : ‖(quarticLog A T-angularJ A T)+radialShift d T‖ ≤
      ‖(quarticLog A T+radialShift d T)-angularJ A T-P‖ + ‖P‖ := by
    rw [add_sub_right_comm]
    exact norm_le_norm_sub_add _ _
  have ha : T^2/2*|frobInner G G/d^2-((d:ℝ)+1)/(2*d)| = |T^2/2*varianceGap G| := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ T^2/2)]
    rfl
  rw [ha]
  have he2 := pow_le_pow_left₀ he' he 2
  have hp2 := pow_le_pow_left₀ (by norm_num) hp 2
  unfold A P at hq
  linarith only [hq,hb,hu,he,he2,hp2]

theorem endpoint {w : ℝ} (ht : |tilt d T| ≤ log d*η) (hw : |w| ≤ 2*log d) :
    EndpointBounds X (symPart (toMat g)) T w (log d) :=
  endpoint_of_center (by linarith [h.large]) h.small h.error
    (h.center ht (by rw [Complex.norm_real,Real.norm_eq_abs];exact hw))

theorem segment {σ : ℝ} (ht : |tilt d (σ*T)| ≤ log d*η) (hs : σ^2 = 1) :
    SegmentData X (symPart (toMat g)) T (log d) (log d^20*η) σ := by
  have hs' : ‖(σ:ℂ)‖ = 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,hs,one_pow])
  refine ⟨(h.real_bound ht (by rw [hs'];linarith [h.hp])).1,fun u hu => h.center ht ?_⟩
  rw [norm_mul,hs',one_mul]
  refine (norm_add_le (1:ℂ) (u*Complex.I)).trans ?_
  rw [norm_one,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  linarith [h.hp]

end DirectionData
end EllipsoidFitting.CriticalCLT.Spectral
