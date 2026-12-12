import roadmap.ellipsoid_clt_row_refined
import roadmap.ellipsoid_clt_spectral_trace
import roadmap.ellipsoid_clt_offset_stein

/-!
# Moments of the radial fluctuation of the symmetric projection
-/
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open TighterWindow RowVariation Spectral GaussianPath
variable {d : ℕ} {K : SectionCone (MatE d)} {u : ℝ}
namespace Radial

open Graph.MPInsertion.GaussianIBP Graph.GaussianLinearHilbertMoment GOE MvPolynomial
open private eval_error from roadmap.ellipsoid_clt_spectral_trace

def sym (d : ℕ) : MatE d →L[ℝ] MatE d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g => ofMat (symPart (toMat g))
      map_add' := by
        intro g h
        change ofMat (symPart (toMat g + toMat h)) = _
        rw [symPart,transpose_add,add_add_add_comm,smul_add]
        rfl
      map_smul' := by
        intro c g
        change ofMat (symPart (c • toMat g)) = _
        rw [symPart,transpose_smul,← smul_add,smul_comm]
        rfl }

theorem sym_pair (g x : MatE d) (hx : (toMat x).IsSymm) :
    ⟪sym d g,x⟫ = ⟪g,x⟫ := by
  conv => lhs; rhs; rw [← ofMat_toMat x]
  conv => rhs; rhs; rw [← ofMat_toMat x]
  change ⟪ofMat (symPart (toMat g)),_⟫ = _
  rw [inner_ofMat,inner_ofMat,toMat_ofMat,frobInner_symPart _ hx]

theorem sym_norm (g : MatE d) :
    ⟪sym d g,g⟫ = frobInner (symPart (toMat g)) (symPart (toMat g)) := by
  rw [real_inner_comm]
  change ⟪g,ofMat _⟫ = _
  rw [inner_ofMat,frobInner_symPart _ (symPart_isHermitian _).isSymm]

def center (d : ℕ) : ℝ := (d:ℝ)*(d+1)/2
def noise (g : MatE d) : ℝ := ⟪sym d g,g⟫ - center d

theorem noise_eq (hd : 0 < d) (g : MatE d) :
    noise g = d/2*(traceErr 2 1 g-1) := by
  have hD : 0 < (d:ℝ) := by positivity
  rw [noise,sym_norm,center,traceErr,normalized,smul_pow,trace_smul,smul_eq_mul,
    div_pow,sq_sqrt (by positivity),sq_sqrt hD.le,frobInner,
    (isHermitian_iff_isSymm.mp (symPart_isHermitian _)).eq,sq (symPart _)]
  field_simp
  ring

theorem deviation (hd : 0 < d) (K : SectionCone (MatE d)) (g : MatE d) :
    probeDeviation K g = noise g / K.energy g := by
  rw [probeDeviation,varianceGap,probeRadius,noise,center,sym_norm,K.energy_eq,div_pow,
    div_div_eq_mul_div,sub_mul,div_mul_cancel₀ _ (by positivity)]
  congr 2
  field_simp

theorem trace_moments (hd : 0 < d) :
    (∫ g, traceErr 2 1 g ∂stdGaussian (MatE d)) = 1 ∧
    Integrable (fun g => (traceErr 2 1 g)^2) (stdGaussian (MatE d)) ∧
    (∫ g, (traceErr 2 1 g)^2 ∂stdGaussian (MatE d)) ≤ 9 := by
  let P := T d 2 - C 1
  let μ := iidGaussian (Idx d) 1
  have hm : MeasurePreserving (WithLp.toLp 2) μ (stdGaussian (MatE d)) :=
    ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have hf : Continuous (fun g : MatE d => traceErr 2 1 g) := by
    have ht := continuous_toMat (d:=d)
    unfold traceErr normalized symPart
    fun_prop
  have he (z : Idx d → ℝ) : traceErr 2 1 (WithLp.toLp 2 z) = (d:ℝ)*MvPolynomial.eval z P :=
    (eval_error hd 2 1 z).symm
  have hf' : Continuous (fun g : MatE d => traceErr 2 1 g ^ 2) := hf.pow 2
  rw [← hm.map_eq,integrable_map_measure hf'.aestronglyMeasurable hm.measurable.aemeasurable,
    integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_map hm.measurable.aemeasurable hf'.aestronglyMeasurable]
  simp only [Function.comp_def,he,mul_pow,← map_pow,integral_const_mul]
  have hD : 0 < (d:ℝ) := by positivity
  refine ⟨?_,(integrable_iid_polynomial_eval 1 (P^2)).const_mul _,?_⟩
  · change (d:ℝ)*expect d P = 1
    have h1 : expect d 1 = 1 := by
      change (∫ z, MvPolynomial.eval z (1 : Poly d) ∂stdGaussianOn (Idx d)) = 1
      simp [stdGaussianOn]
    rw [show P = T d 2 - 1 by simp [P],map_sub,E2 hd,h1];field_simp;ring
  · change (d:ℝ)^2*expect d (P^2) ≤ 9
    rw [show P = T d 2 - 1 by simp [P],E22 hd,← mul_assoc,← mul_pow,mul_inv_cancel₀ hD.ne',
      one_pow,one_mul]
    linarith [inv_le_one_of_one_le₀ (by exact_mod_cast hd : (1:ℝ) ≤ d)]

theorem trace_int (hd : 0 < d) : Integrable (traceErr 2 1) (stdGaussian (MatE d)) := by
  have ht := continuous_toMat (d:=d)
  have hf : Continuous (fun g : MatE d => traceErr 2 1 g) := by
    unfold traceErr normalized symPart; fun_prop
  exact (error_bounds hd).2.1.1.mono' hf.aestronglyMeasurable (.of_forall fun g => (Real.norm_eq_abs _).le)

theorem noise_integrable (hd : 0 < d) : Integrable noise (stdGaussian (MatE d)) := by
  simp_rw [show (noise : MatE d → ℝ) = fun g => d/2*(traceErr 2 1 g-1) from funext (noise_eq hd)]
  exact ((trace_int hd).sub (integrable_const 1)).const_mul _

theorem sym_mean (hd : 0 < d) : Offset.quadMean (sym d) = center d := by
  have he : (∫ g, noise g ∂stdGaussian (MatE d)) = 0 := by
    simp_rw [noise_eq hd]
    rw [integral_const_mul,integral_sub (trace_int hd)
      (integrable_const _),(trace_moments hd).1,integral_const,probReal_univ,one_smul,sub_self,mul_zero]
  have hu : (fun g => ⟪sym d g,g⟫) = fun g => noise g + center d := by
    ext;rw [noise,sub_add_cancel]
  rw [Offset.quadMean,hu,integral_add (noise_integrable hd) (integrable_const _),he]
  simp

theorem dim_upper (hd : 0 < d) (hs : ∀ x ∈ K, (toMat x).PosSemidef) :
    K.dimension ≤ (d:ℝ)^2 := by
  have hi : Integrable (fun g => ⟪sym d g,g⟫) (stdGaussian (MatE d)) := by
    have he : (fun g => ⟪sym d g,g⟫) = fun g => noise g + center d := by ext;rw [noise,sub_add_cancel]
    rw [he];exact (noise_integrable hd).add (integrable_const _)
  have he (g : MatE d) : K.energy g ≤ ⟪sym d g,g⟫ := by
    have h := sym_pair g (K.proj g) (hs _ (K.proj_mem g)).isHermitian.isSymm
    rw [K.inner_proj] at h
    have hn : ⟪sym d g,g⟫ = ‖sym d g‖^2 := (sym_norm g).trans (norm_sq_ofMat _).symm
    rw [hn,K.energy_eq]
    nlinarith [h.ge.trans (real_inner_le_norm _ _),sq_nonneg (‖sym d g‖-‖K.proj g‖)]
  apply (integral_mono_of_nonneg (.of_forall K.energy_nonneg) hi (.of_forall he)).trans
  change Offset.quadMean (sym d) ≤ _
  rw [sym_mean hd,center]
  nlinarith [show 1 ≤ (d:ℝ) by exact_mod_cast hd]

theorem noise_sq (hd : 0 < d) : Integrable (fun g => noise g ^ 2) (stdGaussian (MatE d)) ∧
    (∫ g, noise g ^ 2 ∂stdGaussian (MatE d)) ≤ 5*(d:ℝ)^2 := by
  obtain ⟨_,hi,hu⟩ := trace_moments hd
  have h (g : MatE d) : noise g^2 ≤ (d:ℝ)^2/2 * (traceErr 2 1 g^2 + 1) := by
    rw [noise_eq hd]
    nlinarith only [mul_nonneg (sq_nonneg (d:ℝ)) (sq_nonneg (traceErr 2 1 g+1))]
  have hj : Integrable (fun g => (d:ℝ)^2/2 * (traceErr 2 1 g^2 + 1)) (stdGaussian (MatE d)) :=
    (hi.add (integrable_const 1)).const_mul _
  have hg : Integrable (fun g => noise g ^ 2) (stdGaussian (MatE d)) :=
    hj.mono' (by unfold noise;fun_prop) (.of_forall fun g => by
      rw [Real.norm_of_nonneg (sq_nonneg _)];exact h _)
  refine ⟨hg,(integral_mono hg hj h).trans ?_⟩
  rw [integral_const_mul,integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]
  linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg (d:ℝ))]
