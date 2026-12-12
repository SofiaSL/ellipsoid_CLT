import roadmap.ellipsoid_clt_level_density
import roadmap.ellipsoid_clt_support_heavy

/-!
# A joint Gaussian translation for short rays

The rare quadratic-form event is tested before translation. The cost of
shifting is bounded by the exact density at twice the displacement, whose
mass is one. This avoids a change of covariance depending on the projection.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open TighterWindow Spectral
open PilotWidth (pairLaw ProbePair)
variable {d j m : ℕ} {a b : ℝ}

open private Spectral.testRow_tail_of Spectral.heavy_scalar from roadmap.ellipsoid_clt_support_heavy

variable {t : ℝ}

lemma translated (E : Set (ProbePair d)) (hm : MeasurableSet E) (r : ℝ)
    (ht : ∀ p ∈ E, t^2*‖rowVector 4 p.1‖^2 ≤ r) :
    (pairLaw d).real (shiftedPair 4 t ⁻¹' E) ≤
      exp (2*r)*(pairLaw d).real E + exp (-r) := by
  let μ := pairLaw d
  let w (u : ℝ) (p : ProbePair d) := weight 4 u p.1 p.2
  have hi := (weight_integrable (d:=d) 4 t).indicator hm
  have hj : Integrable (w (2*t)) μ := weight_integrable _ _
  have hk := (integrable_const (μ:=μ) (exp (2*r))).indicator hm
  have hu : (∫ p, w (2*t) p ∂μ) = 1 := by
    rw [integral_prod _ hj]
    simp only [w,weight_normalized,integral_const,probReal_univ,one_smul]
  rw [probability_translate _ _ _ hm,← integral_prod_symm _ hi]
  apply (integral_mono hi (hk.fun_add (hj.const_mul (exp (-r)))) (fun p => ?_)).trans_eq
  · rw [integral_add hk (hj.const_mul _),integral_indicator_const _ hm,smul_eq_mul,
      integral_const_mul,hu,mul_one,mul_comm]
  · by_cases hp : p ∈ E
    · rw [indicator_of_mem hp,indicator_of_mem hp]
      change w t p ≤ exp (2*r)+exp (-r)*w (2*t) p
      by_cases he : w t p ≤ exp (2*r)
      · exact he.trans (le_add_of_nonneg_right (by unfold w weight;positivity))
      apply le_trans _ (le_add_of_nonneg_left (exp_pos (2*r)).le)
      unfold w weight at *
      rw [← exp_add,exp_le_exp]
      rw [exp_le_exp] at he
      linarith only [he,ht p hp]
    rw [indicator_of_notMem hp,indicator_of_notMem hp]
    unfold w weight
    positivity

lemma row_scaled (x : MatE d) (g : Fin d → ℝ) (r : ℝ) :
    testRow ((r/(d:ℝ)) • x) (1-4/(d:ℝ)) g = r*⟪rowVector 4 g,x⟫ := by
  rw [show ⟪rowVector 4 g,x⟫ = pairing 4 x g from rfl,pairing_eq,testRow]
  change (g ⬝ᵥ (((r/(d:ℝ)) • toMat x) *ᵥ g) -
    (1-4/(d:ℝ))*((r/(d:ℝ)) • toMat x).trace)/√2 = _
  rw [smul_mulVec,dotProduct_smul,trace_smul,smul_eq_mul,smul_eq_mul]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

set_option maxRecDepth 4096
lemma pairing_tail (hd : 0 < d) (hl : 100 ≤ log d) (x : MatE d)
    (hx : ‖x‖ ≤ (d:ℝ)/log d^150) :
    (standardPointLaw d).real {g | 1/log d^40 < |⟪rowVector 4 g,x⟫|} ≤
      2*exp (-(log d^30)) := by
  have hD : (0:ℝ) < d := by positivity
  have h1 : 1 ≤ log d := by linarith
  have hp : 0 < log d := by linarith
  let R := (log d^110)⁻¹
  have hR : 0 < R := by unfold R;positivity
  have hA : ‖(log d^40/(d:ℝ)) • x‖ ≤ R := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ log d^40/(d:ℝ))).trans_eq
      (by unfold R;field_simp)
  have hs : 8*R*log d^30 ≤ 1 := by
    unfold R;field_simp
    linarith [le_self_pow₀ h1 (by decide : (80:ℕ) ≠ 0)]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (Spectral.testRow_tail_of hR
    (by positivity) hA (Spectral.heavy_scalar (by exact_mod_cast hd) hR (one_le_pow₀ h1) hs))
  intro g hg
  simp only [mem_ofPred_eq,row_scaled,abs_mul,abs_of_pos (by positivity : 0 < log d^40)]
  exact (div_lt_iff₀' (by positivity : 0 < log d^40)).mp hg

end EllipsoidFitting.CriticalCLT.Level.Joint
