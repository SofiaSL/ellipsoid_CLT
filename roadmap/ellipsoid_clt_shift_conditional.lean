import roadmap.ellipsoid_clt_shift_clip

/-!
# Regression of the two matrix polynomials

Reflection removes all odd powers of the independent probe. The remaining
two insertions contract in both orders, even when the projection in the
pairing does not commute with the conditioned probe.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral RowVariation GOE GOE.Mixed
variable {d : ℕ} {q a b : ℝ}

open private GOE.Mixed.twice_angle GOE.Mixed.thrice_angle GOE.Mixed.sym_mean
  from roadmap.ellipsoid_clt_goe_contraction
open private GOE.Resolvent.normalized_neg from roadmap.ellipsoid_clt_goe_resolvent

lemma combine (a b : ℝ) (g h : MatE d) :
    normalized (a • g + b • h) = a • normalized g + b • normalized h := by
  ext i j
  simp [normalized,symPart,toMat]
  ring

lemma second_pair (g v : MatE d) :
    ⟪test false g,v⟫ = (√((d:ℝ)/2)/3) * ((toMat v * normalized g^2).trace - (toMat v).trace) := by
  change ⟪ofMat (secondTest g),v⟫ = _
  have hs : (normalized g).IsHermitian := isHermitian_iff_isSymm.mpr (Resolvent.normalized_sym g)
  have he : (secondTest g).IsHermitian := isHermitian_iff_isSymm.mpr (((hs.pow 2).sub isHermitian_one).isSymm.smul _)
  rw [test_pair _ he,secondTest,mul_smul_comm,trace_smul,smul_eq_mul,
    mul_sub,Matrix.mul_one,trace_sub]

lemma third_pair (g v : MatE d) :
    ⟪test true g,v⟫ = (√((d:ℝ)/2)/4) * ((toMat v * normalized g^3).trace -
      2*(toMat v * normalized g).trace) := by
  change ⟪ofMat (thirdTest g),v⟫ = _
  have hs : (normalized g).IsHermitian := isHermitian_iff_isSymm.mpr (Resolvent.normalized_sym g)
  have he : (thirdTest g).IsHermitian := isHermitian_iff_isSymm.mpr
    (((hs.pow 3).isSymm.sub (hs.isSymm.smul (2:ℝ))).smul _)
  rw [test_pair _ he,thirdTest,mul_smul_comm,trace_smul,
    smul_eq_mul,mul_sub,mul_smul_comm,trace_sub,trace_smul,smul_eq_mul]

lemma even_quadratic (a b : ℝ) (g v h : MatE d) :
    ⟪test false (a • g + b • h),v⟫ + ⟪test false (a • g + b • -h),v⟫ =
    2 * (√((d:ℝ)/2)/3) * ((a^2*(toMat v * normalized g^2).trace - (toMat v).trace)
      + b^2*(toMat v * normalized h^2).trace) := by
  rw [second_pair,second_pair,combine,combine,GOE.Resolvent.normalized_neg,smul_neg,← sub_eq_add_neg,
    ← mul_add,sub_add_sub_comm,← trace_add,← mul_add,GOE.Mixed.twice_angle]
  simp only [_root_.smul_pow,mul_smul_comm,trace_smul,smul_eq_mul,mul_add,trace_add]
  ring

lemma even_cubic (a b : ℝ) (g v h : MatE d) :
    ⟪test true (a • g + b • h),v⟫ + ⟪test true (a • g + b • -h),v⟫ =
    2 * (√((d:ℝ)/2)/4) * ((a^3*(toMat v * normalized g^3).trace - 2*a*(toMat v*normalized g).trace)
      + a*b^2*(((toMat v*normalized g)*normalized h^2).trace +
        ((normalized g*toMat v)*normalized h^2).trace +
        (toMat v * (normalized h * normalized g * normalized h)).trace)) := by
  rw [third_pair,third_pair,combine,combine,GOE.Resolvent.normalized_neg,smul_neg,← sub_eq_add_neg,
    ← mul_add,sub_add_sub_comm,← trace_add,← mul_add,GOE.Mixed.thrice_angle]
  simp only [_root_.smul_pow,mul_smul_comm,smul_mul_assoc,trace_smul,smul_eq_mul,mul_add,
    trace_add,mul_sub,trace_sub]
  rw [← Matrix.mul_assoc (toMat v) (normalized g) (normalized h^2),
    ← Matrix.mul_assoc (toMat v) (normalized h^2) (normalized g),
    trace_mul_comm (toMat v * normalized h ^ 2),← Matrix.mul_assoc (normalized g) (toMat v) (normalized h^2)]
  ring


def degree (i : Bool) : ℕ := if i then 3 else 2

def residual (i : Bool) (a b : ℝ) (g v : MatE d) :=
  if i then (√((d:ℝ)/2)/4) * (a*b^2) * (d:ℝ)⁻¹ *
    (3*(toMat v * normalized g).trace + (toMat v).trace*(normalized g).trace)
  else (√((d:ℝ)/2)/3)*b^2*(d:ℝ)⁻¹*(toMat v).trace

theorem regress (hd : 0 < d) (hab : a^2+b^2=1) (i : Bool) (g v : MatE d)
    (hi : Integrable (fun h => ⟪test i (a • g + b • h),v⟫) (stdGaussian (MatE d))) :
    (∫ h, ⟪test i (a • g + b • h),v⟫ ∂stdGaussian (MatE d)) =
      a^(degree i)*⟪test i g,v⟫ + residual i a b g v := by
  have h := GOE.Mixed.sym_mean hi
  cases i
  · simp_rw [even_quadratic] at h
    have hq := square_mean hd (toMat v)
    rw [integral_const_mul,integral_add (integrable_const _) (hq.1.const_mul _),
      integral_const,probReal_univ,one_smul,integral_const_mul,hq.2] at h
    rw [second_pair]
    simp only [degree,residual,Bool.false_eq_true,↓reduceIte]
    linear_combination -h / 2 + (√((d:ℝ)/2)/3)*(toMat v).trace * hab
  · simp_rw [even_cubic] at h
    have h1 := square_mean hd (toMat v*normalized g)
    have h2 := square_mean hd (normalized g*toMat v)
    have hc := contraction hd (toMat v) (normalized g)
    rw [integral_const_mul,integral_add (integrable_const _)
      (((h1.1.fun_add h2.1).fun_add hc.1).const_mul _),
      integral_const,probReal_univ,one_smul,integral_const_mul,
      integral_add (h1.1.fun_add h2.1) hc.1,integral_add h1.1 h2.1,h1.2,h2.2,hc.2,
      frobInner_comm,frobInner,Resolvent.normalized_sym,trace_mul_comm (normalized g) (toMat v)] at h
    rw [third_pair]
    simp only [degree,residual,↓reduceIte]
    linear_combination -h / 2 + (√((d:ℝ)/2)/4)*2*a*(toMat v*normalized g).trace * hab

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
