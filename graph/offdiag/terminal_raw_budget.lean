import graph.offdiag.tracefree.compression_resolvent
import graph.offdiag.graph_terminal_decay
import graph.horizontal.source
import definitions

/-!
# Terminal raw budget

This module collects the following parts, each in its own section:

- `centered_schur_resolvent`: Centering the true inverse compression reduces exactly to centering K=CᵀGoff⁻¹C. Only the genuine offdiagonal inverse enters K. The small Schur inverse has norm at most one, so no second polynomial is
- `terminal_raw_budget`: Terminal graph decay at the unchanged original target budget
-/

/-! ## `centered_schur_resolvent` -/

section

/-! Centering the true inverse compression reduces exactly to centering
K=CᵀGoff⁻¹C. Only the genuine offdiagonal inverse enters K. The small
Schur inverse has norm at most one, so no second polynomial is required. -/
open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne MPInverse
variable {d m : ℕ}

theorem traceFreeDiagonalCoordinates_mul_projector (hd : d≠0)
    (v : Fin m→ Fin d→ℝ) :
    traceFreeDiagonalCoordinates v*diagonalCoordinateProjector d=traceFreeDiagonalCoordinates v:=by
  calc
    _=(centeredSquareCoordinates v*diagonalCoordinateProjector d)*diagonalCoordinateProjector d:=by
      rw [←traceFreeDiagonalCoordinates_eq_centered_mul_projector hd]
    _=centeredSquareCoordinates v*diagonalCoordinateProjector d:=by
      rw [Matrix.mul_assoc,diagonalCoordinateProjector_sq hd]
    _=traceFreeDiagonalCoordinates v:=(traceFreeDiagonalCoordinates_eq_centered_mul_projector hd v).symm

theorem projector_mul_traceFreeDiagonalCoordinates_transpose (hd : d≠0)
    (v : Fin m→ Fin d→ℝ) :
    diagonalCoordinateProjector d*(traceFreeDiagonalCoordinates v)ᵀ=(traceFreeDiagonalCoordinates v)ᵀ:=by
  have h:=congrArg Matrix.transpose (traceFreeDiagonalCoordinates_mul_projector hd v)
  simpa only [Matrix.transpose_mul,(diagonalCoordinateProjector_isSymm d).eq] using h

noncomputable def traceFreeDiagonalSchurKernel (v : Fin m→ Fin d→ℝ) : Mat d:=
  (traceFreeDiagonalCoordinates v)ᵀ*(offdiagGram v)⁻¹*traceFreeDiagonalCoordinates v

theorem traceFreeDiagonalSchurKernel_mul_projector (hd : d≠0)
    (v : Fin m→ Fin d→ℝ) :
    traceFreeDiagonalSchurKernel v*diagonalCoordinateProjector d=traceFreeDiagonalSchurKernel v:=by
  rw [traceFreeDiagonalSchurKernel,Matrix.mul_assoc,
    traceFreeDiagonalCoordinates_mul_projector hd]

theorem projector_mul_traceFreeDiagonalSchurKernel (hd : d≠0)
    (v : Fin m→ Fin d→ℝ) :
    diagonalCoordinateProjector d*traceFreeDiagonalSchurKernel v=traceFreeDiagonalSchurKernel v:=by
  rw [traceFreeDiagonalSchurKernel,←Matrix.mul_assoc,←Matrix.mul_assoc,
    projector_mul_traceFreeDiagonalCoordinates_transpose hd]

theorem traceFreeDiagonalSchurGram_inverse_norm_le_one (v : Fin m→ Fin d→ℝ) :
    ‖(traceFreeDiagonalSchurGram v)⁻¹‖≤1:=by
  simpa only [inv_one] using
    norm_inverse_le_of_LoewnerLB (traceFreeDiagonalSchurGram_loewnerLB v) (by norm_num)

theorem traceFreeDiagonalCompression_eq_inverse_mul_kernel (hd : d≠0)
    (v : Fin m→ Fin d→ℝ) (hG : IsUnit (offdiagGram v).det)
    (hT : IsUnit (traceFreeGram v).det) :
    traceFreeDiagonalCompression v=(traceFreeDiagonalSchurGram v)⁻¹*traceFreeDiagonalSchurKernel v:=by
  have hi:=Matrix.nonsing_inv_mul (traceFreeDiagonalSchurGram v)
    (traceFreeDiagonalSchurGram_isUnit_det v)
  change (traceFreeDiagonalSchurGram v)⁻¹*(1+traceFreeDiagonalSchurKernel v)=1 at hi
  rw [Matrix.mul_add,Matrix.mul_one] at hi
  have hA:=traceFreeDiagonalSchurGram_inv_eq_one_sub_compression hd v hG hT
  linear_combination (norm := module) hA-hi

theorem traceFreeDiagonalSchurGram_inverse_mul_projector (hd : d≠0)
    (v : Fin m→ Fin d→ℝ) (hG : IsUnit (offdiagGram v).det)
    (hT : IsUnit (traceFreeGram v).det) :
    (traceFreeDiagonalSchurGram v)⁻¹*diagonalCoordinateProjector d=
      diagonalCoordinateProjector d-traceFreeDiagonalCompression v:=by
  have hAP : traceFreeDiagonalSchurGram v*diagonalCoordinateProjector d=
      diagonalCoordinateProjector d+traceFreeDiagonalSchurKernel v:=by
    change (1+traceFreeDiagonalSchurKernel v)*diagonalCoordinateProjector d=_
    rw [Matrix.add_mul,Matrix.one_mul,traceFreeDiagonalSchurKernel_mul_projector hd]
  have hi : (traceFreeDiagonalSchurGram v)⁻¹*
      (traceFreeDiagonalSchurGram v*diagonalCoordinateProjector d)=diagonalCoordinateProjector d:=by
    rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (traceFreeDiagonalSchurGram_isUnit_det v),Matrix.one_mul]
  rw [hAP,Matrix.mul_add,←traceFreeDiagonalCompression_eq_inverse_mul_kernel hd v hG hT] at hi
  linear_combination (norm := module) hi

theorem traceFreeDiagonalCompression_centered_resolvent (hd : d≠0)
    (v : Fin m→ Fin d→ℝ) (hG : IsUnit (offdiagGram v).det)
    (hT : IsUnit (traceFreeGram v).det) (γ : ℝ) (hγ : γ≠1) :
    traceFreeDiagonalCompression v-γ • diagonalCoordinateProjector d=
      (1-γ) • ((traceFreeDiagonalSchurGram v)⁻¹*
        (traceFreeDiagonalSchurKernel v-(γ/(1-γ)) • diagonalCoordinateProjector d)):=by
  have hc : (1-γ)*(γ/(1-γ))=γ:=by
    exact mul_div_cancel₀ γ (sub_ne_zero.mpr (Ne.symm hγ))
  rw [Matrix.mul_sub,Matrix.mul_smul,
    ←traceFreeDiagonalCompression_eq_inverse_mul_kernel hd v hG hT,
    traceFreeDiagonalSchurGram_inverse_mul_projector hd v hG hT,
    smul_sub,smul_smul,hc,smul_sub]
  module

theorem norm_traceFreeDiagonalCompression_centered_le (hd : d≠0)
    (v : Fin m→ Fin d→ℝ) (hG : IsUnit (offdiagGram v).det)
    (hT : IsUnit (traceFreeGram v).det) (γ : ℝ) (hγ : γ≠1) :
    ‖traceFreeDiagonalCompression v-γ • diagonalCoordinateProjector d‖≤
      |1-γ| * ‖traceFreeDiagonalSchurKernel v-(γ/(1-γ)) • diagonalCoordinateProjector d‖:=by
  rw [traceFreeDiagonalCompression_centered_resolvent hd v hG hT γ hγ,norm_smul,Real.norm_eq_abs]
  gcongr
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul_of_nonneg_right (traceFreeDiagonalSchurGram_inverse_norm_le_one v)
      (norm_nonneg _)).trans_eq (one_mul _))

theorem norm_traceFreeDiagonalCompression_centered_le_of_window (hd : d≠0)
    (v : Fin m→ Fin d→ℝ) {γ : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) :
    ‖traceFreeDiagonalCompression v-γ • diagonalCoordinateProjector d‖≤
      (1-γ)*‖traceFreeDiagonalSchurKernel v-(γ/(1-γ)) • diagonalCoordinateProjector d‖:=by
  have hγne : γ≠1:=by linarith
  simpa only [abs_of_nonneg (show 0≤1-γ by linarith)] using
    norm_traceFreeDiagonalCompression_centered_le hd v
      (isUnit_det_of_mp_window hγ hγ1 hG)
      (traceFreeGram_inverse_of_offdiag_window hd v hγ hγ1 hG).1 γ hγne
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `terminal_raw_budget` -/

section

/-! # Terminal graph decay at the unchanged original target budget

The source radius is supplied by its proved horizontal moment. The long
terminal polynomial pays all dimension losses, while the final graph-noise
scale retains the original target N, Dv and coefficient budget A.
-/

open Filter MeasureTheory Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse VerticalInverse HorizontalSourceMoments Quantitative ProperRecursion

/-- The original coefficient envelope already contains the source radius. -/
theorem horizontal_source_radius_le_raw_factor {q N Dv : ℕ} {A : ℝ}
    (hq : 1 ≤ q) (hA : 0 ≤ A) :
    1+4*A*4^Dv ≤ coefficientMomentFactor (rawCoefficientBudget N A) q (rawVertexBudget N Dv) := by
  let T := rawCoefficientBudget N A
  let V := rawVertexBudget N Dv
  have hT : 1 ≤ T := by
    dsimp only [T,rawCoefficientBudget]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  have hAT : A ≤ T := by
    dsimp only [T,rawCoefficientBudget]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  have hV : Dv+1 ≤ V := by dsimp only [V,rawVertexBudget];omega
  have hV1 : 1 ≤ V := by omega
  have hbase : 1 ≤ (3*T : ℝ) := by linarith
  have hTp : T ≤ T^3 := by simpa only [pow_one] using pow_le_pow_right₀ hT (show 1 ≤ 3 by decide)
  have h4 : (4 : ℝ) ≤ (3*T)^3 := by nlinarith
  have hcoef : 1+4*A ≤ (3*T)^3 := by nlinarith
  have hsource : (4 : ℝ)^Dv ≤ (3*T)^(3*Dv) := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) h4 Dv
    simpa only [←pow_mul] using hp
  have hroom : 3*(Dv+1) ≤ 3*V := Nat.mul_le_mul_left 3 hV
  have hpow : (3*T)^(3*(Dv+1)) ≤ (3*T)^(3*V) := pow_le_pow_right₀ hbase hroom
  have hcore : 1+4*A*4^Dv ≤ (3*T)^(3*V) := by
    calc
      _ ≤ (1+4*A)*4^Dv := by
        have hh : (1 : ℝ) ≤ 4^Dv := one_le_pow₀ (by norm_num)
        nlinarith
      _ ≤ (3*T)^3*(3*T)^(3*Dv) :=
        mul_le_mul hcoef hsource (by positivity) (by positivity)
      _ = (3*T)^(3*(Dv+1)) := by rw [←pow_add];congr 1;omega
      _ ≤ _ := hpow
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hVR : (1 : ℝ) ≤ V := by exact_mod_cast hV1
  have hqV : (1 : ℝ) ≤ (q : ℝ)*V := one_le_mul_of_one_le_of_one_le hqR hVR
  have hs : (1 : ℝ) ≤ ((q : ℝ)*V)^2 := one_le_pow₀ hqV
  apply hcore.trans
  change (3*T)^(3*V) ≤ (3*T)^(3*V)*((q : ℝ)*V)^2
  exact le_mul_of_one_le_right (by positivity) hs

theorem horizontal_source_terminal_radius_le_raw_noise {d q N Dv : ℕ} {A : ℝ}
    (hd : 1 ≤ d) (hq : 1 ≤ q) (hA : 0 ≤ A) :
    (1+4*A*4^Dv)/(d : ℝ)^2 ≤ (d : ℝ)^(-1/2 : ℝ)*
      coefficientMomentFactor (rawCoefficientBudget N A) q (rawVertexBudget N Dv) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 1/(d : ℝ)^2 ≤ (d : ℝ)^(-1/2 : ℝ) := by
    have hh := Real.rpow_le_rpow_of_exponent_le hdR (show (-2 : ℝ) ≤ -1/2 by norm_num)
    simpa only [Real.rpow_neg (Nat.cast_nonneg d),Real.rpow_two,one_div] using hh
  calc
    _=(1+4*A*4^Dv)*(1/(d : ℝ)^2) := by ring
    _ ≤ (1+4*A*4^Dv)*(d : ℝ)^(-1/2 : ℝ) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_right (horizontal_source_radius_le_raw_factor hq hA)
      (Real.rpow_nonneg (Nat.cast_nonneg d) _)).trans_eq (mul_comm _ _)

end EllipsoidFitting.Graph.CompressedLiftGram

end
