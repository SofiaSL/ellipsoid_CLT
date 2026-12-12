import roadmap.ellipsoid_clt_score_design

/-!
# Uniform moment control for one reference direction
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Function Real Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral
variable {d m : ℕ} {S : MatE d}

structure Reference (S : MatE d) : Prop where
  sym : (toMat S).IsHermitian
  unit : ‖S‖ = 1
  small : ‖toMat S‖ ≤ 10/√d

theorem Reference.norm_sum (h : Reference S) : ∑ i, ∑ j, toMat S i j ^ 2 = 1 := by
  simp only [sq]
  rw [← frobInner_eq_sum,← norm_sq_ofMat,ofMat_toMat,h.unit,one_pow]

theorem test_int (h : Reference S) {j : ℕ} (hj : j ≤ 4) :
    Integrable (fun x => test S x ^ j) (stdGaussianPi d) := by
  simp only [test,testRow,one_mul,div_pow]
  exact (integrable_quadForm_centered_pow h.sym hj).div_const _

theorem test_second (h : Reference S) : (∫ x, test S x ^2 ∂stdGaussianPi d) = 1 := by
  simp only [test,testRow,one_mul,div_pow]
  rw [integral_div,(quadForm_centered_moments h.sym).2,h.norm_sum,sq_sqrt (by norm_num)]
  norm_num

theorem test_fourth (h : Reference S) : (∫ x, test S x ^4 ∂stdGaussianPi d) ≤ 15 := by
  simp only [test,testRow,one_mul,div_pow]
  have hs : √(2:ℝ)^4 = 4 := by
    rw [show 4=2*2 by decide,pow_mul,sq_sqrt (by norm_num)]
    norm_num
  rw [integral_div,hs]
  have he := quadForm_centered_fourth h.sym
  rw [h.norm_sum] at he
  linarith only [he]

private theorem square_size (hd : 0 < d) (h : Reference S) :
    ∑ i, ∑ j, (toMat S ^2) i j ^2 ≤ 100/(d:ℝ) := by
  have hu (j : Fin d) : ∑ i, (toMat S ^ 2) i j ^ 2 ≤
      (10/√d)^2 * ∑ i, toMat S i j ^ 2 := by
    let z : V (Fin d) := WithLp.toLp 2 fun i => toMat S i j
    have hk := pow_le_pow_left₀ (norm_nonneg _) ((l2_opNorm_mulVec (toMat S) z).trans
      (mul_le_mul_of_nonneg_right h.small (norm_nonneg _))) 2
    rw [EuclideanSpace.real_norm_sq_eq,mul_pow,EuclideanSpace.real_norm_sq_eq] at hk
    rw [sq]
    exact hk
  rw [sum_comm]
  refine (sum_le_sum fun j _ => hu j).trans_eq ?_
  rw [← mul_sum,sum_comm,h.norm_sum,div_pow,sq_sqrt (by positivity),mul_one]
  norm_num

private theorem slope_center (h : Reference S) (x : Point d) :
    slopeSq S x - 1 = x ⬝ᵥ ((toMat S)^2 *ᵥ x) - ((toMat S)^2).trace := by
  have ht : (toMat S)ᵀ = toMat S := by rw [← conjTranspose_eq_transpose_of_trivial,h.sym.eq]
  have hu : ((toMat S)^2).trace = 1 := by
    have he := norm_sq_ofMat (toMat S)
    rw [ofMat_toMat,h.unit,one_pow] at he
    rw [sq,he]
    unfold frobInner
    rw [ht]
  rw [hu,sq,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,ht]
  rfl

theorem length_int (d : ℕ) :
    Integrable (fun x : Point d => (x ⬝ᵥ x - d)^2) (stdGaussianPi d) ∧
    (∫ x : Point d, (x ⬝ᵥ x - d)^2 ∂stdGaussianPi d) = 2*d := by
  have h : (1 : Mat d).IsHermitian := isHermitian_one
  simpa [Matrix.one_apply] using And.intro
    (integrable_quadForm_centered_pow h (j:=2) (by decide)) (quadForm_centered_moments h).2

def packet (S : MatE d) (x : Point d) := 4*d^2*(slopeSq S x-1)^4 +
  (x ⬝ᵥ x-d)^2/(d:ℝ)^2 + test S x ^ 4 + 20

private theorem packet_scalar {D : ℝ} (hd : 1 ≤ D) (q z v : ℝ) :
    (1-q)^2*(z+D) + 2*(v^2*q) ≤ 4*D^2*(q-1)^4 + (z-D)^2/D^2 + v^4 + 20 ∧
    2*q ≤ 4*D^2*(q-1)^4 + (z-D)^2/D^2 + v^4 + 20 := by
  have hd' : 0 < D := by linarith
  have h1 : (1-q)^2*(z+D) ≤ D^2*(q-1)^4 + (z-D)^2/D^2 + 4 := by
    have hh : D*(q-1)^2*((z-D)/D + 2) = (1-q)^2*(z+D) := by field_simp; ring
    rw [← hh,← div_pow]
    nlinarith only [sq_nonneg (D*(q-1)^2 - (z-D)/D - 2),sq_nonneg ((z-D)/D - 2)]
  have h2 : q^2 ≤ 2*D^2*(q-1)^4 + 4 := by
    have he : (q-1)^4 ≤ D^2*(q-1)^4 :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hd)
    nlinarith only [he,sq_nonneg ((q-1)^2-1),sq_nonneg (q-2)]
  constructor
  · nlinarith only [h1,h2,sq_nonneg (v^2-q),show 0 ≤ D^2*(q-1)^4 by positivity]
  · nlinarith only [h2,sq_nonneg (q-1),show 0 ≤ D^2*(q-1)^4 by positivity,
      show 0 ≤ (z-D)^2/D^2 by positivity,show 0 ≤ v^4 by positivity]

theorem allowance_le (hd : 0 < d) (S : MatE d) (u : ℝ) (x : Point d) :
    allowance S u x ≤ (u^2+u^4)*packet S x := by
  obtain ⟨h1,h2⟩ := packet_scalar (by exact_mod_cast hd : 1 ≤ (d:ℝ)) (slopeSq S x) (x ⬝ᵥ x) (test S x)
  unfold allowance packet
  linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg u),mul_le_mul_of_nonneg_left h2
    (show 0 ≤ u^4 by positivity)]

theorem packet_mean (hd : 0 < d) (h : Reference S) :
    Integrable (packet S) (stdGaussianPi d) ∧
    (∫ x, packet S x ∂stdGaussianPi d) ≤ 3000000 := by
  have he : Integrable (fun x => (slopeSq S x-1)^4) (stdGaussianPi d) := by
    simp_rw [slope_center h]
    exact integrable_quadForm_centered_pow (h.sym.pow 2) (by decide)
  have hf : (∫ x, (slopeSq S x-1)^4 ∂stdGaussianPi d) ≤ 60*(100/(d:ℝ))^2 := by
    simp_rw [slope_center h]
    exact (quadForm_centered_fourth (h.sym.pow 2)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (square_size hd h) 2)
        (by positivity))
  have ha := he.const_mul (4*(d:ℝ)^2)
  have hb := (length_int d).1.div_const ((d:ℝ)^2)
  have hc := test_int h (j:=4) (by decide)
  refine ⟨((ha.fun_add hb).fun_add hc).add (integrable_const _),?_⟩
  unfold packet
  rw [integral_add ((ha.fun_add hb).fun_add hc) (integrable_const _),integral_add (ha.fun_add hb) hc,
    integral_add ha hb,integral_const_mul,integral_div,(length_int d).2,
    integral_const,probReal_univ,one_smul]
  have h1 := mul_le_mul_of_nonneg_left hf (show 0 ≤ 4*(d:ℝ)^2 by positivity)
  have h2 : 4*(d:ℝ)^2*(60*(100/(d:ℝ))^2) = 2400000 := by field_simp; ring
  have h3 : 2*(d:ℝ)/(d:ℝ)^2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by exact_mod_cast hd) (by decide)) zero_le_two
  linarith only [h1,h2,h3,test_fourth h]

end EllipsoidFitting.CriticalCLT.Offset.Score
