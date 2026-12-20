import Ellipsoid.CLT.score_residual

/-!
# Second moment of a single Gaussian drift

For each reference matrix, the squared norm of one drift is bounded by
a product of independent factors. Its expectation costs only one power
of the dimension because the quadratic form with matrix `S²` is centered.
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

/-! ## Uniform fourth moments -/

/-- Dimensionless bound in terms of the three centered quadratic forms
with matrices `S²`, `I`, and `S`. -/
private def packet (S : MatE d) (x : Point d) := 4*d^2*(slopeSq S x-1)^4 +
  16*((x ⬝ᵥ x-d)^4/(d:ℝ)^4) + 32*test S x ^ 4 + 300

private theorem packet_mean (hd : 0 < d) (h : Reference S) :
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
  have hid : (1 : Mat d).IsHermitian := isHermitian_one
  have hi : Integrable (fun x : Point d => (x ⬝ᵥ x - d)^4) (stdGaussianPi d) ∧
      (∫ x : Point d, (x ⬝ᵥ x - d)^4 ∂stdGaussianPi d) ≤ 60*(d:ℝ)^2 := by
    simpa [Matrix.one_apply] using And.intro
      (integrable_quadForm_centered_pow hid (j:=4) (by decide)) (quadForm_centered_fourth hid)
  have hb := (hi.1.div_const ((d:ℝ)^4)).const_mul 16
  have hc := (test_int h (j:=4) (by decide)).const_mul 32
  refine ⟨((ha.fun_add hb).fun_add hc).add (integrable_const _),?_⟩
  unfold packet
  rw [integral_add ((ha.fun_add hb).fun_add hc) (integrable_const _),integral_add (ha.fun_add hb) hc,
    integral_add ha hb,integral_const_mul,integral_const_mul,integral_div,integral_const_mul,
    integral_const,probReal_univ,one_smul]
  have h1 := mul_le_mul_of_nonneg_left hf (show 0 ≤ 4*(d:ℝ)^2 by positivity)
  have h2 : 4*(d:ℝ)^2*(60*(100/(d:ℝ))^2) = 2400000 := by field_simp; ring
  have h3 : (∫ x : Point d, (x ⬝ᵥ x - d)^4 ∂stdGaussianPi d)/(d:ℝ)^4 ≤ 60 := by
    rw [div_le_iff₀ (by positivity)]
    exact hi.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by exact_mod_cast hd) (by decide)) (by norm_num))
  linarith only [h1,h2,h3,test_fourth h]

/-! ## Factoring the auxiliary Gaussian coordinate -/

def weight (u : ℝ) := u^2+u^4

theorem weight_mean : Integrable weight (gaussianReal 0 1) ∧
    (∫ u, weight u ∂gaussianReal 0 1) = 4 := by
  have he (u : ℝ) : weight u = (u^2)^1 + (u^2)^2 := by unfold weight; ring
  simp_rw [show weight = _ from funext he]
  have hi := integrable_sq_pow_gaussian 1
  have hj := integrable_sq_pow_gaussian 2
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,integral_sq_pow_gaussian,integral_sq_pow_gaussian]
  norm_num [prod_range_succ]

abbrev noiseLaw (d : ℕ) := (gaussianReal 0 1).prod (stdGaussianPi d)

/-- The drift from a single row, including its auxiliary Gaussian coordinate. -/
def rowDrift (S : MatE d) (t : ℝ) (p : ℝ × Point d) :=
  shift t p.1 (slopeSq S p.2) • row p.2 + stretch t p.1 (test S p.2) • cross S p.2

/-- Write `A = d(1-q)²` and `W = 1 + z/d`. Apply Young's inequality to
`qW(1+v²)` and `AW²` to separate the three fourth moments. -/
private theorem moments_scalar {D : ℝ} (hd : 1 ≤ D) {q : ℝ} (hq : 0 ≤ q) (z v : ℝ) :
    2*((1-q)^2*(z+D)^2 + (1+v^2)*(4*q*z)) ≤
      D*(4*D^2*(q-1)^4 + 16*((z-D)^4/D^4) + 32*v^4 + 300) := by
  have hd' : 0 < D := by linarith
  let W := (z-D)/D + 2
  let A := D*(q-1)^2
  have hw : z+D = D*W := by unfold W; field_simp; ring
  have hq' : q^2 ≤ 2*A+2 := by
    unfold A
    nlinarith only [sq_nonneg (q-2),le_mul_of_one_le_left (sq_nonneg (q-1)) hd]
  have hw' : W^4 ≤ 8*(((z-D)/D)^4+16) := by
    have aux := Even.add_pow_le (a := (z-D)/D) (b := (2:ℝ)) (show Even 4 by decide)
    norm_num at aux
    exact aux
  have hb : 2*A*W^2 + 8*(1+v^2)*q*W ≤ 4*A^2 + 16*((z-D)/D)^4 + 32*v^4 + 300 := by
    nlinarith only [sq_nonneg (q*W-4*(1+v^2)),sq_nonneg (v^2-1),hw',
      mul_le_mul_of_nonneg_right hq' (sq_nonneg W),sq_nonneg (2*A-W^2),sq_nonneg (1-W^2)]
  refine le_trans (b := 2*((1-q)^2*(z+D)^2 + (1+v^2)*(4*q*(z+D)))) ?_ ?_
  · gcongr; linarith
  rw [hw,← div_pow]
  exact le_trans (by unfold A; apply le_of_eq; ring)
    ((mul_le_mul_of_nonneg_left hb hd'.le).trans_eq (by unfold A; ring))

theorem rank_inner (A : MatE d) (u v : Point d) :
    ⟪A,rank u v⟫ = u ⬝ᵥ (toMat A *ᵥ v) := by
  change ⟪A,ofMat (vecMulVec u v)⟫ = _
  rw [inner_ofMat,frobInner_eq_sum]
  simp only [mulVec,dotProduct,vecMulVec_apply,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private theorem rank_sq (a b : Point d) : ‖rank a b‖^2 = (a ⬝ᵥ a)*(b ⬝ᵥ b) := by
  rw [← real_inner_self_eq_norm_sq,rank_inner]
  change a ⬝ᵥ (toMat (ofMat (vecMulVec a b)) *ᵥ b) = _
  rw [toMat_ofMat,vecMulVec_mulVec,dotProduct_smul]
  rfl

private theorem add_sq (a b : MatE d) : ‖a+b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le

private theorem shift_sq (t u q : ℝ) : shift t u q ^2 ≤ weight u * (1-q)^2 := by
  rw [shift,div_pow,sq_sqrt (by norm_num),mul_pow,mul_pow]
  refine (div_le_self (by positivity) (by norm_num)).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact (mul_le_of_le_one_left (sq_nonneg _) (sin_sq_le_one t)).trans
    (le_add_of_nonneg_right (by positivity))

private theorem stretch_sq (t u v : ℝ) : stretch t u v ^2 ≤ weight u * (1+v^2) := by
  have h : (-cos t*u-sin t*v)^2 ≤ u^2+v^2 := by
    nlinarith only [sq_nonneg (sin t*u-cos t*v),congrArg (· * (u^2+v^2)) (sin_sq_add_cos_sq t)]
  unfold stretch weight
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg u),sq_nonneg u,
    show 0 ≤ u^4 * v^2 by positivity,show 0 ≤ u^4 by positivity,show 0 ≤ u^2*v^2 by positivity]

private theorem rowDrift_sq (hd : 0 < d) (S : MatE d) (t : ℝ) (p : ℝ × Point d) :
    ‖rowDrift S t p‖^2 ≤ weight p.1 * packet S p.2 * d := by
  obtain ⟨u,x⟩ := p
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hz := dot_self_nonneg x
  have hq : 0 ≤ slopeSq S x := dot_self_nonneg _
  have hw : 0 ≤ weight u := by unfold weight; positivity
  have hr : ‖row x‖ ≤ x ⬝ᵥ x + d := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact le_of_sq_le_sq (by rw [rank_sq,sq]) hz
    · rw [identity_norm]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ hd' (by decide)⟩
  have hc : ‖cross S x‖^2 ≤ 4*slopeSq S x*(x ⬝ᵥ x) := by
    refine (add_sq _ _).trans_eq ?_
    rw [rank_sq,rank_sq,slopeSq]
    ring
  refine (add_sq _ _).trans ?_
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (shift_sq _ _ _) (pow_le_pow_left₀ (norm_nonneg _) hr 2) (sq_nonneg _) (by positivity))
    (mul_le_mul (stretch_sq _ _ _) hc (sq_nonneg _) (by positivity))) zero_le_two).trans ?_
  have hb := mul_le_mul_of_nonneg_left (moments_scalar hd' hq (x ⬝ᵥ x) (test S x)) hw
  unfold packet
  linarith only [hb]

/-- The cancellation in the first summand of the residual saves a factor of `d`.
Paper: Corollary 6.7 (alternative interpolation estimate). -/
theorem rowDrift_moment (hd : 0 < d) (h : Reference S) (t : ℝ) :
    MemLp (rowDrift S t) 2 (noiseLaw d) ∧
    (∫ p, ‖rowDrift S t p‖^2 ∂noiseLaw d) ≤ 12000000*d := by
  have hf : Continuous (rowDrift S t) := by
    unfold rowDrift shift stretch row cross slopeSq test testRow dotProduct mulVec
    fun_prop
  have hi := (weight_mean.1.mul_prod (packet_mean hd h).1).mul_const (d:ℝ)
  have hj : Integrable (fun p => ‖rowDrift S t p‖^2) (noiseLaw d) := by
    refine hi.mono' (hf.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact rowDrift_sq hd S t p
  refine ⟨(memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hj,
    (integral_mono hj hi (rowDrift_sq hd S t)).trans ?_⟩
  rw [integral_mul_const,integral_prod_mul,weight_mean.2]
  exact mul_le_mul_of_nonneg_right (by linarith only [(packet_mean hd h).2]) (by positivity)

end EllipsoidFitting.CriticalCLT.Offset.Score
