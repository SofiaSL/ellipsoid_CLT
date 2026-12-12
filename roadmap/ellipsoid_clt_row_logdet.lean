import roadmap.ellipsoid_clt_row_scalar

/-!
# Trace expansion of the Gaussian determinant

Differentiate along the straight line from the identity to a complex
precision matrix. The derivative of the determinant is a resolvent trace,
which can be integrated term by term. A continuous choice of square root
on that line then gives the logarithm of the Gaussian integral.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT
namespace RowVariation

abbrev CMat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
variable {d : ℕ}

/-! ## The derivative along an affine matrix path -/

open Polynomial in
private theorem det_poly (M : CMat d) (z : ℂ) :
    eval z (det (1 + (X:ℂ[X]) • M.map C)) = det (1 + z • M) := by
  change evalRingHom z _ = _
  rw [RingHom.map_det,map_add,map_one,RingHom.mapMatrix_apply]
  congr 2
  ext i j
  simp [smul_eq_mul]
  exact mul_comm _ _

private theorem det_zero_deriv (M : CMat d) :
    HasDerivAt (fun t : ℝ => det (1 + (t:ℂ) • M)) M.trace 0 := by
  have h := (det (1 + (Polynomial.X:Polynomial ℂ) • M.map Polynomial.C)).hasDerivAt 0
  rw [Matrix.derivative_det_one_add_X_smul] at h
  simp_rw [det_poly] at h
  exact HasDerivAt.comp_ofReal (z := 0) (by simpa only [Complex.ofReal_zero] using h)

private def resolventTerm (M : CMat d) (t : ℝ) :=
  (∑' n : ℕ, ((t:ℂ) • M)^n) * M

private theorem det_deriv (M : CMat d) (t : ℝ) (ht : ‖(t:ℂ) • M‖ < 1) :
    HasDerivAt (fun y : ℝ => det (1 - (y:ℂ) • M))
      (det (1 - (t:ℂ) • M) * (-(resolventTerm M t).trace)) t := by
  let U := 1 - (t:ℂ) • M
  let V := resolventTerm M t
  have he : U * V = M := by
    unfold V resolventTerm U
    rw [← Matrix.mul_assoc,mul_neg_geom_series _ ht,Matrix.one_mul]
  have he' (y : ℝ) : U * (1 + ((y-t:ℝ):ℂ) • (-V)) = 1 - (y:ℂ) • M := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, mul_neg, he,
      Complex.ofReal_sub, smul_neg, sub_smul]
    unfold U
    abel
  have h0 := det_zero_deriv (-V)
  rw [← sub_self t] at h0
  have h := h0.scomp (h := fun y : ℝ => y-t) t ((hasDerivAt_id' t).sub_const t)
  simpa only [Function.comp_def,← det_mul,he',one_smul,trace_neg] using h.const_mul U.det

/-! ## The matrix logarithm under the trace -/

theorem norm_trace_le (M : CMat d) : ‖M.trace‖ ≤ (d:ℝ)*‖M‖ := by
  have h (i : Fin d) : ‖M i i‖ ≤ ‖M‖ := by
    let x := (EuclideanSpace.single i (1:ℂ))
    have hu := (PiLp.norm_apply_le _ i).trans (Matrix.l2_opNorm_mulVec M x)
    simpa [x,Matrix.mulVec_single] using hu
  unfold Matrix.trace
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp))

/-- The sign convention gives the negative logarithm of the determinant
of the precision matrix 1 - t M, with the branch fixed at t = 0. -/
def traceSeries (M : CMat d) (t : ℝ) : ℂ :=
  ∑' n : ℕ, (t:ℂ)^(n+1)*(M^(n+1)).trace / (n+1:ℂ)

private theorem norm_small (M : CMat d) (hM : ‖M‖ < 1/2) {t : ℝ} (ht : t ∈ Ioo (-2) 2) :
    ‖(t:ℂ) • M‖ < 1 := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  have h : |t| < 2 := abs_lt.mpr ht
  nlinarith [norm_nonneg M]

private theorem trace_deriv (M : CMat d) (hM : ‖M‖ < 1/2) {t : ℝ} (ht : t ∈ Ioo (-2) 2) :
    HasDerivAt (traceSeries M) (resolventTerm M t).trace t := by
  let f := fun (n : ℕ) (y : ℝ) => (y:ℂ)^(n+1)*(M^(n+1)).trace / (n+1:ℂ)
  let g := fun (n : ℕ) (y : ℝ) => (y:ℂ)^n*(M^(n+1)).trace
  have hg (n : ℕ) (y : ℝ) (_ : y ∈ Ioo (-2) 2) : HasDerivAt (f n) (g n y) y := by
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
    have h := (((hasDerivAt_id' (y:ℂ)).pow (n+1)).mul_const (M^(n+1)).trace).div_const (n+1:ℂ)
    unfold f g
    convert h.comp_ofReal using 1
    push_cast
    field_simp
  have hb (n : ℕ) (y : ℝ) (hy : y ∈ Ioo (-2) 2) :
      ‖g n y‖ ≤ ((d:ℝ)*‖M‖)*(2*‖M‖)^n := by
    rw [show g n y = _ from rfl, norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg y) (abs_lt.mpr hy).le _)
      ((norm_trace_le _).trans (mul_le_mul_of_nonneg_left (norm_pow_le' M (by omega))
        (by positivity))) (by positivity) (by positivity)).trans_eq ?_
    ring
  have hu : Summable (fun n : ℕ => ((d:ℝ)*‖M‖)*(2*‖M‖)^n) :=
    (summable_geometric_of_lt_one (by positivity) (by linarith : 2*‖M‖ < 1)).mul_left _
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hb
    (by norm_num : (0:ℝ) ∈ Ioo (-2) 2) (by simp [f]) ht
  have he : (∑' n, g n t) = (resolventTerm M t).trace := by
    have ha := ((summable_geometric_of_norm_lt_one
      (norm_small M hM ht)).hasSum.mul_right M).matrix_trace.tsum_eq
    simpa only [smul_pow,Matrix.smul_mul,← pow_succ,trace_smul,smul_eq_mul,g,resolventTerm]
      using ha
  rw [he] at h
  exact h

theorem traceSeries_exp_det (M : CMat d) (hM : ‖M‖ < 1/2) {t : ℝ} (ht : t ∈ Ioo (-2) 2) :
    Complex.exp (traceSeries M t) * (1 - (t:ℂ) • M).det = 1 := by
  let F := fun y : ℝ => Complex.exp (traceSeries M y) * (1 - (y:ℂ) • M).det
  have h (y : ℝ) (hy : y ∈ Ioo (-2) 2) : HasDerivAt F 0 y := by
    let g := (trace_deriv M hM hy).cexp.mul (det_deriv M y (norm_small M hM hy))
    convert g using 1
    ring
  have he := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (show DifferentiableOn ℝ F (Ioo (-2) 2) from fun y hy =>
      (h y hy).differentiableAt.differentiableWithinAt) (fun y hy => (h y hy).deriv)
    ht (by norm_num : (0:ℝ) ∈ Ioo (-2) 2)
  simpa [F,show traceSeries M 0 = 0 by simp [traceSeries]] using he

/-! ## Selecting the square root by continuity -/

private def path (A : Mat d) (t : ℝ) := (1-t) • (1:Mat d) + t • A

private theorem path_pos {A : Mat d} (hA : A.PosDef) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (path A t).PosDef := by
  rcases ht.1.eq_or_lt with h|h
  · simpa [path,← h] using (Matrix.PosDef.one (n := Fin d) (R := ℝ))
  rcases ht.2.eq_or_lt with h'|h'
  · simpa [path,h'] using hA
  exact (Matrix.PosDef.one.smul (sub_pos.mpr h')).add (hA.smul h)

private theorem path_precision (A B : Mat d) (t : ℝ) :
    precision (path A t) (t • B) = 1 - (t:ℂ) • (1 - precision A B) := by
  ext i j
  simp only [precision,path,map_add,RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    show ∀ x : ℝ, Complex.ofRealHom x = x from fun _ => rfl,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  simp only [Matrix.one_apply,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]
  ring

private theorem path_bound (A B : Mat d) {t : ℝ} (ht : t ∈ Icc 0 1) (g : Fin d → ℝ) :
    ‖quadExp (path A t) (t • B) g‖ ≤ 1 + ‖quadExp A 0 g‖ := by
  have hb (x : ℝ) : Real.exp (t*x) ≤ 1 + Real.exp x := by
    rcases le_total 0 x with h|h
    · exact (Real.exp_le_exp.mpr (mul_le_of_le_one_left h ht.2)).trans
        (le_add_of_nonneg_left zero_le_one)
    exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1 h)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  simp [quadExp,Complex.norm_exp,path,add_mulVec,smul_mulVec,dotProduct_add,
    dotProduct_smul,smul_eq_mul]
  convert hb ((g ⬝ᵥ g - g ⬝ᵥ A *ᵥ g)/2) using 2
  ring

private theorem path_continuous {A B : Mat d} (hA : A.PosDef) (hB : B.IsHermitian) :
    ContinuousOn (fun t : ℝ => gaussianTransform (path A t) (t • B)) (Icc 0 1) := by
  have hi := quadExp_integrable hA (show (0:Mat d).IsHermitian from Matrix.isHermitian_zero)
  refine continuousOn_of_dominated (F := fun t : ℝ => quadExp (path A t) (t • B))
    (fun t ht => (quadExp_integrable (path_pos hA ht)
      (hB.smul (IsSelfAdjoint.all _))).aestronglyMeasurable)
    (fun t ht => .of_forall (path_bound A B ht)) ((integrable_const (1:ℝ)).fun_add hi.norm)
    (.of_forall fun g => ?_)
  unfold quadExp path dotProduct mulVec
  fun_prop

/-- The convergent trace expansion of the exact Gaussian transform, with
the sign of the square root fixed by continuation from the identity.
Paper: Successive sections, Section 3, logarithmic determinant in (6). -/
theorem gaussianTransform_traceSeries {A B : Mat d} (hA : A.PosDef) (hB : B.IsHermitian)
    (h : ‖1 - precision A B‖ < 1/2) :
    gaussianTransform A B = Complex.exp (traceSeries (1 - precision A B) 1 / 2) := by
  let M := 1 - precision A B
  let f := fun t : ℝ => gaussianTransform (path A t) (t • B)
  let g := fun t : ℝ => Complex.exp (traceSeries M t / 2)
  have hi {t : ℝ} (ht : t ∈ Icc 0 1) : t ∈ Ioo (-2) 2 :=
    ⟨(by norm_num : (-2:ℝ) < 0).trans_le ht.1, ht.2.trans_lt (by norm_num)⟩
  have hc : ContinuousOn (traceSeries M) (Icc 0 1) :=
    fun t ht => (trace_deriv M h (hi ht)).continuousAt.continuousWithinAt
  have hg : ContinuousOn g (Icc 0 1) := by unfold g; fun_prop
  have hs : Set.EqOn (f^2) (g^2) (Icc 0 1) := by
    intro t ht
    have hd := traceSeries_exp_det M h (hi ht)
    have hn : det (1 - (t:ℂ) • M) ≠ 0 := by intro e; rw [e,mul_zero] at hd; exact zero_ne_one hd
    apply mul_right_cancel₀ hn
    have he := gaussianTransform_sq_det (path_pos hA ht)
      (hB.smul (IsSelfAdjoint.all t))
    rw [path_precision] at he
    rw [Pi.pow_apply,Pi.pow_apply, show g t ^ 2 = Complex.exp (traceSeries M t) by
      unfold g; rw [sq,← Complex.exp_add,add_halves]]
    exact he.trans hd.symm
  have hz : f 0 = g 0 := by
    simp [f,g,path,traceSeries,gaussianTransform,quadExp]
  have he := isPreconnected_Icc.eq_of_sq_eq (path_continuous hA hB) hg hs
    (fun _ => Complex.exp_ne_zero _) (left_mem_Icc.mpr zero_le_one) hz
    (right_mem_Icc.mpr zero_le_one)
  simpa [path,g,M] using he

/-! ## Truncating the trace series -/

def traceTerm (M : CMat d) (n : ℕ) := (M^(n+1)).trace / (n+1:ℂ)
def tracePartial (M : CMat d) (k : ℕ) := ∑ n ∈ Finset.range k, traceTerm M n
def traceTail (M : CMat d) (k : ℕ) := traceSeries M 1 - tracePartial M k

theorem traceTerm_bound (M : CMat d) (n : ℕ) :
    ‖traceTerm M n‖ ≤ (d:ℝ) * ‖M‖^(n+1) := by
  rw [traceTerm,norm_div,show ‖(n:ℂ)+1‖ = (n:ℝ)+1 by
    rw [← Nat.cast_add_one,Complex.norm_natCast,Nat.cast_add_one]]
  apply (div_le_self (norm_nonneg _) (by simp)).trans
  exact (norm_trace_le _).trans (mul_le_mul_of_nonneg_left
    (norm_pow_le' _ (by omega)) (by positivity))

theorem traceTerm_summable {M : CMat d} (hM : ‖M‖ < 1) :
    Summable (traceTerm M) := by
  have hs := (summable_geometric_of_lt_one (norm_nonneg _) hM).mul_left ((d:ℝ)*‖M‖)
  exact hs.of_norm_bounded (fun n => (traceTerm_bound M n).trans_eq (by rw [pow_succ'];ring))

theorem traceTail_hasSum {M : CMat d} (hM : ‖M‖ < 1) (k : ℕ) :
    HasSum (fun i => traceTerm M (i+k)) (traceTail M k) := by
  have he : traceSeries M 1 = ∑' n, traceTerm M n := by simp [traceSeries, traceTerm]
  rw [traceTail,he,← (traceTerm_summable hM).sum_add_tsum_nat_add k,tracePartial,
    add_sub_cancel_left]
  exact ((summable_nat_add_iff k).mpr (traceTerm_summable hM)).hasSum

theorem traceTail_bound {M : CMat d} (hM : ‖M‖ < 1) (k : ℕ) :
    ‖traceTail M k‖ ≤ (d:ℝ)*‖M‖^(k+1) * (1-‖M‖)⁻¹ := by
  refine (traceTail_hasSum hM k).norm_le_of_bounded
    ((hasSum_geometric_of_lt_one (norm_nonneg _) hM).mul_left _) fun i => ?_
  exact (traceTerm_bound M _).trans_eq (by rw [Nat.add_assoc,pow_add]; ring)

/-- A branch-consistent logarithm on the central scalar interval. -/
theorem rowTilt_central (X G : Mat d) (hX : X.IsHermitian) (T : ℝ) (z : ℂ)
    (h : (realPrecision X G T z).PosDef) (R : ℝ)
    (hs : ∀ s ∈ Icc (-R) R, ‖1 - precision (realPrecision X G T z)
      (imagPrecision X z - (2*(rowScale d*T)*s) • (1:Mat d))‖ < 1/2) :
    let q := rowScale d * T
    let M := fun s : ℝ => 1 - precision (realPrecision X G T z)
      (imagPrecision X z - (2*q*s) • (1:Mat d))
    Complex.exp (tiltConstant X G T z) *
      (∫ s in Icc (-R) R, Complex.exp (-Complex.I * (q*radialCenter d*s:ℝ)) *
        gaussianTransform (realPrecision X G T z)
          (imagPrecision X z - (2*q*s) • (1:Mat d)) ∂gaussianReal 0 1) =
      ∫ s in Icc (-R) R, Complex.exp (tiltConstant X G T z +
        (-Complex.I * (q*radialCenter d*s:ℝ) + traceSeries (M s) 1 / 2)) ∂gaussianReal 0 1 := by
  intro q M
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun s hsr => ?_
  rw [gaussianTransform_traceSeries h (shifted_imaginary_hermitian hX z _) (hs s hsr),
    ← Complex.exp_add, ← Complex.exp_add]

end RowVariation
end EllipsoidFitting.CriticalCLT
