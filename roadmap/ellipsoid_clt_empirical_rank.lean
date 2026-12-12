import roadmap.ellipsoid_clt_empirical_spectral

/-!
# Rank-one comparison

The imaginary part of a quadratic form controls the second resolvent
power. This gives a deterministic trace bound even when the coefficient
is negative, without assuming a lower bound on the update denominator.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
namespace EllipsoidFitting.CriticalCLT.Spectral.Green
open TighterWindow
variable {d : ℕ} {A B : Mat d} {z : ℂ}

theorem kernel_norm (hz : 0 < z.im) (a : ℝ) : ‖(z-(a:ℂ))⁻¹‖ ≤ 1/z.im := by
  have h := Complex.abs_im_le_norm (z - a)
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero,abs_of_pos hz] at h
  rw [norm_inv,one_div]
  exact inv_anti₀ hz h

theorem ward (hA : A.IsHermitian) (hz : 0 < z.im) (x : Fin d → ℝ) :
    ‖quad (col x) (resolve A z * resolve A z)‖ * z.im ≤
      -(quad (col x) (resolve A z)).im := by
  rw [resolve_spec hA hz,spec_mul,spec_quad,spec_quad,Complex.im_sum,← sum_neg_distrib]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hz.le).trans ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  generalize hA.eigenvalues i = a
  generalize ((eigU hA)ᵀ *ᵥ x) i = b
  rw [← Complex.ofReal_pow,Complex.im_mul_ofReal,Complex.inv_im,Complex.sub_im,
    Complex.ofReal_im,sub_zero,Complex.normSq_eq_norm_sq,norm_mul,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  exact le_of_eq (by ring)

theorem rank_mv (u v w : CVec d) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  funext i
  rw [vecMulVec_mulVec,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,mul_comm]; rfl

theorem rank_trace (D : CMat d) (u v : CVec d) :
    (D * vecMulVec u v).trace = v ⬝ᵥ (D *ᵥ u) := by
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]

theorem resolve_sub (hA : A.IsHermitian) (hB : B.IsHermitian) (hz : 0 < z.im) :
    resolve A z - resolve B z = resolve B z * embed (A-B) * resolve A z := by
  have he : embed (A-B) = pencil B z - pencil A z := by
    rw [map_sub,pencil,pencil]; abel
  rw [he,Matrix.mul_sub,Matrix.sub_mul,resolve_pencil hB hz,Matrix.one_mul,
    Matrix.mul_assoc,pencil_resolve hA hz,Matrix.mul_one]

theorem rank_equation (hA : A.IsHermitian) (hB : B.IsHermitian) (hz : 0 < z.im)
    {x : Fin d → ℝ} {c : ℝ} (he : A-B = c • vecMulVec x x) :
    let t := quad (col x) (resolve B z)
    let u := quad (col x) (resolve A z)
    (1-c*t)*u = t ∧ 1-(c:ℂ)*t ≠ 0 ∧
      ((resolve A z).trace - (resolve B z).trace)*(1-c*t) =
        (c:ℂ)*quad (col x) (resolve B z * resolve B z) := by
  let t := quad (col x) (resolve B z)
  let u := quad (col x) (resolve A z)
  have hs := resolve_sub hA hB hz
  rw [he,embed_smul,embed_rank,Matrix.mul_smul,Matrix.smul_mul] at hs
  have hv : resolve A z *ᵥ col x = resolve B z *ᵥ col x +
      (c:ℂ) • (u • (resolve B z *ᵥ col x)) := by
    have h := congrArg (fun M => M *ᵥ col x) hs
    rw [sub_mulVec,smul_mulVec,← mulVec_mulVec,← mulVec_mulVec,rank_mv,mulVec_smul] at h
    exact (sub_eq_iff_eq_add'.mp h)
  have h1 : u = t + c*(u*t) := by
    change col x ⬝ᵥ (resolve A z *ᵥ col x) = _
    rw [hv,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    rfl
  have h2 : (1-(c:ℂ)*t)*u = t := by linear_combination h1
  refine ⟨h2,?_,?_⟩
  · change 1-(c:ℂ)*t ≠ 0
    intro hn; rw [hn,zero_mul] at h2; rw [← h2,mul_zero,sub_zero] at hn; exact one_ne_zero hn
  · have hs' := congrArg Neg.neg (resolve_sub hB hA hz)
    rw [neg_sub,← neg_sub A B,map_neg,Matrix.mul_neg,Matrix.neg_mul,neg_neg,
      he,embed_smul,embed_rank,Matrix.mul_smul,Matrix.smul_mul] at hs'
    rw [← trace_sub,hs',trace_smul,smul_eq_mul,trace_mul_cycle,rank_trace,← mulVec_mulVec,
      hv,mulVec_add,mulVec_smul,mulVec_smul,dotProduct_add,
      dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    nth_rw 2 [quad]
    rw [← mulVec_mulVec]
    change (c:ℂ)*(_+_)*(1-c*t) = _
    generalize col x ⬝ᵥ (resolve B z *ᵥ (resolve B z *ᵥ col x)) = y
    linear_combination (c:ℂ)^2*y*h2

theorem rank_trace_distance (hA : A.IsHermitian) (hB : B.IsHermitian) (hz : 0 < z.im)
    {x : Fin d → ℝ} {c : ℝ} (he : A-B = c • vecMulVec x x) :
    ‖(resolve A z).trace - (resolve B z).trace‖ ≤ 1/z.im := by
  obtain ⟨_,hne,hq⟩ := rank_equation hA hB hz he
  rw [le_div_iff₀ hz]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hne)
  rw [mul_right_comm,← norm_mul,hq,norm_mul,mul_assoc,one_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (ward hB hz x) (abs_nonneg c)).trans ?_
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [Complex.sub_im,Complex.one_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,add_zero,zero_sub,abs_neg,abs_mul]
  exact mul_le_mul_of_nonneg_left (neg_le_abs _) (abs_nonneg _)

end EllipsoidFitting.CriticalCLT.Spectral.Green
