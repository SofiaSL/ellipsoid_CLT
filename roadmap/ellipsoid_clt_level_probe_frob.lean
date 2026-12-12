import roadmap.ellipsoid_clt_level_velocity

/-!
# Nuclear norm estimates for the mixed trace expansion

A direction close in Frobenius norm to a capped direction does not
inherit the operator norm cap. We keep two Frobenius norms in the
trace estimates throughout the power series. This gives fourth order
control in the distance between directions for terms of degree at
least four, as needed for the uncapped sections.
-/

noncomputable section
open Matrix Real
open scoped Matrix
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow RowVariation

variable {d : ℕ}

/-! ## Hilbert–Schmidt inequalities -/

section
open scoped Matrix.Norms.Frobenius

def hs (A : CMat d) : ℝ := ‖A‖

theorem hs_pos (A : CMat d) : 0 ≤ hs A := norm_nonneg _

theorem hs_smul (z : ℂ) (A : CMat d) : hs (z • A) = ‖z‖ * hs A :=
  norm_smul _ _

theorem hs_add (A B : CMat d) : hs (A+B) ≤ hs A + hs B := norm_add_le _ _

theorem hs_star (A : CMat d) : hs Aᴴ = hs A := frobenius_norm_conjTranspose A

theorem hs_formula (A : CMat d) : hs A = √(∑ i, ∑ j, ‖A i j‖^2) := by
  simp only [hs,frobenius_norm_def,Real.sqrt_eq_rpow,Real.rpow_two]

theorem hs_sq (A : CMat d) : hs A ^ 2 = ∑ i, ∑ j, ‖A i j‖^2 := by
  rw [hs_formula,sq_sqrt (by positivity)]

theorem hs_one : hs (1 : CMat d) = √d := by
  simp [hs_formula,Matrix.one_apply,apply_ite (norm ·),ite_pow]

theorem hs_ofReal (A : Mat d) :
    hs (Complex.ofRealHom.mapMatrix A) = ‖ofMat A‖ := by
  apply (sq_eq_sq₀ (hs_pos _) (norm_nonneg _)).mp
  rw [hs_sq,norm_sq_ofMat,frobInner_eq_sum]
  simp [Real.norm_eq_abs,← sq]

theorem hs_trace_mul (A B : CMat d) : ‖(A*B).trace‖ ≤ hs A * hs B := by
  rw [hs_formula,hs_formula,Finset.sum_comm (f := fun i j => ‖B i j‖^2)]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  have h := Real.sum_mul_le_sqrt_mul_sqrt
    ((Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ : Finset (Fin d)))
    (fun ij => ‖A ij.1 ij.2‖) (fun ij => ‖B ij.2 ij.1‖)
  simp only [Finset.sum_product] at h
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) h)
  simpa only [norm_mul] using norm_sum_le Finset.univ (fun j => A i j * B j i)

theorem hs_trace (A : CMat d) : ‖A.trace‖ ≤ hs A * √d := by
  simpa only [Matrix.mul_one,hs_one] using hs_trace_mul A 1

end

open scoped Matrix.Norms.L2Operator

theorem hs_left (A B : CMat d) : hs (A*B) ≤ ‖A‖ * hs B := by
  apply (sq_le_sq₀ (hs_pos _) (mul_nonneg (norm_nonneg _) (hs_pos _))).mp
  rw [mul_pow,hs_sq,hs_sq,Finset.sum_comm,Finset.sum_comm (f := fun i j => ‖B i j‖^2),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A
    ((EuclideanSpace.equiv _ ℂ).symm (fun i => B i j))) 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at h
  exact h

theorem hs_right (A B : CMat d) : hs (A*B) ≤ hs A * ‖B‖ := by
  rw [← hs_star,conjTranspose_mul,mul_comm (hs A)]
  simpa only [hs_star,l2_opNorm_conjTranspose] using hs_left Bᴴ Aᴴ

/-! ## A second variation in a trace pairing -/

structure Mixed (X Y : CMat d) (M b r : ℝ) : Prop where
  scale : 0 ≤ M
  middle : 0 ≤ b
  order : b ≤ r
  base : ‖X‖ ≤ M*b
  total : ‖X+Y‖ ≤ M*r
  size : hs Y ≤ M
  sandwich : ∀ Z : CMat d, hs (Y*Z*(X+Y)) ≤ M^2*b*‖Z‖

open private RowVariation.variation RowVariation.trace_variation RowVariation.majorant_sum
  from roadmap.ellipsoid_clt_row_mixed_tail

namespace Mixed

variable {X Y : CMat d} {M b r : ℝ} (h : Mixed X Y M b r)
include h

theorem radius : 0 ≤ r := h.middle.trans h.order

private theorem diff_two : hs ((X+Y)^2-X^2) ≤ 2*M^2*b := by
  have hm := h.scale
  have hb := h.middle
  have ho : ‖(1:CMat d)‖ ≤ 1 := by
    rw [show (1:CMat d) = Matrix.diagonal (fun _ => (1:ℂ)) from rfl, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => norm_one.le
  have hy := h.sandwich 1
  rw [Matrix.mul_one] at hy
  rw [show (X+Y)^2-X^2 = X*Y+Y*(X+Y) by noncomm_ring]
  exact (hs_add _ _).trans ((add_le_add ((hs_left _ _).trans
    (mul_le_mul h.base h.size (hs_pos _) (by positivity)))
    (hy.trans (mul_le_of_le_one_right (by positivity) ho))).trans_eq (by ring))

theorem diff (n : ℕ) : hs ((X+Y)^(n+2)-X^(n+2)) ≤ ((n:ℝ)+2)*M^2*b*(M*r)^n := by
  have hm := h.scale
  have hb := h.middle
  have hr := h.radius
  induction n with
  | zero => simpa using h.diff_two
  | succ n ih =>
    have he : (X+Y)^(n+2+1)-X^(n+2+1) =
        (X+Y)*((X+Y)^(n+2)-X^(n+2)) + Y*X^(n+2) := by
      rw [pow_succ',pow_succ' X (n+2),Matrix.mul_sub,Matrix.add_mul X Y (X^_),Matrix.add_mul]
      abel
    have hx : ‖X^(n+2)‖ ≤ M*b*(M*r)^(n+1) := by
      refine (norm_pow_le' X (by omega)).trans ?_
      rw [pow_succ']
      exact mul_le_mul h.base (pow_le_pow_left₀ (norm_nonneg _) (h.base.trans
        (mul_le_mul_of_nonneg_left h.order hm)) _) (by positivity) (by positivity)
    rw [show n+1+2 = n+2+1 by omega,he]
    refine (hs_add _ _).trans ((add_le_add ((hs_left _ _).trans
      (mul_le_mul h.total ih (hs_pos _) (by positivity)))
      ((hs_right _ _).trans (mul_le_mul h.size hx (norm_nonneg _) hm))).trans_eq ?_)
    push_cast
    ring

private def residual (X Y : CMat d) (n : ℕ) :=
  (X+Y)^(n+2) - X^(n+2) - RowVariation.variation X Y (n+2)

omit h in
private theorem residual_succ (n : ℕ) (Z : CMat d) :
    (residual X Y (n+1) * Z).trace =
      (residual X Y n * (X*Z)).trace + (((X+Y)^(n+2)-X^(n+2))*(Y*Z)).trace := by
  have he : residual X Y (n+1) = residual X Y n * X + ((X+Y)^(n+2)-X^(n+2))*Y := by
    unfold residual
    rw [show n+1+2 = n+2+1 by omega,RowVariation.variation,pow_succ _ (n+2),pow_succ X (n+2),Matrix.mul_add,
      Matrix.sub_mul,Matrix.sub_mul,Matrix.sub_mul]
    generalize RowVariation.variation X Y (n+2) = v
    generalize (X+Y)^(n+2) = A
    generalize X^(n+2) = B
    abel
  rw [he,Matrix.add_mul,trace_add,Matrix.mul_assoc,Matrix.mul_assoc]

private theorem residual_zero (Z : CMat d) : ‖(residual X Y 0*Z).trace‖ ≤ M^2*‖Z‖ := by
  have he : residual X Y 0 = Y*Y := by
    simp only [residual,RowVariation.variation,pow_zero,Matrix.zero_mul,Matrix.one_mul,zero_add]
    noncomm_ring
  have hm := h.scale
  rw [he,Matrix.mul_assoc]
  exact (hs_trace_mul _ _).trans ((mul_le_mul h.size
    ((hs_right _ _).trans (mul_le_mul_of_nonneg_right h.size (norm_nonneg _)))
    (hs_pos _) hm).trans_eq (by ring))

private theorem residual_one (Z : CMat d) : ‖(residual X Y 1*Z).trace‖ ≤ 3*M^3*b*‖Z‖ := by
  have hm := h.scale
  have hb := h.middle
  rw [residual_succ 0]
  refine (norm_add_le _ _).trans ((add_le_add ((h.residual_zero _).trans
    (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right h.base (norm_nonneg _))) (sq_nonneg _)))
    ((hs_trace_mul _ _).trans (mul_le_mul h.diff_two ((hs_right _ _).trans
      (mul_le_mul_of_nonneg_right h.size (norm_nonneg _))) (hs_pos _) (by positivity)))).trans_eq ?_)
  ring

private theorem increment (n : ℕ) (Z : CMat d) :
    ‖(((X+Y)^(n+3)-X^(n+3))*(Y*Z)).trace‖ ≤ ((n:ℝ)+3)*M^4*b^2*(M*r)^n*‖Z‖ := by
  have hm := h.scale
  have hb := h.middle
  have hr := h.radius
  have he : (X+Y)^(n+3)-X^(n+3) =
      (X+Y)*((X+Y)^(n+2)-X^(n+2)) + Y*X^(n+2) := by
    rw [pow_succ',pow_succ' X (n+2),Matrix.mul_sub,Matrix.add_mul X Y (X^_),Matrix.add_mul]
    abel
  have hx : ‖X^(n+2)‖ ≤ (M*r)^n*(M*b)^2 := by
    refine (norm_pow_le' X (by omega)).trans ?_
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h.base.trans
      (mul_le_mul_of_nonneg_left h.order hm)) _) (pow_le_pow_left₀ (norm_nonneg _) h.base _)
      (sq_nonneg _) (by positivity)
  rw [he,Matrix.add_mul,trace_add,Matrix.mul_assoc (X+Y),trace_mul_comm (X+Y),
    Matrix.mul_assoc]
  refine (norm_add_le _ _).trans ((add_le_add ((hs_trace_mul _ _).trans
    (mul_le_mul (h.diff n) (h.sandwich Z) (hs_pos _) (by positivity)))
    ((hs_trace_mul _ _).trans (mul_le_mul ((hs_right _ _).trans
      (mul_le_mul h.size hx (norm_nonneg _) hm)) ((hs_right _ _).trans
        (mul_le_mul_of_nonneg_right h.size (norm_nonneg _))) (hs_pos _) (by positivity)))).trans_eq ?_)
  ring

private theorem residual_bound (n : ℕ) (Z : CMat d) :
    ‖(residual X Y (n+2)*Z).trace‖ ≤ ((n:ℝ)+4)*((n:ℝ)+3)*M^4*b^2*(M*r)^n*‖Z‖ := by
  have hm := h.scale
  have hb := h.middle
  have hr := h.radius
  induction n generalizing Z with
  | zero =>
    rw [residual_succ 1]
    refine (norm_add_le _ _).trans ((add_le_add ((h.residual_one _).trans
      (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right h.base (norm_nonneg _))) (by positivity)))
        (h.increment 0 Z)).trans ?_)
    push_cast
    linarith only [show 0 ≤ M^4*b^2*‖Z‖ by positivity]
  | succ n ih =>
    rw [show n+1+2 = n+2+1 by omega,residual_succ (n+2)]
    refine (norm_add_le _ _).trans ((add_le_add ((ih _).trans
      (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (h.base.trans
          (mul_le_mul_of_nonneg_left h.order hm)) (norm_nonneg _))) (by positivity)))
        (h.increment (n+1) Z)).trans ?_)
    push_cast
    rw [pow_succ _ n]
    linarith only [show 0 ≤ ((n:ℝ)+4)*M^4*b^2*(M*r)^n*(M*r)*‖Z‖ by positivity]


omit h in
private theorem mixed_aux (n : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ Z : CMat d, ‖(residual X Y n*Z).trace‖ ≤ c*‖Z‖) :
    ‖traceTerm (X+Y) (n+1) - traceTerm X (n+1) - (Y*X^(n+1)).trace‖ * ((n:ℝ)+2) ≤ c := by
  have hn : (↑(n+1:ℕ):ℂ) + 1 ≠ 0 := by exact_mod_cast (show n+1+1 ≠ 0 by omega)
  have hf : traceTerm (X+Y) (n+1) - traceTerm X (n+1) - (Y*X^(n+1)).trace =
      (residual X Y n).trace / (↑(n+1:ℕ)+1:ℂ) := by
    rw [residual,trace_sub,trace_sub,RowVariation.trace_variation _ _ (n+1),traceTerm,traceTerm,
      ← sub_div,sub_div,sub_div,mul_div_cancel_left₀ _ hn,sub_div]
  have ho : ‖(1:CMat d)‖ ≤ 1 := by
    rw [show (1:CMat d) = Matrix.diagonal (fun _ => (1:ℂ)) from rfl, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => norm_one.le
  rw [hf,norm_div,← Nat.cast_add_one,Complex.norm_natCast]
  push_cast
  rw [show (n:ℝ)+1+1 = n+2 by ring,div_mul_cancel₀ _ (by positivity)]
  simpa only [Matrix.mul_one] using (he 1).trans (mul_le_of_le_one_right hc ho)

theorem second : ‖traceTerm (X+Y) 1 - traceTerm X 1 - (Y*X^1).trace‖ ≤ M^2 := by
  have ht := mixed_aux 0 (sq_nonneg _) h.residual_zero
  norm_num only [Nat.cast_zero,zero_add] at ht
  linarith [sq_nonneg M]

theorem third : ‖traceTerm (X+Y) 2 - traceTerm X 2 - (Y*X^2).trace‖ ≤ M^3*b := by
  have hm := h.scale
  have hb := h.middle
  have ht := mixed_aux 1 (by positivity) h.residual_one
  norm_num only [Nat.cast_one,show (1:ℕ)+1 = 2 by norm_num] at ht
  linarith

theorem higher (n : ℕ) :
    ‖traceTerm (X+Y) (n+3) - traceTerm X (n+3) - (Y*X^(n+3)).trace‖ ≤
      ((n:ℝ)+3)*M^4*b^2*(M*r)^n := by
  have hm := h.scale
  have hb := h.middle
  have hr := h.radius
  have ht := mixed_aux (n+2) (by positivity) (h.residual_bound n)
  push_cast at ht
  exact (mul_le_mul_iff_left₀ (show 0 < (n:ℝ)+2+2 by positivity)).mp (ht.trans_eq (by ring))

theorem tail (hr : M*r ≤ 1/2) :
    ‖traceTail (X+Y) 4 - traceTail X 4 - linearTail X Y‖ ≤ 10 * (M^5*b^2*r) := by
  have hm := h.scale
  have hb := h.middle
  have hr' := h.radius
  have hx : ‖X‖ < 1 := (h.base.trans (mul_le_mul_of_nonneg_left h.order hm)).trans_lt
    (by linarith)
  have hz : ‖X+Y‖ < 1 := h.total.trans_lt (by linarith)
  have ha := ((traceTail_hasSum hz 4).sub (traceTail_hasSum hx 4)).sub (linearTail_hasSum hx Y)
  refine ha.norm_le_of_bounded (RowVariation.majorant_sum _) fun n => ?_
  refine (h.higher (n+1)).trans ?_
  rw [pow_succ]
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ M*r) hr n) (by positivity))
  exact le_of_eq (by ring)

end Mixed
end EllipsoidFitting.CriticalCLT.Level.Free
