import roadmap.ellipsoid_clt_score_residual
import roadmap.ellipsoid_clt_support_design

/-!
# Deterministic bound for the drift of the test

Pair the residual matrix with an arbitrary Frobenius direction. The
design bound controls one factor in Cauchy–Schwarz. This leaves only a
sum of individual low-degree row moments.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Function Real Matrix Finset
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral
variable {d m : ℕ} {B : ℝ} {z : Cloud d m}

private theorem rank_inner (A : MatE d) (u v : Point d) :
    ⟪A,rank u v⟫ = u ⬝ᵥ (toMat A *ᵥ v) := by
  change ⟪A,ofMat (vecMulVec u v)⟫ = _
  rw [inner_ofMat,frobInner_eq_sum]
  simp only [mulVec,dotProduct,vecMulVec_apply,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private theorem design_sq (h : ColBound z univ B) (M : MatE d) :
    ∑ i, ∑ j, (toMat M *ᵥ z i) j ^ 2 ≤ B*‖M‖^2 := by
  have he : ∑ j, toMat M j ⬝ᵥ toMat M j = ‖M‖^2 := by
    rw [← ofMat_toMat M, norm_sq_ofMat,toMat_ofMat,frobInner_eq_sum]; rfl
  rw [sum_comm,← he,mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp_rw [mulVec,dotProduct_comm _ (z _)]
  exact h _

private theorem rank_sum (hB : 0 ≤ B) (h : ColBound z univ B)
    (u : Cloud d m) (v : Fin m → ℝ) :
    ‖∑ i, v i • rank (u i) (z i)‖ ≤ B + ∑ i, v i^2 * (u i ⬝ᵥ u i) := by
  let M := ∑ i, v i • rank (u i) (z i)
  let U := ∑ i, v i^2 * (u i ⬝ᵥ u i)
  have hu : 0 ≤ U := sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (dot_self_nonneg _)
  have he : ‖M‖^2 = ∑ i, ∑ j, (v i * u i j) * (toMat M *ᵥ z i) j := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => arg -1; unfold M
    simp only [inner_sum,real_inner_smul_right,rank_inner,dotProduct,mul_sum,mul_assoc]
  have hs := sum_mul_sq_le_sq_mul_sq (univ ×ˢ univ)
    (fun p : Fin m × Fin d => v p.1 * u p.1 p.2) (fun p => (toMat M *ᵥ z p.1) p.2)
  simp only [sum_product,← he] at hs
  have he' : ∑ i, ∑ j, (v i * u i j)^2 = U := by
    simp only [U,dotProduct,mul_sum,mul_pow,← sq]
  rw [he'] at hs
  have ht := hs.trans (mul_le_mul_of_nonneg_left (design_sq h M) hu)
  by_cases hz : ‖M‖ = 0
  · change ‖M‖ ≤ B+U
    rw [hz]; positivity
  have hl := le_of_mul_le_mul_right (show ‖M‖^2*‖M‖^2 ≤ U*B*‖M‖^2 by
    linarith only [ht]) (show 0 < ‖M‖^2 by positivity)
  exact le_of_sq_le_sq (hl.trans (by nlinarith only [sq_nonneg (U-B),mul_nonneg hu hB]))
    (add_nonneg hB hu)

private theorem cross_sum (hB : 0 ≤ B) (h : ColBound z univ B)
    (S : MatE d) (v : Fin m → ℝ) :
    ‖∑ i, v i • cross S (z i)‖ ≤ 2*(B + ∑ i, v i^2 * slopeSq S (z i)) := by
  let u (i) := toMat S *ᵥ z i
  let M := ∑ i, v i • rank (u i) (z i)
  have he : ∑ i, v i • rank (z i) (u i) = ofMat (toMat M)ᵀ := by
    ext ⟨j,k⟩
    simp [M,toMat,ofMat,rank,vecMulVec,mul_comm]
  change ‖∑ i, v i • (rank (u i) (z i) + rank (z i) (u i))‖ ≤ _
  simp only [smul_add,sum_add_distrib,he]
  refine (norm_add_le _ _).trans ?_
  rw [transpose_norm,ofMat_toMat,two_mul]
  exact add_le_add (rank_sum hB h u v) (rank_sum hB h u v)

private theorem row_sum (hB : 0 ≤ B) (h : ColBound z univ B) (v : Fin m → ℝ) :
    ‖∑ i, v i • row (z i)‖ ≤ B + m + ∑ i, v i^2 * ((z i ⬝ᵥ z i)+d) := by
  have hh : ‖(∑ i, v i) • ofMat (1 : Mat d)‖ ≤ m + ∑ i, v i^2 * d := by
    rw [norm_smul,Real.norm_eq_abs,identity_norm]
    have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin m => (1:ℝ)) v
    simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hc
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs,sq_sqrt (by positivity),← sum_mul]
    exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg d)).trans
      (by nlinarith only [sq_nonneg ((m:ℝ)-(∑ i,v i^2)*d),show 0 ≤ (m:ℝ)*(∑ i,v i^2)*d by positivity])
  simp only [row,smul_sub,sum_sub_distrib,← sum_smul]
  exact (norm_sub_le _ _).trans ((add_le_add (rank_sum hB h z v) hh).trans_eq
    (by simp only [mul_add,sum_add_distrib]; ring))

private theorem shift_sq (t u q : ℝ) : shift t u q ^2 ≤ u^2 * (1-q)^2 := by
  rw [shift,div_pow,sq_sqrt (by norm_num),mul_pow,mul_pow,mul_assoc]
  refine div_le_self ?_ (by norm_num) |>.trans ?_
  · positivity
  · exact mul_le_of_le_one_left (by positivity)
      (by nlinarith only [sin_sq_add_cos_sq t,sq_nonneg (cos t)])

private theorem stretch_sq (t u v : ℝ) :
    stretch t u v ^2 ≤ u^4 + u^2 * v^2 := by
  have h1 : (-cos t * u)^2 ≤ u^2 := by
    rw [mul_pow,neg_sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [sin_sq_add_cos_sq t,sq_nonneg (sin t)])
  have h2 : (sin t * v)^2 ≤ v^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [sin_sq_add_cos_sq t,sq_nonneg (cos t)])
  have h3 : (-cos t * u - sin t * v)^2 ≤ 4*(u^2+v^2) := by
    nlinarith only [h1,h2,sq_nonneg (-cos t*u + sin t*v),sq_nonneg u,sq_nonneg v]
  unfold stretch
  linarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg u)]

def allowance (S : MatE d) (u : ℝ) (v : Point d) :=
  u^2*((1-slopeSq S v)^2*((v ⬝ᵥ v)+d)) +
    2*(u^4*slopeSq S v + u^2*(test S v^2*slopeSq S v))

theorem drift_bound (hB : 0 ≤ B) (h : ColBound z univ B)
    (S : MatE d) (t : ℝ) (u : Fin m → ℝ) :
    ‖drift S t u z‖ ≤ 3*B + m + ∑ i, allowance S (u i) (z i) := by
  unfold drift
  refine (norm_add_le _ _).trans ((add_le_add (row_sum hB h _) (cross_sum hB h S _)).trans ?_)
  simp only [allowance,mul_add,sum_add_distrib,← mul_sum]
  have h1 (i : Fin m) : shift t (u i) (slopeSq S (z i)) ^ 2 * ((z i ⬝ᵥ z i) + d) ≤
      u i ^ 2 * ((1 - slopeSq S (z i)) ^ 2 * ((z i ⬝ᵥ z i) + d)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (shift_sq _ _ _) (add_nonneg (dot_self_nonneg _) (by positivity))
  have h2 (i : Fin m) : stretch t (u i) (test S (z i)) ^ 2 * slopeSq S (z i) ≤
      u i ^4*slopeSq S (z i) + u i^2*(test S (z i)^2*slopeSq S (z i)) :=
    (mul_le_mul_of_nonneg_right (stretch_sq _ _ _) (dot_self_nonneg _)).trans_eq (by unfold slopeSq; ring)
  have ha := sum_le_sum (s:=univ) fun i _ => h1 i
  have hb := sum_le_sum (s:=univ) fun i _ => h2 i
  simp only [mul_add,sum_add_distrib] at ha hb
  linarith only [ha,hb]
end EllipsoidFitting.CriticalCLT.Offset.Score
