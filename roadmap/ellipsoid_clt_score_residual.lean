import roadmap.ellipsoid_clt_score_row

/-!
# Velocity remaining after Gaussian cancellation
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Function Real Matrix WithLp Finset
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral
variable {d m : ℕ} (S : MatE d) (t : ℝ)

def a (u v : ℝ) := (-cos t * u - sin t * v) / √2
def av (u v : ℝ) := (sin t * u - cos t * v) / √2
def change (u v q : ℝ) := (-cos t * v - sin t * (-u*q)) / √2
def shift (u q : ℝ) := sin t * u * (1-q) / √2
def stretch (u v : ℝ) := (-cos t * u - sin t * v) * u / 2

private theorem shift_eq (u v q : ℝ) :
    av t u v - change t u v q = shift t u q := by unfold av change shift; ring

private theorem stretch_eq (u v : ℝ) :
    -(a t u v * (-(√2)⁻¹*u)) = stretch t u v := by
  unfold a stretch
  field_simp
  rw [sq_sqrt (by norm_num)]

theorem mix_eq (x : H d m) : mix X (Y S) t x =
    ∑ i, a t (w x i) (test S (g x i)) • row (g x i) := by
  unfold mix GaussianPath.pos X Y
  simp only [smul_sum,← sum_add_distrib,smul_smul,← add_smul]
  exact sum_congr rfl fun i _ => congrArg (fun c : ℝ => c • row (g x i)) (by unfold a; ring)

theorem speed_eq (x : H d m) : speed X (Y S) t x =
    ∑ i, av t (w x i) (test S (g x i)) • row (g x i) := by
  unfold speed GaussianPath.vel X Y
  simp only [smul_sum,← sum_add_distrib,smul_smul,← add_smul]
  exact sum_congr rfl fun i _ => congrArg (fun c : ℝ => c • row (g x i)) (by unfold av; ring)

private def along (u : ℝ) (z : Point d) :=
  change t u (test S z) (slopeSq S z) • row z +
    a t u (test S z) • ((-(√2)⁻¹*u) • cross S z)

private theorem mix_deriv (hs : (toMat S).IsHermitian) {γ : ℝ → H d m} {s : ℝ}
    (h : HasDerivAt γ (fieldSum S (γ s)) s) :
    HasDerivAt (fun u => mix X (Y S) t (γ u)) (∑ i, along S t (w (γ s) i) (g (γ s) i)) s := by
  simp_rw [mix_eq]
  refine HasDerivAt.fun_sum fun i _ => ?_
  rw [along,add_comm]
  exact
    ((((w_deriv S h hs i).const_mul (-cos t)).sub
      ((test_deriv S h hs i).const_mul (sin t))).div_const (√2)).smul (row_deriv S h i)

private theorem along_eq (hs : (toMat S).IsHermitian) (x : H d m) :
    fderiv ℝ (mix X (Y S) t) x (fieldSum S x) =
    ∑ i, along S t (w x i) (g x i) := by
  let γ (s : ℝ) := x + s • fieldSum S x
  have hz : γ 0 = x := by simp [γ]
  have h : HasDerivAt γ (fieldSum S (γ 0)) 0 := by
    rw [hz]
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (fieldSum S x)).const_add x)
  have h' := (mix_growth (X_growth d m) (Y_growth S m) t).1.differentiable (by simp) (γ 0)
  have he := (h'.hasFDerivAt.comp_hasDerivAt 0 h).unique (mix_deriv S t hs h)
  simpa only [hz] using he

def drift (u : Fin m → ℝ) (z : Cloud d m) :=
  (∑ i, shift t (u i) (slopeSq S (z i)) • row (z i)) +
  (∑ i, stretch t (u i) (test S (z i)) • cross S (z i))

theorem residual_eq (hs : (toMat S).IsHermitian) (x : H d m) :
    residual X (Y S) (fieldSum S) t x = drift S t (w x) (g x) := by
  rw [residual,speed_eq,along_eq S t hs,drift,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [along,← sub_sub,← sub_smul,shift_eq,smul_smul,sub_eq_add_neg,← neg_smul,stretch_eq]

end EllipsoidFitting.CriticalCLT.Offset.Score
