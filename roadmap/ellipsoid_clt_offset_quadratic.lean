import roadmap.ellipsoid_clt_offset_stein
import roadmap.ellipsoid_clt_offset_jets

/-!
# Interpolating linear and quadratic Gaussian measurement vectors

The linear and quadratic measurements act on orthogonal subspaces of a
single Gaussian vector. Two integrations by parts replace the difference
of their joint laws by an average of third derivatives against triple
products of the quadratic operators.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {I : Type*} [Fintype I] {F : (I → ℝ) → ℝ} {C : ℝ}

/-- Realize both ensembles on a single Gaussian probability space. -/
structure Ensemble (I E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] where
  A : I → E →L[ℝ] E
  b : I → E
  symm : ∀ i x y, ⟪A i x,y⟫ = ⟪x,A i y⟫
  orth : ∀ i j, A i (b j) = 0
  covariance : ∀ i j, quadMean ((A j).comp (A i)) = ⟪b j,b i⟫

namespace Ensemble

variable (P : Ensemble I E) {H : Prop} (J : Derivatives F C H)

def Q (x : E) (i : I) := (⟪P.A i x,x⟫ - quadMean (P.A i))/√2
def L (x : E) (i : I) := ⟪P.b i,x⟫
def mix (t : ℝ) (x : E) (i : I) := cos t * P.Q x i + sin t * P.L x i
def velocity (t : ℝ) (x : E) (i : I) := -sin t * P.Q x i + cos t * P.L x i
def direction (t : ℝ) (x : E) (i : I) :=
  (cos t * √2) • P.A i x + sin t • P.b i

omit [Fintype I] in
@[fun_prop] theorem cont_mix (t : ℝ) : Continuous (P.mix t) := by
  unfold mix Q L
  fun_prop

omit [Fintype I] in
@[fun_prop] theorem cont_direction (t : ℝ) (i : I) :
    Continuous (fun x => P.direction t x i) := by
  unfold direction
  fun_prop

omit [Fintype I] in
theorem mix_deriv (t : ℝ) (x : E) (i : I) :
    HasDerivAt (fun s => P.mix s x i) (P.velocity t x i) t :=
  ((Real.hasDerivAt_cos t).mul_const _).add ((Real.hasDerivAt_sin t).mul_const _)

omit [Fintype I] in
theorem mix_chain (t : ℝ) {γ : ℝ → E} {w : E} {s : ℝ} (h : HasDerivAt γ w s) (i : I) :
    HasDerivAt (fun r => P.mix t (γ r) i) ⟪P.direction t (γ s) i,w⟫ s := by
  have hq := (((HasDerivAt.inner ℝ (clm_path (P.A i) h) h).sub_const
    (quadMean (P.A i))).div_const (√2)).const_mul (cos t)
  have hl := (HasDerivAt.inner ℝ (hasDerivAt_const s (P.b i)) h).const_mul (sin t)
  refine (hq.add hl).congr_deriv ?_
  rw [direction,inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_zero_left,
    add_zero,P.symm i w,real_inner_comm w]
  have hs : √(2:ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  linear_combination -(cos t * ⟪w,P.A i (γ s)⟫) * hs

omit [Fintype I] in
theorem direction_growth (t : ℝ) (x : E) (i : I) :
    ‖P.direction t x i‖ ≤ (2*‖P.A i‖ + ‖P.b i‖) * (1+‖x‖) := by
  have h : ‖cos t * √2‖ ≤ 2 := by
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)).trans
      (Real.sqrt_le_iff.mpr (by norm_num))
  have hl : ‖sin t‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  unfold direction
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  have h1 := mul_le_mul h ((P.A i).le_opNorm x) (norm_nonneg _) zero_le_two
  have h2 := mul_le_mul_of_nonneg_right hl (norm_nonneg (P.b i))
  linarith only [h1,h2,norm_nonneg (P.A i),mul_nonneg (norm_nonneg (P.b i)) (norm_nonneg x)]

def field (t : ℝ) (H : (I → ℝ) → I → ℝ) (x : E) :=
  ∑ i, H (P.mix t x) i • P.direction t x i

theorem field_inner (t : ℝ) (H : (I → ℝ) → I → ℝ) (x y : E) :
    ⟪P.field t H x,y⟫ = ∑ i, H (P.mix t x) i * ⟪P.direction t x i,y⟫ := by
  simp only [field,sum_inner,real_inner_smul_left]

private lemma test (t : ℝ) (f : (I → ℝ) → ℝ) (H : (I → ℝ) → I → ℝ)
    (hf : Continuous f) (hH : ∀ i, Continuous (fun x => H x i))
    (hb : ∀ x, |f x| ≤ C) (hC : 0 ≤ C) (hu : ∀ x i, |H x i| ≤ C)
    (hc : ∀ {v : ℝ → I → ℝ} {w : I → ℝ} {s : ℝ},
      (∀ i, HasDerivAt (fun r => v r i) (w i) s) →
      HasDerivAt (fun r => f (v r)) (∑ i, H (v s) i * w i) s) :
    ∃ K, Test (fun x => f (P.mix t x)) (P.field t H) K := by
  let c (i : I) := C * (2*‖P.A i‖ + ‖P.b i‖)
  have hn : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => by unfold c; positivity
  refine ⟨C + ∑ i, c i,hf.comp (P.cont_mix t),?_,by positivity,?_,?_,?_⟩
  · unfold field
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((hH i).comp (P.cont_mix t)).smul (P.cont_direction t i)
  · intro x
    rw [Real.norm_eq_abs]
    exact (hb _).trans (le_add_of_nonneg_right hn)
  · intro x
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (by positivity))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul (hu _ i) (P.direction_growth t x i) (norm_nonneg _) hC).trans_eq
      (by unfold c; ring)
  · intro γ w s h
    rw [field_inner]
    exact hc (P.mix_chain t h)


private lemma test1 (t : ℝ) (i : I) :
    ∃ K, Test (fun x => J.D1 (P.mix t x) i)
      (P.field t (fun u j => J.D2 u i j)) K :=
  P.test t (fun u => J.D1 u i) _ (J.cont1 i) (J.cont2 i) (fun x => J.bound1 x i)
    J.nonneg (fun x => J.bound2 x i) (J.chain1 i)

theorem bound3 (x : I → ℝ) (i j k : I) : |J.D3 x i j k| ≤ C :=
  le_trans (Finset.single_le_sum (f := fun k => |J.D3 x i j k|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ k)) <|
  le_trans (Finset.single_le_sum (f := fun j => ∑ k, |J.D3 x i j k|)
    (fun _ _ => by positivity) (Finset.mem_univ j)) <|
  le_trans (Finset.single_le_sum (f := fun i => ∑ j, ∑ k, |J.D3 x i j k|)
    (fun _ _ => by positivity) (Finset.mem_univ i)) (J.bound3 x)

private lemma test2 (t : ℝ) (i j : I) :
    ∃ K, Test (fun x => J.D2 (P.mix t x) i j)
      (P.field t (fun u k => J.D3 u i j k)) K :=
  P.test t (fun u => J.D2 u i j) _ (J.cont2 i j) (J.cont3 i j)
    (fun x => J.bound2 x i j) J.nonneg (fun x => bound3 J x i j) (J.chain2 i j)

/-! ## Integration by parts along the interpolation -/

private theorem affine_center {f : E → ℝ} {D : E → E} {M : ℝ} (h : Test f D M)
    (A : E →L[ℝ] E) (b : E) :
    (∫ x, f x * (⟪A x + b,x⟫ - quadMean A) ∂stdGaussian E) =
      ∫ x, ⟪D x,A x + b⟫ ∂stdGaussian E := by
  have hv : Integrable (fun x => f x * ⟪A x + b,x⟫) (stdGaussian E) := by
    have hi : Integrable (fun x : E => (1+‖x‖)^2) (stdGaussian E) := by
      have he : MemLp (fun x : E => 1 + ‖x‖) 2 (stdGaussian E) :=
        (memLp_const _).add IsGaussian.memLp_two_id.norm
      exact he.integrable_sq
    refine (hi.const_mul (M*(‖A‖+‖b‖))).mono'
      ((h.cont.mul ((A.continuous.add continuous_const).inner continuous_id)).aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [norm_mul]
    have hu := (norm_inner_le_norm (𝕜 := ℝ) (A x+b) x).trans
      (mul_le_mul (affine_bound A b (le_refl (1+‖x‖))) (le_add_of_nonneg_left zero_le_one)
        (norm_nonneg _) (by positivity))
    exact (mul_le_mul (h.bounded _) hu (norm_nonneg _) h.nonneg).trans_eq (by ring)
  have hf := Integrable.of_bound h.cont.aestronglyMeasurable M (.of_forall h.bounded)
    (μ := stdGaussian E)
  simp_rw [mul_sub]
  rw [integral_sub hv (hf.mul_const _),integral_mul_const,sub_eq_iff_eq_add,affine_stein A b h]

omit [Fintype I] in
private lemma velocity_eq (t : ℝ) (x : E) (i : I) :
    P.velocity t x i =
      ⟪((-sin t / √2) • P.A i) x + cos t • P.b i,x⟫ -
        quadMean ((-sin t / √2) • P.A i) := by
  simp only [velocity,Q,L,smul_apply,inner_add_left,
    real_inner_smul_left,quadMean,integral_const_mul]
  ring


def pairDiff (x : E) (i j : I) :=
  ⟪(P.A j).comp (P.A i) x,x⟫ - quadMean ((P.A j).comp (P.A i))

def triple (x : E) (i j k : I) := ⟪P.A k x,P.A j (P.A i x)⟫

omit [Fintype I] in
private lemma cancel (t : ℝ) (x : E) (i j : I) :
    ⟪P.direction t x j,(-sin t / √2) • P.A i x + cos t • P.b i⟫ =
      (-sin t * cos t) * P.pairDiff x i j := by
  have h : ⟪P.A j x,P.b i⟫ = 0 := by rw [P.symm,P.orth,inner_zero_right]
  have h' : ⟪P.b j,P.A i x⟫ = 0 := by rw [← P.symm,P.orth,inner_zero_left]
  simp only [direction,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    h,h',pairDiff,ContinuousLinearMap.comp_apply,P.covariance]
  rw [P.symm j (P.A i x),real_inner_comm (P.A i x)]
  field_simp
  ring

omit [Fintype I] in
private lemma contract (t : ℝ) (x : E) (i j k : I) :
    ⟪P.direction t x k,P.A j (P.A i x)⟫ = cos t * √2 * P.triple x i j k := by
  rw [direction,inner_add_left,real_inner_smul_left,real_inner_smul_left,← P.symm j (P.b k),
    P.orth,inner_zero_left,mul_zero,add_zero,triple]

theorem first_ibp (t : ℝ) (i : I) :
    (∫ x, J.D1 (P.mix t x) i * P.velocity t x i ∂stdGaussian E) =
    (-sin t * cos t) * ∫ x, ∑ j, J.D2 (P.mix t x) i j * P.pairDiff x i j ∂stdGaussian E := by
  obtain ⟨K,h⟩ := P.test1 J t i
  simp_rw [P.velocity_eq t]
  rw [affine_center h ((-sin t / √2) • P.A i) (cos t • P.b i),← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [field_inner,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply,P.cancel]
  ring

theorem second_ibp (t : ℝ) (i j : I) :
    (∫ x, J.D2 (P.mix t x) i j * P.pairDiff x i j ∂stdGaussian E) =
      cos t * √2 * ∫ x, ∑ k, J.D3 (P.mix t x) i j k * P.triple x i j k ∂stdGaussian E := by
  obtain ⟨K,h⟩ := P.test2 J t i j
  unfold pairDiff
  rw [quadratic_stein ((P.A j).comp (P.A i)) h,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [field_inner,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousLinearMap.comp_apply,P.contract]
  ring

end Ensemble
end EllipsoidFitting.CriticalCLT.Offset
