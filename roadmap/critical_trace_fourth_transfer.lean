import graph.offdiag.graph_terminal_decay
import proof.ridge.gaussian

/-! # From fourth traces to a signed sum of collision traces -/

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.CriticalGram
open EllipsoidFitting.Graph RemainingScaffold.GaussianRidgeMoments

/-- The alternating fourth trace controls the scalar trace even when the
collision matrix is nonsymmetric. The dimension factor is attained by the identity. -/
theorem trace_fourth_le_alternating {d : ℕ} (A : Mat d) :
    A.trace^4 ≤ (d:ℝ)^3 * ((A*A.transpose)^2).trace := by
  have tr (B : Mat d) : B.trace^2 ≤ (d:ℝ)*frobInner B B := by
    simpa only [frobInner_one_one,frobInner_one_left,Matrix.trace_one,Fintype.card_fin] using
      CompressedLiftGram.frobInner_sq_le_self_mul_self (1 : Mat d) B
  let G := A*A.transpose
  have hG : G.transpose=G := by simp only [G,Matrix.transpose_mul,Matrix.transpose_transpose]
  have hg : frobInner A A = G.trace := Matrix.trace_mul_comm A.transpose A
  have hgg : frobInner G G = (G^2).trace := by rw [frobInner,hG,pow_two]
  calc
    _ = (A.trace^2)^2 := by ring
    _ ≤ ((d:ℝ)*frobInner A A)^2 := pow_le_pow_left₀ (sq_nonneg _) (tr A) 2
    _ = (d:ℝ)^2 * G.trace^2 := by rw [hg,mul_pow]
    _ ≤ (d:ℝ)^2 * ((d:ℝ)*frobInner G G) := mul_le_mul_of_nonneg_left (tr G) (sq_nonneg _)
    _ = _ := by rw [hgg]; ring

/-- A fourth-trace bound for each frequency gives a bound for the signed
sum on the same Gaussian sample. All frequencies may be dependent. -/
theorem signed_second_of_alternating_fourth {d m : ℕ} {ι : Type*}
    (J : Finset ι) (a : ι → ℝ) (A : ι → (Fin m → Fin d → ℝ) → Mat d)
    (hA : ∀ j ∈ J, ∀ i k, IsPolyFn (fun v => A j v i k)) {T : ℝ}
    (hT : ∀ j ∈ J, (∫ v, (((A j v)*(A j v).transpose)^2).trace ∂gaussianSample d m) ≤ T) :
    (∫ v, (∑ j ∈ J, a j*(A j v).trace)^2 ∂gaussianSample d m) ≤
      (∑ j ∈ J, |a j|)^2 * Real.sqrt ((d:ℝ)^3*T) := by
  let μ := gaussianSample d m
  let R := Real.sqrt ((d:ℝ)^3*T)
  let W := ∑ j ∈ J, |a j|
  have hW : 0≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ht (j : ι) (hj : j∈J) : IsPolyFn (fun v => (A j v).trace) :=
    IsPolyFn.sum _ fun i _ => hA j hj i i
  have hsecond (j : ι) (hj : j∈J) : (∫v, (A j v).trace^2 ∂μ) ≤ R := by
    let G := fun v => A j v*(A j v).transpose
    have pg (i k : Fin d) : IsPolyFn (fun v => G v i k) := by
      simp only [G,Matrix.mul_apply,Matrix.transpose_apply]
      exact IsPolyFn.sum _ fun l _ => (hA j hj i l).mul (hA j hj k l)
    have pq : IsPolyFn (fun v => ((G v)^2).trace) := by
      simp only [pow_two,Matrix.trace,Matrix.diag,Matrix.mul_apply]
      exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun l _ => (pg i l).mul (pg l i)
    have hv := integral_mul_sq_le (μ:=μ) (fun v => (A j v).trace^2) (fun _ => 1)
      (((ht j hj).pow 2).pow 2).integrable (integrable_const _) (by simpa only [mul_one] using ((ht j hj).pow 2).integrable)
    simp only [one_pow,mul_one,integral_const,probReal_univ,one_smul] at hv
    apply Real.le_sqrt_of_sq_le
    apply hv.trans
    calc
      _ ≤ ∫v, (d:ℝ)^3 * ((G v)^2).trace ∂μ := by
        apply integral_mono (((ht j hj).pow 2).pow 2).integrable (pq.integrable.const_mul _)
        intro v
        simpa only [←pow_mul] using trace_fourth_le_alternating (A j v)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hT j hj) (by positivity)
  let F := fun v => ∑ j ∈ J, |a j| * (A j v).trace^2
  have hF : IsPolyFn F := IsPolyFn.sum _ fun j hj => ((ht j hj).pow 2).smul _
  have hpt (v : Fin m → Fin d → ℝ) : (∑ j ∈ J, a j*(A j v).trace)^2 ≤ W*F v := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul J (fun j _ => abs_nonneg _) (fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    intro j _
    rw [mul_pow,←mul_assoc,←sq,sq_abs]
  apply (integral_mono_of_nonneg (ae_of_all μ fun _ => sq_nonneg _) (hF.integrable.const_mul W) (ae_of_all μ hpt)).trans
  change (∫v, W*F v ∂μ) ≤ W^2*R
  rw [integral_const_mul,show W^2*R=W*(W*R) by ring]
  apply mul_le_mul_of_nonneg_left _ hW
  change (∫v, ∑ j ∈ J, |a j| * (A j v).trace^2 ∂μ) ≤ W*R
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
    rw [show W*R=∑ j ∈ J, |a j| * R by simp only [W,Finset.sum_mul]]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hsecond j hj) (abs_nonneg (a j))
  · intro j hj
    exact ((ht j hj).pow 2).integrable.const_mul _

end EllipsoidFitting.Roadmap.CriticalGram
