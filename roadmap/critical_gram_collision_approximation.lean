import roadmap.critical_weighted_second
import roadmap.critical_horizontal_pair
import roadmap.critical_trace_fourth_transfer

/-! # Collision moments under a bounded weight on the original Gaussian sample -/

open Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.CriticalGram
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
open private pair_poly young_pair from roadmap.critical_horizontal_pair

theorem frob_add_self_le_twice {d : ℕ} (X Y : Mat d) :
    frobInner (X+Y) (X+Y) ≤ 2*frobInner X X+2*frobInner Y Y := by
  have h := young_pair 1 X Y
  simp only [one_pow,one_mul,mul_one] at h
  simp only [frobInner_add_left,frobInner_add_right,frobInner_comm Y X]
  linarith only [h,le_abs_self (frobInner X Y)]

/-- An alternating fourth trace controls the square of the squared
Frobenius norm with a single factor of the matrix dimension. -/
theorem frob_fourth_le_alternating {d : ℕ} (A : Mat d) :
    (frobInner A A)^2 ≤ (d:ℝ)*((A*A.transpose)^2).trace := by
  let G := A*A.transpose
  have sym : G.transpose=G := by simp only [G, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h := CompressedLiftGram.frobInner_sq_le_self_mul_self (1:Mat d) G
  rw [frobInner_one_one,frobInner_one_left] at h
  rw [show frobInner A A=G.trace from Matrix.trace_mul_comm A.transpose A]
  simpa only [frobInner,sym,pow_two] using h

/-- On a bounded score weight the truncated matrix needs an alternating
fourth trace. Its approximation error only needs an ordinary second moment. -/
theorem tilted_collision_approximation {d m : ℕ} {μ : Measure (Fin m → Fin d → ℝ)}
    (hμ : μ≤ gaussianSample d m) {y : (Fin m → Fin d → ℝ) → ℝ}
    (ym : Measurable y) (yL : MemLp y 2 μ) (bounded : scoreMeasure μ y≤μ)
    (C A : (Fin m → Fin d → ℝ) → Mat d) (pC : ∀i j,IsPolyFn (fun v => C v i j))
    (pA : ∀i j,IsPolyFn (fun v => A v i j)) {T E : ℝ} (hT : 0≤ T)
    (fourth : (d:ℝ)*(∫v, ((A v*(A v).transpose)^2).trace ∂gaussianSample d m) ≤ T^2)
    (error : (∫v,frobInner (C v-A v) (C v-A v) ∂μ) ≤ E) :
    (∫v, frobInner (C v) (C v) ∂scoreMeasure μ y) ≤
      2*Real.sqrt (∫v,(y v)^2 ∂μ)*T+2*E := by
  let ν := scoreMeasure μ y
  let F := fun v => frobInner (A v) (A v)
  let R := fun v => C v-A v
  have pR (i j) : IsPolyFn (fun v => R v i j) := by
    change IsPolyFn (fun v => C v i j-A v i j)
    simpa only [sub_eq_add_neg,neg_one_mul] using (pC i j).add ((pA i j).smul (-1))
  have pF : IsPolyFn F := pair_poly pA pA
  have pG (i j : Fin d) : IsPolyFn (fun v => (A v*(A v).transpose) i j) := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact IsPolyFn.sum _ fun k _ => (pA i k).mul (pA j k)
  have p4 : IsPolyFn (fun v => ((A v*(A v).transpose)^2).trace) := by
    simp only [pow_two,Matrix.trace,Matrix.diag,Matrix.mul_apply]
    exact IsPolyFn.sum _ fun i _ => IsPolyFn.sum _ fun j _ => (pG i j).mul (pG j i)
  have h4 : (∫v,(F v)^2 ∂μ) ≤ T^2 := by
    apply (integral_mono_measure hμ (ae_of_all _ fun _ => sq_nonneg _) (pF.pow 2).integrable).trans
    have h := integral_mono (pF.pow 2).integrable (p4.integrable.const_mul (d:ℝ))
      (fun v => frob_fourth_le_alternating (A v))
    rw [integral_const_mul] at h
    exact h.trans fourth
  have hF : MemLp F 2 μ := (memLp_two_iff_integrable_sq pF.continuous.aestronglyMeasurable).mpr
    ((pF.pow 2).integrable.mono_measure hμ)
  have hA : (∫v, F v ∂ν) ≤ Real.sqrt (∫v,(y v)^2 ∂μ)*T := by
    simpa only [F,abs_of_nonneg (frobInner_self_nonneg _)] using (first_on_scoreMeasure ym yL hF hT h4).2
  have iR := (pair_poly pR pR).integrable.mono_measure hμ
  have hR := (integral_mono_measure bounded (ae_of_all _ fun v => frobInner_self_nonneg (R v)) iR).trans error
  have hsplit (v) : frobInner (C v) (C v) ≤ 2*F v+2*frobInner (R v) (R v) := by
    have he : A v+R v=C v := by dsimp only [R]; abel
    simpa only [he] using frob_add_self_le_twice (A v) (R v)
  have iF := pF.integrable.mono_measure (bounded.trans hμ)
  have iD := iR.mono_measure bounded
  have hs := integral_mono ((pair_poly pC pC).integrable.mono_measure (bounded.trans hμ))
    ((iF.const_mul 2).add (iD.const_mul 2)) hsplit
  change (∫v,frobInner (C v) (C v) ∂ν) ≤ ∫v,2*F v+2*frobInner (R v) (R v) ∂ν at hs
  rw [integral_add (iF.const_mul 2) (iD.const_mul 2),integral_const_mul,integral_const_mul] at hs
  linarith only [hs,hA,hR]

end EllipsoidFitting.Roadmap.CriticalGram
