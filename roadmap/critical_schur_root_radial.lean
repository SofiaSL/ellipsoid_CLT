import graph.gaussian.quadratic_radial_factor
import proof.polynomial.angular
import proof.polynomial.vertical.canonical_lift
import roadmap.critical_schur_native_self
import proof.polynomial.vertical.recurrent.prefix_bounds

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph ProperRecursion Quantitative OriginalEstimatesProof
  RemainingScaffold RemainingScaffold.FreshQuadraticGate GaussianPolynomialEnergy VerticalLongNormalOccupied
  VerticalRootPairWick.OriginalSourceOpening DerivativeFourier.Canonical
open private symmetricPart symmetricPart_quad symmetricPart_energy from proof.polynomial.vertical.canonical_lift

/-- A real radial root coefficient, conditionally on the *actual* deleted exterior
of its own row, has squared size at most 52/d³ times the original source norm. -/
theorem deleted_radial_quadratic_second {d : ℕ} (hd : 0< d) (A : Mat d) (hs : A.IsSymm) (ht : A.trace=0) :
    (∫x : Fin d→ℝ, ((x ⬝ᵥ x-1)*(x ⬝ᵥ (A *ᵥ x)))^2 ∂gaussianPoint d) ≤
      52*frobInner A A/(d:ℝ)^3 := by
  have he := quadratic_radial_factor hd A
  rw [integral_gaussianPoint_quadratic_sq A hs,ht,zero_pow (by decide : 2≠0),add_zero] at he
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hd')).mp
  rw [he]
  have hr : (2*(d:ℝ)+24)*2≤52*(d:ℝ) := by linarith only [hd1]
  calc
    _ = ((2*(d:ℝ)+24)*2)*frobInner A A/(d:ℝ)^2 := by ring
    _ ≤ (52*(d:ℝ))*frobInner A A/(d:ℝ)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr (frobInner_self_nonneg A)) (sq_nonneg _)
    _ = _ := by field_simp [hd'.ne']

theorem deleted_radial_quadratic_poly {d n : ℕ} (r : Fin (n+1)) (H : FramedCombination) :
    IsPolyFn (fun v : Fin (n+1)→ Fin d→ℝ => (v r ⬝ᵥ v r-1)*(v r ⬝ᵥ (evaluateFramed (deleteRow r v) H *ᵥ v r))) := by
  have hentry (i j : Fin d) : IsPolyFn (fun v : Fin (n+1)→ Fin d→ℝ => evaluateFramed (deleteRow r v) H i j) := by
    obtain ⟨p,hp⟩ := evaluateFramed_isPolyFn (d:=d) (m:=n) H i j
    refine ⟨MvPolynomial.rename (fun z : Fin n × Fin d => (r.succAbove z.1,z.2)) p,fun v => ?_⟩
    rw [hp,MvPolynomial.eval_rename];rfl
  dsimp only [dotProduct,Matrix.mulVec]
  apply IsPolyFn.mul
  · simpa only [sub_eq_add_neg] using (IsPolyFn.sum Finset.univ fun i _=> (IsPolyFn.coord r i).mul (IsPolyFn.coord r i)).add (IsPolyFn.const (-1))
  · exact IsPolyFn.sum Finset.univ fun i _ => (IsPolyFn.coord r i).mul (IsPolyFn.sum Finset.univ fun j _ => (hentry i j).mul (IsPolyFn.coord r j))

/-- Measure a deterministic source function on the exterior of its tested row.
The conditional mean-square radial gain survives on the physical product sample. -/
theorem radial_deleted_source_joint {d n : ℕ} (hd : 0< d) (r : Fin (n+1)) (H : FramedCombination) :
    let K (v : Fin (n+1)→ Fin d→ℝ) := (v r ⬝ᵥ v r-1)*(v r ⬝ᵥ (evaluateFramed (deleteRow r v) H *ᵥ v r))
    (∫v, (K v)^2 ∂gaussianSample d (n+1)) ≤
      (52/(d:ℝ)^3)*(∫ w : Fin n→ Fin d→ℝ, frobInner (evaluateFramed w H) (evaluateFramed w H) ∂gaussianSample d n) := by
  intro K
  let F (w : Fin n→ Fin d→ℝ) := frobInner (evaluateFramed w H) (evaluateFramed w H)
  let B := 52/(d:ℝ)^3
  have hF : IsPolyFn F := by
    simp only [F,frobInner_eq_sum]
    exact IsPolyFn.sum Finset.univ fun i _ => IsPolyFn.sum Finset.univ fun j _ =>
      (evaluateFramed_isPolyFn H i j).mul (evaluateFramed_isPolyFn H i j)
  have hK : IsPolyFn K := deleted_radial_quadratic_poly r H
  rw [show (∫v,(K v)^2 ∂gaussianSample d (n+1)) = _ from ChainEnergy.integral_insertNth (gaussianPoint d) r (fun v=>(K v)^2) (hK.pow 2).integrable]
  have hw (x : Fin d→ℝ) (w : Fin n→ Fin d→ℝ) : deleteRow r (r.insertNth x w)=w := by
    funext j;exact Fin.insertNth_apply_succAbove r _ _ j
  simp only [K,hw,Fin.insertNth_apply_same]
  change (∫w : Fin n→ Fin d→ℝ, ∫x : Fin d→ℝ, ((x ⬝ᵥ x-1)*(x ⬝ᵥ (evaluateFramed w H *ᵥ x)))^2 ∂gaussianPoint d ∂gaussianSample d n)≤ B*∫w,F w ∂gaussianSample d n
  rw [←integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall fun _=>integral_nonneg fun _=>sq_nonneg _) (hF.integrable.const_mul B) (.of_forall fun w=>?_ )
  let A := evaluateFramed w H
  have hs : (symmetricPart A).IsSymm := by
    show (symmetricPart A)ᵀ = symmetricPart A
    simp only [symmetricPart,Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_transpose]
    rw [add_comm Aᵀ A]
  have ht : (symmetricPart A).trace=0 := by
    simp [symmetricPart,A,Matrix.trace_smul,Matrix.trace_add,Matrix.trace_transpose,
      VerticalMPCollision.evaluateFramed_trace_eq_zero]
  have h := deleted_radial_quadratic_second hd _ hs ht
  simp only [symmetricPart_quad] at h
  calc
    _ ≤ 52*frobInner (symmetricPart A) (symmetricPart A)/(d:ℝ)^3 := h
    _ = B*frobInner (symmetricPart A) (symmetricPart A) := by dsimp [B];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (symmetricPart_energy A) (by dsimp only [B];positivity)

end EllipsoidFitting.Roadmap.VerticalPolynomial
