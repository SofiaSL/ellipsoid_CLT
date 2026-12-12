import random_matrix.hermite_contractions

/-! # The finite-dimensional obstruction to fitting

More than `d(d+1)/2` independent Gaussian points almost surely satisfy no system
`vᵢᵀ Q vᵢ = 1`, even when the entries of `Q` are unrestricted. The constant
function and the unordered quadratic monomials give a square evaluation minor.
Its determinant vanishes on every fit. The zero vector and the points supported
on one or two coordinates give a configuration at which the minor is invertible.
-/

open MeasureTheory Matrix

namespace EllipsoidFitting

open private symPt linearIndependent_symPt gaussianSample_zeroSet from random_matrix.hermite_contractions

private def quadraticCoordinate {R : Type*} [CommSemiring R] {d : ℕ} (x : Fin d → R) :
    Sym2 (Fin d) → R :=
  Sym2.lift ⟨fun a b => x a * x b, fun a b => mul_comm (x a) (x b)⟩

private def quadraticEvaluation {R : Type*} [CommSemiring R] {d n : ℕ}
    (e : Fin n ≃ Sym2 (Fin d)) (x : Fin (n+1) → Fin d → R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i => Fin.cons 1 (fun j => quadraticCoordinate (x i) (e j))

private theorem evaluation_det_nonzero {d n : ℕ} (e : Fin n ≃ Sym2 (Fin d)) :
    (quadraticEvaluation e (Fin.cons 0 (fun i => symPt (e i)))).det ≠ 0 := by
  classical
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit,
    Fintype.linearIndependent_iff]
  intro g hg
  have hforms : ∑ i : Fin n, g i.succ • vecMulVec (symPt (e i)) (symPt (e i)) = 0 := by
    ext a b
    have h := congrFun hg (e.symm s(a,b)).succ
    simpa [Matrix.row, quadraticEvaluation, quadraticCoordinate, Fin.sum_univ_succ, Matrix.sum_apply,
      Matrix.smul_apply, vecMulVec_apply, smul_eq_mul] using h
  have hg' := Fintype.linearIndependent_iff.mp (linearIndependent_symPt e e.injective) _ hforms
  intro i
  refine Fin.cases ?_ (fun j => hg' j) i
  have h := congrFun hg 0
  simpa [Matrix.row, quadraticEvaluation, Fin.sum_univ_succ, hg'] using h

private theorem evaluation_det_zero_of_quadratic_fit {d n : ℕ} (e : Fin n ≃ Sym2 (Fin d))
    (x : Fin (n+1) → Fin d → ℝ) (Q : Mat d) (hQ : ∀ i, x i ⬝ᵥ (Q *ᵥ x i) = 1) :
    (quadraticEvaluation e x).det = 0 := by
  classical
  by_contra hdet
  have hunit : IsUnit (quadraticEvaluation e x) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨w, hw⟩ := (Matrix.vecMul_surjective_iff_isUnit.mpr hunit) (Pi.single 0 (1 : ℝ))
  have htotal : ∑ i, w i = 1 := by
    simpa [Matrix.vecMul, dotProduct, quadraticEvaluation] using congrFun hw 0
  have hzero : liftMap x w = 0 := by
    ext a b
    have h := congrFun hw (e.symm s(a,b)).succ
    simpa [Matrix.vecMul, dotProduct, quadraticEvaluation, quadraticCoordinate, liftMap_apply,
      Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Pi.single_apply] using h
  have h := frobInner_liftMap_left x w Q
  have hvalues : constraintMap x Q = 1 := funext hQ
  rw [hzero, frobInner_zero_left, hvalues] at h
  simp [dotProduct, htotal] at h

/-- Up to and including the symmetric dimension, almost every sample admits
quadratic interpolation of every vector of prescribed values. The Gram
inverse gives one symmetric interpolant for each right-hand side. -/
theorem ae_quadratic_interpolation {d m : ℕ} (hm : m ≤ d * (d + 1) / 2) :
    ∀ᵐ v ∂gaussianSample d m, ∀ y : Fin m → ℝ, ∃ Q : Mat d,
      Q.IsSymm ∧ ∀ i, v i ⬝ᵥ (Q *ᵥ v i) = y i := by
  have hg : ∀ᵐ v ∂gaussianSample d m, IsUnit (gramMatrix v).det :=
    ae_iff.mpr (gaussianSample_gram_singular hm)
  filter_upwards [hg] with v hv
  intro y
  let w := (gramMatrix v)⁻¹ *ᵥ y
  refine ⟨liftMap v w, ?_, ?_⟩
  · apply Matrix.IsSymm.ext
    intro a b
    simp only [liftMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have h : constraintMap v (liftMap v w) = y := by
      dsimp only [w]
      rw [constraintMap_liftMap, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hv, Matrix.one_mulVec]
    exact fun i => congrFun h i

/-- For more points than the dimension of the symmetric matrices, almost surely
even the unconstrained quadratic interpolation equations have no solution.

Paper: Introduction, dimension-counting obstruction. -/
theorem gaussianSample_quadratic_fit_null {d m : ℕ} (hm : d * (d + 1) / 2 < m) :
    gaussianSample d m {v | ∃ Q : Mat d, ∀ i, v i ⬝ᵥ (Q *ᵥ v i) = 1} = 0 := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · apply measure_mono_null (t := ∅) _ (measure_empty : gaussianSample 0 m ∅ = 0)
    rintro v ⟨Q, hQ⟩
    have h := hQ ⟨0, by simpa using hm⟩
    simp [dotProduct] at h
  let n := Fintype.card (Sym2 (Fin d))
  let e : Fin n ≃ Sym2 (Fin d) := (Fintype.equivFin _).symm
  have hnm : n + 1 ≤ m := by simpa [n, card_sym2_fin] using hm
  let ι := Fin.castLE hnm
  let P : MvPolynomial (Fin m × Fin d) ℝ :=
    (quadraticEvaluation e (fun i a => MvPolynomial.X (ι i, a))).det
  have heval (v : Fin m → Fin d → ℝ) :
      MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2) P = (quadraticEvaluation e (v ∘ ι)).det := by
    dsimp only [P]
    rw [RingHom.map_det]
    congr 1
    ext i j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [quadraticEvaluation]
    · obtain ⟨a,b,hab⟩ : ∃ a b, e k = s(a,b) := Sym2.ind (fun a b => ⟨a,b,rfl⟩) (e k)
      simp [quadraticEvaluation, hab, quadraticCoordinate]
  have hP : P ≠ 0 := by
    intro hP
    let x₀ : Fin (n+1) → Fin d → ℝ := Fin.cons 0 (fun i => symPt (e i))
    let v₀ := Function.extend ι x₀ (fun _ => 0)
    have hres : v₀ ∘ ι = x₀ := by
      funext i
      exact (show Function.Injective ι from Fin.castLE_injective hnm).extend_apply x₀ (fun _ => 0) i
    have h := heval v₀
    rw [hP, map_zero, hres] at h
    exact evaluation_det_nonzero e h.symm
  apply measure_mono_null _ (gaussianSample_zeroSet hd P hP)
  rintro v ⟨Q,hQ⟩
  exact (heval v).trans (evaluation_det_zero_of_quadratic_fit e _ Q (fun i => hQ (ι i)))

/-- Above the dimension of the space of symmetric matrices, the Gaussian
probability of fitting a centered ellipsoid is exactly zero.

Paper: Introduction, dimension-counting obstruction. -/
theorem fitProb_eq_zero_of_symm_dimension_lt {d m : ℕ} (hm : d * (d + 1) / 2 < m) :
    fitProb d m = 0 := by
  unfold fitProb
  apply measure_mono_null _ (gaussianSample_quadratic_fit_null hm)
  rintro v ⟨Q, _, hQ⟩
  exact ⟨Q, hQ⟩

end EllipsoidFitting
