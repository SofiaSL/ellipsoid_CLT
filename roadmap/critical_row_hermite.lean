import graph.gaussian.fourier

/-! # Normalized Hermite monomials of one sample row

The factors are the same unnormalized Hermite polynomials as in the
graph matrices. Dividing by the square root of the exact second moment
gives an orthonormal family for a point of covariance (I/d).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Roadmap.RowMoments

variable {d : ℕ}

noncomputable def rowHermite (v : Fin d → Fin 3) (x : Fin d → ℝ) : ℝ :=
  ∏ a, (Graph.sampleHermite d (v a)).eval (x a)

noncomputable def rowWeight (v : Fin d → Fin 3) : ℝ :=
  ∏ a, ((v a).val.factorial : ℝ) * (1/(d : ℝ))^(v a).val

noncomputable def unitRowHermite (v : Fin d → Fin 3) (x : Fin d → ℝ) : ℝ :=
  rowHermite v x / Real.sqrt (rowWeight v)

theorem rowWeight_pos (hd : 0 < d) (v : Fin d → Fin 3) : 0 < rowWeight v := by
  unfold rowWeight
  exact Finset.prod_pos (fun a _ => mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity))

theorem integral_rowHermite_mul (v w : Fin d → Fin 3) :
    ∫ x, rowHermite v x * rowHermite w x ∂gaussianPoint d = if v = w then rowWeight v else 0 := by
  classical
  have he (x : Fin d → ℝ) : rowHermite v x * rowHermite w x =
      ∏ a, (Graph.sampleHermite d (v a)).eval (x a) * (Graph.sampleHermite d (w a)).eval (x a) :=
    Finset.prod_mul_distrib.symm
  simp_rw [he]
  unfold gaussianPoint
  rw [integral_fintype_prod_eq_prod (fun a (y : ℝ) =>
    (Graph.sampleHermite d (v a)).eval y * (Graph.sampleHermite d (w a)).eval y)]
  simp_rw [Graph.sampleHermite_orthogonal]
  by_cases hv : v = w
  · subst w
    simp [rowWeight]
  · rw [ite_eq_right hv]
    obtain ⟨a,ha⟩ := Function.ne_iff.mp hv
    exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)

theorem unitRowHermite_orthonormal (hd : 0 < d) (v w : Fin d → Fin 3) :
    ∫ x, unitRowHermite v x * unitRowHermite w x ∂gaussianPoint d = if v = w then 1 else 0 := by
  simp only [unitRowHermite, div_mul_div_comm, integral_div, integral_rowHermite_mul]
  split
  · rename_i h
    subst w
    rw [Real.mul_self_sqrt (rowWeight_pos hd v).le,div_self (rowWeight_pos hd v).ne']
  · simp

theorem unitRowHermite_centered {v : Fin d → Fin 3} (hv : v ≠ 0) :
    ∫ x, unitRowHermite v x ∂gaussianPoint d = 0 := by
  have h := integral_rowHermite_mul v 0
  have hz (x : Fin d → ℝ) : rowHermite 0 x = 1 := by simp [rowHermite]
  simp only [hz,mul_one,ite_eq_right hv] at h
  simp only [unitRowHermite,integral_div,h,zero_div]

theorem rowHermite_eq_scale (hd : 0 < d) (v : Fin d → Fin 3) (x : Fin d → ℝ) :
    rowHermite v x = Real.sqrt (rowWeight v) * unitRowHermite v x := by
  unfold unitRowHermite
  field_simp [(Real.sqrt_pos.mpr (rowWeight_pos hd v)).ne']


theorem unitRowProduct_integrable {I : Type*} [Fintype I] {m : ℕ}
    (v : I → Fin d → Fin 3) (f : I → Fin m) :
    Integrable (fun x : Fin m → Fin d → ℝ => ∏ i, unitRowHermite (v i) (x (f i)))
      (gaussianSample d m) := by
  apply IsPolyFn.integrable
  apply IsPolyFn.prod
  intro i _
  have hp : IsPolyFn (fun x : Fin m → Fin d → ℝ => rowHermite (v i) (x (f i))) := by
    apply IsPolyFn.prod
    intro a _
    simp_rw [Polynomial.eval_eq_sum_range]
    apply IsPolyFn.sum
    intro k _
    exact ((IsPolyFn.coord (f i) a).pow k).smul _
  simpa only [unitRowHermite,div_eq_inv_mul] using hp.smul (Real.sqrt (rowWeight (v i)))⁻¹

/-- Each ordinary incidence has Fourier index one and each doubled
incidence has index two. A missing column has index zero. -/
noncomputable def tagIndex (S : Finset (Fin d × Bool)) (a : Fin d) : Fin 3 :=
  if (a,true) ∈ S then 2 else if (a,false) ∈ S then 1 else 0

def UniqueColumn (S : Finset (Fin d × Bool)) : Prop :=
  ∀ a, (a,false) ∈ S → (a,true) ∉ S

private theorem tag_mem_iff (S : Finset (Fin d × Bool)) (h : UniqueColumn S)
    (a : Fin d) (b : Bool) : (a,b) ∈ S ↔ tagIndex S a = if b then 2 else 1 := by
  cases b <;> by_cases ht : (a,true) ∈ S <;> by_cases hf : (a,false) ∈ S <;>
    simp_all [tagIndex,UniqueColumn]

theorem tagIndex_eq_iff {S T : Finset (Fin d × Bool)} (hS : UniqueColumn S) (hT : UniqueColumn T) :
    tagIndex S = tagIndex T ↔ S = T := by
  constructor
  · intro h
    ext ⟨a,b⟩
    rw [tag_mem_iff S hS,tag_mem_iff T hT,h]
  · rintro rfl
    rfl

theorem tagIndex_ne_zero {S : Finset (Fin d × Bool)} (hS : UniqueColumn S) (hs : S.Nonempty) :
    tagIndex S ≠ 0 := by
  intro he
  obtain ⟨⟨a,b⟩,hab⟩ := hs
  have h := (tag_mem_iff S hS a b).mp hab
  rw [he] at h
  cases b <;> norm_num at h

theorem tagWeight (S : Finset (Fin d × Bool)) (hu : UniqueColumn S) :
    rowWeight (tagIndex S) =
      2^((Finset.univ.filter (fun i : Fin d => (i,true) ∈ S)).card) *
      (1/(d : ℝ))^((Finset.univ.filter (fun i : Fin d => (i,false) ∈ S)).card +
        2*(Finset.univ.filter (fun i : Fin d => (i,true) ∈ S)).card) := by
  classical
  let a := 1/(d : ℝ)
  have he (i : Fin d) : (((tagIndex S i).val.factorial : ℝ) * a^(tagIndex S i).val) =
      (if (i,true) ∈ S then 2*a^2 else 1) * (if (i,false) ∈ S then a else 1) := by
    by_cases ht : (i,true) ∈ S <;> by_cases hf : (i,false) ∈ S <;> simp_all [tagIndex,UniqueColumn]
  unfold rowWeight
  change (∏ i, ((tagIndex S i).val.factorial : ℝ) * a^(tagIndex S i).val) = _
  simp_rw [he]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rw [mul_pow,← pow_mul, pow_add]
  dsimp [a]
  ring

end EllipsoidFitting.Roadmap.RowMoments
