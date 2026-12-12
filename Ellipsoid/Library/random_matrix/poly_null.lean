import Mathlib
import Ellipsoid.Library.linalg.operators

/-! # Poly null -/

section

open Polynomial

namespace EllipsoidFitting

end EllipsoidFitting

end

section

open Matrix Polynomial

namespace EllipsoidFitting

variable {d m : ℕ}

namespace IsPolyFn

variable {n : ℕ} {A : (Fin m → Fin d → ℝ) → Mat n}

end IsPolyFn

end EllipsoidFitting

end

section

open MeasureTheory

namespace MvPolynomial

/-- The zero set of a real polynomial is closed, hence measurable. -/
theorem measurableSet_zeroSet {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) :
    MeasurableSet {x : ι → ℝ | eval x p = 0} :=
  (isClosed_eq (continuous_eval p) continuous_const).measurableSet

/-- The `Fin n` case of `measure_pi_zeroSet_eq_zero`, by induction on `n`. -/
private theorem pi_zeroSet_fin (ν : Measure ℝ) [SigmaFinite ν] [NullSingletonClass ν] :
    ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ), p ≠ 0 →
      Measure.pi (fun _ : Fin n => ν) {x | eval x p = 0} = 0
  | 0, p, hp => by
      have h0 : p.coeff 0 ≠ 0 := by
        intro h; apply hp; rw [eq_C_of_isEmpty p, h, map_zero]
      have : {x : Fin 0 → ℝ | eval x p = 0} = ∅ := by
        ext x
        rw [eq_C_of_isEmpty p]
        simp [h0]
      rw [this, measure_empty]
  | n + 1, p, hp => by
      set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have he : MeasurePreserving e.symm (ν.prod (Measure.pi fun _ : Fin n => ν))
          (Measure.pi fun _ : Fin (n + 1) => ν) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm e
      set Q := finSuccEquiv ℝ n p with hQdef
      have hQ : Q ≠ 0 := by
        rw [hQdef, ne_eq, map_eq_zero_iff _ (finSuccEquiv ℝ n).injective]; exact hp
      have hq := pi_zeroSet_fin ν n Q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hQ)
      have hslice : ∀ y : Fin n → ℝ, eval y Q.leadingCoeff ≠ 0 →
          ν ((fun t => (t, y)) ⁻¹' (e.symm ⁻¹' {x | eval x p = 0})) = 0 := by
        intro y hy
        have hQy : Q.map (eval y) ≠ 0 := by
          intro h
          apply hy
          have := congrArg (fun r : Polynomial ℝ => r.coeff Q.natDegree) h
          simpa [Polynomial.coeff_map] using this
        refine Set.Finite.measure_zero ?_ ν
        refine (Polynomial.finite_setOfPred_isRoot hQy).subset ?_
        intro t ht
        have hcons : e.symm (t, y) = Fin.cons t y := by
          funext j
          rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
            Fin.insertNth_zero']
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hcons, eval_eq_eval_mv_eval'] at ht
        exact ht
      have hae : (fun y => ν ((fun t => (t, y)) ⁻¹' (e.symm ⁻¹' {x | eval x p = 0})))
          =ᵐ[Measure.pi fun _ : Fin n => ν] 0 := by
        have : ∀ᵐ y ∂(Measure.pi fun _ : Fin n => ν), eval y Q.leadingCoeff ≠ 0 := by
          rw [ae_iff]; simpa using hq
        filter_upwards [this] with y hy using hslice y hy
      rw [← he.measure_preimage_equiv, Measure.prod_apply_symm
        ((measurableSet_zeroSet p).preimage e.symm.measurable), lintegral_congr_ae hae]
      simp

/-- The zero set of a nonzero real polynomial in finitely many variables is null for any
product of identical σ-finite atomless measures on `ℝ`.

Paper: M invertible w.h.p. (lem:M-inverse, Cor. "M invertible"). -/
theorem measure_pi_zeroSet_eq_zero {ι : Type*} [Fintype ι] (ν : Measure ℝ) [SigmaFinite ν]
    [NullSingletonClass ν] (p : MvPolynomial ι ℝ) (hp : p ≠ 0) :
    Measure.pi (fun _ : ι => ν) {x | eval x p = 0} = 0 := by
  let f : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft (fun _ : ι => ν) f
  rw [← hmp.measure_preimage_equiv]
  have hpre : MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) f ⁻¹' {x | eval x p = 0} =
      {y | eval y (rename f.symm p) = 0} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, eval_rename]
    have : (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) f) y = y ∘ f.symm := by
      funext i
      rw [MeasurableEquiv.coe_piCongrLeft, Function.comp_apply, ← f.apply_symm_apply i,
        Equiv.piCongrLeft_apply_apply, f.apply_symm_apply]
    rw [this]
  rw [hpre]
  refine pi_zeroSet_fin ν _ _ ?_
  rw [ne_eq, map_eq_zero_iff _ (rename_injective _ f.symm.injective)]
  exact hp

end MvPolynomial

end
