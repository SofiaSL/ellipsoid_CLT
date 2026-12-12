import roadmap.ellipsoid_clt_stein

/-!
# Gaussian integration by parts against affine fields

A derivative under orthogonal rotation evaluates the integral of a
function times a centered quadratic or a linear Gaussian observable.
The quadratic operator need not be symmetric.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset
open GaussianPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Test (f : E → ℝ) (D : E → E) (C : ℝ) : Prop where
  cont : Continuous f
  grad : Continuous D
  nonneg : 0 ≤ C
  bounded : ∀ x, ‖f x‖ ≤ C
  growth : ∀ x, ‖D x‖ ≤ C * (1+‖x‖)
  chain : ∀ {γ : ℝ → E} {w : E} {s : ℝ}, HasDerivAt γ w s →
    HasDerivAt (fun t => f (γ t)) ⟪D (γ s),w⟫ s

variable {f : E → ℝ} {D : E → E} {C : ℝ} (A : E →L[ℝ] E) (b : E)

private def observable (f : E → ℝ) (A : E →L[ℝ] E) (b : E) (p : E × E) :=
  f p.1 * ⟪A p.1 + b,p.2⟫

private def tangent (D : E → E) (A : E →L[ℝ] E) (b : E) (p : E × E) :=
  ⟪D p.1,p.2⟫ * ⟪A p.1 + b,p.2⟫

private def center (f : E → ℝ) (A : E →L[ℝ] E) (p : E × E) :=
  f p.1 * ⟪A p.2,p.2⟫

private def value (f : E → ℝ) (A : E →L[ℝ] E) (b : E) (p : E × E) :=
  f p.1 * ⟪A p.1 + b,p.1⟫

theorem clm_path {γ : ℝ → E} {w : E} {s : ℝ} (h : HasDerivAt γ w s) :
    HasDerivAt (fun t => A (γ t)) (A w) s := by
  simpa using ((hasDerivAt_const s A).clm_apply h)

private lemma test_deriv (h : Test f D C) (t : ℝ) (p : E × E) :
    HasDerivAt (fun t => observable f A b (spin t p))
      (tangent D A b (spin t p) + (center f A (spin t p) - value f A b (spin t p))) t := by
  have hd := (h.chain (pos_deriv t p)).mul
    (HasDerivAt.inner ℝ ((clm_path A (pos_deriv t p)).add_const b) (vel_deriv t p))
  simpa only [observable,spin,tangent,center,value,inner_neg_right,neg_add_eq_sub,mul_sub] using! hd

theorem affine_bound {r : ℝ} {x : E} (hx : 1+‖x‖ ≤ r) :
    ‖A x + b‖ ≤ (‖A‖+‖b‖) * r := by
  refine (norm_add_le _ _).trans ((add_le_add_left (A.le_opNorm x) ‖b‖).trans ?_)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
    (le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg x]))

private lemma test_bounds (h : Test f D C) (t : ℝ) (p : E × E) :
    ‖observable f A b (spin t p)‖ ≤ C*(‖A‖+‖b‖)*radius p^2 ∧
    ‖tangent D A b (spin t p)‖ ≤ C*(‖A‖+‖b‖)*radius p^4 ∧
    ‖center f A (spin t p)‖ ≤ C*‖A‖*radius p^2 ∧
    ‖value f A b (spin t p)‖ ≤ C*(‖A‖+‖b‖)*radius p^2 := by
  obtain ⟨hx,hy⟩ := radius_bounds t p
  have hx' : ‖pos t p‖ ≤ radius p := by linarith
  have hy' : ‖vel t p‖ ≤ radius p := by linarith
  have hr : 0 ≤ radius p := (norm_nonneg _).trans hx'
  have hc := h.nonneg
  have hd := (h.growth _).trans (mul_le_mul_of_nonneg_left hx hc)
  have hu := affine_bound A b hx
  have hv := (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy' (norm_nonneg _))
  have H {x y : E} {a : ℝ} (ha : 0 ≤ a) (h1 : ‖x‖ ≤ a*radius p) (h2 : ‖y‖ ≤ radius p) :
      ‖⟪x,y⟫‖ ≤ a*radius p^2 := by
    rw [sq,← mul_assoc]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg ha hr))
  simp only [observable,spin,tangent,center,value,norm_mul]
  refine ⟨?_,?_,?_,?_⟩
  · exact (mul_le_mul (h.bounded _) (H (by positivity) hu hy') (norm_nonneg _) hc).trans_eq
      (by ring)
  · exact (mul_le_mul (H hc hd hy') (H (by positivity) hu hy') (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  · exact (mul_le_mul (h.bounded _) (H (by positivity) hv hy') (norm_nonneg _) hc).trans_eq
      (by ring)
  exact (mul_le_mul (h.bounded _) (H (by positivity) hu hx') (norm_nonneg _) hc).trans_eq
    (by ring)


variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem test_integrable (h : Test f D C) :
    Integrable (tangent D A b) (pairLaw E) ∧
    Integrable (center f A) (pairLaw E) ∧
    Integrable (value f A b) (pairLaw E) := by
  have hf := h.cont
  have hg := h.grad
  refine ⟨?_,?_,?_⟩
  · refine ((radius_pow 4).const_mul (C*(‖A‖+‖b‖))).mono' (by unfold tangent; fun_prop) ?_
    exact .of_forall fun p => by simpa only [spin_zero] using (test_bounds A b h 0 p).2.1
  · refine ((radius_pow 2).const_mul (C*‖A‖)).mono' (by unfold center; fun_prop) ?_
    exact .of_forall fun p => by simpa only [spin_zero] using (test_bounds A b h 0 p).2.2.1
  refine ((radius_pow 2).const_mul (C*(‖A‖+‖b‖))).mono' (by unfold value; fun_prop) ?_
  exact .of_forall fun p => by simpa only [spin_zero] using (test_bounds A b h 0 p).2.2.2

private theorem spin_fixed (h : Test f D C) :
    (∫ p, tangent D A b p + (center f A p - value f A b p) ∂pairLaw E) = 0 := by
  have hf := h.cont
  have hg := h.grad
  have hd : HasDerivAt (fun t => ∫ p, observable f A b (spin t p) ∂pairLaw E)
      (∫ p, tangent D A b p + (center f A p - value f A b p) ∂pairLaw E) 0 := by
    have hi : Integrable (fun p => observable f A b (spin 0 p)) (pairLaw E) := by
      refine ((radius_pow 2).const_mul (C*(‖A‖+‖b‖))).mono'
        (by unfold observable spin pos vel; fun_prop) (.of_forall fun p => (test_bounds A b h 0 p).1)
    have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t p => observable f A b (spin t p))
      (F' := fun t p => tangent D A b (spin t p) +
        (center f A (spin t p) - value f A b (spin t p)))
      (x₀ := 0) (μ := pairLaw E) (s := Set.univ) univ_mem
      (.of_forall fun _ => by unfold observable spin pos vel; fun_prop) hi
      (by unfold tangent center value spin pos vel; fun_prop)
      (.of_forall fun p t _ => (norm_add_le _ _).trans
        (add_le_add (test_bounds A b h t p).2.1 ((norm_sub_le _ _).trans
          (add_le_add (test_bounds A b h t p).2.2.1 (test_bounds A b h t p).2.2.2))))
      (((radius_pow 4).const_mul (C*(‖A‖+‖b‖))).add
        (((radius_pow 2).const_mul (C*‖A‖)).add ((radius_pow 2).const_mul (C*(‖A‖+‖b‖)))))
      (.of_forall fun p t _ => test_deriv A b h t p)
    simpa only [spin_zero] using he.2
  simp_rw [integral_spin (observable f A b) (by unfold observable; fun_prop)] at hd
  exact hd.unique (hasDerivAt_const _ _)

def quadMean (A : E →L[ℝ] E) := ∫ x, ⟪A x,x⟫ ∂stdGaussian E

theorem affine_stein (h : Test f D C) :
    (∫ x, f x * ⟪A x + b,x⟫ ∂stdGaussian E) =
      (∫ x, ⟪D x,A x+b⟫ ∂stdGaussian E) + (∫ x, f x ∂stdGaussian E) * quadMean A := by
  obtain ⟨ht,hc,hv⟩ := test_integrable A b h
  have hs := spin_fixed A b h
  have hsub : Integrable (fun p => center f A p - value f A b p) (pairLaw E) := hc.sub hv
  rw [integral_add ht hsub,integral_sub hc hv,integral_prod _ ht] at hs
  unfold tangent center value pairLaw at hs
  simp_rw [std_inner] at hs
  rw [integral_prod_mul f (fun x => ⟪A x,x⟫),
    integral_fun_fst (fun x => f x * ⟪A x+b,x⟫),probReal_univ,one_smul] at hs
  unfold quadMean
  linarith only [hs]

theorem linear_stein (h : Test f D C) :
    (∫ x, f x * ⟪b,x⟫ ∂stdGaussian E) = ∫ x, ⟪D x,b⟫ ∂stdGaussian E := by
  simpa [quadMean] using affine_stein (0 : E →L[ℝ] E) b h

theorem quadratic_stein (h : Test f D C) :
    (∫ x, f x * (⟪A x,x⟫ - quadMean A) ∂stdGaussian E) = ∫ x, ⟪D x,A x⟫ ∂stdGaussian E := by
  have hv : Integrable (fun x => f x * ⟪A x,x⟫) (stdGaussian E) := by
    have hp := (test_integrable A 0 h).2.2
    have hi := hp.integral_prod_left
    simpa [value] using hi
  have hf : Integrable f (stdGaussian E) :=
    Integrable.of_bound h.cont.aestronglyMeasurable C (.of_forall h.bounded)
  simp_rw [mul_sub]
  rw [integral_sub hv (hf.mul_const _),integral_mul_const,sub_eq_iff_eq_add]
  simpa using affine_stein A 0 h

end EllipsoidFitting.CriticalCLT.Offset
