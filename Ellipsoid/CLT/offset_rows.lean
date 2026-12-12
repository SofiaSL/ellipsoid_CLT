import Ellipsoid.CLT.offset_interpolation

/-!
# Simultaneous Gaussian comparison for functions of independent rows

Interpolate all the rows at once. After fixing the other rows, the Gaussian
integration by parts formula estimates one partial derivative by the mass
of its third derivatives times a triple contraction. Summing before taking
the expectation lets different rows share one bound.

The escape loss uses constant derivative bounds. For a smoothed min-max,
the bounds are Gibbs averages depending on the full array.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Offset

variable {J : Type*} [Fintype J] {m : ℕ} {C : ℝ}
    {F : (Fin m → J → ℝ) → ℝ} {w : (Fin m → J → ℝ) → Fin m → ℝ}

/-- Each restriction to a single row has third derivative mass bounded
by the weight of that row in the updated array. -/
structure RowTest (F : (Fin m → J → ℝ) → ℝ) (w : (Fin m → J → ℝ) → Fin m → ℝ)
    (C : ℝ) : Prop where
  smooth : ContDiff ℝ 1 F
  growth : ∃ A : ℝ, ∀ b, |F b| ≤ (∑ r, ‖b r‖) + A
  continuous : ∀ r, Continuous (fun b => w b r)
  bound : ∀ b r, ‖w b r‖ ≤ C
  restrict : ∀ b r, ∃ D : Derivatives J C, (∀ u, D.F u = F (Function.update b r u)) ∧
    ∀ u, D.m3 u ≤ w (Function.update b r u) r

namespace RowTest
open private dTerm_bound from Ellipsoid.CLT.offset_interpolation

variable (H : RowTest F w C)

private def partialRow (F : (Fin m → J → ℝ) → ℝ) (b : Fin m → J → ℝ)
    (r : Fin m) (u : J → ℝ) := fderiv ℝ F b (Pi.single r u)

include H in
private lemma partial_cont {X : Type*} [TopologicalSpace X] {b : X → Fin m → J → ℝ}
    {f : X → J → ℝ} (r : Fin m) (hb : Continuous b) (hf : Continuous f) :
    Continuous (fun x => partialRow F (b x) r (f x)) := by
  refine ((H.smooth.continuous_fderiv (by norm_num)).comp hb).clm_apply ?_
  refine continuous_pi fun s => ?_
  by_cases h : s = r
  · simpa only [h,Pi.single_eq_same] using hf
  · simp [Pi.single_eq_of_ne h]; exact continuous_const

include H in
private lemma deriv_full {v : ℝ → Fin m → J → ℝ} {u : Fin m → J → ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => v s i j) (u i j) t) :
    HasDerivAt (fun s => F (v s)) (∑ r, partialRow F (v t) r (u r)) t := by
  have h' : HasDerivAt v u t := hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h i)
  have hf := (H.smooth.differentiable (by norm_num) (v t)).hasFDerivAt
  refine (hf.comp_hasDerivAt t h').congr_deriv ?_
  unfold partialRow
  rw [← map_sum]
  congr 1
  ext r j
  simp [Finset.sum_apply,Pi.single_apply,ite_apply]

include H in
private lemma partial_eq (b : Fin m → J → ℝ) (r : Fin m) (D : Derivatives J C)
    (hf : ∀ u, D.F u = F (Function.update b r u))
    {v : ℝ → J → ℝ} {u : J → ℝ} {t : ℝ} (h : ∀ j, HasDerivAt (fun s => v s j) (u j) t) :
    partialRow F (Function.update b r (v t)) r u = ∑ j, D.d1 (v t) j * u j := by
  have h' : HasDerivAt (fun s => Function.update b r (v s)) (Pi.single r u) t := by
    refine hasDerivAt_pi.mpr fun i => ?_
    by_cases hi : i = r
    · simp only [hi,Function.update_self,Pi.single_eq_same]
      exact hasDerivAt_pi.mpr h
    · simp only [Function.update_of_ne hi,Pi.single_eq_of_ne hi]
      exact hasDerivAt_const _ _
  have hD := D.chain h
  simp_rw [hf] at hD
  exact (((H.smooth.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t h').unique hD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (P : Ensemble J E)

private def rows (t : ℝ) (x : Fin m → E) (r : Fin m) := P.mix t (x r)

private def motion (F : (Fin m → J → ℝ) → ℝ) (t : ℝ) (r : Fin m) (x : Fin m → E) :=
  partialRow F (rows P t x) r (P.velocity t (x r))

omit [Fintype J] in
private theorem rows_cont (t : ℝ) : Continuous (rows (m:=m) P t) :=
  continuous_pi fun r => (P.cont_mix t).comp (continuous_apply r)

private def envelope (P : Ensemble J E) (C : ℝ) (r : Fin m) (x : Fin m → E) :=
  ∑ j, C * (‖P.Q (x r) j‖ + ‖P.L (x r) j‖)

private lemma envelope_int (r : Fin m) :
    Integrable (envelope P C r) (iid (stdGaussian E) m) :=
  (measurePreserving_eval (fun _ : Fin m => stdGaussian E) r).integrable_comp_of_integrable
    (integrable_finsetSum _ fun j _ =>
      ((P.Q_integrable j).norm.add (P.L_integrable j).norm).const_mul C)

include H in
private lemma motion_bound (t : ℝ) (r : Fin m) (x : Fin m → E) :
    ‖motion P F t r x‖ ≤ envelope P C r x := by
  obtain ⟨D,hf,_⟩ := H.restrict (rows P t x) r
  have he := H.partial_eq _ _ D hf (P.mix_deriv t (x r))
  rw [show P.mix t (x r) = rows P t x r from rfl,Function.update_eq_self] at he
  unfold motion
  rw [he]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => dTerm_bound P D t j (x r))

include H in
private lemma motion_cont (t : ℝ) (r : Fin m) : Continuous (motion P F t r) :=
  H.partial_cont r (rows_cont P t) (by unfold Ensemble.velocity Ensemble.Q Ensemble.L; fun_prop)

include H in
private lemma motion_int (t : ℝ) (r : Fin m) :
    Integrable (motion P F t r) (iid (stdGaussian E) m) :=
  (envelope_int P r).mono' (H.motion_cont P t r).aestronglyMeasurable
    (.of_forall (H.motion_bound P t r))

include H in
private lemma energy_deriv (t : ℝ) :
    HasDerivAt (fun s => ∫ x, F (rows P s x) ∂iid (stdGaussian E) m)
      (∑ r, ∫ x, motion P F t r x ∂iid (stdGaussian E) m) t := by
  have hv (s) := (H.smooth.continuous.comp (rows_cont P s)).aestronglyMeasurable
    (μ := iid (stdGaussian E) m)
  obtain ⟨A,hA⟩ := H.growth
  have hsum : Integrable (fun x : Fin m → E => ∑ r, ‖P.mix t (x r)‖) (iid (stdGaussian E) m) :=
    integrable_finsetSum _ fun r _ => (measurePreserving_eval (fun _ : Fin m => stdGaussian E) r)
      |>.integrable_comp_of_integrable (P.mix_integrable t).norm
  rw [← integral_finsetSum _ (fun r _ => H.motion_int P t r)]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun s x => F (rows P s x)) (F' := fun s x => ∑ r, motion P F s r x) (x₀ := t)
    (s := Set.univ) univ_mem (.of_forall hv)
    ((hsum.add (integrable_const A)).mono' (hv t) (.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hA _))
    (Continuous.aestronglyMeasurable (continuous_finsetSum _ fun r _ => H.motion_cont P t r))
    (.of_forall fun x s _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun r _ => H.motion_bound P s r x))
    (integrable_finsetSum _ (fun r _ => envelope_int P r))
    (.of_forall fun x s _ => H.deriv_full (v := fun t => rows P t x)
      (u := fun r => P.velocity s (x r)) (fun r => P.mix_deriv s (x r)))).2

variable {R : E → ℝ}

include H in
private theorem single_row (hR : Integrable R (stdGaussian E)) (h0 : ∀ x, 0 ≤ R x)
    (h : ∀ x i j k, |P.triple x i j k| ≤ R x)
    (t : ℝ) (b : Fin m → J → ℝ) (r : Fin m) :
    ‖∫ x, partialRow F (Function.update b r (P.mix t x)) r (P.velocity t x) ∂stdGaussian E‖ ≤
      2 * ∫ x, w (Function.update b r (P.mix t x)) r * R x ∂stdGaussian E := by
  obtain ⟨D,hf,hD⟩ := H.restrict b r
  have hc : Continuous (fun x => Function.update b r (P.mix t x)) := by
    refine continuous_pi fun k => ?_
    by_cases hk : k = r
    · simp only [hk, Function.update_self]; exact P.cont_mix t
    · simp only [Function.update_of_ne hk]; exact continuous_const
  have hi := hR.bdd_mul ((H.continuous r).comp hc).aestronglyMeasurable
      (.of_forall fun x => H.bound (Function.update b r (P.mix t x)) r)
  simp_rw [fun x => H.partial_eq b r D hf (P.mix_deriv t x)]
  refine (P.slope_bound D t hR h).trans (mul_le_mul_of_nonneg_left
    (integral_mono_of_nonneg (.of_forall fun x => ?_) hi (.of_forall fun x => ?_)) zero_le_two)
  · exact mul_nonneg (by unfold SoftTest.m3; positivity) (h0 x)
  · exact mul_le_mul_of_nonneg_right (hD _) (h0 x)

private theorem redraw {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (r : Fin m) :
    MeasurePreserving (fun p : (Fin m → X) × X => Function.update p.1 r p.2)
      ((iid μ m).prod μ) (iid μ m) := by
  cases m with
  | zero => exact Fin.elim0 r
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) r
    have he : MeasurePreserving e (iid μ (n+1)) (μ.prod (iid μ n)) :=
      measurePreserving_piFinSuccAbove (fun _ => μ) r
    have h := (he.symm e).comp (Measure.measurePreserving_swap.comp (measurePreserving_snd.comp
      ((measurePreserving_prodAssoc μ (iid μ n) μ).comp (he.prod (MeasurePreserving.id μ)))))
    convert h using 1
    funext p
    exact (Fin.insertNth_removeNth r _ _).symm

omit [Fintype J] in
private theorem rows_update (t : ℝ) (x : Fin m → E) (r : Fin m) (y : E) :
    rows P t (Function.update x r y) = Function.update (rows P t x) r (P.mix t y) := by
  funext k
  by_cases h : k = r
  · simp [h,rows]
  · simp [rows,Function.update_of_ne h]

private def cost (w : (Fin m → J → ℝ) → Fin m → ℝ) (R : E → ℝ)
    (t : ℝ) (r : Fin m) (x : Fin m → E) := w (rows P t x) r * R (x r)

include H in
private theorem cost_int (hR : Integrable R (stdGaussian E)) (t : ℝ) (r : Fin m) :
    Integrable (cost P w R t r) (iid (stdGaussian E) m) := by
  have hi : Integrable (fun x : Fin m → E => R (x r)) (iid (stdGaussian E) m) :=
    (measurePreserving_eval (fun _ : Fin m => stdGaussian E) r).integrable_comp_of_integrable hR
  exact hi.bdd_mul ((H.continuous r).comp (rows_cont P t)).aestronglyMeasurable
    (.of_forall fun _ => H.bound _ r)

include H in
private theorem motion_estimate (hR : Integrable R (stdGaussian E)) (h0 : ∀ x, 0 ≤ R x)
    (h : ∀ x i j k, |P.triple x i j k| ≤ R x)
    (t : ℝ) (r : Fin m) :
    ‖∫ x, motion P F t r x ∂iid (stdGaussian E) m‖ ≤
      2 * ∫ x, cost P w R t r x ∂iid (stdGaussian E) m := by
  have hf := H.motion_int P t r
  have hg := H.cost_int P hR t r
  have hi : Integrable (fun x => ∫ y, cost P w R t r (Function.update x r y) ∂stdGaussian E)
      (iid (stdGaussian E) m) :=
    ((redraw (stdGaussian E) r).integrable_comp_of_integrable hg).integral_prod_left
  rw [TighterWindow.integral_pi_update _ r hf, TighterWindow.integral_pi_update _ r hg,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul 2) (.of_forall fun x => ?_)
  simp only [motion,cost,rows_update,Function.update_self]
  exact H.single_row P hR h0 h t (rows P t x) r

include H in
/-- Simultaneous comparison for any smooth statistic with controlled row derivatives.
The same bound on the sum of the weighted contractions works along the entire path. -/
theorem compare (hR : Integrable R (stdGaussian E)) (h0 : ∀ x, 0 ≤ R x)
    (h : ∀ x i j k, |P.triple x i j k| ≤ R x)
    {M : (Fin m → E) → ℝ} (hM : Integrable M (iid (stdGaussian E) m))
    (hcost : ∀ x b, (∑ r, w b r * R (x r)) ≤ M x) :
    |(∫ x, F (fun r => P.L (x r)) ∂iid (stdGaussian E) m) -
      (∫ x, F (fun r => P.Q (x r)) ∂iid (stdGaussian E) m)| ≤
        4 * ∫ x, M x ∂iid (stdGaussian E) m := by
  have hsum (t) : ‖∑ r, ∫ x, motion P F t r x ∂iid (stdGaussian E) m‖ ≤
      2 * ∫ x, M x ∂iid (stdGaussian E) m := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ =>
      H.motion_estimate P hR h0 h t r).trans ?_)
    rw [← Finset.mul_sum,← integral_finsetSum _ (fun r _ => H.cost_int P hR t r)]
    exact mul_le_mul_of_nonneg_left
      (integral_mono (integrable_finsetSum _ (fun r _ => H.cost_int P hR t r))
        hM (fun x => hcost x (rows P t x))) zero_le_two
  have hp : 0 < π/2 := by positivity
  have hu := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := π/2) (f := fun t => ∫ x, F (rows P t x) ∂iid (stdGaussian E) m)
    (fun t _ => (H.energy_deriv P t).hasDerivWithinAt)
    (fun t _ => hsum t) (π/2) ⟨hp.le,le_rfl⟩
  have hq : P.mix 0 = P.Q := by ext x i; simp [Ensemble.mix]
  have hl : P.mix (π/2) = P.L := by ext x i; simp [Ensemble.mix]
  unfold rows at hu
  rw [hq,hl,Real.norm_eq_abs,sub_zero] at hu
  have hv := mul_le_mul_of_nonneg_left (show π/2 ≤ 2 by linarith [Real.pi_le_four])
    ((norm_nonneg _).trans (hsum 0))
  exact hu.trans (hv.trans_eq (by ring))

end RowTest
end EllipsoidFitting.CriticalCLT.Offset
