import roadmap.ellipsoid_clt_separator_slope

/-!
# Interpolation for simultaneous rows of a smooth min-max

At a common interpolation time the third derivative bounds carry the
same outer Gibbs weights. Integrating a single row conditionally and
then summing preserves these weights.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Separator.Soft
open Offset
open private dTerm slope mean_deriv_of_integrable growth_integrable from roadmap.ellipsoid_clt_offset_interpolation

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {m : ℕ} {z : I → Fin m → ℝ} {β ε : ℝ} (P : Ensemble J E)

private def rows (t : ℝ) (x : Fin m → E) (r : Fin m) := P.mix t (x r)

private def value (z : I → Fin m → ℝ) (β t : ℝ) (x : Fin m → E) := full z β (rows P t x)

private def motion (z : I → Fin m → ℝ) (β t : ℝ) (r : Fin m) (x : Fin m → E) :=
  dRow z β (rows P t x) r (P.velocity t (x r))

private def oneEnvelope (x : E) := ∑ j, (‖P.Q x j‖ + ‖P.L x j‖)

omit [Nonempty J] in
private theorem oneEnvelope_int : Integrable (oneEnvelope P) (stdGaussian E) := by
  unfold oneEnvelope
  exact integrable_finsetSum _ fun j _ => (P.Q_integrable j).norm.add (P.L_integrable j).norm

private def envelope (r : Fin m) (x : Fin m → E) := oneEnvelope P (x r)

omit [Nonempty J] in
private theorem envelope_int (r : Fin m) : Integrable (envelope P r) (iid (stdGaussian E) m) :=
  (measurePreserving_eval (fun _ : Fin m => stdGaussian E) r).integrable_comp_of_integrable
    (oneEnvelope_int P)

omit [Fintype J] [Nonempty J] in
private theorem rows_cont (t : ℝ) : Continuous (rows (m:=m) P t) :=
  continuous_pi fun r => (P.cont_mix t).comp (continuous_apply r)

private theorem value_int (hz : ∀ i r, |z i r| ≤ 1) (hβ : 0 < β) (t : ℝ) :
    Integrable (value P z β t) (iid (stdGaussian E) m) := by
  have hi : Integrable (fun x : Fin m → E => ∑ r, ‖P.mix t (x r)‖) (iid (stdGaussian E) m) :=
    integrable_finsetSum _ fun r _ => (measurePreserving_eval (fun _ : Fin m => stdGaussian E) r)
      |>.integrable_comp_of_integrable (P.mix_integrable t).norm
  refine ((hi.add (integrable_const (log (Fintype.card J) / β))).add
    (integrable_const (log (Fintype.card I) / β))).mono'
    (((full_contDiff z β).continuous.comp (rows_cont P t)).aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact full_abs hz hβ (rows P t x)

private theorem motion_cont (z : I → Fin m → ℝ) (β t : ℝ) (r : Fin m) :
    Continuous (motion P z β t r) := by
  refine dRow_cont z β r (rows_cont P t) ?_
  unfold Ensemble.velocity Ensemble.Q Ensemble.L
  fun_prop

private theorem motion_bound (hz : ∀ i r, |z i r| ≤ 1) (hβ : 0 < β) (t : ℝ)
    (r : Fin m) (x : Fin m → E) :
    ‖motion P z β t r x‖ ≤ envelope P r x := by
  classical
  refine (dRow_bound hz hβ (rows P t x) r (P.velocity t (x r))).trans
    (Finset.sum_le_sum fun j _ => ?_)
  unfold Ensemble.velocity
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_neg, Real.norm_eq_abs (sin t), Real.norm_eq_abs (cos t)]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _))
    (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _))

private theorem motion_int (hz : ∀ i r, |z i r| ≤ 1) (hβ : 0 < β) (t : ℝ) (r : Fin m) :
    Integrable (motion P z β t r) (iid (stdGaussian E) m) :=
  (envelope_int P r).mono' (motion_cont P z β t r).aestronglyMeasurable
    (.of_forall (motion_bound P hz hβ t r))

private def energy (z : I → Fin m → ℝ) (β t : ℝ) :=
  ∫ x, value P z β t x ∂iid (stdGaussian E) m

private theorem energy_deriv (hz : ∀ i r, |z i r| ≤ 1) (hβ : 0 < β) (t : ℝ) :
    HasDerivAt (energy P z β)
      (∑ r, ∫ x, motion P z β t r x ∂iid (stdGaussian E) m) t := by
  have hi : Integrable (fun x => ∑ r, envelope P r x) (iid (stdGaussian E) m) :=
    integrable_finsetSum _ fun r _ => envelope_int P r
  rw [← integral_finsetSum _ (fun r _ => motion_int P hz hβ t r)]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=value P z β) (F' := fun s x => ∑ r, motion P z β s r x) (x₀ := t)
    (s := Set.univ) univ_mem
    (.of_forall fun s => (value_int P hz hβ s).aestronglyMeasurable)
    (value_int P hz hβ t)
    (Continuous.aestronglyMeasurable (continuous_finsetSum _ fun r _ => motion_cont P z β t r))
    (.of_forall fun x s _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun r _ => motion_bound P hz hβ s r x))
    hi (.of_forall fun x s _ => deriv_full z β (v := fun t => rows P t x)
      (w := fun r => P.velocity s (x r)) (fun r => P.mix_deriv s (x r)))).2

private theorem mass_update [DecidableEq J] (hz : ∀ i r, |z i r| ≤ 1) (hβ : 0 < β)
    (b : Fin m → J → ℝ) (r : Fin m) (u : J → ℝ) :
    (derivatives (offset z b r) hβ (a:=fun i => z i r) (fun i => hz i r)).mass u ≤
      cubic z β (Function.update b r u) r := by
  have ho : offset z (Function.update b r u) r = offset z b r := by
    funext i j
    exact Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have h := mass_le_cubic z hβ (Function.update b r u) r
  rw [rowTest,ho,Function.update_self] at h
  exact h

omit [Nonempty J] in
private theorem cubic_bound (hn : ∀ i, (∑ r, z i r ^ 2) = 1) (he : ∀ i r, |z i r| ≤ ε)
    (β : ℝ) (b : Fin m → J → ℝ) (r : Fin m) : ‖cubic z β b r‖ ≤ 24*β^2*ε := by
  rw [Real.norm_of_nonneg (cubic_nonneg _ _ _ _)]
  exact (Finset.single_le_sum (f := cubic z β b) (fun k _ => cubic_nonneg _ _ _ k)
    (Finset.mem_univ r)).trans (cubic_sum z β b hn he)

variable {R : E → ℝ}

private theorem single_row (hn : ∀ i, (∑ r, z i r ^ 2) = 1) (he : ∀ i r, |z i r| ≤ ε)
    (hz : ∀ i r, |z i r| ≤ 1) (hβ : 0 < β)
    (hR : Integrable R (stdGaussian E)) (h0 : ∀ x, 0 ≤ R x)
    (h : ∀ x i j k, |P.triple x i j k| ≤ R x)
    (t : ℝ) (b : Fin m → J → ℝ) (r : Fin m) :
    ‖∫ x, dRow z β (Function.update b r (P.mix t x)) r (P.velocity t x) ∂stdGaussian E‖ ≤
      2 * ∫ x, cubic z β (Function.update b r (P.mix t x)) r * R x ∂stdGaussian E := by
  classical
  let D := derivatives (offset z b r) hβ (a:=fun i => z i r) (fun i => hz i r)
  have heq (x : E) :
      dRow z β (Function.update b r (P.mix t x)) r (P.velocity t x) =
        ∑ j, dTerm P D t j x := by
    have h1 := (rowTest z b hβ r).chain (P.mix_deriv t x)
    simp_rw [rowTest_update] at h1
    exact (deriv_dRow z β b r (P.mix_deriv t x)).unique h1
  have hc : Continuous (fun x => Function.update b r (P.mix t x)) := by
    refine continuous_pi fun k => ?_
    by_cases hk : k = r
    · simp only [hk, Function.update_self]; exact P.cont_mix t
    · simp only [Function.update_of_ne hk]; exact continuous_const
  have hi : Integrable (fun x => cubic z β (Function.update b r (P.mix t x)) r * R x)
      (stdGaussian E) :=
    hR.bdd_mul ((cubic_cont z β r).comp hc).aestronglyMeasurable
      (.of_forall fun _ => cubic_bound hn he _ _ _)
  have hu := P.deriv_bound D t hR h
  rw [(mean_deriv_of_integrable P D t (growth_integrable P D t)).deriv] at hu
  simp_rw [heq]
  refine hu.trans (mul_le_mul_of_nonneg_left
    (integral_mono_of_nonneg (.of_forall fun x => ?_) hi (.of_forall fun x => ?_)) zero_le_two)
  · exact mul_nonneg (by unfold Derivatives.mass; positivity) (h0 x)
  · exact mul_le_mul_of_nonneg_right (mass_update hz hβ b r _) (h0 x)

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

omit [Fintype J] [Nonempty J] in
private theorem rows_update (t : ℝ) (x : Fin m → E) (r : Fin m) (y : E) :
    rows P t (Function.update x r y) = Function.update (rows P t x) r (P.mix t y) := by
  funext k
  by_cases h : k = r
  · simp [h,rows]
  · simp [rows,Function.update_of_ne h]

private def cost (z : I → Fin m → ℝ) (β : ℝ) (R : E → ℝ) (t : ℝ) (r : Fin m) (x : Fin m → E) :=
  cubic z β (rows P t x) r * R (x r)

private theorem cost_int (hn : ∀ i, (∑ r, z i r ^ 2) = 1) (he : ∀ i r, |z i r| ≤ ε)
    (β : ℝ) (hR : Integrable R (stdGaussian E)) (t : ℝ) (r : Fin m) :
    Integrable (cost P z β R t r) (iid (stdGaussian E) m) := by
  have hi : Integrable (fun x : Fin m → E => R (x r)) (iid (stdGaussian E) m) :=
    (measurePreserving_eval (fun _ : Fin m => stdGaussian E) r).integrable_comp_of_integrable hR
  exact hi.bdd_mul ((cubic_cont z β r).comp (rows_cont P t)).aestronglyMeasurable
    (.of_forall fun _ => cubic_bound hn he _ _ _)

private theorem motion_estimate (hn : ∀ i, (∑ r, z i r ^ 2) = 1) (he : ∀ i r, |z i r| ≤ ε)
    (hz : ∀ i r, |z i r| ≤ 1) (hβ : 0 < β)
    (hR : Integrable R (stdGaussian E)) (h0 : ∀ x, 0 ≤ R x)
    (h : ∀ x i j k, |P.triple x i j k| ≤ R x)
    (t : ℝ) (r : Fin m) :
    ‖∫ x, motion P z β t r x ∂iid (stdGaussian E) m‖ ≤
      2 * ∫ x, cost P z β R t r x ∂iid (stdGaussian E) m := by
  have hf := motion_int P hz hβ t r
  have hg := cost_int P hn he β hR t r
  have hi : Integrable (fun x => ∫ y, cost P z β R t r (Function.update x r y) ∂stdGaussian E)
      (iid (stdGaussian E) m) :=
    ((redraw (stdGaussian E) r).integrable_comp_of_integrable hg).integral_prod_left
  rw [TighterWindow.integral_pi_update _ r hf, TighterWindow.integral_pi_update _ r hg,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul 2) (.of_forall fun x => ?_)
  simp only [motion,cost,rows_update,Function.update_self]
  exact single_row P hn he hz hβ hR h0 h t (rows P t x) r

private theorem motion_sum (hn : ∀ i, (∑ r, z i r ^ 2) = 1) (he : ∀ i r, |z i r| ≤ ε)
    (hz : ∀ i r, |z i r| ≤ 1) (hβ : 0 < β)
    (hR : Integrable R (stdGaussian E)) (h0 : ∀ x, 0 ≤ R x)
    (h : ∀ x i j k, |P.triple x i j k| ≤ R x)
    {M : (Fin m → E) → ℝ} (hM : Integrable M (iid (stdGaussian E) m))
    (hM0 : ∀ x, 0 ≤ M x) (hMR : ∀ x r, R (x r) ≤ M x) (t : ℝ) :
    ‖∑ r, ∫ x, motion P z β t r x ∂iid (stdGaussian E) m‖ ≤
      2 * ((24*β^2*ε) * ∫ x, M x ∂iid (stdGaussian E) m) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ =>
    motion_estimate P hn he hz hβ hR h0 h t r).trans ?_)
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun r _ => cost_int P hn he β hR t r)]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ (fun r _ => cost_int P hn he β hR t r))
    (hM.const_mul _) fun x => ?_
  calc _ ≤ ∑ r, cubic z β (rows P t x) r * M x := Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left (hMR x r) (cubic_nonneg _ _ _ _)
       _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (cubic_sum z β _ hn he) (hM0 x)

/-- The comparison error does not contain the number of rows. Only the
largest triple contraction and the maximum coordinate of a unit direction
enter. -/
theorem compare (hn : ∀ i, (∑ r, z i r ^ 2) = 1) (he : ∀ i r, |z i r| ≤ ε)
    (hε : 0 ≤ ε) (hβ : 0 < β)
    (hR : Integrable R (stdGaussian E)) (h0 : ∀ x, 0 ≤ R x)
    (h : ∀ x i j k, |P.triple x i j k| ≤ R x)
    {M : (Fin m → E) → ℝ} (hM : Integrable M (iid (stdGaussian E) m))
    (hM0 : ∀ x, 0 ≤ M x) (hMR : ∀ x r, R (x r) ≤ M x) :
    (∫ x, full z β (fun r => P.L (x r)) ∂iid (stdGaussian E) m) ≤
      (∫ x, full z β (fun r => P.Q (x r)) ∂iid (stdGaussian E) m) +
        96 * β^2 * ε * ∫ x, M x ∂iid (stdGaussian E) m := by
  have hz (i : I) (r : Fin m) : |z i r| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs,one_pow,← hn i]
    exact Finset.single_le_sum (f := fun k => z i k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
  have hp : 0 < π/2 := by positivity
  have hu := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := π/2) (f := energy P z β)
    (fun t _ => (energy_deriv P hz hβ t).hasDerivWithinAt)
    (fun t _ => motion_sum P hn he hz hβ hR h0 h hM hM0 hMR t) (π/2) ⟨hp.le,le_rfl⟩
  have hq : P.mix 0 = P.Q := by ext x i; simp [Ensemble.mix]
  have hl : P.mix (π/2) = P.L := by ext x i; simp [Ensemble.mix]
  unfold energy value rows at hu
  rw [hq,hl,Real.norm_eq_abs,sub_zero] at hu
  have hv := mul_le_mul_of_nonneg_left (show π/2 ≤ 2 by linarith [Real.pi_le_four])
    (mul_nonneg zero_le_two (mul_nonneg (show 0 ≤ 24*β^2*ε by positivity)
      (integral_nonneg (μ := iid (stdGaussian E) m) hM0)))
  linarith only [(le_abs_self _).trans hu,hv]

end EllipsoidFitting.CriticalCLT.Separator.Soft
