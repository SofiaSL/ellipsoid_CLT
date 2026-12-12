import tighter.gordon_kahane

/-!
# Gordon's Gaussian min-max comparison

`gordon_comparison`: for centered Gaussian vectors `X = A g`, `Y = B h` indexed by `I × J` with
equal variances, smaller covariances inside each row (`AAᵀ ≤ BBᵀ` on pairs `(i,j),(i,j')`) and
larger covariances across rows (`BBᵀ ≤ AAᵀ` on pairs `(i,j),(i',j')`, `i ≠ i'`),

  `P(∀ i, ∃ j, c_{ij} ≤ Y_{ij}) ≤ P(∀ i, ∃ j, c_{ij} ≤ X_{ij})`.

Proof: Kahane's comparison (`kahane_comparison`) applied to the smooth functions
`F(x) = ∏_i (1 - ∏_j h_{ij}(x_{ij}))` with `h_{ij}` smooth nonincreasing approximations of the
indicator of `(-∞, c_{ij})`, followed by dominated convergence.
-/

namespace EllipsoidFitting.TighterWindow

open MeasureTheory ProbabilityTheory Real Matrix Filter Topology
open scoped ContDiff

/-! ### The smooth step and its derivatives -/

/-- First derivative of `Real.smoothTransition`. -/
noncomputable def step1 : ℝ → ℝ := deriv smoothTransition

/-- Second derivative of `Real.smoothTransition`. -/
noncomputable def step2 : ℝ → ℝ := deriv step1

lemma step_diff : Differentiable ℝ smoothTransition ∧ ContDiff ℝ ∞ step1 :=
  contDiff_infty_iff_deriv.1 (smoothTransition.contDiff (n := ⊤))

lemma step1_diff : Differentiable ℝ step1 ∧ ContDiff ℝ ∞ step2 :=
  contDiff_infty_iff_deriv.1 step_diff.2

lemma hasDerivAt_smoothTransition (x : ℝ) : HasDerivAt smoothTransition (step1 x) x :=
  (step_diff.1 x).hasDerivAt

lemma hasDerivAt_step1 (x : ℝ) : HasDerivAt step1 (step2 x) x :=
  (step1_diff.1 x).hasDerivAt

lemma continuous_step2 : Continuous step2 := step1_diff.2.continuous

lemma step1_eq_zero {x : ℝ} (hx : x < 0 ∨ 1 < x) : step1 x = 0 := by
  rcases hx with hx | hx
  · have h : smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      (eventually_lt_nhds hx).mono fun y hy => smoothTransition.zero_of_nonpos hy.le
    simp [step1, h.deriv_eq]
  · have h : smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      (eventually_gt_nhds hx).mono fun y hy => smoothTransition.one_of_one_le hy.le
    simp [step1, h.deriv_eq]

lemma step2_eq_zero {x : ℝ} (hx : x < 0 ∨ 1 < x) : step2 x = 0 := by
  rcases hx with hx | hx
  · have h : step1 =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      (eventually_lt_nhds hx).mono fun y hy => step1_eq_zero (Or.inl hy)
    simp [step2, h.deriv_eq]
  · have h : step1 =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      (eventually_gt_nhds hx).mono fun y hy => step1_eq_zero (Or.inr hy)
    simp [step2, h.deriv_eq]

lemma exists_bound_of_vanishing {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ x, x < 0 ∨ 1 < x → f x = 0) : ∃ M, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · exact (by simpa [Real.norm_eq_abs] using hM x hx : |f x| ≤ M).trans (le_max_left _ _)
  · have : x < 0 ∨ 1 < x := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hx; exact hx
    rw [h0 x this, abs_zero]; exact le_max_right _ _

lemma nonneg_deriv_of_monotone {f : ℝ → ℝ} (hf : Monotone f) {x f' : ℝ}
    (h : HasDerivAt f f' x) : 0 ≤ f' := by
  have ht := (hasDerivAt_iff_tendsto_slope.1 h).mono_left
    (nhdsWithin_mono x (fun y (hy : y ∈ Set.Ioi x) => (show y ≠ x from hy.ne')))
  refine ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun y (hy : x < y) => ?_)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 (hf hy.le)) (sub_nonneg.2 hy.le)

lemma step1_nonneg (x : ℝ) : 0 ≤ step1 x :=
  nonneg_deriv_of_monotone smoothTransition.monotone (hasDerivAt_smoothTransition x)

/-! ### Product rule in coefficient form -/

section Prod

variable {ι : Type*} [Fintype ι]

lemma hasFDerivAt_prod_coeff {κ : Type*} [DecidableEq κ] (s : Finset κ)
    {G : κ → (ι → ℝ) → ℝ} {g : κ → ι → (ι → ℝ) → ℝ} {x : ι → ℝ}
    (h : ∀ k ∈ s, HasFDerivAt (G k)
      (∑ b, g k b x • (ContinuousLinearMap.proj b : (ι → ℝ) →L[ℝ] ℝ)) x) :
    HasFDerivAt (fun y => ∏ k ∈ s, G k y)
      (∑ b, (∑ k ∈ s, (∏ j ∈ s.erase k, G j x) * g k b x) •
        (ContinuousLinearMap.proj b : (ι → ℝ) →L[ℝ] ℝ)) x := by
  refine (HasFDerivAt.finsetProd h).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul', Finset.sum_apply,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring

lemma hasFDerivAt_coord_comp {f f' : ℝ → ℝ} (a : ι) [DecidableEq ι] {x : ι → ℝ}
    (h : HasDerivAt f (f' (x a)) (x a)) :
    HasFDerivAt (fun y : ι → ℝ => f (y a))
      (∑ b, (if b = a then f' (x a) else 0) • (ContinuousLinearMap.proj b : (ι → ℝ) →L[ℝ] ℝ))
      x := by
  have := HasDerivAt.comp_hasFDerivAt (f := fun y : ι → ℝ => y a) x h ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a).hasFDerivAt)
  refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [ContinuousLinearMap.coe_sum', Finset.sum_apply]

end Prod

lemma hasFDerivAt_mul_coeff {ι : Type*} [Fintype ι] {c d : (ι → ℝ) → ℝ} {cc dd : ι → ℝ}
    {x : ι → ℝ}
    (hc : HasFDerivAt c (∑ b, cc b • (ContinuousLinearMap.proj b : (ι → ℝ) →L[ℝ] ℝ)) x)
    (hd : HasFDerivAt d (∑ b, dd b • (ContinuousLinearMap.proj b : (ι → ℝ) →L[ℝ] ℝ)) x) :
    HasFDerivAt (fun y => c y * d y)
      (∑ b, (cc b * d x + c x * dd b) • (ContinuousLinearMap.proj b : (ι → ℝ) →L[ℝ] ℝ)) x := by
  refine (hc.mul hd).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

lemma hasFDerivAt_neg_coeff {ι : Type*} [Fintype ι] {c : (ι → ℝ) → ℝ} {cc : ι → ℝ}
    {x : ι → ℝ}
    (hc : HasFDerivAt c (∑ b, cc b • (ContinuousLinearMap.proj b : (ι → ℝ) →L[ℝ] ℝ)) x) :
    HasFDerivAt (fun y => -c y)
      (∑ b, (-cc b) • (ContinuousLinearMap.proj b : (ι → ℝ) →L[ℝ] ℝ)) x := by
  refine hc.neg.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [Finset.sum_apply]

lemma hasFDerivAt_const_sub_coeff {ι : Type*} [Fintype ι] {c : (ι → ℝ) → ℝ} {cc : ι → ℝ}
    {x : ι → ℝ}
    (hc : HasFDerivAt c (∑ b, cc b • (ContinuousLinearMap.proj b : (ι → ℝ) →L[ℝ] ℝ)) x) :
    HasFDerivAt (fun y => 1 - c y)
      (∑ b, (-cc b) • (ContinuousLinearMap.proj b : (ι → ℝ) →L[ℝ] ℝ)) x := by
  refine (hc.const_sub 1).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [Finset.sum_apply]

/-! ### The smoothed Gordon functional -/

section Smooth

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (h h1 h2 : I × J → ℝ → ℝ)

/-- Partial row product `∏_{j ∈ s} h_{ij}(x_{ij})`. -/
noncomputable def rowProd (i : I) (s : Finset J) (x : I × J → ℝ) : ℝ :=
  ∏ j ∈ s, h (i, j) (x (i, j))

/-- Row factor `1 - ∏_j h_{ij}(x_{ij})`. -/
noncomputable def rowFac (i : I) (x : I × J → ℝ) : ℝ := 1 - rowProd h i Finset.univ x

/-- Partial product of row factors. -/
noncomputable def facProd (s : Finset I) (x : I × J → ℝ) : ℝ := ∏ i ∈ s, rowFac h i x

/-- The smoothed Gordon functional `∏_i (1 - ∏_j h_{ij}(x_{ij}))`. -/
noncomputable def gordonF (x : I × J → ℝ) : ℝ := facProd h Finset.univ x

/-- Its gradient. -/
noncomputable def gordonDF (a : I × J) (x : I × J → ℝ) : ℝ :=
  -(facProd h (Finset.univ.erase a.1) x *
    (rowProd h a.1 (Finset.univ.erase a.2) x * h1 a (x a)))

/-- Its Hessian. -/
noncomputable def gordonD2F (a b : I × J) (x : I × J → ℝ) : ℝ :=
  -((if b.1 ∈ Finset.univ.erase a.1 then
        facProd h ((Finset.univ.erase a.1).erase b.1) x *
          (-(rowProd h b.1 (Finset.univ.erase b.2) x * h1 b (x b))) else 0) *
      (rowProd h a.1 (Finset.univ.erase a.2) x * h1 a (x a)) +
    facProd h (Finset.univ.erase a.1) x *
      ((if b.1 = a.1 ∧ b.2 ∈ Finset.univ.erase a.2 then
          rowProd h a.1 ((Finset.univ.erase a.2).erase b.2) x * h1 b (x b) else 0) * h1 a (x a) +
        rowProd h a.1 (Finset.univ.erase a.2) x * (if b = a then h2 a (x a) else 0)))

variable {h h1 h2}

lemma hasFDerivAt_rowProd (hd : ∀ p t, HasDerivAt (h p) (h1 p t) t) (i : I) (s : Finset J)
    (x : I × J → ℝ) :
    HasFDerivAt (rowProd h i s)
      (∑ b, (if b.1 = i ∧ b.2 ∈ s then rowProd h i (s.erase b.2) x * h1 b (x b) else 0) •
        (ContinuousLinearMap.proj b : (I × J → ℝ) →L[ℝ] ℝ)) x := by
  have := hasFDerivAt_prod_coeff s (G := fun j y => h (i, j) (y (i, j)))
    (g := fun j b x => if b = (i, j) then h1 (i, j) (x (i, j)) else 0) (x := x)
    (fun j _ => hasFDerivAt_coord_comp (i, j) (hd (i, j) (x (i, j))))
  refine this.congr_fderiv (Finset.sum_congr rfl fun b _ => ?_)
  congr 1
  symm
  · obtain ⟨b1, b2⟩ := b
    by_cases hb : b1 = i ∧ b2 ∈ s
    · obtain ⟨rfl, hb2⟩ := hb
      rw [if_pos ⟨rfl, hb2⟩, Finset.sum_eq_single b2]
      · simp [rowProd]
      · intro j _ hj; simp [Ne.symm hj]
      · intro h'; exact absurd hb2 h'
    · rw [if_neg hb]
      refine (Finset.sum_eq_zero fun j hj => ?_).symm
      rw [if_neg, mul_zero]
      rintro ⟨⟩
      exact hb ⟨rfl, hj⟩

lemma hasFDerivAt_facProd (hd : ∀ p t, HasDerivAt (h p) (h1 p t) t) (s : Finset I)
    (x : I × J → ℝ) :
    HasFDerivAt (facProd h s)
      (∑ b, (if b.1 ∈ s then facProd h (s.erase b.1) x *
          (-(rowProd h b.1 (Finset.univ.erase b.2) x * h1 b (x b))) else 0) •
        (ContinuousLinearMap.proj b : (I × J → ℝ) →L[ℝ] ℝ)) x := by
  have := hasFDerivAt_prod_coeff s (G := fun i y => rowFac h i y)
    (g := fun i b x => -(if b.1 = i ∧ b.2 ∈ Finset.univ then
      rowProd h i (Finset.univ.erase b.2) x * h1 b (x b) else 0)) (x := x)
    (fun i _ => hasFDerivAt_const_sub_coeff (hasFDerivAt_rowProd hd i Finset.univ x))
  refine this.congr_fderiv (Finset.sum_congr rfl fun b _ => ?_)
  congr 1
  symm
  · obtain ⟨b1, b2⟩ := b
    by_cases hb : b1 ∈ s
    · rw [if_pos hb, Finset.sum_eq_single b1]
      · simp [facProd]
      · intro i _ hi; simp [Ne.symm hi]
      · intro h'; exact absurd hb h'
    · rw [if_neg hb]
      refine (Finset.sum_eq_zero fun i hi => ?_).symm
      have : ¬ b1 = i := fun e => hb (e ▸ hi)
      simp [this]

lemma hasFDerivAt_gordonF (hd : ∀ p t, HasDerivAt (h p) (h1 p t) t) (x : I × J → ℝ) :
    HasFDerivAt (gordonF h)
      (∑ a, gordonDF h h1 a x • (ContinuousLinearMap.proj a : (I × J → ℝ) →L[ℝ] ℝ)) x := by
  have := hasFDerivAt_facProd hd Finset.univ x
  refine this.congr_fderiv (Finset.sum_congr rfl fun b _ => ?_)
  congr 1
  simp [gordonDF]

lemma hasFDerivAt_gordonDF (hd : ∀ p t, HasDerivAt (h p) (h1 p t) t)
    (hd1 : ∀ p t, HasDerivAt (h1 p) (h2 p t) t) (a : I × J) (x : I × J → ℝ) :
    HasFDerivAt (gordonDF h h1 a)
      (∑ b, gordonD2F h h1 h2 a b x • (ContinuousLinearMap.proj b : (I × J → ℝ) →L[ℝ] ℝ)) x := by
  have hQ := hasFDerivAt_rowProd hd a.1 (Finset.univ.erase a.2) x
  have hh1 := hasFDerivAt_coord_comp a (hd1 a (x a)) (f := h1 a)
  have hS := hasFDerivAt_facProd hd (Finset.univ.erase a.1) x
  have := hasFDerivAt_neg_coeff (hasFDerivAt_mul_coeff hS (hasFDerivAt_mul_coeff hQ hh1))
  exact this

lemma abs_mul_le_of_abs_le_one {u v K : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ K) : |u * v| ≤ K := by
  rw [abs_mul]; nlinarith [abs_nonneg u, abs_nonneg v]

section Bounds

variable (h0 : ∀ p t, 0 ≤ h p t) (hle : ∀ p t, h p t ≤ 1)
include h0 hle

lemma rowProd_mem (i : I) (s : Finset J) (x : I × J → ℝ) :
    0 ≤ rowProd h i s x ∧ rowProd h i s x ≤ 1 :=
  ⟨Finset.prod_nonneg fun j _ => h0 _ _,
    Finset.prod_le_one₀ (fun j _ => h0 _ _) (fun j _ => hle _ _)⟩

lemma rowFac_mem (i : I) (x : I × J → ℝ) : 0 ≤ rowFac h i x ∧ rowFac h i x ≤ 1 := by
  have := rowProd_mem h0 hle i Finset.univ x
  unfold rowFac; constructor <;> linarith [this.1, this.2]

lemma facProd_mem (s : Finset I) (x : I × J → ℝ) : 0 ≤ facProd h s x ∧ facProd h s x ≤ 1 :=
  ⟨Finset.prod_nonneg fun i _ => (rowFac_mem h0 hle i x).1,
    Finset.prod_le_one₀ (fun i _ => (rowFac_mem h0 hle i x).1)
      (fun i _ => (rowFac_mem h0 hle i x).2)⟩

lemma abs_rowProd_le (i : I) (s : Finset J) (x : I × J → ℝ) : |rowProd h i s x| ≤ 1 := by
  have := rowProd_mem h0 hle i s x; rw [abs_le]; constructor <;> linarith [this.1, this.2]

lemma abs_facProd_le (s : Finset I) (x : I × J → ℝ) : |facProd h s x| ≤ 1 := by
  have := facProd_mem h0 hle s x; rw [abs_le]; constructor <;> linarith [this.1, this.2]

lemma abs_gordonF_le (x : I × J → ℝ) : |gordonF h x| ≤ 1 := abs_facProd_le h0 hle _ x

variable {M : ℝ} (hM1 : ∀ p t, |h1 p t| ≤ M)
include hM1

lemma abs_gordonDF_le (a : I × J) (x : I × J → ℝ) : |gordonDF h h1 a x| ≤ M := by
  unfold gordonDF
  rw [abs_neg]
  exact abs_mul_le_of_abs_le_one (abs_facProd_le h0 hle _ x)
    (abs_mul_le_of_abs_le_one (abs_rowProd_le h0 hle _ _ x) (hM1 _ _))

lemma abs_gordonD2F_le (hM2 : ∀ p t, |h2 p t| ≤ M) (a b : I × J) (x : I × J → ℝ) :
    |gordonD2F h h1 h2 a b x| ≤ M * M + (M * M + M) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hM1 a 0)
  have hQa : |rowProd h a.1 (Finset.univ.erase a.2) x * h1 a (x a)| ≤ M :=
    abs_mul_le_of_abs_le_one (abs_rowProd_le h0 hle _ _ x) (hM1 _ _)
  have e1 : |(if b.1 ∈ Finset.univ.erase a.1 then
        facProd h ((Finset.univ.erase a.1).erase b.1) x *
          (-(rowProd h b.1 (Finset.univ.erase b.2) x * h1 b (x b))) else 0)| ≤ M := by
    split_ifs
    · exact abs_mul_le_of_abs_le_one (abs_facProd_le h0 hle _ x) (by
        rw [abs_neg]; exact abs_mul_le_of_abs_le_one (abs_rowProd_le h0 hle _ _ x) (hM1 _ _))
    · simpa using hM
  have e2 : |(if b.1 = a.1 ∧ b.2 ∈ Finset.univ.erase a.2 then
        rowProd h a.1 ((Finset.univ.erase a.2).erase b.2) x * h1 b (x b) else 0)| ≤ M := by
    split_ifs
    · exact abs_mul_le_of_abs_le_one (abs_rowProd_le h0 hle _ _ x) (hM1 _ _)
    · simpa using hM
  have e3 : |(if b = a then h2 a (x a) else 0)| ≤ M := by
    split_ifs
    · exact hM2 _ _
    · simpa using hM
  unfold gordonD2F
  rw [abs_neg]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul e1 hQa (abs_nonneg _) hM
  · refine abs_mul_le_of_abs_le_one (abs_facProd_le h0 hle _ x) ((abs_add_le _ _).trans
      (add_le_add ?_ ?_))
    · rw [abs_mul]; exact mul_le_mul e2 (hM1 _ _) (abs_nonneg _) hM
    · exact abs_mul_le_of_abs_le_one (abs_rowProd_le h0 hle _ _ x) e3

end Bounds

lemma continuous_rowProd (hc : ∀ p, Continuous (h p)) (i : I) (s : Finset J) :
    Continuous (rowProd h i s) :=
  continuous_finsetProd _ fun j _ => (hc _).comp (continuous_apply _)

lemma continuous_facProd (hc : ∀ p, Continuous (h p)) (s : Finset I) :
    Continuous (facProd h s) :=
  continuous_finsetProd _ fun i _ => continuous_const.sub (continuous_rowProd hc i _)

lemma continuous_gordonD2F (hc : ∀ p, Continuous (h p)) (hc1 : ∀ p, Continuous (h1 p))
    (hc2 : ∀ p, Continuous (h2 p)) (a b : I × J) : Continuous (gordonD2F h h1 h2 a b) := by
  have hR := continuous_rowProd hc
  have hF := continuous_facProd hc
  have hh1 : ∀ p, Continuous fun x : I × J → ℝ => h1 p (x p) :=
    fun p => (hc1 p).comp (continuous_apply p)
  have hh2 : ∀ p, Continuous fun x : I × J → ℝ => h2 p (x p) :=
    fun p => (hc2 p).comp (continuous_apply p)
  have c1 : Continuous fun x : I × J → ℝ => (if b.1 ∈ Finset.univ.erase a.1 then
        facProd h ((Finset.univ.erase a.1).erase b.1) x *
          (-(rowProd h b.1 (Finset.univ.erase b.2) x * h1 b (x b))) else 0) := by
    by_cases hb : b.1 ∈ Finset.univ.erase a.1
    · simp only [if_pos hb]; exact (hF _).mul (((hR _ _).mul (hh1 _)).neg)
    · simp only [if_neg hb]; exact continuous_const
  have c2 : Continuous fun x : I × J → ℝ => (if b.1 = a.1 ∧ b.2 ∈ Finset.univ.erase a.2 then
        rowProd h a.1 ((Finset.univ.erase a.2).erase b.2) x * h1 b (x b) else 0) := by
    by_cases hb : b.1 = a.1 ∧ b.2 ∈ Finset.univ.erase a.2
    · simp only [if_pos hb]; exact (hR _ _).mul (hh1 _)
    · simp only [if_neg hb]; exact continuous_const
  have c3 : Continuous fun x : I × J → ℝ => (if b = a then h2 a (x a) else 0) := by
    by_cases hb : b = a
    · simp only [if_pos hb]; exact hh2 _
    · simp only [if_neg hb]; exact continuous_const
  unfold gordonD2F
  exact ((c1.mul ((hR _ _).mul (hh1 _))).add ((hF _).mul ((c2.mul (hh1 _)).add
    ((hR _ _).mul c3)))).neg

lemma gordonD2F_sign (h0 : ∀ p t, 0 ≤ h p t) (hle : ∀ p t, h p t ≤ 1)
    (hneg : ∀ p t, h1 p t ≤ 0) (Δ : I × J → I × J → ℝ) (hdiag : ∀ a, Δ a a = 0)
    (hrow : ∀ a b : I × J, a.1 = b.1 → Δ a b ≤ 0) (hcross : ∀ a b : I × J, a.1 ≠ b.1 → 0 ≤ Δ a b)
    (a b : I × J) (x : I × J → ℝ) : 0 ≤ Δ a b * gordonD2F h h1 h2 a b x := by
  by_cases hab : b = a
  · subst hab; simp [hdiag]
  by_cases h11 : b.1 = a.1
  · have h22 : b.2 ≠ a.2 := fun e => hab (Prod.ext h11 e)
    unfold gordonD2F
    rw [if_neg (by simp [h11]), if_pos ⟨h11, by simp [h22]⟩, if_neg hab]
    simp only [zero_mul, zero_add, mul_zero, add_zero]
    refine mul_nonneg_of_nonpos_of_nonpos (hrow a b h11.symm) (neg_nonpos.2 ?_)
    refine mul_nonneg (facProd_mem h0 hle _ x).1 ?_
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (rowProd_mem h0 hle _ _ x).1 (hneg _ _)) (hneg _ _)
  · unfold gordonD2F
    rw [if_pos (by simp [h11]), if_neg (fun hh => h11 hh.1), if_neg hab]
    simp only [zero_mul, zero_add, mul_zero, add_zero]
    refine mul_nonneg (hcross a b (Ne.symm h11)) ?_
    have e : ∀ T Qb u Qa v : ℝ, -((T * -(Qb * u)) * (Qa * v)) = T * Qb * Qa * (u * v) :=
      fun _ _ _ _ _ => by ring
    rw [e]
    exact mul_nonneg (mul_nonneg (mul_nonneg (facProd_mem h0 hle _ x).1
      (rowProd_mem h0 hle _ _ x).1) (rowProd_mem h0 hle _ _ x).1)
      (mul_nonneg_of_nonpos_of_nonpos (hneg _ _) (hneg _ _))

/-- **Gordon's comparison, smooth form.** -/
theorem gordon_smooth {k l : ℕ} (A : Matrix (I × J) (Fin k) ℝ) (B : Matrix (I × J) (Fin l) ℝ)
    (hdiag : ∀ p, (A * Aᵀ) p p = (B * Bᵀ) p p)
    (hrow : ∀ i j j', (A * Aᵀ) (i, j) (i, j') ≤ (B * Bᵀ) (i, j) (i, j'))
    (hcross : ∀ i i' j j', i ≠ i' → (B * Bᵀ) (i, j) (i', j') ≤ (A * Aᵀ) (i, j) (i', j'))
    (hd : ∀ p t, HasDerivAt (h p) (h1 p t) t) (hd1 : ∀ p t, HasDerivAt (h1 p) (h2 p t) t)
    (hc2 : ∀ p, Continuous (h2 p)) (h0 : ∀ p t, 0 ≤ h p t) (hle : ∀ p t, h p t ≤ 1)
    (hneg : ∀ p t, h1 p t ≤ 0) {M : ℝ} (hM1 : ∀ p t, |h1 p t| ≤ M)
    (hM2 : ∀ p t, |h2 p t| ≤ M) :
    ∫ y, gordonF h (B *ᵥ y) ∂stdGaussianPi l ≤ ∫ g, gordonF h (A *ᵥ g) ∂stdGaussianPi k := by
  have hc : ∀ p, Continuous (h p) := fun p =>
    continuous_iff_continuousAt.2 fun t => (hd p t).continuousAt
  have hc1 : ∀ p, Continuous (h1 p) := fun p =>
    continuous_iff_continuousAt.2 fun t => (hd1 p t).continuousAt
  by_cases hne : Nonempty (I × J)
  swap
  · have : IsEmpty (I × J) := not_nonempty_iff.1 hne
    have e : ∀ x y : I × J → ℝ, gordonF h x = gordonF h y := by
      intro x y; congr 1; funext p; exact isEmptyElim p
    rw [show (fun y => gordonF h (B *ᵥ y)) = fun _ => gordonF h (A *ᵥ 0) from
      funext fun y => e _ _, show (fun g => gordonF h (A *ᵥ g)) = fun _ => gordonF h (A *ᵥ 0) from
      funext fun g => e _ _]
    simp
  have hM : 0 ≤ M := (abs_nonneg _).trans (hM1 (Classical.arbitrary _) 0)
  have hC1 : (1 : ℝ) ≤ M * M + (M * M + M) + 1 := by nlinarith
  have hCM : M ≤ M * M + (M * M + M) + 1 := by nlinarith
  refine kahane_comparison A B (gordonF h) (DF := gordonDF h h1) (D2F := gordonD2F h h1 h2)
    (hasFDerivAt_gordonF hd) (hasFDerivAt_gordonDF hd hd1) (continuous_gordonD2F hc hc1 hc2)
    (C := M * M + (M * M + M) + 1) (fun x => (abs_gordonF_le h0 hle x).trans hC1)
    (fun a x => (abs_gordonDF_le h0 hle hM1 a x).trans hCM)
    (fun a b x => (abs_gordonD2F_le h0 hle hM1 hM2 a b x).trans (by linarith)) ?_
  intro a b x
  refine gordonD2F_sign h0 hle hneg (fun a b => (A * Aᵀ) a b - (B * Bᵀ) a b)
    (fun a => sub_eq_zero.2 (hdiag a)) ?_ ?_ a b x
  · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ (hab : a1 = b1)
    subst hab
    exact sub_nonpos.2 (hrow a1 a2 b2)
  · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ (hab : a1 ≠ b1)
    exact sub_nonneg.2 (hcross a1 b1 a2 b2 hab)

end Smooth

/-! ### From the smooth form to probabilities -/

section Limit

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Smooth approximations of `1_{t < c}`. -/
noncomputable def hApprox (c : I × J → ℝ) (n : ℕ) (p : I × J) (t : ℝ) : ℝ :=
  smoothTransition ((c p - t) * ((n : ℝ) + 1))

noncomputable def h1Approx (c : I × J → ℝ) (n : ℕ) (p : I × J) (t : ℝ) : ℝ :=
  -((n : ℝ) + 1) * step1 ((c p - t) * ((n : ℝ) + 1))

noncomputable def h2Approx (c : I × J → ℝ) (n : ℕ) (p : I × J) (t : ℝ) : ℝ :=
  ((n : ℝ) + 1) ^ 2 * step2 ((c p - t) * ((n : ℝ) + 1))

lemma hasDerivAt_affine (c t : ℝ) (n : ℕ) :
    HasDerivAt (fun t => (c - t) * ((n : ℝ) + 1)) (-((n : ℝ) + 1)) t := by
  have := ((hasDerivAt_id t).const_sub c).mul_const ((n : ℝ) + 1)
  exact this.congr_deriv (by simp)

lemma hasDerivAt_hApprox (c : I × J → ℝ) (n : ℕ) (p : I × J) (t : ℝ) :
    HasDerivAt (hApprox c n p) (h1Approx c n p t) t := by
  have := HasDerivAt.comp (h := fun t => (c p - t) * ((n : ℝ) + 1)) (h₂ := smoothTransition) t
    (hasDerivAt_smoothTransition ((c p - t) * ((n : ℝ) + 1))) (hasDerivAt_affine (c p) t n)
  exact this.congr_deriv (by simp only [h1Approx]; ring)

lemma hasDerivAt_h1Approx (c : I × J → ℝ) (n : ℕ) (p : I × J) (t : ℝ) :
    HasDerivAt (h1Approx c n p) (h2Approx c n p t) t := by
  have := (HasDerivAt.comp (h := fun t => (c p - t) * ((n : ℝ) + 1)) (h₂ := step1) t
    (hasDerivAt_step1 ((c p - t) * ((n : ℝ) + 1))) (hasDerivAt_affine (c p) t n)).const_mul
      (-((n : ℝ) + 1))
  exact this.congr_deriv (by simp only [h2Approx]; ring)

lemma continuous_h2Approx (c : I × J → ℝ) (n : ℕ) (p : I × J) :
    Continuous (h2Approx c n p) :=
  continuous_const.mul (continuous_step2.comp
    ((continuous_const.sub continuous_id).mul continuous_const))

/-- The limit indicator `1_{t < c}`. -/
noncomputable def hLim (c : I × J → ℝ) (p : I × J) (t : ℝ) : ℝ := if t < c p then 1 else 0

lemma tendsto_hApprox (c : I × J → ℝ) (p : I × J) (t : ℝ) :
    Tendsto (fun n => hApprox c n p t) atTop (𝓝 (hLim c p t)) := by
  unfold hApprox hLim
  split_ifs with ht
  · have hpos : 0 < c p - t := sub_pos.2 ht
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / (c p - t))
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
    symm
    apply smoothTransition.one_of_one_le
    have h1 : 1 / (c p - t) ≤ (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [div_le_iff₀ hpos] at h1
    linarith
  · have : ∀ n : ℕ, smoothTransition ((c p - t) * ((n : ℝ) + 1)) = 0 := fun n =>
      smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
        (by linarith [not_lt.1 ht]) (by positivity))
    simp only [this]
    exact tendsto_const_nhds

lemma gordonF_hLim (c : I × J → ℝ) (x : I × J → ℝ) :
    gordonF (hLim c) x = {x : I × J → ℝ | ∀ i, ∃ j, c (i, j) ≤ x (i, j)}.indicator 1 x := by
  unfold gordonF facProd rowFac rowProd hLim
  by_cases hE : ∀ i, ∃ j, c (i, j) ≤ x (i, j)
  · rw [Set.indicator_of_mem (show x ∈ {x : I × J → ℝ | ∀ i, ∃ j, c (i, j) ≤ x (i, j)} from hE)]
    refine Finset.prod_eq_one fun i _ => ?_
    obtain ⟨j, hj⟩ := hE i
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [not_lt.2 hj])]
    simp
  · rw [Set.indicator_of_notMem (show x ∉ {x : I × J → ℝ | ∀ i, ∃ j, c (i, j) ≤ x (i, j)} from hE)]
    push_neg at hE
    obtain ⟨i, hi⟩ := hE
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Finset.prod_eq_one fun j _ => by simp [hi j]]
    simp

lemma tendsto_integral_gordonF {k : ℕ} (A : Matrix (I × J) (Fin k) ℝ) (c : I × J → ℝ) :
    Tendsto (fun n => ∫ g, gordonF (hApprox c n) (A *ᵥ g) ∂stdGaussianPi k) atTop
      (𝓝 ((stdGaussianPi k).real {g | ∀ i, ∃ j, c (i, j) ≤ (A *ᵥ g) (i, j)})) := by
  have hS : MeasurableSet {g : Fin k → ℝ | ∀ i, ∃ j, c (i, j) ≤ (A *ᵥ g) (i, j)} := by
    have e : {g : Fin k → ℝ | ∀ i, ∃ j, c (i, j) ≤ (A *ᵥ g) (i, j)} =
        ⋂ i, ⋃ j, {g : Fin k → ℝ | c (i, j) ≤ (A *ᵥ g) (i, j)} := by
      ext g; simp
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j =>
      measurableSet_le measurable_const
        ((continuous_apply (i, j)).comp (continuous_mulVec' A)).measurable
  have hlim : (stdGaussianPi k).real {g | ∀ i, ∃ j, c (i, j) ≤ (A *ᵥ g) (i, j)} =
      ∫ g, gordonF (hLim c) (A *ᵥ g) ∂stdGaussianPi k := by
    rw [← integral_indicator_one hS]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    show _ = gordonF (hLim c) (A *ᵥ g)
    rw [gordonF_hLim]
    simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  rw [hlim]
  have hc : ∀ n p, Continuous (hApprox c n p) := fun n p =>
    smoothTransition.continuous.comp ((continuous_const.sub continuous_id).mul continuous_const)
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => ((continuous_facProd (hc n) _).comp (continuous_mulVec' A)).aestronglyMeasurable)
    (integrable_const 1) (fun n => Filter.Eventually.of_forall fun g => ?_)
    (Filter.Eventually.of_forall fun g => ?_)
  · rw [Real.norm_eq_abs]
    exact abs_gordonF_le (fun p t => smoothTransition.nonneg _)
      (fun p t => smoothTransition.le_one _) _
  · unfold gordonF facProd rowFac rowProd
    exact tendsto_finsetProd _ fun i _ => tendsto_const_nhds.sub
      (tendsto_finsetProd _ fun j _ => tendsto_hApprox c (i, j) _)

/-- **Gordon's Gaussian min-max comparison** (Gordon 1985). Let `X = A g`, `Y = B h` with
`g`, `h` standard Gaussian vectors, indexed by `I × J`, with equal variances, in-row
covariances `E X_{ij} X_{ij'} ≤ E Y_{ij} Y_{ij'}` and cross-row covariances
`E X_{ij} X_{i'j'} ≥ E Y_{ij} Y_{i'j'}` (`i ≠ i'`). Then for all thresholds `c`,
`P(∀ i, ∃ j, c_{ij} ≤ Y_{ij}) ≤ P(∀ i, ∃ j, c_{ij} ≤ X_{ij})`. -/
theorem gordon_comparison {k l : ℕ} (A : Matrix (I × J) (Fin k) ℝ) (B : Matrix (I × J) (Fin l) ℝ)
    (hdiag : ∀ p, (A * Aᵀ) p p = (B * Bᵀ) p p)
    (hrow : ∀ i j j', (A * Aᵀ) (i, j) (i, j') ≤ (B * Bᵀ) (i, j) (i, j'))
    (hcross : ∀ i i' j j', i ≠ i' → (B * Bᵀ) (i, j) (i', j') ≤ (A * Aᵀ) (i, j) (i', j'))
    (c : I × J → ℝ) :
    stdGaussianPi l {h | ∀ i, ∃ j, c (i, j) ≤ (B *ᵥ h) (i, j)} ≤
      stdGaussianPi k {g | ∀ i, ∃ j, c (i, j) ≤ (A *ᵥ g) (i, j)} := by
  obtain ⟨M1, hM1, hb1⟩ := exists_bound_of_vanishing step_diff.2.continuous
    (fun x hx => step1_eq_zero hx)
  obtain ⟨M2, hM2, hb2⟩ := exists_bound_of_vanishing continuous_step2
    (fun x hx => step2_eq_zero hx)
  have hsmooth : ∀ n : ℕ, ∫ y, gordonF (hApprox c n) (B *ᵥ y) ∂stdGaussianPi l ≤
      ∫ g, gordonF (hApprox c n) (A *ᵥ g) ∂stdGaussianPi k := by
    intro n
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    refine gordon_smooth A B hdiag hrow hcross (h1 := h1Approx c n) (h2 := h2Approx c n)
      (hasDerivAt_hApprox c n) (hasDerivAt_h1Approx c n) (continuous_h2Approx c n)
      (fun p t => smoothTransition.nonneg _) (fun p t => smoothTransition.le_one _)
      (fun p t => ?_) (M := ((n : ℝ) + 1) ^ 2 * (M1 + M2)) (fun p t => ?_) (fun p t => ?_)
    · unfold h1Approx
      exact mul_nonpos_of_nonpos_of_nonneg (show -((n : ℝ) + 1) ≤ 0 by linarith) (step1_nonneg _)
    · unfold h1Approx
      rw [abs_mul, abs_neg, abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by linarith)]
      have := hb1 ((c p - t) * ((n : ℝ) + 1))
      calc ((n : ℝ) + 1) * |step1 ((c p - t) * ((n : ℝ) + 1))| ≤ ((n : ℝ) + 1) * M1 :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ ((n : ℝ) + 1) ^ 2 * (M1 + M2) := by
          have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1) h0) hM1,
            mul_nonneg (sq_nonneg ((n : ℝ) + 1)) hM2]
    · unfold h2Approx
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 by positivity)]
      have := hb2 ((c p - t) * ((n : ℝ) + 1))
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have := le_of_tendsto_of_tendsto' (tendsto_integral_gordonF B c) (tendsto_integral_gordonF A c)
    hsmooth
  rw [measureReal_def, measureReal_def] at this
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 this

end Limit

end EllipsoidFitting.TighterWindow
