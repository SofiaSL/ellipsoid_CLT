import tighter.gordon_stein

/-!
# Gaussian interpolation and Kahane's comparison inequality

For `X = A g`, `Y = B h` with `g, h` independent standard Gaussians, the interpolation
`Z θ = sin θ • X + cos θ • Y` satisfies, for a `C²` function `F` with bounded derivatives,

  `E F(X) - E F(Y) = ∫_0^{π/2} sin θ cos θ ∑_{a,b} (AAᵀ - BBᵀ)_{ab} E ∂_a∂_b F(Z θ) dθ`.

Consequently (`kahane_comparison`), if `(AAᵀ - BBᵀ)_{ab} ∂_a∂_b F ≥ 0` everywhere, then
`E F(Y) ≤ E F(X)`.
-/

namespace EllipsoidFitting.TighterWindow

open MeasureTheory ProbabilityTheory Real Matrix

variable {ι : Type*} [Fintype ι] {k l : ℕ}

lemma clm_sum_proj_apply (D : ι → ℝ) (v : ι → ℝ) :
    (∑ a, D a • (ContinuousLinearMap.proj a : (ι → ℝ) →L[ℝ] ℝ)) v = ∑ a, D a * v a := by
  simp [sum_apply]

lemma continuous_mulVec' {n : Type*} [Fintype n] (A : Matrix ι n ℝ) :
    Continuous fun x : n → ℝ => A *ᵥ x :=
  (Matrix.mulVecLin A).continuous_of_finiteDimensional

lemma hasDerivAt_mulVec_update {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix ι n ℝ)
    (g : n → ℝ) (c : n) (t : ℝ) :
    HasDerivAt (fun t => A *ᵥ Function.update g c t) (fun b => A b c) t := by
  rw [hasDerivAt_pi]
  intro b
  have h := fun (j : n) (_ : j ∈ (Finset.univ : Finset n)) =>
    ((hasDerivAt_pi.1 (hasDerivAt_update g c t)) j).const_mul (A b j)
  have := HasDerivAt.fun_sum h
  convert this using 1
  · funext t; simp [mulVec, dotProduct]
  · simp [Pi.single_apply]

/-- The Gaussian interpolation path. -/
noncomputable def interp (A : Matrix ι (Fin k) ℝ) (B : Matrix ι (Fin l) ℝ) (θ : ℝ)
    (p : (Fin k → ℝ) × (Fin l → ℝ)) : ι → ℝ :=
  sin θ • (A *ᵥ p.1) + cos θ • (B *ᵥ p.2)

lemma continuous_interp (A : Matrix ι (Fin k) ℝ) (B : Matrix ι (Fin l) ℝ) :
    Continuous fun q : ℝ × ((Fin k → ℝ) × (Fin l → ℝ)) => interp A B q.1 q.2 := by
  unfold interp
  have h1 := continuous_mulVec' A
  have h2 := continuous_mulVec' B
  fun_prop

lemma interp_pi_div_two (A : Matrix ι (Fin k) ℝ) (B : Matrix ι (Fin l) ℝ) p :
    interp A B (π / 2) p = A *ᵥ p.1 := by
  simp [interp]

lemma interp_zero (A : Matrix ι (Fin k) ℝ) (B : Matrix ι (Fin l) ℝ) p :
    interp A B 0 p = B *ᵥ p.2 := by
  simp [interp]

lemma hasDerivAt_interp_theta (A : Matrix ι (Fin k) ℝ) (B : Matrix ι (Fin l) ℝ) (θ : ℝ) p :
    HasDerivAt (fun θ => interp A B θ p) (cos θ • (A *ᵥ p.1) - sin θ • (B *ᵥ p.2)) θ := by
  have := ((hasDerivAt_sin θ).smul_const (A *ᵥ p.1)).add ((hasDerivAt_cos θ).smul_const (B *ᵥ p.2))
  have e : (fun θ => interp A B θ p) =
      (fun y => sin y • (A *ᵥ p.1)) + fun y => cos y • (B *ᵥ p.2) := by
    funext y; rfl
  rw [e, sub_eq_add_neg, ← neg_smul]
  exact this

lemma hasDerivAt_interp_fst (A : Matrix ι (Fin k) ℝ) (B : Matrix ι (Fin l) ℝ) (θ : ℝ)
    (g : Fin k → ℝ) (h : Fin l → ℝ) (c : Fin k) (t : ℝ) :
    HasDerivAt (fun t => interp A B θ (Function.update g c t, h)) (sin θ • fun b => A b c) t := by
  show HasDerivAt (fun t => sin θ • (A *ᵥ Function.update g c t) + cos θ • (B *ᵥ h)) _ t
  exact ((hasDerivAt_mulVec_update A g c t).const_smul (sin θ)).add_const _

lemma hasDerivAt_interp_snd (A : Matrix ι (Fin k) ℝ) (B : Matrix ι (Fin l) ℝ) (θ : ℝ)
    (g : Fin k → ℝ) (h : Fin l → ℝ) (c : Fin l) (t : ℝ) :
    HasDerivAt (fun t => interp A B θ (g, Function.update h c t)) (cos θ • fun b => B b c) t := by
  show HasDerivAt (fun t => sin θ • (A *ᵥ g) + cos θ • (B *ᵥ Function.update h c t)) _ t
  exact ((hasDerivAt_mulVec_update B h c t).const_smul (cos θ)).const_add _

/-- The product of the two standard Gaussians. -/
noncomputable abbrev gaussPair (k l : ℕ) : Measure ((Fin k → ℝ) × (Fin l → ℝ)) :=
  (stdGaussianPi k).prod (stdGaussianPi l)

lemma integrable_coord (c : Fin k) : Integrable (fun x : Fin k → ℝ => x c) (stdGaussianPi k) := by
  have h := (measurePreserving_eval (fun _ : Fin k => gaussianReal 0 1) c).integrable_comp
    (g := id) (by fun_prop)
  exact h.2 integrable_id_gaussianReal_std

lemma integrable_fst_coord (c : Fin k) :
    Integrable (fun p : (Fin k → ℝ) × (Fin l → ℝ) => p.1 c) (gaussPair k l) :=
  (integrable_coord c).comp_fst _

lemma integrable_snd_coord (c : Fin l) :
    Integrable (fun p : (Fin k → ℝ) × (Fin l → ℝ) => p.2 c) (gaussPair k l) :=
  (integrable_coord c).comp_snd _

lemma integrable_mulVec_fst (A : Matrix ι (Fin k) ℝ) (a : ι) :
    Integrable (fun p : (Fin k → ℝ) × (Fin l → ℝ) => (A *ᵥ p.1) a) (gaussPair k l) := by
  simp only [mulVec, dotProduct]
  exact integrable_finsetSum _ fun c _ => (integrable_fst_coord c).const_mul _

lemma integrable_mulVec_snd (B : Matrix ι (Fin l) ℝ) (a : ι) :
    Integrable (fun p : (Fin k → ℝ) × (Fin l → ℝ) => (B *ᵥ p.2) a) (gaussPair k l) := by
  simp only [mulVec, dotProduct]
  exact integrable_finsetSum _ fun c _ => (integrable_snd_coord c).const_mul _

lemma integrable_of_continuous_bdd {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hC x)

lemma abs_sum_mul_le {D w : ι → ℝ} {C : ℝ} (hD : ∀ b, |D b| ≤ C) :
    |∑ b, D b * w b| ≤ ∑ b, C * |w b| :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hD b) (abs_nonneg _))

section Kahane

variable (A : Matrix ι (Fin k) ℝ) (B : Matrix ι (Fin l) ℝ)
  {DF : ι → (ι → ℝ) → ℝ} {D2F : ι → ι → (ι → ℝ) → ℝ}

lemma continuous_interp_theta (θ : ℝ) : Continuous fun p => interp A B θ p := by
  unfold interp
  have h1 := continuous_mulVec' A
  have h2 := continuous_mulVec' B
  fun_prop

/-- Stein's identity along the interpolation path, first Gaussian. -/
lemma stein_interp_fst
    (hDF : ∀ a x, HasFDerivAt (DF a)
      (∑ b, D2F a b x • (ContinuousLinearMap.proj b : (ι → ℝ) →L[ℝ] ℝ)) x)
    (hD2c : ∀ a b, Continuous (D2F a b)) {C : ℝ} (hDFb : ∀ a x, |DF a x| ≤ C)
    (hD2b : ∀ a b x, |D2F a b x| ≤ C) (θ : ℝ) (a : ι) (c : Fin k) :
    ∫ p, p.1 c * DF a (interp A B θ p) ∂gaussPair k l =
      ∫ p, ∑ b, D2F a b (interp A B θ p) * (sin θ * A b c) ∂gaussPair k l := by
  have hDFc : ∀ a, Continuous (DF a) := fun a =>
    continuous_iff_continuousAt.2 fun x => (hDF a x).continuousAt
  have hZθ := continuous_interp_theta A B θ
  have i1 : Integrable (fun p : (Fin k → ℝ) × (Fin l → ℝ) => p.1 c * DF a (interp A B θ p))
      (gaussPair k l) :=
    (integrable_fst_coord c).mul_bdd ((hDFc a).comp hZθ).aestronglyMeasurable (c := C)
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hDFb a _)
  have hG'c : ∀ h : Fin l → ℝ, Continuous fun g : Fin k → ℝ =>
      ∑ b, D2F a b (interp A B θ (g, h)) * (sin θ * A b c) := fun h => by
    have hin : Continuous fun g : Fin k → ℝ => ((g, h) : (Fin k → ℝ) × (Fin l → ℝ)) :=
      continuous_id.prodMk continuous_const
    have := fun b => (hD2c a b).comp (hZθ.comp hin)
    exact continuous_finsetSum _ fun b _ => (this b).mul continuous_const
  have hcont2 : Continuous fun p : (Fin k → ℝ) × (Fin l → ℝ) =>
      ∑ b, D2F a b (interp A B θ p) * (sin θ * A b c) :=
    continuous_finsetSum _ fun b _ => ((hD2c a b).comp hZθ).mul continuous_const
  have hb2 : ∀ x, |∑ b, D2F a b x * (sin θ * A b c)| ≤ ∑ b, C * |sin θ * A b c| :=
    fun x => abs_sum_mul_le fun b => hD2b a b x
  have i2 := integrable_of_continuous_bdd (μ := gaussPair k l) hcont2 (fun p => hb2 _)
  rw [integral_prod_symm _ i1, integral_prod_symm _ i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  refine stein_pi c (G := fun g => DF a (interp A B θ (g, h)))
    (G' := fun g => ∑ b, D2F a b (interp A B θ (g, h)) * (sin θ * A b c)) (fun x s => ?_)
    ((hDFc a).comp (hZθ.comp (continuous_id.prodMk (continuous_const (y := h))))) (hG'c h)
    (M := C) (M' := ∑ b, C * |sin θ * A b c|) (fun g => hDFb a _) (fun g => hb2 _)
  have := (hDF a _).comp_hasDerivAt s (hasDerivAt_interp_fst A B θ x h c s)
  rw [clm_sum_proj_apply] at this
  simpa only [Function.comp_def, Pi.smul_apply, smul_eq_mul] using this

/-- Stein's identity along the interpolation path, second Gaussian. -/
lemma stein_interp_snd
    (hDF : ∀ a x, HasFDerivAt (DF a)
      (∑ b, D2F a b x • (ContinuousLinearMap.proj b : (ι → ℝ) →L[ℝ] ℝ)) x)
    (hD2c : ∀ a b, Continuous (D2F a b)) {C : ℝ} (hDFb : ∀ a x, |DF a x| ≤ C)
    (hD2b : ∀ a b x, |D2F a b x| ≤ C) (θ : ℝ) (a : ι) (c : Fin l) :
    ∫ p, p.2 c * DF a (interp A B θ p) ∂gaussPair k l =
      ∫ p, ∑ b, D2F a b (interp A B θ p) * (cos θ * B b c) ∂gaussPair k l := by
  have hDFc : ∀ a, Continuous (DF a) := fun a =>
    continuous_iff_continuousAt.2 fun x => (hDF a x).continuousAt
  have hZθ := continuous_interp_theta A B θ
  have i1 : Integrable (fun p : (Fin k → ℝ) × (Fin l → ℝ) => p.2 c * DF a (interp A B θ p))
      (gaussPair k l) :=
    (integrable_snd_coord c).mul_bdd ((hDFc a).comp hZθ).aestronglyMeasurable (c := C)
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hDFb a _)
  have hG'c : ∀ g : Fin k → ℝ, Continuous fun h : Fin l → ℝ =>
      ∑ b, D2F a b (interp A B θ (g, h)) * (cos θ * B b c) := fun g => by
    have hin : Continuous fun h : Fin l → ℝ => ((g, h) : (Fin k → ℝ) × (Fin l → ℝ)) :=
      continuous_const.prodMk continuous_id
    have := fun b => (hD2c a b).comp (hZθ.comp hin)
    exact continuous_finsetSum _ fun b _ => (this b).mul continuous_const
  have hcont2 : Continuous fun p : (Fin k → ℝ) × (Fin l → ℝ) =>
      ∑ b, D2F a b (interp A B θ p) * (cos θ * B b c) :=
    continuous_finsetSum _ fun b _ => ((hD2c a b).comp hZθ).mul continuous_const
  have hb2 : ∀ x, |∑ b, D2F a b x * (cos θ * B b c)| ≤ ∑ b, C * |cos θ * B b c| :=
    fun x => abs_sum_mul_le fun b => hD2b a b x
  have i2 := integrable_of_continuous_bdd (μ := gaussPair k l) hcont2 (fun p => hb2 _)
  rw [integral_prod _ i1, integral_prod _ i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  refine stein_pi c (G := fun h => DF a (interp A B θ (g, h)))
    (G' := fun h => ∑ b, D2F a b (interp A B θ (g, h)) * (cos θ * B b c)) (fun x s => ?_)
    ((hDFc a).comp (hZθ.comp ((continuous_const (y := g)).prodMk continuous_id))) (hG'c g)
    (M := C) (M' := ∑ b, C * |cos θ * B b c|) (fun g => hDFb a _) (fun g => hb2 _)
  have := (hDF a _).comp_hasDerivAt s (hasDerivAt_interp_snd A B θ g x c s)
  rw [clm_sum_proj_apply] at this
  simpa only [Function.comp_def, Pi.smul_apply, smul_eq_mul] using this

/-- The first Gaussian term of the interpolation derivative. -/
lemma interp_term_fst
    (hDF : ∀ a x, HasFDerivAt (DF a)
      (∑ b, D2F a b x • (ContinuousLinearMap.proj b : (ι → ℝ) →L[ℝ] ℝ)) x)
    (hD2c : ∀ a b, Continuous (D2F a b)) {C : ℝ} (hDFb : ∀ a x, |DF a x| ≤ C)
    (hD2b : ∀ a b x, |D2F a b x| ≤ C) (θ : ℝ) :
    ∫ p, ∑ a, DF a (interp A B θ p) * (A *ᵥ p.1) a ∂gaussPair k l =
      sin θ * ∑ a, ∑ b, (A * Aᵀ) a b * ∫ p, D2F a b (interp A B θ p) ∂gaussPair k l := by
  have hDFc : ∀ a, Continuous (DF a) := fun a =>
    continuous_iff_continuousAt.2 fun x => (hDF a x).continuousAt
  have hZθ := continuous_interp_theta A B θ
  have iD2 : ∀ a b, Integrable (fun p => D2F a b (interp A B θ p)) (gaussPair k l) :=
    fun a b => integrable_of_continuous_bdd ((hD2c a b).comp hZθ) (fun p => hD2b a b _)
  have iterm : ∀ a c, Integrable (fun p : (Fin k → ℝ) × (Fin l → ℝ) =>
      p.1 c * DF a (interp A B θ p)) (gaussPair k l) := fun a c =>
    (integrable_fst_coord c).mul_bdd ((hDFc a).comp hZθ).aestronglyMeasurable (c := C)
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hDFb a _)
  have e1 : ∀ p : (Fin k → ℝ) × (Fin l → ℝ), ∑ a, DF a (interp A B θ p) * (A *ᵥ p.1) a =
      ∑ a, ∑ c, A a c * (p.1 c * DF a (interp A B θ p)) := by
    intro p
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have e2 : ∀ a c, ∫ p, A a c * (p.1 c * DF a (interp A B θ p)) ∂gaussPair k l =
      A a c * ∑ b, (sin θ * A b c) * ∫ p, D2F a b (interp A B θ p) ∂gaussPair k l := by
    intro a c
    rw [integral_const_mul, stein_interp_fst A B hDF hD2c hDFb hD2b θ a c,
      integral_finsetSum Finset.univ (f := fun b p => D2F a b (interp A B θ p) * (sin θ * A b c))
        fun b _ => (iD2 a b).mul_const _]
    simp_rw [integral_mul_const]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [e1]
  rw [integral_finsetSum Finset.univ
    (f := fun a p => ∑ c, A a c * (p.1 c * DF a (interp A B θ p)))
    fun a _ => integrable_finsetSum _ fun c _ => (iterm a c).const_mul _]
  have e3 : ∀ a, ∫ p, ∑ c, A a c * (p.1 c * DF a (interp A B θ p)) ∂gaussPair k l =
      ∑ c, A a c * ∑ b, (sin θ * A b c) * ∫ p, D2F a b (interp A B θ p) ∂gaussPair k l := by
    intro a
    rw [integral_finsetSum Finset.univ
      (f := fun c p => A a c * (p.1 c * DF a (interp A B θ p)))
      fun c _ => (iterm a c).const_mul _]
    exact Finset.sum_congr rfl fun c _ => e2 a c
  simp_rw [e3]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

/-- The second Gaussian term of the interpolation derivative. -/
lemma interp_term_snd
    (hDF : ∀ a x, HasFDerivAt (DF a)
      (∑ b, D2F a b x • (ContinuousLinearMap.proj b : (ι → ℝ) →L[ℝ] ℝ)) x)
    (hD2c : ∀ a b, Continuous (D2F a b)) {C : ℝ} (hDFb : ∀ a x, |DF a x| ≤ C)
    (hD2b : ∀ a b x, |D2F a b x| ≤ C) (θ : ℝ) :
    ∫ p, ∑ a, DF a (interp A B θ p) * (B *ᵥ p.2) a ∂gaussPair k l =
      cos θ * ∑ a, ∑ b, (B * Bᵀ) a b * ∫ p, D2F a b (interp A B θ p) ∂gaussPair k l := by
  have hDFc : ∀ a, Continuous (DF a) := fun a =>
    continuous_iff_continuousAt.2 fun x => (hDF a x).continuousAt
  have hZθ := continuous_interp_theta A B θ
  have iD2 : ∀ a b, Integrable (fun p => D2F a b (interp A B θ p)) (gaussPair k l) :=
    fun a b => integrable_of_continuous_bdd ((hD2c a b).comp hZθ) (fun p => hD2b a b _)
  have iterm : ∀ a c, Integrable (fun p : (Fin k → ℝ) × (Fin l → ℝ) =>
      p.2 c * DF a (interp A B θ p)) (gaussPair k l) := fun a c =>
    (integrable_snd_coord c).mul_bdd ((hDFc a).comp hZθ).aestronglyMeasurable (c := C)
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hDFb a _)
  have e1 : ∀ p : (Fin k → ℝ) × (Fin l → ℝ), ∑ a, DF a (interp A B θ p) * (B *ᵥ p.2) a =
      ∑ a, ∑ c, B a c * (p.2 c * DF a (interp A B θ p)) := by
    intro p
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have e2 : ∀ a c, ∫ p, B a c * (p.2 c * DF a (interp A B θ p)) ∂gaussPair k l =
      B a c * ∑ b, (cos θ * B b c) * ∫ p, D2F a b (interp A B θ p) ∂gaussPair k l := by
    intro a c
    rw [integral_const_mul, stein_interp_snd A B hDF hD2c hDFb hD2b θ a c,
      integral_finsetSum Finset.univ (f := fun b p => D2F a b (interp A B θ p) * (cos θ * B b c))
        fun b _ => (iD2 a b).mul_const _]
    simp_rw [integral_mul_const]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [e1]
  rw [integral_finsetSum Finset.univ
    (f := fun a p => ∑ c, B a c * (p.2 c * DF a (interp A B θ p)))
    fun a _ => integrable_finsetSum _ fun c _ => (iterm a c).const_mul _]
  have e3 : ∀ a, ∫ p, ∑ c, B a c * (p.2 c * DF a (interp A B θ p)) ∂gaussPair k l =
      ∑ c, B a c * ∑ b, (cos θ * B b c) * ∫ p, D2F a b (interp A B θ p) ∂gaussPair k l := by
    intro a
    rw [integral_finsetSum Finset.univ
      (f := fun c p => B a c * (p.2 c * DF a (interp A B θ p)))
      fun c _ => (iterm a c).const_mul _]
    exact Finset.sum_congr rfl fun c _ => e2 a c
  simp_rw [e3]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

/-- **Kahane's Gaussian comparison inequality** (smooth form). Let `X = A g`, `Y = B h` with
`g, h` standard Gaussian vectors. If `F` is `C²` with bounded value, gradient and Hessian
(given explicitly by `DF`, `D2F`), and `((AAᵀ)_{ab} - (BBᵀ)_{ab}) ∂_a∂_b F ≥ 0` everywhere,
then `E F(Y) ≤ E F(X)`. -/
theorem kahane_comparison (F : (ι → ℝ) → ℝ)
    (hF : ∀ x, HasFDerivAt F (∑ a, DF a x • (ContinuousLinearMap.proj a : (ι → ℝ) →L[ℝ] ℝ)) x)
    (hDF : ∀ a x, HasFDerivAt (DF a)
      (∑ b, D2F a b x • (ContinuousLinearMap.proj b : (ι → ℝ) →L[ℝ] ℝ)) x)
    (hD2c : ∀ a b, Continuous (D2F a b)) {C : ℝ} (hFb : ∀ x, |F x| ≤ C)
    (hDFb : ∀ a x, |DF a x| ≤ C) (hD2b : ∀ a b x, |D2F a b x| ≤ C)
    (hsign : ∀ a b x, 0 ≤ ((A * Aᵀ) a b - (B * Bᵀ) a b) * D2F a b x) :
    ∫ h, F (B *ᵥ h) ∂stdGaussianPi l ≤ ∫ g, F (A *ᵥ g) ∂stdGaussianPi k := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  have hDFc : ∀ a, Continuous (DF a) := fun a =>
    continuous_iff_continuousAt.2 fun x => (hDF a x).continuousAt
  have hC : 0 ≤ C := (abs_nonneg _).trans (hFb 0)
  have hZ := continuous_interp A B
  have hA := continuous_mulVec' A
  have hB := continuous_mulVec' B
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → (Fin k → ℝ) × (Fin l → ℝ) → ℝ, ψ = fun θ p =>
      ∑ a, DF a (interp A B θ p) * (cos θ * (A *ᵥ p.1) a - sin θ * (B *ᵥ p.2) a) := ⟨_, rfl⟩
  have hψc : Continuous fun q : ((Fin k → ℝ) × (Fin l → ℝ)) × ℝ => ψ q.2 q.1 := by
    have hZ' : Continuous fun q : ((Fin k → ℝ) × (Fin l → ℝ)) × ℝ => interp A B q.2 q.1 :=
      Continuous.comp (g := fun q : ℝ × ((Fin k → ℝ) × (Fin l → ℝ)) => interp A B q.1 q.2)
        (f := fun q : ((Fin k → ℝ) × (Fin l → ℝ)) × ℝ => (q.2, q.1)) hZ
        (continuous_snd.prodMk continuous_fst)
    rw [hψ]
    refine continuous_finsetSum _ fun a _ => ((hDFc a).comp hZ').mul ?_
    have h1 : Continuous fun q : ((Fin k → ℝ) × (Fin l → ℝ)) × ℝ => (A *ᵥ q.1.1) a :=
      (continuous_apply a).comp (hA.comp (continuous_fst.comp continuous_fst))
    have h2 : Continuous fun q : ((Fin k → ℝ) × (Fin l → ℝ)) × ℝ => (B *ᵥ q.1.2) a :=
      (continuous_apply a).comp (hB.comp (continuous_snd.comp continuous_fst))
    exact ((continuous_cos.comp continuous_snd).mul h1).sub
      ((continuous_sin.comp continuous_snd).mul h2)
  have hFP : ∀ θ, Integrable (fun p => F (interp A B θ p)) (gaussPair k l) := fun θ =>
    integrable_of_continuous_bdd (hFc.comp (continuous_interp_theta A B θ)) (fun p => hFb _)
  -- endpoints
  have e1 : ∫ g, F (A *ᵥ g) ∂stdGaussianPi k = ∫ p, F (interp A B (π / 2) p) ∂gaussPair k l := by
    simp_rw [interp_pi_div_two]
    rw [integral_prod _ (by simpa [interp_pi_div_two] using hFP (π / 2))]
    simp
  have e0 : ∫ h, F (B *ᵥ h) ∂stdGaussianPi l = ∫ p, F (interp A B 0 p) ∂gaussPair k l := by
    simp_rw [interp_zero]
    rw [integral_prod_symm _ (by simpa [interp_zero] using hFP 0)]
    simp
  -- fundamental theorem of calculus along the path
  have ftc : ∀ p, F (interp A B (π / 2) p) - F (interp A B 0 p) =
      ∫ θ in Set.Ioc 0 (π / 2), ψ θ p := by
    intro p
    rw [← intervalIntegral.integral_of_le (by positivity)]
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => F (interp A B θ p))
    · intro θ _
      have := (hF _).comp_hasDerivAt θ (hasDerivAt_interp_theta A B θ p)
      rw [clm_sum_proj_apply] at this
      rw [hψ]
      simpa only [Function.comp_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using this
    · exact (hψc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  -- joint integrability
  have hint : Integrable (Function.uncurry fun p θ => ψ θ p)
      ((gaussPair k l).prod (volume.restrict (Set.Ioc 0 (π / 2)))) := by
    have hβ : Integrable (fun p : (Fin k → ℝ) × (Fin l → ℝ) =>
        ∑ a, C * (|(A *ᵥ p.1) a| + |(B *ᵥ p.2) a|)) (gaussPair k l) :=
      integrable_finsetSum _ fun a _ =>
        ((integrable_mulVec_fst A a).abs.add (integrable_mulVec_snd B a).abs).const_mul C
    refine (hβ.comp_fst _).mono' hψc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, Function.uncurry_apply_pair, hψ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul]
    refine mul_le_mul (hDFb a _) ?_ (abs_nonneg _) hC
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)
  have hdiff : ∫ g, F (A *ᵥ g) ∂stdGaussianPi k - ∫ h, F (B *ᵥ h) ∂stdGaussianPi l =
      ∫ θ in Set.Ioc 0 (π / 2), ∫ p, ψ θ p ∂gaussPair k l := by
    rw [e1, e0, ← integral_sub (hFP _) (hFP _)]
    rw [← integral_integral_swap hint]
    exact integral_congr_ae (Filter.Eventually.of_forall ftc)
  -- the derivative is nonnegative
  have hθ : ∀ θ ∈ Set.Ioc 0 (π / 2), 0 ≤ ∫ p, ψ θ p ∂gaussPair k l := by
    intro θ hθ
    have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [pi_pos, hθ.2])
    have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hθ.1], hθ.2⟩
    have hZθ := continuous_interp_theta A B θ
    have i1 : Integrable (fun p => ∑ a, DF a (interp A B θ p) * (A *ᵥ p.1) a) (gaussPair k l) :=
      integrable_finsetSum _ fun a _ => (integrable_mulVec_fst A a).bdd_mul
        ((hDFc a).comp hZθ).aestronglyMeasurable (c := C)
        (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hDFb a _)
    have i2 : Integrable (fun p => ∑ a, DF a (interp A B θ p) * (B *ᵥ p.2) a) (gaussPair k l) :=
      integrable_finsetSum _ fun a _ => (integrable_mulVec_snd B a).bdd_mul
        ((hDFc a).comp hZθ).aestronglyMeasurable (c := C)
        (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hDFb a _)
    have hsplit : ∀ p, ψ θ p = cos θ * ∑ a, DF a (interp A B θ p) * (A *ᵥ p.1) a -
        sin θ * ∑ a, DF a (interp A B θ p) * (B *ᵥ p.2) a := by
      intro p
      rw [hψ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp_rw [hsplit]
    rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      interp_term_fst A B hDF hD2c hDFb hD2b, interp_term_snd A B hDF hD2c hDFb hD2b]
    have hE : 0 ≤ ∑ a, ∑ b, ((A * Aᵀ) a b - (B * Bᵀ) a b) *
        ∫ p, D2F a b (interp A B θ p) ∂gaussPair k l := by
      refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
      rw [← integral_const_mul]
      exact integral_nonneg fun p => hsign a b _
    have : cos θ * (sin θ * ∑ a, ∑ b, (A * Aᵀ) a b * ∫ p, D2F a b (interp A B θ p) ∂gaussPair k l) -
        sin θ * (cos θ * ∑ a, ∑ b, (B * Bᵀ) a b * ∫ p, D2F a b (interp A B θ p) ∂gaussPair k l) =
        sin θ * cos θ * ∑ a, ∑ b, ((A * Aᵀ) a b - (B * Bᵀ) a b) *
          ∫ p, D2F a b (interp A B θ p) ∂gaussPair k l := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [this]
    exact mul_nonneg (mul_nonneg hs hc) hE
  have := setIntegral_nonneg (μ := volume) measurableSet_Ioc hθ
  linarith

end Kahane

end EllipsoidFitting.TighterWindow
