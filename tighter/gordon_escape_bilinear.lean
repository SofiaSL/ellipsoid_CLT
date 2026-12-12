import tighter.gordon_escape_expect

/-!
# Gordon's min-max inequality for bilinear Gaussian forms (finite index sets)

`stdGaussianOn κ` is the standard Gaussian on `κ → ℝ` for a finite type `κ`.

* `gordon_expectation_pi`: `gordon_expectation` for Gaussian vectors indexed by any finite type.
* `gordon_bilinear_finite`: for unit vectors `r i ∈ ℝ^{n₁}`, `c j ∈ ℝ^{n₂}` and a standard Gaussian
  matrix `y` on `Fin n₁ × Fin n₂`,
  `E max_j ⟨g, c j⟩ - E max_i ⟨h, r i⟩ ≤ E min_i max_j r iᵀ y c j`.
-/

namespace EllipsoidFitting.TighterWindow

open MeasureTheory ProbabilityTheory Real Matrix Filter Topology

/-- The standard Gaussian on `κ → ℝ`. -/
noncomputable abbrev stdGaussianOn (κ : Type*) [Fintype κ] : Measure (κ → ℝ) :=
  Measure.pi fun _ : κ => gaussianReal 0 1

lemma piCongrLeft_symm_apply' {κ : Type*} [Fintype κ] {m : ℕ} (e : κ ≃ Fin m) (y : Fin m → ℝ)
    (k : κ) : MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) e.symm y k = y (e k) := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ : κ => ℝ) y (e k)
  simp only [Equiv.symm_apply_apply] at h
  exact h

lemma integral_reindex {κ : Type*} [Fintype κ] {m : ℕ} (e : κ ≃ Fin m) (F : (κ → ℝ) → ℝ) :
    ∫ x, F x ∂stdGaussianOn κ = ∫ y, F (fun k => y (e k)) ∂stdGaussianPi m := by
  have h := measurePreserving_piCongrLeft (fun _ : κ => gaussianReal 0 1) e.symm
  have := h.integral_comp' (f := MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) e.symm) F
  rw [← this]
  congr 1
  funext y
  congr 1
  funext k
  exact piCongrLeft_symm_apply' e y k

lemma measure_reindex {κ : Type*} [Fintype κ] {m : ℕ} (e : κ ≃ Fin m) (S : Set (κ → ℝ)) :
    stdGaussianOn κ S = stdGaussianPi m {y | (fun k => y (e k)) ∈ S} := by
  have h := measurePreserving_piCongrLeft (fun _ : κ => gaussianReal 0 1) e.symm
  have hS := h.measure_preimage_equiv S
  rw [← hS]
  congr 1
  ext y
  simp only [Set.mem_preimage, Set.mem_setOf_eq]
  have : (MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) e.symm) y = fun k => y (e k) :=
    funext fun k => piCongrLeft_symm_apply' e y k
  rw [this]

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Nonempty I] [Nonempty J]

/-- Reindexing the columns of a matrix. -/
def reindexMat {κ : Type*} [Fintype κ] {m : ℕ} (e : κ ≃ Fin m) (A : Matrix (I × J) κ ℝ) :
    Matrix (I × J) (Fin m) ℝ := Matrix.of fun p c => A p (e.symm c)

lemma mulVec_reindex {κ : Type*} [Fintype κ] {m : ℕ} (e : κ ≃ Fin m) (A : Matrix (I × J) κ ℝ)
    (y : Fin m → ℝ) :
    A *ᵥ (fun k => y (e k)) = reindexMat e A *ᵥ y := by
  ext p
  simp only [mulVec, dotProduct, reindexMat, Matrix.of_apply]
  exact Fintype.sum_equiv e _ _ fun k => by simp

lemma mul_transpose_reindex {κ : Type*} [Fintype κ] {m : ℕ} (e : κ ≃ Fin m)
    (A : Matrix (I × J) κ ℝ) :
    reindexMat e A * (reindexMat e A)ᵀ = A * Aᵀ := by
  refine Matrix.ext fun p q => ?_
  simp only [mul_apply, transpose_apply, reindexMat, Matrix.of_apply]
  exact (Fintype.sum_equiv e _ _ fun k => by simp).symm

/-- `gordon_expectation` for Gaussian vectors indexed by finite types. -/
theorem gordon_expectation_pi {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (A : Matrix (I × J) κ ℝ) (B : Matrix (I × J) κ' ℝ)
    (hdiag : ∀ p, (A * Aᵀ) p p = (B * Bᵀ) p p)
    (hrow : ∀ i j j', (A * Aᵀ) (i, j) (i, j') ≤ (B * Bᵀ) (i, j) (i, j'))
    (hcross : ∀ i i' j j', i ≠ i' → (B * Bᵀ) (i, j) (i', j') ≤ (A * Aᵀ) (i, j) (i', j')) :
    ∫ h, minmax (B *ᵥ h) ∂stdGaussianOn κ' ≤ ∫ g, minmax (A *ᵥ g) ∂stdGaussianOn κ := by
  set e := Fintype.equivFin κ
  set e' := Fintype.equivFin κ'
  rw [integral_reindex e, integral_reindex e']
  simp_rw [mulVec_reindex e A, mulVec_reindex e' B]
  refine gordon_expectation _ _ ?_ ?_ ?_
  · intro p; rw [mul_transpose_reindex, mul_transpose_reindex]; exact hdiag p
  · intro i j j'; rw [mul_transpose_reindex, mul_transpose_reindex]; exact hrow i j j'
  · intro i i' j j' h; rw [mul_transpose_reindex, mul_transpose_reindex]; exact hcross i i' j j' h

/-! ### Gaussian bookkeeping on `κ → ℝ` -/

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] in
lemma integrable_on_reindex {κ : Type*} [Fintype κ] {F : (κ → ℝ) → ℝ} (hF : Continuous F)
    (h : ∀ {m : ℕ} (e : κ ≃ Fin m), Integrable (fun y : Fin m → ℝ => F (fun k => y (e k)))
      (stdGaussianPi m)) : Integrable F (stdGaussianOn κ) := by
  set e := Fintype.equivFin κ
  have hp := measurePreserving_piCongrLeft (fun _ : κ => gaussianReal 0 1) e.symm
  have := (hp.integrable_comp hF.aestronglyMeasurable).1
  refine this ?_
  have e2 : (F ∘ MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) e.symm) =
      fun y : Fin (Fintype.card κ) → ℝ => F (fun k => y (e k)) :=
    funext fun y => congrArg F (funext fun k => piCongrLeft_symm_apply' e y k)
  rw [e2]; exact h e

lemma integrable_minmax_on {κ : Type*} [Fintype κ] (C : Matrix (I × J) κ ℝ) :
    Integrable (fun x => minmax (C *ᵥ x)) (stdGaussianOn κ) := by
  refine integrable_on_reindex (continuous_minmax.comp (continuous_mulVec' C)) fun e => ?_
  simp_rw [mulVec_reindex e C]
  exact integrable_minmax_mulVec _

lemma integral_comp_inl {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] (F : (κ₁ → ℝ) → ℝ) :
    ∫ x, F (fun k => x (Sum.inl k)) ∂stdGaussianOn (κ₁ ⊕ κ₂) = ∫ y, F y ∂stdGaussianOn κ₁ := by
  have h := measurePreserving_sumPiEquivProdPi (X := fun _ : κ₁ ⊕ κ₂ => ℝ)
    (fun _ => gaussianReal 0 1)
  have := h.integral_comp' (f := MeasurableEquiv.sumPiEquivProdPi fun _ : κ₁ ⊕ κ₂ => ℝ)
    (fun p => F p.1 * 1)
  simp only [mul_one] at this
  rw [show (fun x : κ₁ ⊕ κ₂ → ℝ => F fun k => x (Sum.inl k)) =
      fun x => F ((MeasurableEquiv.sumPiEquivProdPi fun _ : κ₁ ⊕ κ₂ => ℝ) x).1 from rfl, this]
  have h2 := integral_prod_mul (μ := stdGaussianOn κ₁) (ν := stdGaussianOn κ₂) F (fun _ => (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h2
  exact h2

lemma integral_comp_inr {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] (F : (κ₂ → ℝ) → ℝ) :
    ∫ x, F (fun k => x (Sum.inr k)) ∂stdGaussianOn (κ₁ ⊕ κ₂) = ∫ y, F y ∂stdGaussianOn κ₂ := by
  have h := measurePreserving_sumPiEquivProdPi (X := fun _ : κ₁ ⊕ κ₂ => ℝ)
    (fun _ => gaussianReal 0 1)
  have := h.integral_comp' (f := MeasurableEquiv.sumPiEquivProdPi fun _ : κ₁ ⊕ κ₂ => ℝ)
    (fun p => 1 * F p.2)
  simp only [one_mul] at this
  rw [show (fun x : κ₁ ⊕ κ₂ → ℝ => F fun k => x (Sum.inr k)) =
      fun x => F ((MeasurableEquiv.sumPiEquivProdPi fun _ : κ₁ ⊕ κ₂ => ℝ) x).2 from rfl, this]
  have h2 := integral_prod_mul (μ := stdGaussianOn κ₁) (ν := stdGaussianOn κ₂) (fun _ => (1 : ℝ)) F
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul] at h2
  exact h2

lemma integral_coord_on {κ : Type*} [Fintype κ] (k : κ) :
    ∫ x, x k ∂stdGaussianOn κ = 0 := by
  have h := measurePreserving_eval (fun _ : κ => gaussianReal 0 1) k
  have := integral_map (μ := stdGaussianOn κ) (φ := Function.eval k) h.measurable.aemeasurable
    (f := id) (by rw [h.map_eq]; exact aestronglyMeasurable_id)
  rw [h.map_eq] at this
  simp only [id] at this
  rw [← this]
  simp [integral_id_gaussianReal]

lemma integral_neg_on {κ : Type*} [Fintype κ] {F : (κ → ℝ) → ℝ} (hF : Continuous F) :
    ∫ x, F (-x) ∂stdGaussianOn κ = ∫ x, F x ∂stdGaussianOn κ := by
  have hmap : Measure.map (fun x : κ → ℝ => -x) (stdGaussianOn κ) = stdGaussianOn κ := by
    have := Measure.pi_map_pi (μ := fun _ : κ => gaussianReal 0 1) (f := fun _ (t : ℝ) => -t)
      (fun _ => measurable_neg.aemeasurable)
    simp only [gaussianReal_map_neg, neg_zero] at this
    exact this
  rw [← integral_map measurable_neg.aemeasurable (by rw [hmap]; exact hF.aestronglyMeasurable),
    hmap]

omit [DecidableEq I] [DecidableEq J] in
lemma minmax_add_const (X : I × J → ℝ) (γ : ℝ) : minmax (fun p => X p + γ) = minmax X + γ := by
  apply le_antisymm
  · have h := (le_minmax_iff (fun p => X p + γ) _).1 le_rfl
    have : minmax (fun p => X p + γ) - γ ≤ minmax X :=
      (le_minmax_iff _ _).2 fun i => by obtain ⟨j, hj⟩ := h i; exact ⟨j, by linarith⟩
    linarith
  · have h := (le_minmax_iff X _).1 le_rfl
    exact (le_minmax_iff _ _).2 fun i => by obtain ⟨j, hj⟩ := h i; exact ⟨j, by linarith⟩

omit [DecidableEq I] [DecidableEq J] in
lemma minmax_sep (a : J → ℝ) (b : I → ℝ) :
    minmax (fun p : I × J => a p.2 + b p.1) =
      Finset.univ.sup' Finset.univ_nonempty a + Finset.univ.inf' Finset.univ_nonempty b := by
  obtain ⟨jm, -, hjm⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := J)) a
  apply le_antisymm
  · have h := (le_minmax_iff (fun p : I × J => a p.2 + b p.1) _).1 le_rfl
    have : minmax (fun p : I × J => a p.2 + b p.1) - Finset.univ.sup' Finset.univ_nonempty a ≤
        Finset.univ.inf' Finset.univ_nonempty b := by
      refine (Finset.le_inf'_iff _ _).2 fun i _ => ?_
      obtain ⟨j, hj⟩ := h i
      have := Finset.le_sup' a (Finset.mem_univ j)
      simp only at hj
      linarith
    linarith
  · refine (le_minmax_iff _ _).2 fun i => ⟨jm, ?_⟩
    have := Finset.inf'_le b (Finset.mem_univ i)
    simp only
    rw [← hjm]
    linarith

/-- `max_j ⟨g, S j⟩`. -/
noncomputable def supDot {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} (S : ι → Fin n → ℝ)
    (g : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j => ∑ b, g b * S j b

lemma continuous_supDot {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} (S : ι → Fin n → ℝ) :
    Continuous (supDot S) := by
  unfold supDot
  exact Continuous.finset_sup'_apply _ fun j _ =>
    continuous_finsetSum _ fun b _ => (continuous_apply b).mul continuous_const

lemma integrable_supDot {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} (S : ι → Fin n → ℝ) :
    Integrable (supDot S) (stdGaussianOn (Fin n)) := by
  have hb : Integrable (fun g : Fin n → ℝ => ∑ j, |∑ b, g b * S j b|) (stdGaussianOn (Fin n)) :=
    integrable_finsetSum _ fun j _ => (integrable_finsetSum _ fun b _ =>
      (integrable_coord b).mul_const _).abs
  refine hb.mono' (continuous_supDot S).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨j0⟩ := ‹Nonempty ι›
  have hle : ∀ j, |∑ b, g b * S j b| ≤ ∑ j, |∑ b, g b * S j b| := fun j =>
    Finset.single_le_sum (f := fun j => |∑ b, g b * S j b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
  rw [abs_le]
  constructor
  · have := Finset.le_sup' (fun j => ∑ b, g b * S j b) (Finset.mem_univ j0)
    unfold supDot
    linarith [neg_abs_le (∑ b, g b * S j0 b), hle j0]
  · unfold supDot
    exact Finset.sup'_le _ _ fun j _ => (le_abs_self _).trans (hle j)

lemma dot_le_one {n : ℕ} {u v : Fin n → ℝ} (hu : ∑ a, u a ^ 2 = 1) (hv : ∑ a, v a ^ 2 = 1) :
    ∑ a, u a * v a ≤ 1 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rw [hu, hv, one_mul] at h
  nlinarith [sq_nonneg (∑ a, u a * v a - 1)]

lemma measurePreserving_comp_inl {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] :
    MeasurePreserving (fun x : κ₁ ⊕ κ₂ → ℝ => fun k => x (Sum.inl k)) (stdGaussianOn (κ₁ ⊕ κ₂))
      (stdGaussianOn κ₁) :=
  measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi (X := fun _ : κ₁ ⊕ κ₂ => ℝ)
    (fun _ => gaussianReal 0 1))

lemma measurePreserving_comp_inr {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] :
    MeasurePreserving (fun x : κ₁ ⊕ κ₂ → ℝ => fun k => x (Sum.inr k)) (stdGaussianOn (κ₁ ⊕ κ₂))
      (stdGaussianOn κ₂) :=
  measurePreserving_snd.comp (measurePreserving_sumPiEquivProdPi (X := fun _ : κ₁ ⊕ κ₂ => ℝ)
    (fun _ => gaussianReal 0 1))

lemma integrable_coord_on {κ : Type*} [Fintype κ] (k : κ) :
    Integrable (fun x : κ → ℝ => x k) (stdGaussianOn κ) :=
  ((measurePreserving_eval (fun _ : κ => gaussianReal 0 1) k).integrable_comp
    (g := id) (by fun_prop)).2 integrable_id_gaussianReal_std

omit [DecidableEq I] [DecidableEq J] [Nonempty J] in
lemma inf'_eq_neg_sup'_neg (b : I → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty b =
      -Finset.univ.sup' Finset.univ_nonempty (fun i => -b i) := by
  apply le_antisymm
  · have : Finset.univ.sup' Finset.univ_nonempty (fun i => -b i) ≤
        -Finset.univ.inf' Finset.univ_nonempty b :=
      Finset.sup'_le _ _ fun i _ => neg_le_neg (Finset.inf'_le b (Finset.mem_univ i))
    linarith
  · refine (Finset.le_inf'_iff _ _).2 fun i _ => ?_
    have := Finset.le_sup' (fun i => -b i) (Finset.mem_univ i)
    linarith

/-- The bilinear form `rᵀ y c`. -/
noncomputable def bil {n₁ n₂ : ℕ} (y : Fin n₁ × Fin n₂ → ℝ) (r : Fin n₁ → ℝ) (c : Fin n₂ → ℝ) :
    ℝ := ∑ a, ∑ b, r a * y (a, b) * c b

lemma measurePreserving_neg_on {κ : Type*} [Fintype κ] :
    MeasurePreserving (fun x : κ → ℝ => -x) (stdGaussianOn κ) (stdGaussianOn κ) := by
  refine ⟨measurable_neg, ?_⟩
  have := Measure.pi_map_pi (μ := fun _ : κ => gaussianReal 0 1) (f := fun _ (t : ℝ) => -t)
    (fun _ => measurable_neg.aemeasurable)
  simp only [gaussianReal_map_neg, neg_zero] at this
  exact this

/-- The Gaussian matrix process `X_{ij} = r iᵀ y c j + γ` as a matrix acting on `(y, γ)`. -/
def gordonAX {n₁ n₂ : ℕ} (r : I → Fin n₁ → ℝ) (c : J → Fin n₂ → ℝ) :
    Matrix (I × J) ((Fin n₁ × Fin n₂) ⊕ Unit) ℝ :=
  Matrix.of fun p => Sum.elim (fun ab => r p.1 ab.1 * c p.2 ab.2) (fun _ => (1 : ℝ))

/-- The comparison process `Y_{ij} = ⟨g, c j⟩ + ⟨h, r i⟩` acting on `(g, h)`. -/
def gordonBY {n₁ n₂ : ℕ} (r : I → Fin n₁ → ℝ) (c : J → Fin n₂ → ℝ) :
    Matrix (I × J) (Fin n₂ ⊕ Fin n₁) ℝ :=
  Matrix.of fun p => Sum.elim (c p.2) (r p.1)

omit [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] in
lemma gordonAX_cov {n₁ n₂ : ℕ} (r : I → Fin n₁ → ℝ) (c : J → Fin n₂ → ℝ) (p q : I × J) :
    (gordonAX r c * (gordonAX r c)ᵀ) p q =
      (∑ a, r p.1 a * r q.1 a) * (∑ b, c p.2 b * c q.2 b) + 1 := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp only [gordonAX, transpose_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, mul_one,
    Finset.univ_unique, Finset.sum_singleton]
  congr 1
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

omit [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] in
lemma gordonBY_cov {n₁ n₂ : ℕ} (r : I → Fin n₁ → ℝ) (c : J → Fin n₂ → ℝ) (p q : I × J) :
    (gordonBY r c * (gordonBY r c)ᵀ) p q = ∑ b, c p.2 b * c q.2 b + ∑ a, r p.1 a * r q.1 a := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [gordonBY, transpose_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]

omit [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] in
lemma gordonAX_mulVec {n₁ n₂ : ℕ} (r : I → Fin n₁ → ℝ) (c : J → Fin n₂ → ℝ)
    (x : (Fin n₁ × Fin n₂) ⊕ Unit → ℝ) :
    gordonAX r c *ᵥ x = fun p => bil (fun ab => x (Sum.inl ab)) (r p.1) (c p.2) + x (Sum.inr ()) := by
  funext p
  rw [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [gordonAX, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
    Finset.sum_singleton, one_mul, bil]
  congr 1
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

omit [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J] in
lemma gordonBY_mulVec {n₁ n₂ : ℕ} (r : I → Fin n₁ → ℝ) (c : J → Fin n₂ → ℝ)
    (h : Fin n₂ ⊕ Fin n₁ → ℝ) :
    gordonBY r c *ᵥ h = fun p : I × J => (fun j => ∑ b, h (Sum.inl b) * c j b) p.2 +
        (fun i => ∑ a, h (Sum.inr a) * r i a) p.1 := by
  funext p
  rw [mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [gordonBY, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Gordon's min-max inequality for a Gaussian bilinear form, finite index sets.** -/
theorem gordon_bilinear_finite {n₁ n₂ : ℕ} (r : I → Fin n₁ → ℝ) (c : J → Fin n₂ → ℝ)
    (hr : ∀ i, ∑ a, r i a ^ 2 = 1) (hc : ∀ j, ∑ b, c j b ^ 2 = 1) :
    ∫ g, supDot c g ∂stdGaussianOn (Fin n₂) - ∫ h, supDot r h ∂stdGaussianOn (Fin n₁) ≤
      ∫ y, minmax (fun p : I × J => bil y (r p.1) (c p.2)) ∂stdGaussianOn (Fin n₁ × Fin n₂) := by
  have hr' : ∀ i, ∑ a, r i a * r i a = 1 := fun i => by simpa [sq] using hr i
  have hc' : ∀ j, ∑ b, c j b * c j b = 1 := fun j => by simpa [sq] using hc j
  have hG := gordon_expectation_pi (gordonAX r c) (gordonBY r c)
    (fun p => by rw [gordonAX_cov, gordonBY_cov, hr', hc']; ring)
    (fun i j j' => by rw [gordonAX_cov, gordonBY_cov, hr']; simp)
    (fun i i' j j' _ => by
      rw [gordonAX_cov, gordonBY_cov]
      have h1 := dot_le_one (hr i) (hr i')
      have h2 := dot_le_one (hc j) (hc j')
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)])
  -- the right-hand side
  have hR : ∫ x, minmax (gordonAX r c *ᵥ x) ∂stdGaussianOn ((Fin n₁ × Fin n₂) ⊕ Unit) =
      ∫ y, minmax (fun p : I × J => bil y (r p.1) (c p.2)) ∂stdGaussianOn (Fin n₁ × Fin n₂) := by
    have e : ∀ x, minmax (gordonAX r c *ᵥ x) =
        minmax (fun p : I × J => bil (fun ab => x (Sum.inl ab)) (r p.1) (c p.2)) + x (Sum.inr ()) :=
      fun x => by rw [gordonAX_mulVec, minmax_add_const]
    have hi1 : Integrable (fun x : (Fin n₁ × Fin n₂) ⊕ Unit → ℝ =>
        minmax (fun p : I × J => bil (fun ab => x (Sum.inl ab)) (r p.1) (c p.2)))
        (stdGaussianOn _) := by
      refine ((integrable_minmax_on (gordonAX r c)).sub
        (integrable_coord_on (Sum.inr ()))).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply, e, add_sub_cancel_right]
    simp_rw [e]
    rw [integral_add hi1 (integrable_coord_on _), integral_coord_on, add_zero]
    exact integral_comp_inl (fun y => minmax (fun p : I × J => bil y (r p.1) (c p.2)))
  -- the left-hand side
  have hinf : ∀ h : Fin n₁ → ℝ, Finset.univ.inf' Finset.univ_nonempty
      (fun i => ∑ a, h a * r i a) = -supDot r (-h) := by
    intro h
    rw [inf'_eq_neg_sup'_neg]
    congr 1
    unfold supDot
    congr 1
    funext i
    simp [Finset.sum_neg_distrib]
  have hBYv : ∀ h : Fin n₂ ⊕ Fin n₁ → ℝ, minmax (gordonBY r c *ᵥ h) =
      supDot c (fun b => h (Sum.inl b)) + -supDot r (-fun a => h (Sum.inr a)) := by
    intro h
    rw [gordonBY_mulVec, minmax_sep (fun j => ∑ b, h (Sum.inl b) * c j b)
      (fun i => ∑ a, h (Sum.inr a) * r i a), hinf]
    rfl
  have hL : ∫ h, minmax (gordonBY r c *ᵥ h) ∂stdGaussianOn (Fin n₂ ⊕ Fin n₁) =
      ∫ g, supDot c g ∂stdGaussianOn (Fin n₂) - ∫ h, supDot r h ∂stdGaussianOn (Fin n₁) := by
    simp_rw [hBYv]
    have i1 : Integrable (fun h : Fin n₂ ⊕ Fin n₁ → ℝ => supDot c (fun b => h (Sum.inl b)))
        (stdGaussianOn _) :=
      (measurePreserving_comp_inl.integrable_comp
        (continuous_supDot c).aestronglyMeasurable).2 (integrable_supDot c)
    have i0 : Integrable (fun h : Fin n₁ → ℝ => -supDot r (-h)) (stdGaussianOn _) :=
      ((measurePreserving_neg_on.integrable_comp
        (continuous_supDot r).aestronglyMeasurable).2 (integrable_supDot r)).neg
    have i2 : Integrable (fun h : Fin n₂ ⊕ Fin n₁ → ℝ => -supDot r (-fun a => h (Sum.inr a)))
        (stdGaussianOn _) :=
      (measurePreserving_comp_inr.integrable_comp (g := fun h => -supDot r (-h))
        ((continuous_supDot r).comp continuous_neg).neg.aestronglyMeasurable).2 i0
    rw [integral_add i1 i2, integral_comp_inl (supDot c),
      integral_comp_inr (fun h : Fin n₁ → ℝ => -supDot r (-h)), integral_neg,
      integral_neg_on (continuous_supDot r)]
    ring
  rw [hL, hR] at hG
  exact hG

end EllipsoidFitting.TighterWindow
