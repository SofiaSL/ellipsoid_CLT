import graph.semicircle.recurrence
import graph.hermite_geometry

/-!
# Signed-permutation isotropy of graph polynomial means

The encoded graphs have odd coordinate degree at precisely their two boundary
vertices. Their matrices therefore transform by conjugation under coordinate
sign changes, and by simultaneous row and column permutation under coordinate
permutations. The Gaussian law has the same invariances. These facts force the
mean of every matrix polynomial to be a scalar identity matrix.
-/

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators Classical NNReal

namespace EllipsoidFitting.Graph

open Quantitative ProperRecursion OriginalEstimatesProof

private theorem sampleHermite_eval_sign (d k : ℕ) (hk : k ≤ 2) (ε x : ℝ)
    (hε : ε ^ 2 = 1) :
    (sampleHermite d k).eval (ε * x) = ε ^ k * (sampleHermite d k).eval x := by
  rcases sq_eq_one_iff.mp hε with rfl | rfl <;>
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
    simp [sampleHermite]

namespace FramedShape

private theorem sign_boundary_product (τ : FramedShape) (hτ : τ.RegularColumns)
    {d : ℕ} (ε : Fin d → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (c : Fin τ.toShape.circles ↪ Fin d) :
    (∏ b : Fin τ.toShape.circles,
      ε (c b) ^ (∑ a : Fin τ.toShape.squares, τ.toShape.index a b)) =
        ε (c τ.toShape.left) * ε (c τ.toShape.right) := by
  have hcol (b : Fin τ.toShape.circles) :
      (∑ a : Fin τ.toShape.squares, τ.toShape.index a b) =
        if b.val < 2 then 1 else 2 := by
    have h := hτ b.val
    have hb : b.val < τ.interior + 2 := b.isLt
    simp only [column, value, Fin.isLt, hb, and_self, ite_true] at h
    change (∑ a : Fin τ.squares, τ.edge a.val b.val) =
      if b.val < 2 then 1 else 2
    convert h using 1
  calc
    _ = ∏ b : Fin (τ.interior + 2), if b.val < 2 then ε (c b) else 1 := by
      apply Finset.prod_congr rfl
      intro b _
      rw [hcol]
      split_ifs <;> simp [hε]
    _ = _ := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have htail : (∏ b : Fin τ.interior,
          if b.succ.succ.val < 2 then ε (c b.succ.succ) else 1) = 1 := by
        apply Finset.prod_eq_one
        intro b _
        have hn : ¬(b.val + 1 + 1 < 2) := by omega
        simp only [Fin.val_succ, ite_eq_right hn]
      norm_num [Fin.val_zero, Fin.val_succ, htail, toShape]
      rfl

theorem labelingWeight_sign (τ : FramedShape) (hτ : τ.RegularColumns)
    (hb : τ.BoundedIndex) {d m : ℕ} (ε : Fin d → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (v : Fin m → Fin d → ℝ) (s : Fin τ.toShape.squares ↪ Fin m)
    (c : Fin τ.toShape.circles ↪ Fin d) :
    τ.toShape.labelingWeight (fun a i => ε i * v a i) s c =
      (ε (c τ.toShape.left) * ε (c τ.toShape.right)) * τ.toShape.labelingWeight v s c := by
  unfold BipartiteShape.labelingWeight
  have heval (a : Fin τ.toShape.squares) (b : Fin τ.toShape.circles) :
      (sampleHermite d (τ.toShape.index a b)).eval (ε (c b) * v (s a) (c b)) =
        ε (c b) ^ (τ.toShape.index a b) *
          (sampleHermite d (τ.toShape.index a b)).eval (v (s a) (c b)) :=
    sampleHermite_eval_sign d _ (hb _ _) _ _ (hε _)
  simp_rw [heval]
  simp only [Finset.prod_mul_distrib]
  rw [Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum]
  rw [sign_boundary_product τ hτ ε hε c]

theorem matrix_sign (τ : FramedShape) (hτ : τ.RegularColumns) (hb : τ.BoundedIndex)
    {d m : ℕ} (ε : Fin d → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    τ.toShape.matrix (fun a k => ε k * v a k) i j =
      (ε i * ε j) * τ.toShape.matrix v i j := by
  simp only [BipartiteShape.matrix, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro c _
  split_ifs with hc
  · rw [labelingWeight_sign τ hτ hb ε hε v s c, hc.1, hc.2]
  · simp

end FramedShape

theorem evaluate_sign {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (ε : Fin d → ℝ) (hε : ∀ i, ε i ^ 2 = 1) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    evaluate (fun a k => ε k * v a k) f i j = (ε i * ε j) * evaluate v f i j := by
  simp only [evaluate, Finsupp.linearCombination_apply, Finsupp.sum,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [FramedShape.matrix_sign _ (Cactus.encode_regularColumns t)
    (Cactus.encode_boundedIndex t) ε hε v i j]
  ring

private noncomputable def signAlgHom {d : ℕ} (ε : Fin d → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) : Mat d →ₐ[ℝ] Mat d where
  toFun M := fun i j => (ε i * ε j) * M i j
  map_zero' := by ext i j; simp
  map_one' := by
    ext i j
    by_cases h : i = j
    · subst j; simp [← pow_two, hε]
    · simp [h]
  map_add' M N := by
    ext i j
    change (ε i * ε j) * (M i j + N i j) =
      (ε i * ε j) * M i j + (ε i * ε j) * N i j
    ring
  map_mul' M N := by
    ext i j
    simp only [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    calc
      _ = (ε i * ε j) * (ε k ^ 2) * (M i k * N k j) := by rw [hε]; ring
      _ = _ := by ring
  commutes' r := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, ← pow_two, hε]
    · simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, h]

theorem aeval_evaluate_sign {d m : ℕ} (f : DerivationTree →₀ ℝ) (p : ℝ[X])
    (ε : Fin d → ℝ) (hε : ∀ i, ε i ^ 2 = 1) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    aeval (evaluate (fun a k => ε k * v a k) f) p i j =
      (ε i * ε j) * aeval (evaluate v f) p i j := by
  have he : evaluate (fun a k => ε k * v a k) f = signAlgHom ε hε (evaluate v f) := by
    ext a b
    exact evaluate_sign f ε hε v a b
  rw [he, aeval_algHom_apply]
  rfl

private theorem measurePreserving_signPoint (d : ℕ) (ε : Fin d → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) :
    MeasurePreserving (fun x : Fin d → ℝ => fun i => ε i * x i)
      (gaussianPoint d) (gaussianPoint d) := by
  apply measurePreserving_pi
  intro i
  rcases sq_eq_one_iff.mp (hε i) with h | h
  · have heq : (fun x : ℝ => ε i * x) = id := by
      funext x
      simp [h]
    change MeasurePreserving (fun x : ℝ => ε i * x)
      (gaussianReal 0 (d : ℝ≥0)⁻¹) (gaussianReal 0 (d : ℝ≥0)⁻¹)
    rw [heq]
    exact MeasurePreserving.id _
  · refine ⟨by fun_prop, ?_⟩
    have heq : (fun x : ℝ => ε i * x) = (fun x => -x) := by
      funext x
      simp [h]
    change Measure.map (fun x : ℝ => ε i * x) (gaussianReal 0 (d : ℝ≥0)⁻¹) =
      gaussianReal 0 (d : ℝ≥0)⁻¹
    rw [heq]
    simpa only [neg_zero] using (gaussianReal_map_neg (μ := 0) (v := (d : ℝ≥0)⁻¹))

theorem measurePreserving_signSample (d m : ℕ) (ε : Fin d → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) :
    MeasurePreserving (fun v : Fin m → Fin d → ℝ => fun a i => ε i * v a i)
      (gaussianSample d m) (gaussianSample d m) := by
  exact measurePreserving_pi _ _ fun _ => measurePreserving_signPoint d ε hε

namespace BipartiteShape

private def circlePermutation {d k : ℕ} (e : Equiv.Perm (Fin d)) :
    (Fin k ↪ Fin d) ≃ (Fin k ↪ Fin d) where
  toFun c := c.trans e.toEmbedding
  invFun c := c.trans e.symm.toEmbedding
  left_inv c := by ext a; simp
  right_inv c := by ext a; simp

theorem matrix_coordinate_permutation (τ : BipartiteShape) {d m : ℕ}
    (e : Equiv.Perm (Fin d)) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    τ.matrix (fun a k => v a (e k)) i j = τ.matrix v (e i) (e j) := by
  unfold matrix
  apply Finset.sum_congr rfl
  intro s _
  apply Fintype.sum_equiv (circlePermutation e)
  intro c
  have hl : (circlePermutation e c) τ.left = e i ↔ c τ.left = i := by
    exact e.injective.eq_iff
  have hr : (circlePermutation e c) τ.right = e j ↔ c τ.right = j := by
    exact e.injective.eq_iff
  simp only [hl, hr]
  rfl

end BipartiteShape

theorem evaluate_coordinate_permutation {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (e : Equiv.Perm (Fin d)) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    evaluate (fun a k => v a (e k)) f i j = evaluate v f (e i) (e j) := by
  simp only [evaluate, Finsupp.linearCombination_apply, Finsupp.sum,
    Matrix.sum_apply, Matrix.smul_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [BipartiteShape.matrix_coordinate_permutation]

theorem aeval_evaluate_coordinate_permutation {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (p : ℝ[X]) (e : Equiv.Perm (Fin d)) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    aeval (evaluate (fun a k => v a (e k)) f) p i j =
      aeval (evaluate v f) p (e i) (e j) := by
  have he : evaluate (fun a k => v a (e k)) f =
      Matrix.reindexAlgEquiv ℝ ℝ e.symm (evaluate v f) := by
    ext a b
    exact evaluate_coordinate_permutation f e v a b
  rw [he, aeval_algHom_apply]
  rfl

private theorem measurePreserving_permutePoint (d : ℕ) (e : Equiv.Perm (Fin d)) :
    MeasurePreserving (fun x : Fin d → ℝ => fun i => x (e i))
      (gaussianPoint d) (gaussianPoint d) := by
  have hfun : (MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) e.symm :
      (Fin d → ℝ) → Fin d → ℝ) = (fun x i => x (e i)) := by
    funext x i
    simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      Equiv.symm_symm, eq_rec_constant]
  simpa only [gaussianPoint, hfun] using
    measurePreserving_piCongrLeft (fun _ : Fin d => gaussianReal 0 (d : ℝ≥0)⁻¹) e.symm

theorem measurePreserving_permuteSample (d m : ℕ) (e : Equiv.Perm (Fin d)) :
    MeasurePreserving (fun v : Fin m → Fin d → ℝ => fun a i => v a (e i))
      (gaussianSample d m) (gaussianSample d m) := by
  exact measurePreserving_pi _ _ fun _ => measurePreserving_permutePoint d e

/-- Polynomial matrix means are diagonal, by invariance under a single
coordinate sign flip. -/
theorem integral_aeval_evaluate_offdiag {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (p : ℝ[X]) (i j : Fin d) (hij : i ≠ j) :
    (∫ v : Fin m → Fin d → ℝ, aeval (evaluate v f) p i j ∂gaussianSample d m) = 0 := by
  let ε : Fin d → ℝ := fun k => if k = i then -1 else 1
  have hε (k : Fin d) : ε k ^ 2 = 1 := by simp only [ε]; split_ifs <;> norm_num
  have hμ := measurePreserving_signSample d m ε hε
  have hmeas : AEStronglyMeasurable
      (fun v : Fin m → Fin d → ℝ => aeval (evaluate v f) p i j) (gaussianSample d m) :=
    (matrix_aeval_isPolyFn (m := m) (fun a b => evaluate_isPolyFn f a b) p i j).integrable.aestronglyMeasurable
  have hmap := integral_map (μ := gaussianSample d m) hμ.measurable.aemeasurable
    (hμ.map_eq.symm ▸ hmeas)
  rw [hμ.map_eq] at hmap
  simp_rw [aeval_evaluate_sign f p ε hε, show ε i * ε j = -1 by simp [ε, Ne.symm hij]] at hmap
  rw [integral_const_mul] at hmap
  linarith

theorem integral_aeval_evaluate_diag_eq {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (p : ℝ[X]) (i j : Fin d) :
    (∫ v : Fin m → Fin d → ℝ, aeval (evaluate v f) p i i ∂gaussianSample d m) =
      ∫ v : Fin m → Fin d → ℝ, aeval (evaluate v f) p j j ∂gaussianSample d m := by
  let e : Equiv.Perm (Fin d) := Equiv.swap i j
  have hμ := measurePreserving_permuteSample d m e
  have hmeas : AEStronglyMeasurable
      (fun v : Fin m → Fin d → ℝ => aeval (evaluate v f) p i i) (gaussianSample d m) :=
    (matrix_aeval_isPolyFn (m := m) (fun a b => evaluate_isPolyFn f a b) p i i).integrable.aestronglyMeasurable
  have hmap := integral_map (μ := gaussianSample d m) hμ.measurable.aemeasurable
    (hμ.map_eq.symm ▸ hmeas)
  rw [hμ.map_eq] at hmap
  simpa only [aeval_evaluate_coordinate_permutation, e, Equiv.swap_apply_left] using hmap

/-- The scalar is the normalized expected trace. The statement also covers
dimension zero, whose matrix type is a singleton. -/
theorem integral_aeval_evaluate_eq_scalar_identity {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (p : ℝ[X]) :
    (fun i j => ∫ v : Fin m → Fin d → ℝ,
      aeval (evaluate v f) p i j ∂gaussianSample d m) =
      ((∫ v : Fin m → Fin d → ℝ,
        (aeval (evaluate v f) p).trace ∂gaussianSample d m) / d) • (1 : Mat d) := by
  ext i j
  by_cases hij : i = j
  · subst j
    have hd : 0 < d := Fin.pos i
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have htrace : (∫ v : Fin m → Fin d → ℝ,
        (aeval (evaluate v f) p).trace ∂gaussianSample d m) =
        (d : ℝ) * ∫ v : Fin m → Fin d → ℝ,
          aeval (evaluate v f) p i i ∂gaussianSample d m := by
      simp only [Matrix.trace, Matrix.diag]
      rw [integral_finsetSum]
      · simp_rw [integral_aeval_evaluate_diag_eq f p _ i]
        simp
      · intro k _
        exact (matrix_aeval_isPolyFn (fun a b => evaluate_isPolyFn f a b) p k k).integrable
    rw [htrace]
    simp [Matrix.smul_apply, hdR]
  · simp [integral_aeval_evaluate_offdiag f p i j hij, Matrix.smul_apply,
      hij]

end EllipsoidFitting.Graph
