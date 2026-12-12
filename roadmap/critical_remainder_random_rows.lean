import roadmap.critical_mixed_fresh_score

/-!
# Critical remainder random rows

This module collects the following parts, each in its own section:

- `critical_mixed_boundary_trace`: The double boundary contraction of the mixed score
- `critical_mixed_clipped_score`: Clipped coefficient-energy test for the mixed score
- `critical_mixed_exchange`: Exchangeability of the marked mixed-score coefficient energy
- `critical_remainder_random_rows`: Orthogonality in the opposite-column fluctuation
-/

/-! ## `critical_mixed_boundary_trace` -/

section

/-! # The double boundary contraction of the mixed score

With the other physical columns fixed, a single cactus has diagonal bilinear
coefficients in its two exterior columns. A horizontal chain of length at
least two has zero diagonal bilinear coefficients. Their product therefore
has zero mean after refreshing its two boundary columns. -/

open Matrix MeasureTheory
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Roadmap.FreshDiagonal
open EllipsoidFitting.Graph Graph.ProperRecursion Quantitative Graph.OriginalEstimatesProof
  Graph.HorizontalJoin Graph.HorizontalJoin.ColumnCollision Graph.GaussianLinearHilbertMoment
  Graph.GaussianProductQuadratic CriticalGram

/-- Pin both exterior columns to standard basis vectors. -/
noncomputable def boundaryBasis {d m : ℕ} (v : Fin m → Fin d → ℝ) (i k : Fin d)
    (r t : Fin m) := PhysicalColumnLeverage.restoreColumn (PhysicalColumnLeverage.restoreColumn v i (Pi.single r 1)) k (Pi.single t 1)

private theorem pin_obstruction {d m : ℕ} (τ : FramedShape) (v : Fin m → Fin d → ℝ)
    {i k : Fin d} (hik : i ≠ k) (r t : Fin m) (a b : Fin τ.squares)
    (ha : τ.edge a 0 = 1) (hb : τ.edge b 1 = 1)
    (h : ∀ S : Fin τ.squares ↪ Fin m, S a = r → S b = t → False) :
    τ.toShape.matrix (boundaryBasis v i k r t) i k = 0 := by
  classical
  unfold BipartiteShape.matrix
  apply Finset.sum_eq_zero
  intro S _
  apply Finset.sum_eq_zero
  intro C _
  split_ifs with hc
  · unfold BipartiteShape.labelingWeight
    by_cases hl : S a = r
    · have hr : S b ≠ t := h S hl
      apply Finset.prod_eq_zero (Finset.mem_univ b)
      apply Finset.prod_eq_zero (Finset.mem_univ τ.toShape.right)
      change (sampleHermite d (τ.edge b 1)).eval (boundaryBasis v i k r t (S b) (C τ.toShape.right)) = 0
      rw [hc.2,hb]
      simp [boundaryBasis,PhysicalColumnLeverage.restoreColumn,Pi.single_apply]
      exact hr
    · apply Finset.prod_eq_zero (Finset.mem_univ a)
      apply Finset.prod_eq_zero (Finset.mem_univ τ.toShape.left)
      change (sampleHermite d (τ.edge a 0)).eval (boundaryBasis v i k r t (S a) (C τ.toShape.left)) = 0
      rw [hc.1,ha]
      simp [boundaryBasis,PhysicalColumnLeverage.restoreColumn,hik,Pi.single_apply]
      exact hl
  · rfl

private theorem boundary_unit (τ : FramedShape) (hτ : τ.RegularColumns) (n : ℕ) (hn : n < 2) :
    ∃ a : Fin τ.squares, τ.edge a n = 1 := by
  have hc : n < τ.interior + 2 := by omega
  have hsum : ∑ a : Fin τ.squares, τ.value a n = 1 := by
    simpa [FramedShape.column,hn] using hτ n
  obtain ⟨a,_,ha⟩ := Finset.sum_pos_iff.mp (hsum ▸ Nat.zero_lt_one : 0 < ∑ a : Fin τ.squares, τ.value a n)
  have hle := Finset.single_le_sum (f:=fun a : Fin τ.squares => τ.value a n)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have he : τ.value a n = 1 := by omega
  exact ⟨a,by simpa [FramedShape.value,a.isLt,hc] using he⟩

/-- A cactus receives both boundary coordinates from the same physical row. -/
theorem evaluate_boundaryBasis_offdiag {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) {i k : Fin d} (hik : i ≠ k) {r t : Fin m} (hrt : r ≠ t) :
    evaluate (boundaryBasis v i k r t) f i k = 0 := by
  simp only [evaluate_supported_sum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro u _
  obtain ⟨a,ha⟩ := boundary_unit _ (Cactus.encode_regularColumns u.val) 0 (by decide)
  have hb : (Cactus.encode u.val).edge a 1 = 1 := (Cactus.encode_boundarySymmetric u.val a).symm.trans ha
  rw [pin_obstruction _ v hik r t a a ha hb (fun _ h₁ h₂ => hrt (h₁.symm.trans h₂)),mul_zero]

private theorem join_boundaryBasis_diag {d m : ℕ} (τ σ : FramedShape)
    (hτ : τ.RegularColumns) (hσ : σ.RegularColumns)
    (v : Fin m → Fin d → ℝ) {i k : Fin d} (hik : i ≠ k) (r : Fin m) :
    (τ.join σ).toShape.matrix (boundaryBasis v i k r r) i k = 0 := by
  obtain ⟨a,ha⟩ := boundary_unit _ hτ 0 (by decide)
  obtain ⟨b,hb⟩ := boundary_unit _ hσ 1 (by decide)
  let l : Fin (τ.join σ).squares := ⟨a.val,by change a.val < τ.squares + σ.squares; omega⟩
  let u : Fin (τ.join σ).squares := ⟨τ.squares+b.val,by change _ < τ.squares + σ.squares; omega⟩
  apply pin_obstruction _ v hik r r l u
  · simp [l,FramedShape.join,FramedShape.value,a.isLt,ha]
  · simp [u,FramedShape.join,FramedShape.value,b.isLt,hb]
  · intro S hl hu
    have h := congrArg Fin.val (S.injective (hl.trans hu.symm))
    change a.val = τ.squares + b.val at h
    omega

/-- Injectivity makes the two exterior rows distinct at every nonlinear level. -/
theorem level_boundaryBasis_diag {d m s : ℕ} (hs : 2 ≤ s) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) {i k : Fin d} (hik : i ≠ k) (r : Fin m) :
    horizontalRecurrenceLevel f s (boundaryBasis v i k r r) i k = 0 := by
  obtain ⟨n,rfl⟩ : ∃ n, s=n+2 := ⟨s-2,by omega⟩
  simp only [horizontalRecurrenceLevel_pos f (by omega : 0< n+2),
    evaluate_horizontal_succ_join f (by omega : 0< n+1),Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro t _
  apply Finset.sum_eq_zero
  intro children _
  rw [join_boundaryBasis_diag _ _ (Cactus.encode_regularColumns _) _ v hik r,mul_zero]
  apply FramedShape.chain_regularColumns
  · intro h
    have hl := congrArg List.length h
    simp at hl
  · intro τ ht
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp ht
    exact Cactus.encode_regularColumns _

/-- The coefficientwise double boundary contraction vanishes even with every
interior column held fixed. -/
theorem mixed_boundary_contraction {d m s : ℕ} (hs : 2 ≤ s) (f g : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) {i k : Fin d} (hik : i ≠ k) (r t : Fin m) :
    evaluate (boundaryBasis v i k r t) f i k *
      horizontalRecurrenceLevel g s (boundaryBasis v i k r t) i k = 0 := by
  by_cases h : r=t
  · subst t
    rw [level_boundaryBasis_diag hs g v hik r,mul_zero]
  · rw [evaluate_boundaryBasis_offdiag f v hik h,zero_mul]

open private level_diag centered_mean from graph.polynomial.horizontal.direct

/-- The bilinear coefficient matrix on the two exterior columns. -/
noncomputable def boundaryMatrix {d m : ℕ} (f : DerivationTree →₀ ℝ) (s : ℕ)
    (v : Fin m → Fin d → ℝ) (i k : Fin d) : Mat m :=
  fun r t => horizontalRecurrenceLevel f s (boundaryBasis v i k r t) i k

private theorem level_symm {d m s : ℕ} (hs : 0 < s) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : (horizontalRecurrenceLevel f s v).IsSymm := by
  rw [horizontalRecurrenceLevel_pos f hs]
  exact evaluateFramed_horizontal_isSymm _ _ _

private theorem rowCoefficients_boundary {d m s : ℕ} (hs : 0 < s) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (i k : Fin d) :
    rowCoefficients f s v i k = boundaryMatrix f s v i k *ᵥ (fun a => v a k) := by
  funext r
  by_cases hik : i=k
  · subst k
    simp [rowCoefficients,boundaryMatrix,Matrix.mulVec,dotProduct,level_diag hs]
  let w := PhysicalColumnLeverage.restoreColumn v i (Pi.single r 1)
  have he : PhysicalColumnLeverage.restoreColumn w k (fun a => v a k) = w := by
    funext a b
    by_cases h : b=k
    · subst b
      simp [PhysicalColumnLeverage.restoreColumn,w,Ne.symm hik]
    · simp [PhysicalColumnLeverage.restoreColumn,h]
  have h := congrFun (level_row_refresh hs f w k (fun a => v a k)) i
  rw [he] at h
  change horizontalRecurrenceLevel f s w i k = _
  rw [(level_symm hs f w).apply k i,h]
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro t _
  exact congrArg (· * v t k) ((level_symm hs f (PhysicalColumnLeverage.restoreColumn w k (Pi.single t 1))).apply i k)

/-- Contract the first exterior column. This quadratic coefficient in the
second exterior column has zero trace for every sample. -/
noncomputable def boundaryContraction {d m : ℕ} (f g : DerivationTree →₀ ℝ) (s : ℕ)
    (v : Fin m → Fin d → ℝ) (i k : Fin d) : Mat m :=
  let M := (boundaryMatrix f 1 v i k).transpose * boundaryMatrix g s v i k
  (1/2:ℝ) • (M + M.transpose)

theorem boundaryContraction_isSymm {d m s : ℕ} (f g : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (i k : Fin d) : (boundaryContraction f g s v i k).IsSymm := by
  unfold boundaryContraction Matrix.IsSymm
  rw [Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_transpose,add_comm]

theorem boundaryContraction_diag {d m s : ℕ} (hs : 2 ≤ s) (f g : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (i k : Fin d) (t : Fin m) :
    boundaryContraction f g s v i k t t = 0 := by
  have hz : ∀ r, boundaryMatrix f 1 v i k r t * boundaryMatrix g s v i k r t = 0 := by
    intro r
    by_cases hik : i=k
    · subst k
      simp [boundaryMatrix,level_diag (by decide : 0<1)]
    · simpa only [boundaryMatrix,horizontalRecurrenceLevel_one] using
        mixed_boundary_contraction hs f g v hik r t
  simp only [boundaryContraction,Matrix.smul_apply,Matrix.add_apply,Matrix.transpose_apply,
    Matrix.mul_apply,hz,Finset.sum_const_zero,add_zero,smul_zero]

private theorem boundaryContraction_quadratic {d m s : ℕ} (hs : 0 < s) (f g : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (i k : Fin d) :
    rowCoefficients f 1 v i k ⬝ᵥ rowCoefficients g s v i k =
      (fun a => v a k) ⬝ᵥ (boundaryContraction f g s v i k *ᵥ (fun a => v a k)) := by
  let x := fun a => v a k
  let A := boundaryMatrix f 1 v i k
  let B := boundaryMatrix g s v i k
  let M := A.transpose * B
  have hM : (A *ᵥ x) ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
    dsimp only [M]
    rw [←Matrix.mulVec_mulVec]
    simpa only [Matrix.vecMul_transpose] using (Matrix.dotProduct_mulVec x A.transpose (B *ᵥ x)).symm
  rw [rowCoefficients_boundary (by decide : 0<1),rowCoefficients_boundary hs]
  change (A *ᵥ x) ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (((1/2:ℝ) • (M + M.transpose)) *ᵥ x)
  rw [hM,Matrix.smul_mulVec,dotProduct_smul,Matrix.add_mulVec,dotProduct_add,
    Matrix.dotProduct_transpose_mulVec]
  ring

private theorem symm_gram_trace {d m : ℕ} (A B : Matrix (Fin d) (Fin m) ℝ) :
    ((1/2:ℝ) • (A.transpose * B + (A.transpose * B).transpose)).trace =
      ∑ k, A k ⬝ᵥ B k := by
  simp only [Matrix.trace_smul,Matrix.trace_add,Matrix.trace_transpose,smul_eq_mul]
  rw [show ∀ x : ℝ, 1/2*(x+x)=x by intro x; ring]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,dotProduct]
  exact Finset.sum_comm

private theorem diagonalCoefficient_trace {d m s : ℕ} (hs : 0 < s) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) :
    (diagonalCoefficient f s v i).trace = ∑ k,
      (fun a => v a k) ⬝ᵥ (boundaryContraction f f s v i k *ᵥ (fun a => v a k)) :=
  (symm_gram_trace (rowCoefficients f 1 v i) (rowCoefficients f s v i)).trans
    (Finset.sum_congr rfl (fun k _ => boundaryContraction_quadratic hs f f v i k))

/-- The coefficient in the remaining fresh column after the other exterior
column has been averaged out, summed over endpoint choices and signed modes. -/
noncomputable def traceCoefficient {d m : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ)
    (v : Fin m → Fin d → ℝ) (k : Fin d) : Mat m :=
  (d:ℝ)⁻¹ • ∑ i, ∑ j ∈ modes K, activationCoefficients K j.val • boundaryContraction f f j.val v i k

theorem traceCoefficient_diag {d m : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ)
    (v : Fin m → Fin d → ℝ) (k : Fin d) (t : Fin m) : traceCoefficient f K v k t t = 0 := by
  simp only [traceCoefficient,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  have hz (i : Fin d) : ∑ j ∈ modes K, activationCoefficients K j.val *
      boundaryContraction f f j.val v i k t t = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [boundaryContraction_diag (Finset.mem_filter.mp hj).2,mul_zero]
  simp [hz]

theorem traceCoefficient_refresh {d m : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ)
    (v : Fin m → Fin d → ℝ) (k : Fin d) (x : Fin m → ℝ) :
    traceCoefficient f K (PhysicalColumnLeverage.restoreColumn v k x) k = traceCoefficient f K v k := by
  have he (i : Fin d) (r t : Fin m) : boundaryBasis (PhysicalColumnLeverage.restoreColumn v k x) i k r t = boundaryBasis v i k r t := by
    funext a b
    by_cases hk : b=k <;> simp [boundaryBasis,PhysicalColumnLeverage.restoreColumn,hk]
  have hM (s : ℕ) (i : Fin d) : boundaryMatrix f s (PhysicalColumnLeverage.restoreColumn v k x) i k = boundaryMatrix f s v i k := by
    ext r t
    simp only [boundaryMatrix,he]
  simp only [traceCoefficient,boundaryContraction,hM]

theorem traceCoefficient_isSymm {d m : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ)
    (v : Fin m → Fin d → ℝ) (k : Fin d) : (traceCoefficient f K v k).IsSymm := by
  change _ᵀ = _
  simp only [traceCoefficient,Matrix.transpose_smul,Matrix.transpose_sum,(boundaryContraction_isSymm _ _ _ _ _).eq]

/-- The entire conditional trace is a sum of centered fresh-column quadratic
forms. Every diagonal coefficient in these forms vanishes pointwise. -/
theorem mixedConditionalTrace_centered_eq {d m : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ)
    (v : Fin m → Fin d → ℝ) :
    mixedConditionalTrace f K v = ∑ k, centeredQuadraticVariance (d:ℝ≥0)⁻¹
      (traceCoefficient f K v k) (fun a => v a k) := by
  have hz (k : Fin d) : (traceCoefficient f K v k).trace = 0 := by
    simp only [Matrix.trace,Matrix.diag,traceCoefficient_diag,Finset.sum_const_zero]
  simp only [centeredQuadraticVariance,hz,mul_zero,sub_zero]
  simp only [mixedConditionalTrace,mixedCoefficient,Matrix.trace_sum,Matrix.trace_smul,
    traceCoefficient,Matrix.smul_mulVec,Matrix.sum_mulVec,dotProduct_sum,dotProduct_smul,smul_eq_mul]
  rw [← Finset.mul_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [diagonalCoefficient_trace (by have := (Finset.mem_filter.mp hj).2; omega)]
  exact Finset.mul_sum ..

open private mixedCoefficient_refresh mixedCoefficient_symm from roadmap.critical_mixed_fresh_score

/-- The coefficient of the entire mixed score on each fresh physical column. -/
noncomputable def scoreCoefficient {d m : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) : Mat m :=
  mixedCoefficient f K v i + traceCoefficient f K v i

theorem scoreCoefficient_refresh {d m : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) (x : Fin m → ℝ) :
    scoreCoefficient f K (PhysicalColumnLeverage.restoreColumn v i x) i = scoreCoefficient f K v i := by
  simp only [scoreCoefficient,mixedCoefficient_refresh,traceCoefficient_refresh]

theorem scoreCoefficient_isSymm {d m : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) : (scoreCoefficient f K v i).IsSymm :=
  (mixedCoefficient_symm f K v i).add (traceCoefficient_isSymm f K v i)

theorem mixedTrace_fresh_sum {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (f : DerivationTree →₀ ℝ) (K : ℕ) (v : Fin m → Fin d → ℝ) :
    mixedTrace f v K = ∑ i, centeredQuadraticVariance (d:ℝ≥0)⁻¹
      (scoreCoefficient f K v i) (fun a => v a i) := by
  have h := mixedTrace_centered_eq hd hm f K v
  rw [mixedConditionalTrace_centered_eq] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [scoreCoefficient,centeredQuadraticVariance,Matrix.add_mulVec,dotProduct_add,Matrix.trace_add]
  ring

end EllipsoidFitting.Roadmap.FreshDiagonal

end

/-! ## `critical_mixed_clipped_score` -/

section

/-! # Clipped coefficient-energy test for the mixed score

The two-boundary cancellation represents the mixed score as a sum of
centered quadratic forms in fresh columns. Clipping before the Gaussian
fiber integral gives a second moment bound that also holds for expansions
with heavy coefficient tails. -/

open Matrix MeasureTheory
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Roadmap.FreshDiagonal
open EllipsoidFitting.Graph Graph.ProperRecursion Quantitative Graph.OriginalEstimatesProof
  Graph.HorizontalJoin Graph.HorizontalJoin.ColumnCollision Graph.GaussianLinearHilbertMoment
  Graph.GaussianProductQuadratic Graph.PhysicalReceiverMoments CriticalGram

open private lower_of_fresh_column from graph.polynomial.horizontal.direct
open private coeff_measurable from roadmap.critical_fresh_diagonal

private theorem integrable_bounded_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} (hm : Measurable F) (hp : ∀ x, 0 ≤ F x)
    {B : ℝ} (hB : ∀ x, F x ≤ B) : Integrable F μ :=
  (integrable_const B).mono' hm.aestronglyMeasurable (.of_forall fun x => by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hp x)] using hB x)

private theorem clip_sum_sq {d : ℕ} (z : Fin d → ℝ) :
    min ((∑ i, z i)^2) ((d:ℝ)^2) ≤ ∑ i, min ((d:ℝ)*z i^2) ((d:ℝ)^2) := by
  by_cases h : ∀ i, (d:ℝ)*z i^2 ≤ ((d:ℝ)^2)
  · simp only [min_eq_left (h _),←Finset.mul_sum]
    apply (min_le_left ..).trans
    simpa only [Finset.card_univ,Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=z))
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have hl := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun i => min ((d:ℝ)*z i^2) ((d:ℝ)^2))
      (fun _ _ => le_min (by positivity) (sq_nonneg _)) (Finset.mem_univ i)
    rw [min_eq_right (le_of_not_ge hi)] at hl
    exact (min_le_right ..).trans hl

/-- A symmetric coefficient field independent of its marked column can be
clipped inside the energy expectation. -/
private theorem clipped_fiber_le {d m : ℕ} (hd : 0 < d) (i : Fin d)
    (P : (Fin m → Fin d → ℝ) → Mat m)
    (hPm : ∀ a b, Measurable (fun v => P v a b)) (hPs : ∀ v, (P v).IsSymm)
    (hPr : ∀ v x, P (PhysicalColumnLeverage.restoreColumn v i x) = P v) :
    let Z := fun v => centeredQuadraticVariance (d:ℝ≥0)⁻¹ (P v) (fun r => v r i)
    (∫ v, min ((d:ℝ)*Z v^2) ((d:ℝ)^2) ∂gaussianSample d m) ≤
      ∫ v, min ((2/(d:ℝ))*frobInner (P v) (P v)) ((d:ℝ)^2) ∂gaussianSample d m := by
  let ν := (d:ℝ≥0)⁻¹
  let F := fun v => min ((d:ℝ)*centeredQuadraticVariance ν (P v) (fun r => v r i)^2) ((d:ℝ)^2)
  let G := fun v => min ((2/(d:ℝ))*frobInner (P v) (P v)) ((d:ℝ)^2)
  have hmF : Measurable F := by
    unfold F centeredQuadraticVariance
    simp only [Matrix.mulVec,dotProduct,Matrix.trace,Matrix.diag]
    fun_prop (disch := exact hPm _ _)
  have hmG : Measurable G := by
    unfold G
    simp only [frobInner_eq_sum]
    fun_prop (disch := exact hPm _ _)
  have hF : Integrable F (gaussianSample d m) := integrable_bounded_nonneg hmF
    (fun _ => le_min (by positivity) (sq_nonneg _)) (fun _ => min_le_right ..)
  have hG : Integrable G (gaussianSample d m) := integrable_bounded_nonneg hmG
    (fun v => le_min (mul_nonneg (by positivity) (frobInner_self_nonneg (P v))) (sq_nonneg _))
    (fun _ => min_le_right ..)
  have h := lower_of_fresh_column i (fun v => G v-F v) (hG.sub hF) (hmG.sub hmF) (c:=0) ?_
  · change ∫ v,F v ∂_ ≤ ∫ v,G v ∂_
    rw [integral_sub hG hF] at h
    linarith
  intro v
  let μ := iidGaussian (Fin m) ν
  let D := fun x => (d:ℝ)*centeredQuadraticVariance ν (P v) x^2
  have hD : Integrable D μ := (integrable_centeredQuadraticVariance_pow ν (P v) 2).const_mul _
  have hclip : Integrable (fun x => min (D x) ((d:ℝ)^2)) μ :=
    hD.inf (integrable_const _)
  have hE : (∫ x, D x ∂μ) = 2/(d:ℝ)*frobInner (P v) (P v) := by
    dsimp only [D,μ]
    rw [integral_const_mul,integral_centeredQuadraticVariance_sq _ _ (hPs v)]
    simp only [ν,NNReal.coe_inv,NNReal.coe_natCast]
    field_simp [Nat.cast_ne_zero.mpr hd.ne']
  have he (x : Fin m → ℝ) : G (PhysicalColumnLeverage.restoreColumn v i x)-F (PhysicalColumnLeverage.restoreColumn v i x) = G v-min (D x) ((d:ℝ)^2) := by
    simp only [G,F,D,hPr,PhysicalColumnLeverage.restoreColumn,ite_true]
  simp_rw [he]
  change 0 ≤ ∫ x, G v-min (D x) ((d:ℝ)^2) ∂μ
  rw [integral_sub (integrable_const _) hclip,integral_const,probReal_univ,one_smul,sub_nonneg]
  apply le_min
  · rw [←hE]
    exact integral_mono hclip hD (fun _ => min_le_left ..)
  · apply (integral_mono hclip (integrable_const (((d:ℝ)^2))) (fun _ => min_le_right ..)).trans_eq
    simp

private theorem scoreCoefficient_measurable {d m : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ)
    (k : Fin d) (a b : Fin m) :
    Measurable (fun v : Fin m → Fin d → ℝ => scoreCoefficient f K v k a b) := by
  have hD (s : ℕ) : Measurable (fun v : Fin m → Fin d → ℝ => diagonalCoefficient f s v k a b) :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (coeff_measurable f s k))
  have hB (s : ℕ) (i : Fin d) (r t : Fin m) :
      Measurable (fun v : Fin m → Fin d → ℝ => boundaryMatrix f s v i k r t) := by
    apply (horizontalRecurrenceLevel_isPolyFn f s i k).continuous.measurable.comp
    apply Measurable.of_eval_matrix
    intro e j
    by_cases hj : j=k <;> by_cases hi : j=i <;> simp [boundaryBasis,PhysicalColumnLeverage.restoreColumn,hj,hi]
    fun_prop
  simp only [scoreCoefficient,Matrix.add_apply,mixedCoefficient,traceCoefficient,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,boundaryContraction,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.add_apply]
  fun_prop (disch := first | exact hD _ | exact hB _ _ _ _)

/-- Finite-dimensional reduction of the clipped mixed second moment to
energies of signed, sample-dependent coefficient matrices. -/
theorem mixedTrace_clipped_energy {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (f : DerivationTree →₀ ℝ) (K : ℕ) :
    (∫ v, min (mixedTrace f v K ^ 2) ((d:ℝ)^2) ∂gaussianSample d m) ≤
      ∑ i, ∫ v, min ((2/(d:ℝ))*frobInner (scoreCoefficient f K v i) (scoreCoefficient f K v i))
        ((d:ℝ)^2) ∂gaussianSample d m := by
  let Z := fun (i : Fin d) (v : Fin m → Fin d → ℝ) =>
    centeredQuadraticVariance (d:ℝ≥0)⁻¹ (scoreCoefficient f K v i) (fun r => v r i)
  have hmZ (i : Fin d) : Measurable (Z i) := by
    have hP (a b : Fin m) : Measurable (fun v : Fin m → Fin d → ℝ => scoreCoefficient f K v i a b) :=
      scoreCoefficient_measurable f K i a b
    unfold Z centeredQuadraticVariance
    simp only [Matrix.mulVec,dotProduct,Matrix.trace,Matrix.diag]
    fun_prop (disch := exact hP _ _)
  let F := fun (i : Fin d) v => min ((d:ℝ)*(Z i v)^2) ((d:ℝ)^2)
  have hiF (i : Fin d) : Integrable (F i) (gaussianSample d m) :=
    integrable_bounded_nonneg (by dsimp only [F]; fun_prop (disch := exact hmZ i))
      (fun _ => le_min (by positivity) (sq_nonneg _)) (fun _ => min_le_right ..)
  have hiS : Integrable (fun v => min ((∑ i, Z i v)^2) ((d:ℝ)^2)) (gaussianSample d m) :=
    integrable_bounded_nonneg (by fun_prop (disch := exact hmZ _))
      (fun _ => le_min (sq_nonneg _) (sq_nonneg _)) (fun _ => min_le_right ..)
  simp_rw [mixedTrace_fresh_sum hd hm]
  apply (integral_mono hiS (integrable_finsetSum _ (fun i _ => hiF i)) (fun v => clip_sum_sq (fun i => Z i v))).trans
  rw [integral_finsetSum _ (fun i _ => hiF i)]
  apply Finset.sum_le_sum
  intro i _
  exact clipped_fiber_le hd i (fun v => scoreCoefficient f K v i)
    (scoreCoefficient_measurable f K i) (fun v => scoreCoefficient_isSymm f K v i)
    (fun v x => scoreCoefficient_refresh f K v i x)

/-- Coefficient-energy hypotheses can be supplied directly to the critical
window's clipped mixed-score test at any slack. -/
theorem mixed_clippedSecondMoment_of_energy {n K : ℕ → ℕ} (f : ℕ → DerivationTree →₀ ℝ)
    {η : ℝ} (hn : ∀ᶠ d : ℕ in Filter.atTop, 0 < n d)
    (hE : ∀ᶠ d : ℕ in Filter.atTop, (∑ i : Fin d, ∫ v, min ((2/(d:ℝ))*
      frobInner (scoreCoefficient (f d) (K d) v i) (scoreCoefficient (f d) (K d) v i))
      ((d:ℝ)^2) ∂gaussianSample d (n d)) ≤ (d:ℝ)^(1+η)) :
    ClippedSecondMoment (n:=n) η (fun d v => score (f d) v (K d) .mixed) := by
  filter_upwards [hn,hE,Filter.eventually_ge_atTop (1:ℕ)] with d hm he hd
  exact (mixedTrace_clipped_energy (by omega) hm (f d) (K d)).trans he

end EllipsoidFitting.Roadmap.FreshDiagonal

end

/-! ## `critical_mixed_exchange` -/

section

/-! # Exchangeability of the marked mixed-score coefficient energy -/

open MeasureTheory Matrix
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Roadmap.FreshDiagonal
open EllipsoidFitting.Graph Graph.ProperRecursion Quantitative Graph.OriginalEstimatesProof
  Graph.HorizontalJoin Graph.HorizontalJoin.ColumnCollision Graph.PhysicalColumnLeverage
  Graph.GaussianLinearHilbertMoment CriticalGram

private def permute {d m : ℕ} (π : Equiv.Perm (Fin d)) (v : Fin m → Fin d → ℝ) :=
  fun r i => v r (π i)

private theorem matrix_permute {d m : ℕ} (π : Equiv.Perm (Fin d)) (v : Fin m → Fin d → ℝ)
    (τ : BipartiteShape) (i k : Fin d) : τ.matrix (permute π v) i k = τ.matrix v (π i) (π k) := by
  unfold BipartiteShape.matrix
  apply Finset.sum_congr rfl
  intro S _
  let e := Equiv.embeddingCongr (Equiv.refl (Fin τ.circles)) π
  apply Fintype.sum_equiv e
  intro C
  have h (b : Fin τ.circles) : e C b = π (C b) := rfl
  simp only [h,EmbeddingLike.apply_eq_iff_eq]
  rfl

private theorem level_permute {d m : ℕ} (π : Equiv.Perm (Fin d)) (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (s : ℕ) (i k : Fin d) :
    horizontalRecurrenceLevel f s (permute π v) i k = horizontalRecurrenceLevel f s v (π i) (π k) := by
  cases s with
  | zero => simp [Matrix.one_apply]
  | succ s =>
    simp only [horizontalRecurrenceLevel_pos f (Nat.succ_pos s),evaluate_horizontal_tuple,
      Matrix.sum_apply,Matrix.smul_apply,matrix_permute]

private theorem refresh_permute {d m : ℕ} (π : Equiv.Perm (Fin d)) (v : Fin m → Fin d → ℝ)
    (i : Fin d) (x : Fin m → ℝ) : PhysicalColumnLeverage.restoreColumn (permute π v) i x = permute π (PhysicalColumnLeverage.restoreColumn v (π i) x) := by
  funext r j
  simp [permute,PhysicalColumnLeverage.restoreColumn]

private theorem rowCoefficients_permute {d m : ℕ} (π : Equiv.Perm (Fin d)) (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (s : ℕ) (i k : Fin d) (r : Fin m) :
    rowCoefficients f s (permute π v) i k r = rowCoefficients f s v (π i) (π k) r := by
  simp only [rowCoefficients,refresh_permute,level_permute]

private theorem diagonalCoefficient_permute {d m : ℕ} (π : Equiv.Perm (Fin d)) (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (s : ℕ) (i : Fin d) :
    diagonalCoefficient f s (permute π v) i = diagonalCoefficient f s v (π i) := by
  have h : (rowCoefficients f 1 (permute π v) i).transpose * rowCoefficients f s (permute π v) i =
      (rowCoefficients f 1 v (π i)).transpose * rowCoefficients f s v (π i) := by
    ext a b
    simp only [Matrix.mul_apply,Matrix.transpose_apply,rowCoefficients_permute]
    exact Equiv.sum_comp π (fun j => rowCoefficients f 1 v (π i) j a * rowCoefficients f s v (π i) j b)
  simp only [diagonalCoefficient,h]

private theorem boundaryContraction_permute {d m : ℕ} (π : Equiv.Perm (Fin d)) (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (s : ℕ) (i k : Fin d) :
    boundaryContraction f f s (permute π v) i k = boundaryContraction f f s v (π i) (π k) := by
  have hB (j : ℕ) : boundaryMatrix f j (permute π v) i k = boundaryMatrix f j v (π i) (π k) := by
    ext a b
    simp only [boundaryMatrix,boundaryBasis,refresh_permute,level_permute]
  simp only [boundaryContraction,hB]

private theorem scoreCoefficient_permute {d m : ℕ} (π : Equiv.Perm (Fin d)) (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) (K : ℕ) (k : Fin d) :
    scoreCoefficient f K (permute π v) k = scoreCoefficient f K v (π k) := by
  have h : traceCoefficient f K (permute π v) k = traceCoefficient f K v (π k) := by
    simp only [traceCoefficient,boundaryContraction_permute]
    exact congrArg ((d:ℝ)⁻¹ • ·) (Equiv.sum_comp π (fun i => ∑ j ∈ modes K,
      activationCoefficients K j.val • boundaryContraction f f j.val v i (π k)))
  simp only [scoreCoefficient,h,mixedCoefficient,diagonalCoefficient_permute]

private theorem integral_permute {d m : ℕ} (π : Equiv.Perm (Fin d)) (F : (Fin m → Fin d → ℝ) → ℝ) :
    (∫ v, F (permute π v) ∂gaussianSample d m) = ∫ v, F v ∂gaussianSample d m := by
  rw [integral_sample_eq_physicalColumns,integral_sample_eq_physicalColumns d m F]
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin d => Fin m → ℝ) π
  have hp : MeasurePreserving e (gaussianColumnSample d m) (gaussianColumnSample d m) :=
    measurePreserving_piCongrLeft (fun _ : Fin d => iidGaussian (Fin m) (d:ℝ≥0)⁻¹) π
  exact hp.symm.integral_comp' (fun w => F ((sampleColumnTranspose d m).symm w))

/-- The clipped coefficient energy has the same integral at every marked
column, for arbitrary degree and signed finite tree expansion. -/
theorem markedCoefficientEnergy_eq {d m : ℕ} (f : DerivationTree →₀ ℝ) (K : ℕ) (i k : Fin d) :
    (∫ v, min ((2/(d:ℝ))*frobInner (scoreCoefficient f K v i) (scoreCoefficient f K v i))
        ((d:ℝ)^2) ∂gaussianSample d m) =
      ∫ v, min ((2/(d:ℝ))*frobInner (scoreCoefficient f K v k) (scoreCoefficient f K v k))
        ((d:ℝ)^2) ∂gaussianSample d m := by
  let π := Equiv.swap k i
  have h := integral_permute (m:=m) π (fun v => min ((2/(d:ℝ))*frobInner (scoreCoefficient f K v k)
    (scoreCoefficient f K v k)) ((d:ℝ)^2))
  simpa only [scoreCoefficient_permute,π,Equiv.swap_apply_left] using h

/-- The whole mixed-score energy test can be checked on one designated
physical column. -/
theorem mixedTrace_clipped_one_column {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (f : DerivationTree →₀ ℝ) (K : ℕ) (k : Fin d) :
    (∫ v, min (mixedTrace f v K ^ 2) ((d:ℝ)^2) ∂gaussianSample d m) ≤
      (d:ℝ) * ∫ v, min ((2/(d:ℝ))*frobInner (scoreCoefficient f K v k) (scoreCoefficient f K v k))
        ((d:ℝ)^2) ∂gaussianSample d m := by
  apply (mixedTrace_clipped_energy hd hm f K).trans_eq
  calc
    _ = ∑ _ : Fin d, ∫ v, min ((2/(d:ℝ))*frobInner (scoreCoefficient f K v k) (scoreCoefficient f K v k))
        ((d:ℝ)^2) ∂gaussianSample d m := Finset.sum_congr rfl (fun i _ => markedCoefficientEnergy_eq f K i k)
    _ = _ := by simp

end EllipsoidFitting.Roadmap.FreshDiagonal

end

/-! ## `critical_remainder_random_rows` -/

section

/-! # Orthogonality in the opposite-column fluctuation

Deleting the Hermite arrays that omit a prescribed column preserves the
disjointness of different chain lengths. Consequently the activation sum of
the opposite row has bounded energy after multiplication by the dimension,
independently of the activation degree and the retained tree cutoff. -/

open Matrix MeasureTheory
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Roadmap.HorizontalPair
open EllipsoidFitting.Graph Graph.ProperRecursion Graph.OriginalEstimatesProof Quantitative
  Graph.HorizontalJoin.ColumnCollision Graph.PhysicalColumnLeverage Graph.BipartiteShape

open private project_fourier word_fourier_expansion shape_expansion from roadmap.critical_mixed_fresh_score
open private Word frame parts from graph.polynomial.terminal_chain
open private weight from roadmap.critical_horizontal_pair
open private wordShape from roadmap.critical_chain_orthogonality
open private finite_fourier_sum from graph.polynomial.vertical.column_quadratic_score

variable {d m : ℕ}
private abbrev Smpl (d m : ℕ) := Fin m → Fin d → ℝ

private theorem column_covariance (a b : FourierIndex d m → ℝ) :
    (∫ v, columnFourierSum a v * columnFourierSum b v ∂gaussianSample d m) =
      ∑ F, a F * b F * fourierWeight F := by
  simp_rw [finite_fourier_sum]
  rw [integral_fourierEval_mul,fourierPairing,Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (by intro F; simp)]
  change ∑ F, a F • (b F * fourierWeight F) = _
  simp only [smul_eq_mul,mul_assoc]

private noncomputable def wordCoeffs {s : ℕ} (hs : 0< s) {f : DerivationTree →₀ ℝ} (w : Word f s)
    (i k : Fin d) (F : FourierIndex d m) : ℝ :=
  (frame w).toShape.matrixFourier (TerminalChain.word_fourier_geometry hs w).1 i k F

private theorem disjoint_word_coeffs {s t : ℕ} (hs : 0< s) (ht : 0< t) (hst : s≠t)
    {f g : DerivationTree →₀ ℝ} (w : Word f s) (u : Word g t) (i k : Fin d) (F : FourierIndex d m) :
    wordCoeffs hs w i k F * wordCoeffs ht u i k F * fourierWeight F = 0 := by
  let ws := List.ofFn (fun j => (w j).val)
  let us := List.ofFn (fun j => (u j).val)
  have hw : ws.length = s := List.length_ofFn
  have hu : us.length = t := List.length_ofFn
  have hzero := CriticalGram.integral_word_entry_mul (m:=m) (ts:=ws) (us:=us)
    (fun he => by rw [he] at hw; simp at hw; omega)
    (fun he => by rw [he] at hu; simp at hu; omega) (by rwa [hw,hu]) i k
  have H : ∑ G : FourierIndex d m, wordCoeffs hs w i k G * wordCoeffs ht u i k G * fourierWeight G = 0 := by
    rw [←column_covariance]
    have he (v : Smpl d m) : columnFourierSum (wordCoeffs hs w i k) v = (frame w).toShape.matrix v i k :=
      shape_expansion _ _ _ _ _
    have he' (v : Smpl d m) : columnFourierSum (wordCoeffs ht u i k) v = (frame u).toShape.matrix v i k :=
      shape_expansion _ _ _ _ _
    simp_rw [he,he']
    simpa only [ws,us,wordShape,List.map_ofFn,Function.comp_def,frame,parts] using hzero
  apply (Finset.sum_eq_zero_iff_of_nonneg (fun G _ => mul_nonneg (mul_nonneg
    (matrixFourier_nonneg _ _ _ _ G) (matrixFourier_nonneg _ _ _ _ G)) (fourierWeight_nonneg G))).mp H F
  exact Finset.mem_univ _

private noncomputable def hitCoeffs (f : DerivationTree →₀ ℝ) {s : ℕ} (hs : 0< s)
    (i j k : Fin d) (F : FourierIndex d m) :=
  if hits j F then ∑ w : Word f s, weight w * wordCoeffs hs w i k F else 0

private theorem row_as_fourier (f : DerivationTree →₀ ℝ) {s : ℕ} (hs : 0< s)
    (v : Smpl d m) {i j : Fin d} (hij : i≠j) (k : Fin d) :
    rowFluctuation f s v i j k = columnFourierSum (hitCoeffs f hs i j k) v := by
  simp only [rowFluctuation,Pi.sub_apply,meanRow_apply f hs v hij]
  simp_rw [word_fourier_expansion f hs,project_fourier]
  rfl

private theorem row_fluctuation_poly (f : DerivationTree →₀ ℝ) {s : ℕ} (hs : 0< s)
    {i j : Fin d} (hij : i≠j) (k : Fin d) :
    IsPolyFn (fun v : Smpl d m => rowFluctuation f s v i j k) := by
  simp_rw [row_as_fourier f hs _ hij]
  exact IsPolyFn.sum _ fun F _ => (coordinateHermite_isPolyFn F).smul _

/-- Orthogonality at a specified entry survives simultaneous projection onto
the arrays touching the opposite column, also for two different inputs. -/
theorem opposite_rows_orthogonal (f g : DerivationTree →₀ ℝ) {s t : ℕ}
    (hs : 0< s) (ht : 0< t) (hst : s≠t) {i j : Fin d} (hij : i≠j) (k : Fin d) :
    (∫ v : Smpl d m, rowFluctuation f s v i j k * rowFluctuation g t v i j k ∂gaussianSample d m)=0 := by
  simp_rw [row_as_fourier f hs _ hij,row_as_fourier g ht _ hij]
  rw [column_covariance]
  apply Finset.sum_eq_zero
  intro F _
  by_cases h : hits j F
  · simp only [hitCoeffs,h,ite_true,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro w _
    apply Finset.sum_eq_zero
    intro u _
    linear_combination (weight w * weight u) * disjoint_word_coeffs hs ht hst u w i k F
  · simp [hitCoeffs,h]

/-- At a fixed entry, a deterministic test of the levels pays squared
coefficients times a linear location cost. -/
theorem combined_opposite_row_energy {ι : Type*} (I : Finset ι) (loc : ι → ℕ) (b : ι → ℝ)
    (hloc : Function.Injective loc) (hpos : ∀ s ∈ I, 0 < loc s)
    (hd : 0< d) (hm : 0 < m) {i j : Fin d} (hij : i≠j) {γ : ℝ} (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (c : ℕ → ℝ) (L D S : ℕ) (hc : c 1=0)
    (hV : leadingVariance γ (retained c L D S) ≤ 1) :
    let f := retained c L D S
    let M := ∑ t ∈ f.support, γ^t.cost*(f t)^2*(t.cost:ℝ)
    ((d:ℝ)-1) * (∑ k, ∫ v : Smpl d m, (∑ s ∈ I, b s * rowFluctuation f (loc s) v i j k)^2 ∂gaussianSample d m)
      ≤ ∑ s ∈ I, (b s)^2 * (1+2*(loc s:ℝ)*M) := by
  intro f M
  have hdiag (k : Fin d) :
      (∫ v : Smpl d m, (∑ s ∈ I, b s * rowFluctuation f (loc s) v i j k)^2 ∂gaussianSample d m) =
        ∑ s ∈ I, (b s)^2 * ∫ v : Smpl d m, (rowFluctuation f (loc s) v i j k)^2 ∂gaussianSample d m := by
    rw [integral_weighted_sum_sq _ _ _ (fun s hs => row_fluctuation_poly f (hpos s hs) hij k)]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.sum_eq_single s]
    · simp only [sq]
    · intro t ht hst
      rw [opposite_rows_orthogonal f f (hpos s hs) (hpos t ht) (fun he => hst (hloc he).symm) hij k,mul_zero]
    · exact fun hn => (hn hs).elim
  simp_rw [hdiag]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s hs
  rw [←Finset.mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (opposite_row_energy hd hm (hpos s hs) hij hg hcal c L D S hc hV) (sq_nonneg _)

/-- The specified opposite row in the entire signed activation. -/
noncomputable def activationOppositeRow (f : DerivationTree →₀ ℝ) (K : ℕ)
    (v : Smpl d m) (i j k : Fin d) : ℝ :=
  ∑ s ∈ CriticalGram.modes K, activationCoefficients K s.val * rowFluctuation f s.val v i j k

/-- Squared energy at this row costs one inverse dimension, with no level
factor after including all the activation coefficients. -/
theorem activation_opposite_row_energy (hd : 0< d) (hm : 0 < m) {i j : Fin d}
    (hij : i≠j) {γ : ℝ} (hg : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2=γ/2)
    (c : ℕ → ℝ) (L D S K : ℕ) (hc : c 1=0) (hV : leadingVariance γ (retained c L D S) ≤ 1) :
    let f := retained c L D S
    ((d:ℝ)-1) * (∑ k, ∫ v : Smpl d m, (activationOppositeRow f K v i j k)^2 ∂gaussianSample d m)
      ≤ 16*(1+2*∑ t ∈ f.support, γ^t.cost*(f t)^2*(t.cost:ℝ)) := by
  intro f
  let M := ∑ t ∈ f.support, γ^t.cost*(f t)^2*(t.cost:ℝ)
  have hM : 0≤ M := Finset.sum_nonneg fun t _ => by positivity
  have hpos (s : Fin (12*K+2+1)) (h : s ∈ CriticalGram.modes K) : 2 ≤ s.val := (Finset.mem_filter.mp h).2
  apply (combined_opposite_row_energy (CriticalGram.modes K) Fin.val (fun s => activationCoefficients K s.val)
    Fin.val_injective (fun s hs => by have := hpos s hs; omega) hd hm hij hg hcal c L D S hc hV).trans
  calc
    _ ≤ ∑ s ∈ CriticalGram.modes K, (1+2*M)*((s.val:ℝ)^2*(activationCoefficients K s.val)^2) := by
      apply Finset.sum_le_sum
      intro s hs
      have h2 := hpos s hs
      have hs' : (1:ℝ) ≤ s.val := by exact_mod_cast (show 1 ≤ s.val by omega)
      have hs2 : (s.val:ℝ) ≤ (s.val:ℝ)^2 := by nlinarith only [hs',mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg (α:=ℝ) s.val)]
      change (activationCoefficients K ↑s)^2 * (1+2*(s.val:ℝ)*M) ≤ _
      nlinarith only [mul_le_mul_of_nonneg_left (show 1+2*(s.val:ℝ)*M ≤ (1+2*M)*(s.val:ℝ)^2 by
        nlinarith only [hs2,hs',mul_le_mul_of_nonneg_right hs2 hM]) (sq_nonneg (activationCoefficients K ↑s))]
    _ ≤ _ := by
      rw [←Finset.mul_sum,mul_comm (16:ℝ)]
      exact mul_le_mul_of_nonneg_left (ChainEnergy.activation_square_mass K) (by positivity)

end EllipsoidFitting.Roadmap.HorizontalPair

end
