import graph.polynomial.random_collision_mean
import graph.norm.backtrack
import graph.polynomial.collision.large_deficit
import graph.vertical.physical.feature_moments
import graph.offdiag.graph_terminal_decay
import graph.vertical.physical.pair_fiber_identity
import proof.bounded_product_integration
import graph.polynomial.vertical.column_bias_opening
import graph.universal.mass
import quantitative.polynomial

/-!
# Direct

This module collects the following parts, each in its own section:

- `direct`: A single fresh physical column in a horizontal collision
- `direct_truncation`: Rare decorations in the actual polynomial horizontal witness
-/

/-! ## `direct` -/

section

/-! # A single fresh physical column in a horizontal collision

Each row of a positive horizontal level is linear in its own physical
Gaussian column. Thus every diagonal collision entry has an exact quadratic
form on a fresh column, regardless of the arity or the tree cost. -/

open Matrix MeasureTheory Filter Topology
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Graph.HorizontalJoin
open ProperRecursion OriginalEstimatesProof Quantitative GaussianLinearHilbertMoment
  GaussianProductQuadratic PhysicalReceiverMoments
namespace ColumnCollision

private theorem unique_incidence (τ : FramedShape) (hr : τ.RegularColumns) :
    ∃ a : Fin τ.squares, ∀ b, τ.toShape.index b τ.toShape.left = if b = a then 1 else 0 := by
  let w (b : Fin τ.squares) := τ.toShape.index b τ.toShape.left
  have hsum : ∑ b, w b = 1 := by
    have hh := hr 0
    change (∑ b : Fin τ.squares, τ.value b 0) = _ at hh
    simpa [w, FramedShape.value,FramedShape.toShape] using hh
  obtain ⟨a,_,ha⟩ := Finset.sum_pos_iff.mp (hsum ▸ Nat.zero_lt_one : 0 < ∑ a, w a)
  have hle := Finset.single_le_sum (f := w) (fun b _ => Nat.zero_le _) (Finset.mem_univ a)
  have ha1 : w a = 1 := by omega
  refine ⟨a, fun b => ?_⟩
  change w b = _
  split_ifs with h
  · exact h ▸ ha1
  · have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩
    have hl := Finset.single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) hb
    have ht := Finset.sum_erase_add (f:=w) Finset.univ (Finset.mem_univ a)
    omega

private theorem labeled_linear {d m : ℕ} (τ : FramedShape) (hr : τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (i : Fin d) (S : Fin τ.squares ↪ Fin m)
    (C : Fin τ.toShape.circles ↪ Fin d) (hi : C τ.toShape.left = i) :
    ∃ r : Fin m, ∀ x, τ.toShape.labelingWeight (PhysicalColumnLeverage.restoreColumn v i x) S C =
      x r * τ.toShape.labelingWeight (PhysicalColumnLeverage.restoreColumn v i (fun _ => 1)) S C := by
  classical
  obtain ⟨root, hroot⟩ := unique_incidence τ hr
  let b := τ.toShape.left
  let W (x : Fin m → ℝ) (a : Fin τ.squares) (y : Fin τ.toShape.circles) :=
    (sampleHermite d (τ.toShape.index a y)).eval (PhysicalColumnLeverage.restoreColumn v i x (S a) (C y))
  let U (a : Fin τ.squares) := ∏ y ∈ Finset.univ.erase b, W (fun _ => 1) a y
  have row (x : Fin m → ℝ) (a : Fin τ.squares) :
      (∏ y, W x a y) = U a * (if a = root then x (S a) else 1) := by
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ b)]
    apply congrArg₂ (·*·)
    · apply Finset.prod_congr rfl
      intro y hy
      have h : C y ≠ i := by rw [←hi]; exact fun e => (Finset.mem_erase.mp hy).1 (C.injective e)
      simp only [W,PhysicalColumnLeverage.restoreColumn,ite_eq_right h]
    · dsimp only [W,b]
      have he := hroot a
      change τ.edge a 0 = _ at he
      change (sampleHermite d (τ.edge a 0)).eval (PhysicalColumnLeverage.restoreColumn v i x (S a) (C τ.toShape.left)) = _
      rw [he,hi]
      by_cases ha : a = root <;> simp [ha,PhysicalColumnLeverage.restoreColumn]
  refine ⟨S root, fun x => ?_⟩
  change (∏ a, ∏ y, W x a y) = x (S root) * ∏ a, ∏ y, W (fun _ => 1) a y
  simp_rw [row]
  rw [Finset.prod_mul_distrib]
  simp [mul_comm]

private def LinearFiber {m : ℕ} (F : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ x, F x = ∑ a, x a * F (Pi.single a 1)

private theorem linearFiber_zero {m : ℕ} : LinearFiber (m:=m) (fun _ => 0) := by
  intro x
  simp

private theorem linearFiber_scale {m : ℕ} {F : (Fin m → ℝ) → ℝ} (h : LinearFiber F) (r : ℝ) :
    LinearFiber (fun x => r * F x) := by
  intro x
  calc
    r * F x = r * ∑ a, x a * F (Pi.single a 1) := congrArg (r * ·) (h x)
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

private theorem linearFiber_sum {α : Type*} [Fintype α] {m : ℕ} (F : α → (Fin m → ℝ) → ℝ)
    (h : ∀ j, LinearFiber (F j)) : LinearFiber (fun x => ∑ j, F j x) := by
  intro x
  calc
    (∑ j, F j x) = ∑ j, ∑ a, x a * F j (Pi.single a 1) :=
      Finset.sum_congr rfl (fun j _ => h j x)
    _ = _ := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]

private theorem shape_linear {d m : ℕ} (τ : FramedShape) (hr : τ.RegularColumns)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    LinearFiber (fun x => τ.toShape.matrix (PhysicalColumnLeverage.restoreColumn v i x) i j) := by
  unfold BipartiteShape.matrix
  apply linearFiber_sum
  intro S
  apply linearFiber_sum
  intro C
  by_cases h : C τ.toShape.left = i ∧ C τ.toShape.right = j
  · simp only [ite_eq_left h]
    obtain ⟨r,hr⟩ := labeled_linear τ hr v i S C h.1
    intro x
    have hb (a : Fin m) := hr (Pi.single a (1:ℝ))
    change τ.toShape.labelingWeight (PhysicalColumnLeverage.restoreColumn v i x) S C =
      ∑ a, x a * τ.toShape.labelingWeight (PhysicalColumnLeverage.restoreColumn v i (Pi.single a 1)) S C
    erw [hr x]
    simp_rw [hb]
    simp [Pi.single_apply,mul_ite,ite_mul]
  · simp only [ite_eq_right h]
    exact linearFiber_zero

private theorem level_linear {d m s : ℕ} (hs : 0 < s) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    LinearFiber (fun x => horizontalRecurrenceLevel f s (PhysicalColumnLeverage.restoreColumn v i x) i j) := by
  simp only [horizontalRecurrenceLevel_pos f hs,evaluate_horizontal_tuple,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul]
  apply linearFiber_sum
  intro t
  apply linearFiber_scale
  apply shape_linear
  apply FramedShape.chain_regularColumns
  · intro h
    have hl := congrArg List.length h
    simp only [List.length_nil,List.length_ofFn] at hl
    omega
  · intro τ ht
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp ht
    exact Cactus.encode_regularColumns _


/-- The matrix of row coefficients uses only the columns other than `i`. -/
noncomputable def rowCoefficients {d m : ℕ} (f : DerivationTree →₀ ℝ) (s : ℕ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) : Matrix (Fin d) (Fin m) ℝ :=
  fun j a => horizontalRecurrenceLevel f s (PhysicalColumnLeverage.restoreColumn v i (Pi.single a 1)) i j

theorem rowCoefficients_refresh {d m : ℕ} (f : DerivationTree →₀ ℝ) (s : ℕ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) (x : Fin m → ℝ) :
    rowCoefficients f s (PhysicalColumnLeverage.restoreColumn v i x) i = rowCoefficients f s v i := by
  have he (y : Fin m → ℝ) : PhysicalColumnLeverage.restoreColumn (PhysicalColumnLeverage.restoreColumn v i x) i y = PhysicalColumnLeverage.restoreColumn v i y := by
    funext a j
    by_cases hj : j = i <;> simp [PhysicalColumnLeverage.restoreColumn,hj]
  ext j a
  simp only [rowCoefficients,he]

theorem level_row_refresh {d m s : ℕ} (hs : 0 < s) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) (x : Fin m → ℝ) :
    horizontalRecurrenceLevel f s (PhysicalColumnLeverage.restoreColumn v i x) i = rowCoefficients f s v i *ᵥ x := by
  funext j
  exact (level_linear hs f v i j x).trans (Finset.sum_congr rfl (fun _ _ => mul_comm _ _))

/-- The symmetric matrix of the fresh-column quadratic form. -/
noncomputable def diagonalCoefficient {d m : ℕ} (f : DerivationTree →₀ ℝ) (s : ℕ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) : Mat m :=
  let P := (rowCoefficients f 1 v i).transpose * rowCoefficients f s v i
  (1/2 : ℝ) • (P + P.transpose)

theorem diagonalCoefficient_isSymm {d m : ℕ} (f : DerivationTree →₀ ℝ) (s : ℕ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) : (diagonalCoefficient f s v i).IsSymm := by
  unfold diagonalCoefficient Matrix.IsSymm
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

private theorem level_diag {d m s : ℕ} (hs : 0 < s) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) : horizontalRecurrenceLevel f s v i i = 0 := by
  simp only [horizontalRecurrenceLevel_pos f hs,evaluate_horizontal_tuple,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,FramedShape.matrix_diag_eq_zero,mul_zero,Finset.sum_const_zero]

private theorem product_diag {d m s : ℕ} (hs : 0 < s) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) (x : Fin m → ℝ) :
    (evaluate (PhysicalColumnLeverage.restoreColumn v i x) f * horizontalRecurrenceLevel f s (PhysicalColumnLeverage.restoreColumn v i x)) i i =
      x ⬝ᵥ (diagonalCoefficient f s v i *ᵥ x) := by
  let w := PhysicalColumnLeverage.restoreColumn v i x
  let A := rowCoefficients f 1 v i
  let B := rowCoefficients f s v i
  let P := A.transpose * B
  have hsym : (horizontalRecurrenceLevel f s w).IsSymm := by
    rw [horizontalRecurrenceLevel_pos f hs]
    exact evaluateFramed_horizontal_isSymm _ _ _
  have he : (evaluate w f * horizontalRecurrenceLevel f s w) i i = (A *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    rw [←level_row_refresh hs f v i x,←level_row_refresh (s:=1) (by decide) f v i x,
      horizontalRecurrenceLevel_one]
    simp only [Matrix.mul_apply, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym.apply j i]
  have hP : (A *ᵥ x) ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (P *ᵥ x) := by
    dsimp only [P]
    rw [←Matrix.mulVec_mulVec]
    simpa only [Matrix.vecMul_transpose] using Matrix.dotProduct_mulVec x A.transpose (B *ᵥ x) |>.symm
  have ht := Matrix.dotProduct_transpose_mulVec P x x
  change _ = x ⬝ᵥ (((1/2:ℝ) • (P+P.transpose)) *ᵥ x)
  rw [he,hP,Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec,dotProduct_add,ht]
  ring

private theorem norm_diag {d m s : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hs : 0 < s) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) (i : Fin d) :
    normBacktrackLevel f s v i i =
      if s=1 then normTerminalCoefficient (aspect d m) f d m else 0 := by
  have hcal : (m:ℝ)/(d:ℝ)^2=aspect d m/2 := by unfold aspect; ring
  match s with
  | 0 => omega
  | 1 => rw [normBacktrackLevel_one_eq_scalar hd hm hcal]; simp
  | n+2 =>
    rw [normBacktrackLevel_firstTail hd hm hcal]
    simp [Matrix.sum_apply,FramedShape.matrix_diag_eq_zero]

/-- On each literal column fiber, the actual random collision diagonal is a
quadratic form minus the deterministic finite-label covariance at level one. -/
theorem diagonal_refresh {d m s : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hs : 0 < s) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ)
    (i : Fin d) (x : Fin m → ℝ) :
    randomCollisionPart f s (PhysicalColumnLeverage.restoreColumn v i x) i i =
      x ⬝ᵥ (diagonalCoefficient f s v i *ᵥ x) -
        (if s=1 then normTerminalCoefficient (aspect d m) f d m else 0) := by
  let w := PhysicalColumnLeverage.restoreColumn v i x
  have h := congrArg (fun M : Mat d => M i i)
    (evaluate_mul_horizontal_eq_next_add_collision f hs w)
  rw [horizontalCollisionLevel_eq_three_sectors f hs] at h
  simp only [Matrix.add_apply] at h
  have hz := level_diag (Nat.succ_pos s) f w i
  rw [horizontalRecurrenceLevel_pos f (Nat.succ_pos s)] at hz
  rw [hz,zero_add,norm_diag hd hm hs] at h
  have hp := product_diag hs f v i x
  rw [horizontalRecurrenceLevel_pos f hs] at hp
  change (evaluate w f * evaluateFramed w (properHorizontalChain f s)) i i =
    nonbacktrackingCollisionLevel f s w i i + centeredBacktrackLevel f s w i i + _ at h
  change (evaluate w f * evaluateFramed w (properHorizontalChain f s)) i i = _ at hp
  change nonbacktrackingCollisionLevel f s w i i + centeredBacktrackLevel f s w i i = _
  linarith only [h,hp]


/-- Subtracting the conditional Gaussian trace leaves an exact variance
with a dimension-free coefficient and no degree factor. -/
theorem diagonal_fiber_variance {d m s : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hs : 0 < s) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) (i : Fin d) :
    let ν : ℝ≥0 := (d:ℝ≥0)⁻¹
    let P := diagonalCoefficient f s v i
    let c := if s=1 then normTerminalCoefficient (aspect d m) f d m else 0
    (∫ x, (randomCollisionPart f s (PhysicalColumnLeverage.restoreColumn v i x) i i - ((ν:ℝ)*P.trace-c))^2
      ∂iidGaussian (Fin m) ν) = 2*(ν:ℝ)^2 * frobInner P P := by
  let ν : ℝ≥0 := (d:ℝ≥0)⁻¹
  let P := diagonalCoefficient f s v i
  let c := if s=1 then normTerminalCoefficient (aspect d m) f d m else 0
  have h (x : Fin m → ℝ) : randomCollisionPart f s (PhysicalColumnLeverage.restoreColumn v i x) i i -
      ((ν:ℝ)*P.trace-c) = centeredQuadraticVariance ν P x := by
    rw [diagonal_refresh hd hm hs]
    dsimp only [centeredQuadraticVariance,c,P]
    ring
  exact (integral_congr_ae (Filter.Eventually.of_forall fun x => congrArg (·^2) (h x))).trans
    (integral_centeredQuadraticVariance_sq ν P (diagonalCoefficient_isSymm f s v i))

private theorem centered_mean {m : ℕ} (ν : ℝ≥0) (A : Mat m) :
    (∫ x, centeredQuadraticVariance ν A x ∂iidGaussian (Fin m) ν) = 0 := by
  have he (x : Fin m → ℝ) : centeredQuadraticVariance ν A (Real.sqrt (ν:ℝ) • x) =
      (ν:ℝ)*GaussianQuadratic.centeredQuadratic A x := by
    unfold centeredQuadraticVariance GaussianQuadratic.centeredQuadratic
    simp only [Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul]
    rw [←mul_assoc,←sq,Real.sq_sqrt ν.coe_nonneg]
    ring
  rw [iidGaussian_eq_map_sqrt (Fin m) ν,integral_map (by fun_prop)
    (by unfold centeredQuadraticVariance; fun_prop)]
  simp_rw [he]
  rw [integral_const_mul]
  suffices H : (∫ x, GaussianQuadratic.centeredQuadratic A x ∂GaussianQuadratic.standardGaussian m) = 0 by
    change (ν:ℝ) * (∫ x, GaussianQuadratic.centeredQuadratic A x ∂GaussianQuadratic.standardGaussian m) = 0
    rw [H,mul_zero]
  let μ := GaussianQuadratic.standardGaussian m
  let L := fun i => GaussianQuadratic.linearPolynomial (A i)
  have hI (i : Fin m) : Integrable (fun x => x i * (A i ⬝ᵥ x)) μ := by
    have hi := GaussianQuadratic.integrable_polynomial_eval (MvPolynomial.X i * L i)
    unfold L at hi
    simpa [GaussianQuadratic.eval_linearPolynomial] using hi
  have hterm (i : Fin m) : (∫ x, x i * (A i ⬝ᵥ x) ∂μ) = A i i := by
    have hp : MvPolynomial.pderiv i (L i) = MvPolynomial.C (A i i) := by
      simp [L,GaussianQuadratic.linearPolynomial,MvPolynomial.pderiv_X,Pi.single_apply]
    have hh := GaussianQuadratic.integral_coordinate_mul_eval i (L i)
    rw [hp] at hh
    simpa only [L,GaussianQuadratic.eval_linearPolynomial,MvPolynomial.eval_C,integral_const,
      probReal_univ,one_smul] using hh
  change (∫ x : Fin m → ℝ, (∑ i, x i * (A i ⬝ᵥ x)) - A.trace ∂μ) = 0
  rw [integral_sub (integrable_finsetSum _ (fun i _ => hI i)) (integrable_const _),
    integral_finsetSum _ (fun i _ => hI i)]
  simp only [hterm,integral_const,probReal_univ,one_smul,Matrix.trace,Matrix.diag,sub_self]


private theorem gram_trace_sq_le {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ) :
    (B.transpose * B).trace^2 ≤ d * frobInner (B.transpose * B) (B.transpose * B) := by
  let Z := B * B.transpose
  have hs : Z.transpose = Z := by simp [Z,Matrix.transpose_mul]
  have hf : frobInner Z Z = frobInner (B.transpose * B) (B.transpose * B) := by
    rw [frobInner,hs,frobInner,Matrix.transpose_mul,Matrix.transpose_transpose]
    change ((B*B.transpose)*(B*B.transpose)).trace = _
    calc
      _ = (((B*B.transpose)*B)*B.transpose).trace := by simp only [Matrix.mul_assoc]
      _ = (B.transpose*((B*B.transpose)*B)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have h := CompressedLiftGram.frobInner_sq_le_self_mul_self (1 : Mat d) Z
  rw [frobInner_one_left,frobInner_one_one,hf] at h
  exact (congrArg (·^2) (Matrix.trace_mul_comm B.transpose B)).le.trans h

private theorem diagonalCoefficient_one {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) :
    diagonalCoefficient f 1 v i = (rowCoefficients f 1 v i).transpose * rowCoefficients f 1 v i := by
  unfold diagonalCoefficient
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose,←two_smul ℝ,smul_smul]
  norm_num

/-- Every first-level diagonal has Gaussian fluctuations at least at the
inverse-square-root dimension scale, even after any deterministic centering. -/
theorem first_diagonal_fiber_sq_lower {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) (i : Fin d) :
    let c := normTerminalCoefficient (aspect d m) f d m
    2*c^2/((d:ℝ)+2) ≤
      ∫ x, (randomCollisionPart f 1 (PhysicalColumnLeverage.restoreColumn v i x) i i)^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹ := by
  let ν : ℝ≥0 := (d:ℝ≥0)⁻¹
  let μ := iidGaussian (Fin m) ν
  let P := diagonalCoefficient f 1 v i
  let c := normTerminalCoefficient (aspect d m) f d m
  let b := (ν:ℝ)*P.trace-c
  let Q := centeredQuadraticVariance ν P
  have hQ : Integrable Q μ := by
    simpa only [pow_one] using integrable_centeredQuadraticVariance_pow ν P 1
  have hμ : (∫ x, Q x ∂μ) = 0 := centered_mean ν P
  have hquad (x : Fin m → ℝ) :
      (randomCollisionPart f 1 (PhysicalColumnLeverage.restoreColumn v i x) i i)^2 = Q x^2 + 2*b*Q x + b^2 := by
    rw [diagonal_refresh hd hm (by decide)]; simp only [ite_true]
    dsimp only [Q,b,P,c,centeredQuadraticVariance]
    ring
  have hI : Integrable (fun x => Q x^2) μ := integrable_centeredQuadraticVariance_pow ν P 2
  have hlin : Integrable (fun x => 2*b*Q x) μ := hQ.const_mul _
  have hsum : Integrable (fun x => Q x^2 + 2*b*Q x) μ := hI.add hlin
  change 2*c^2/((d:ℝ)+2) ≤ _
  calc
    _ ≤ 2*(ν:ℝ)^2 * frobInner P P + b^2 := by
      have htr := gram_trace_sq_le (rowCoefficients f 1 v i)
      rw [←diagonalCoefficient_one f v i] at htr
      change P.trace^2 ≤ d * frobInner P P at htr
      have hh := mul_le_mul_of_nonneg_left htr (sq_nonneg (ν:ℝ))
      have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
      apply (div_le_iff₀ (by linarith only [hd'])).mpr
      dsimp only [b]
      apply (mul_le_mul_iff_left₀ hd').mp
      nlinarith only [sq_nonneg ((d:ℝ)*((ν:ℝ)*P.trace-c)+2*((ν:ℝ)*P.trace)),
        mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*((d:ℝ)+2) by linarith only [hd'])]
    _ = _ := by
      rw [←integral_centeredQuadraticVariance_sq ν P (diagonalCoefficient_isSymm f 1 v i)]
      symm
      calc
        _ = ∫ x, Q x^2 + 2*b*Q x + b^2 ∂μ :=
          integral_congr_ae (.of_forall hquad)
        _ = _ := by
          rw [integral_add hsum (integrable_const _),
            integral_add hI hlin,integral_const_mul,hμ]
          simp only [mul_zero,add_zero,integral_const,probReal_univ,one_smul]
          rfl


private theorem lower_of_fresh_column {d m : ℕ} (i : Fin d)
    (F : (Fin m → Fin d → ℝ) → ℝ) (hF : Integrable F (gaussianSample d m))
    (hFm : Measurable F) {c : ℝ}
    (hl : ∀ v, c ≤ ∫ x, F (PhysicalColumnLeverage.restoreColumn v i x) ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹) :
    c ≤ ∫ v, F v ∂gaussianSample d m := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    let μ := iidGaussian (Fin m) ((n+1:ℕ):ℝ≥0)⁻¹
    let μrest := Measure.pi fun _ : Fin n => μ
    let e := PhysicalColumnLeverage.sampleColumnTranspose (n+1) m
    let G := F ∘ e.symm
    have hG : Integrable G (PhysicalColumnLeverage.gaussianColumnSample (n+1) m) :=
      (PhysicalColumnLeverage.measurePreserving_sampleColumnTranspose (n+1) m).symm.integrable_comp_of_integrable hF
    have hm := RemainingScaffold.ProductVariance.insertNth_measurePreserving (μ:=μ) i
    have hFprod := hm.integrable_comp_of_integrable hG
    have ht (t : Fin n → Fin m → ℝ) : c ≤ ∫ x, G (i.insertNth x t) ∂μ := by
      let v := e.symm (i.insertNth 0 t)
      have h (x : Fin m → ℝ) : PhysicalColumnLeverage.restoreColumn v i x = e.symm (i.insertNth x t) := by
        rw [←Fin.update_insertNth (α:=fun _ : Fin (n+1) => Fin m → ℝ) i (0 : Fin m → ℝ) x t]
        funext a j
        let u : Fin (n+1) → Fin m → ℝ := i.insertNth (α:=fun _ => Fin m → ℝ) 0 t
        change (if j = i then x a else u j a) = (Function.update u i x j) a
        by_cases hh : j=i <;> simp [hh]
      exact (hl v).trans_eq (integral_congr_ae (.of_forall fun x => congrArg F (h x)))
    have he : (∫ w, G w ∂PhysicalColumnLeverage.gaussianColumnSample (n+1) m) =
        ∫ t, ∫ x, G (i.insertNth x t) ∂μ ∂μrest := by
      have hmap := integral_map (μ:=μ.prod μrest) hm.measurable.aemeasurable
        (hFm.comp e.symm.measurable).aestronglyMeasurable
      rw [hm.map_eq] at hmap
      exact hmap.trans (integral_prod_symm _ hFprod)
    rw [PhysicalColumnLeverage.integral_sample_eq_physicalColumns]
    change c ≤ ∫ w, G w ∂_
    rw [he]
    have hint : Integrable (fun t => ∫ x, G (i.insertNth x t) ∂μ) μrest :=
      hFprod.integral_prod_right
    calc
      c = ∫ _ : (Fin n → Fin m → ℝ), c ∂μrest := by simp
      _ ≤ _ := integral_mono (integrable_const c) hint ht

private theorem random_poly {d m s : ℕ} (hs : 0 < s) (f : DerivationTree →₀ ℝ)
    (i j : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ => randomCollisionPart f s v i j) := by
  have h₁ := ActualMixedCollision.randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=s-1) f false i j
  have h₂ := ActualMixedCollision.randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=s-1) f true i j
  simpa only [randomCollisionPart, Matrix.add_apply, ActualMixedCollision.randomCollisionLevel,
    Bool.false_eq_true,ite_false,ite_true,show s-1+1=s by omega] using h₁.add h₂

/-- The first-step diagonal lower bound under the original Gaussian sample. -/
theorem first_diagonal_sq_lower {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (f : DerivationTree →₀ ℝ) (i : Fin d) :
    2*(normTerminalCoefficient (aspect d m) f d m)^2/((d:ℝ)+2) ≤
      ∫ v, (randomCollisionPart f 1 v i i)^2 ∂gaussianSample d m := by
  have hp := (random_poly (by decide : 0 < 1) f i i (m:=m)).pow 2
  exact lower_of_fresh_column i _ hp.integrable hp.continuous.measurable
    (fun v => first_diagonal_fiber_sq_lower hd hm f v i)

private theorem diagonal_fourth_le {d : ℕ} (A : Mat d) :
    ∑ i, A i i^4 ≤ ((A * A.transpose)^2).trace := by
  let B := A*A.transpose
  have hs : B.transpose = B := by simp [B,Matrix.transpose_mul]
  have hB : frobInner B B = (B^2).trace := by rw [frobInner,hs,pow_two]
  change _ ≤ (B^2).trace
  rw [←hB,frobInner_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  have hii : A i i^2 ≤ B i i := by
    change _ ≤ ∑ j, A i j * A i j
    simpa only [←sq] using Finset.single_le_sum (f:=fun j => A i j^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h4 := pow_le_pow_left₀ (sq_nonneg _) hii 2
  rw [←pow_mul] at h4
  exact h4.trans (by simpa only [←sq] using
    Finset.single_le_sum (f:=fun j => B i j^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

/-- The first random collision alone forces a fourth trace of order at
least `1/d` whenever its finite-label backtrack coefficient stays positive. -/
theorem first_trace_fourth_lower {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (f : DerivationTree →₀ ℝ) :
    (d:ℝ) * (2*(normTerminalCoefficient (aspect d m) f d m)^2/((d:ℝ)+2))^2 ≤
      ∫ v : Fin m → Fin d → ℝ, ((randomCollisionPart f 1 v * (randomCollisionPart f 1 v).transpose)^2).trace
        ∂gaussianSample d m := by
  let μ := gaussianSample d m
  let A := fun v : Fin m → Fin d → ℝ => randomCollisionPart f 1 v
  let b := 2*(normTerminalCoefficient (aspect d m) f d m)^2/((d:ℝ)+2)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hpoly (i j : Fin d) := random_poly (m:=m) (by decide : 0 < 1) f i j
  have hfour (i : Fin d) : b^2 ≤ ∫ v, A v i i^4 ∂μ := by
    let X := fun v : Fin m → Fin d → ℝ => A v i i
    have h2 : Integrable (fun v => X v^2) μ := ((hpoly i i).pow 2).integrable
    have h4 : Integrable (fun v => X v^4) μ := ((hpoly i i).pow 4).integrable
    have hp : (∫ v, 2*b*X v^2 - b^2 ∂μ) ≤ ∫ v, X v^4 ∂μ :=
      integral_mono ((h2.const_mul (2*b)).sub (integrable_const _)) h4
        (fun v => by nlinarith only [sq_nonneg (X v^2-b)])
    rw [integral_sub (h2.const_mul _) (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul] at hp
    have hl : b ≤ ∫ v, X v^2 ∂μ := first_diagonal_sq_lower hd hm f i
    exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_left hl hb]) hp
  have ht : Integrable (fun v => ((A v * (A v).transpose)^2).trace) μ := by
    apply (IsPolyFn.trace_pow (fun i j => ?_) 2).integrable
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact IsPolyFn.sum _ (fun k _ => (hpoly i k).mul (hpoly j k))
  calc
    _ = ∑ _i : Fin d, b^2 := by simp [b]
    _ ≤ ∑ i, ∫ v, A v i i^4 ∂μ := Finset.sum_le_sum (fun i _ => hfour i)
    _ = ∫ v, ∑ i, A v i i^4 ∂μ := (integral_finsetSum _ (fun i _ => ((hpoly i i).pow 4).integrable)).symm
    _ ≤ _ := integral_mono (integrable_finsetSum _ (fun i _ => ((hpoly i i).pow 4).integrable)) ht
      (fun v => diagonal_fourth_le (A v))


private theorem trace_fourth_nonneg {d : ℕ} (A : Mat d) :
    0 ≤ ((A*A.transpose)^2).trace :=
  (Finset.sum_nonneg fun i _ => by positivity : 0 ≤ ∑ i, A i i^4).trans (diagonal_fourth_le A)

/-- A finite-size floor on the full fourth-moment test as soon as its first
level is included and the first covariance is at least one half. -/
theorem fourth_moment_floor {d m J : ℕ} (hd : 2 ≤ d) (hm : 0 < m) (hJ : 2 ≤ J)
    (f : DerivationTree →₀ ℝ) (hc : 1/2 ≤ normTerminalCoefficient (aspect d m) f d m) :
    1/(16*(d:ℝ)) ≤ randomCollisionFourthMoment d m J f := by
  let c := normTerminalCoefficient (aspect d m) f d m
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0:ℝ) < d := by linarith only [hd2]
  have hc2 : (1/2:ℝ)^2 ≤ c^2 := pow_le_pow_left₀ (by norm_num) hc 2
  have hc' : 1/(4*(d:ℝ)) ≤ 2*c^2/((d:ℝ)+2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hc2 hdp.le,hd2]
  have h := first_trace_fourth_lower (by omega : 0< d) hm f
  have base : 1/(16*(d:ℝ)) = d*(1/(4*(d:ℝ)))^2 := by field_simp; norm_num
  rw [base]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc' 2) hdp.le).trans
  apply h.trans
  exact Finset.single_le_sum (f:=fun s => ∫ v : Fin m → Fin d → ℝ,
    ((randomCollisionPart f s v*(randomCollisionPart f s v).transpose)^2).trace ∂gaussianSample d m)
    (fun _ _ => integral_nonneg fun v => trace_fourth_nonneg _) (Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩)

private theorem coeff_half_of_bias {d m : ℕ} (hd : 0< d) (hm : 0 < m) (f : DerivationTree →₀ ℝ)
    {r : ℝ} (hr : r ≤ 1/2) (hb : QFBound (semicircleBias d m f 2) r) :
    1/2 ≤ normTerminalCoefficient (aspect d m) f d m := by
  have hcal : (m:ℝ)/(d:ℝ)^2 = aspect d m/2 := by unfold aspect; ring
  rw [semicircleBias_two_eq_second_trace f hd,←normTerminalCoefficient_eq_second_trace hd hm hcal] at hb
  let i : Fin d := ⟨0,hd⟩
  have hh : |normTerminalCoefficient (aspect d m) f d m - 1| ≤ r := by
    simpa [Matrix.smul_mulVec,Pi.single_apply,Matrix.mulVec_single,dotProduct,i] using
      hb.2 (Pi.single i 1)
  linarith only [(abs_le.mp hh).1,hr]

/-- The floor `1/(16d)` holds for both actual polynomial witnesses. -/
theorem polynomial_witness_fourth_floor : ∀ᶠ d : ℕ in atTop,
    let J := polynomialEscapeLength polynomialDegree d
    1/(16*(d:ℝ)) ≤ randomCollisionFourthMoment d (polynomialWitness.sampleMinus d) J
      (polynomialWitness.primalExpansion d) ∧
    1/(16*(d:ℝ)) ≤ randomCollisionFourthMoment d (polynomialWitness.samplePlus d) J
      (polynomialWitness.dualExpansion d) := by
  have ht := polynomialWitness.slack_tendsto.const_mul polynomialWitness.width
  rw [mul_zero] at ht
  filter_upwards [polynomial_witness_second_mode_bias,polynomialWitness.parameters,
    ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2),eventually_ge_atTop (2:ℕ),
    polynomialDegree.tendsto_degree.eventually_ge_atTop 2] with d hb hp hwin hd hk
  have hdpos : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0< d)
  have hm : 0 < polynomialWitness.sampleMinus d := by
    have h := hp.2.2.1
    change (1-polynomialWitness.width*inverseDegreeCube polynomialDegree d)*(d:ℝ)^2/4 ≤
      polynomialWitness.sampleMinus d at h
    have h0 : 0 < 1-polynomialWitness.width*inverseDegreeCube polynomialDegree d := by linarith only [hwin]
    exact_mod_cast (lt_of_lt_of_le (by positivity) h : (0:ℝ) < polynomialWitness.sampleMinus d)
  have hp' : 0 < polynomialWitness.samplePlus d := by
    have h := hp.2.2.2.2.2.1.1
    change (1/2:ℝ) < 2*(polynomialWitness.samplePlus d :ℝ)/(d:ℝ)^2 at h
    by_contra! hz
    have h0 := Nat.eq_zero_of_le_zero hz
    norm_num [h0] at h
  have hJ : 2 ≤ polynomialEscapeLength polynomialDegree d :=
    le_trans (by omega) (polynomialEscapeLength_ge _ _)
  have hK2 : (2:ℝ) ≤ polynomialDegree d := by exact_mod_cast hk
  have hr : (polynomialDegree d:ℝ)^(-(6:ℝ)) ≤ 1/2 := by
    rw [Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_ofNat,←one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact (by norm_num : (2:ℝ) ≤ 2^6).trans (pow_le_pow_left₀ (by norm_num) hK2 6)
  exact ⟨fourth_moment_floor hd hm hJ _ (coeff_half_of_bias (by omega) hm _ hr hb.1),
    fourth_moment_floor hd hp' hJ _ (coeff_half_of_bias (by omega) hp' _ hr hb.2)⟩

end ColumnCollision
end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `direct_truncation` -/

section

/-! # Rare decorations in the actual polynomial horizontal witness

The smaller finite ordered-tree family is included into a deeper family with
longer stems while preserving each branching weight. A small complement in
the normalized branching law bounds the omitted signed coefficient energy,
including the subcritical primal calibration. -/

open Filter Topology Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph
open Quantitative ProperRecursion
namespace BoundedTree

private def widen {D L T : ℕ} (ht : T ≤ L) :
    (h N : ℕ) → h ≤ N → BoundedTree D T h → BoundedTree D L N
  | 0, _, _, u => PEmpty.elim u
  | h+1, 0, e, _ => False.elim (by omega)
  | h+1, N+1, e, ⟨l,j,a⟩ =>
    ⟨⟨l.val,by omega⟩,j,fun i => widen ht h N (by omega) (a i)⟩

private theorem widen_derivation {D L T : ℕ} (ht : T ≤ L) :
    ∀ (h N : ℕ) (e : h ≤ N) (u : BoundedTree D T h), (widen ht h N e u).derivation = u.derivation
  | 0,_,_,u => PEmpty.elim u
  | h+1,0,e,_ => False.elim (by omega)
  | h+1,N+1,e,⟨l,j,a⟩ => by
    simp only [widen,derivation]
    congr 2
    exact funext fun i => widen_derivation ht h N (by omega) (a i)

private theorem widen_weight {D L T : ℕ} (ht : T ≤ L) (p : OffspringLaw D) (γ : ℝ) :
    ∀ (h N : ℕ) (e : h ≤ N) (u : BoundedTree D T h),
      weight p γ (widen ht h N e u) = weight p γ u
  | 0,_,_,u => PEmpty.elim u
  | h+1,0,e,_ => False.elim (by omega)
  | h+1,N+1,e,⟨l,j,a⟩ => by
    simp only [widen,weight]
    congr 1
    exact Finset.prod_congr rfl (fun i _ => widen_weight ht p γ h N (by omega) (a i))

private theorem weight_nonnegative {D L : ℕ} (p : OffspringLaw D) {γ : ℝ} (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) : ∀ {n} (u : BoundedTree D L n), 0 ≤ weight p γ u
  | 0,u => PEmpty.elim u
  | _n+1,⟨_l,j,a⟩ => mul_nonneg
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hγ1) (pow_nonneg hγ _)) (p.nonneg j))
    (Finset.prod_nonneg fun i _ => weight_nonnegative p hγ hγ1 (a i))

/-- A derivation admits an ordered representation with the prescribed
height and individual stem caps. -/
def InShortFamily (D T H : ℕ) (t : DerivationTree) : Prop :=
  ∃ u : BoundedTree D T H, u.derivation = t

/-- The full omitted weight is uniform over all original height caps. -/
theorem weight_outside_short_family {D T L : ℕ} (ht : T ≤ L) (p : OffspringLaw D)
    {γ ρ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hρ : p.mean ≤ ρ) (hu : ρ < 1)
    (H N : ℕ) :
    ∑ u ∈ Finset.univ.filter (fun u : BoundedTree D L N => ¬ InShortFamily D T H u.derivation),
      weight p γ u ≤ ρ^H + γ^(T+1)/(1-ρ) := by
  classical
  let M := max H N
  let B := Finset.univ.filter (fun u : BoundedTree D L N => ¬ InShortFamily D T H u.derivation)
  let e : BoundedTree D L N → BoundedTree D L M := widen le_rfl N M (le_max_right H N)
  let k : BoundedTree D T H → BoundedTree D L M := widen ht H M (le_max_left H N)
  have he (x : BoundedTree D L N) : (e x).derivation = x.derivation := widen_derivation ..
  have hk (x : BoundedTree D T H) : (k x).derivation = x.derivation := widen_derivation ..
  have ie : Function.Injective e := fun x y h => derivation_injective N
    ((he x).symm.trans ((congrArg derivation h).trans (he y)))
  have ik : Function.Injective k := fun x y h => derivation_injective H
    ((hk x).symm.trans ((congrArg derivation h).trans (hk y)))
  have hd : Disjoint (B.image e) (Finset.univ.image k) := by
    apply Finset.disjoint_left.mpr
    rintro _ hx hy
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hb).2 ⟨a,(hk a).symm.trans ((congrArg derivation ha).trans (he b))⟩
  have htot := (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ((B.image e) ∪ Finset.univ.image k))
    (fun u _ _ => weight_nonnegative (L:=L) p hγ hγ1 u)).trans
      (sum_weight_le_one (L:=L) p hγ hγ1 M)
  rw [Finset.sum_union hd,Finset.sum_image (fun _ _ _ _ h => ie h),
    Finset.sum_image (fun _ _ _ _ h => ik h)] at htot
  have ew (u : BoundedTree D L N) : weight p γ (e u) = weight p γ u := widen_weight ..
  have kw (u : BoundedTree D T H) : weight p γ (k u) = weight p γ u := widen_weight ..
  simp_rw [ew,kw] at htot
  have hf := congrArg (fun a : ℝ[X] => a.eval 1) (sum_massMonomial (L:=T) p γ H)
  simp only [eval_finsetSum,massMonomial_eval_one,OffspringLaw.decoratedProgenyPolynomial,
    eval_comp,geometricCost_eval_one] at hf
  have hpow := pow_le_one₀ hγ hγ1 (n:=T+1)
  have hshort := p.totalProgeny_mass_defect hρ hu (sub_nonneg.mpr hpow)
    (sub_le_self 1 (pow_nonneg hγ (T+1))) H
  rw [←hf] at hshort
  rw [show 1 - (1-γ^(T+1)) = γ^(T+1) by ring] at hshort
  exact (le_sub_iff_add_le.mpr htot).trans hshort

end BoundedTree
namespace HorizontalJoin.ShortTrees
open BoundedTree

/-- Subcriticality suffices even though the comparison law is normalized.
The original sign and every stem are retained before the squared mass bound. -/
theorem retained_outside_short_mass (b : ℕ → ℝ) {T L D S : ℕ} (ht : T ≤ L) (H : ℕ)
    (hA : 0 < ∑ j : Fin (D+1), b j.val^2) {γ ρ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hcrit : γ * (∑ j : Fin (D+1), b j.val^2) ≤ 1-γ)
    (hρ : (OffspringLaw.ofSquaredCoefficients (fun j : Fin (D+1) => b j.val) hA).mean ≤ ρ)
    (hu : ρ < 1) :
    let f := retained b L D S
    ∑ t ∈ f.support.filter (fun t => ¬ InShortFamily D T H t), γ^t.cost * (f t)^2 ≤
      ρ^H + γ^(T+1)/(1-ρ) := by
  classical
  let f := retained b L D S
  let s := f.support.filter (fun t => ¬ InShortFamily D T H t)
  have h := finite_full_squared_mass_le_weight b L D hA hγ hcrit s _
    (fun t ht => (Finset.mem_filter.mp ht).2)
  apply le_trans _ (h.trans ?_)
  · apply Finset.sum_le_sum
    intro t ht
    have hS := retained_support_cost b L D S t (Finset.mem_filter.mp ht).1
    change γ^t.cost*(retainedCoefficient b L D S t)^2 ≤ _
    rw [retainedCoefficient,ite_eq_left hS]
  · convert weight_outside_short_family ht _ hγ hγ1 hρ hu H (s.sup DerivationTree.cost+1) using 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]


noncomputable def logarithmicTreeCap (d : ℕ) : ℕ := ⌈720*Real.log (d:ℝ)⌉₊

noncomputable def excludedMass (γ : ℝ) (f : DerivationTree →₀ ℝ) (P : DerivationTree → Prop) : ℝ :=
  ∑ t ∈ f.support.filter (fun t => ¬P t), γ^t.cost * (f t)^2

private theorem cap_decay (d : ℕ) (hd : 0< d) :
    (8/9:ℝ)^(logarithmicTreeCap d) ≤ 1/(d:ℝ)^80 := by
  have hd' : (0:ℝ)< d := by exact_mod_cast hd
  have ht := Nat.le_ceil (720*Real.log (d:ℝ))
  change 720*Real.log (d:ℝ) ≤ (logarithmicTreeCap d:ℝ) at ht
  have hlog : Real.log (8/9:ℝ) ≤ -(1/9:ℝ) := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8/9)]
  rw [←Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<8/9),
    one_div,←inv_pow,←Real.rpow_natCast,Real.rpow_def_of_pos (inv_pos.mpr hd'),Real.log_inv]
  apply Real.exp_le_exp.mpr
  push_cast
  linarith only [ht,mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α:=ℝ) (logarithmicTreeCap d))]

/-- Squared mass outside simultaneous logarithmic height and stem cutoffs
at both calibrated samples, before any word or operator estimates. -/
theorem polynomial_witness_short_mass : ∀ᶠ d : ℕ in atTop,
    let P := InShortFamily (12*polynomialDegree d+2) (logarithmicTreeCap d) (logarithmicTreeCap d)
    excludedMass (polynomialWitness.aspectMinus d) (polynomialWitness.primalExpansion d) P ≤ 10/(d:ℝ)^80 ∧
    excludedMass (polynomialWitness.aspectPlus d) (polynomialWitness.dualExpansion d) P ≤ 10/(d:ℝ)^80 := by
  filter_upwards [polynomialWitness.eventually_primal_mass,polynomialWitness.eventually_dual_mass,
    polynomialWitness.eventually_scalar_parameters, polynomialDegree.tendsto_degree.eventually
      positiveLocalizedOffspringLaw_moment_bounds, PolynomialPathTail.eventually_cap (κ:=720) (by norm_num),
    eventually_gt_atTop (0:ℕ)] with d hm hp hpar hmean hT hd
  let K := polynomialDegree d
  let D := 12*K+2
  let T := logarithmicTreeCap d
  let P := InShortFamily D T T
  have hcT : T ≤ K := hT.2.2
  have hscalar {γ : ℝ} (hg : 0 ≤ γ) (hu : γ ≤ 3/4) :
      (8/9:ℝ)^T + γ^(T+1)/(1-8/9) ≤ 10/(d:ℝ)^80 := by
    have hγpow : γ^(T+1) ≤ (8/9:ℝ)^T := by
      rw [pow_succ]
      exact (mul_le_of_le_one_right (pow_nonneg hg _) (by linarith)).trans
        (pow_le_pow_left₀ hg (by linarith) T)
    have h := cap_decay d hd
    change (8/9:ℝ)^T ≤ 1/(d:ℝ)^80 at h
    rw [div_eq_mul_inv (10:ℝ)]; rw [one_div] at h
    norm_num only [show (1-8/9:ℝ) = 1/9 by norm_num,div_div_eq_mul_div,div_one] at *
    linarith only [hγpow,h]
  have hmin := retained_outside_short_mass (polynomialWitness.primalCoefficients d)
    (S:=polynomialWitness.size d) (D:=D) (ρ:=8/9) hcT T hm.1 hpar.1 (le_trans hpar.2.1 (by norm_num)) hm.2
  have hmmean : (OffspringLaw.ofSquaredCoefficients (fun j : Fin (D+1) =>
      polynomialWitness.primalCoefficients d j.val) hm.1).mean ≤ 8/9 := by
    change (OffspringLaw.ofSquaredCoefficients (fun j : Fin (12*K+2+1) => primalActivationCoefficients K j.val) _).mean ≤ 8/9
    rw [primalActivationCoefficients_law]
    exact hmean.1
  have hplus := hpar.2.2.1
  have hρ := hpar.2.2.2.1
  have hcrit := hpar.2.2.2.2.2.1
  let hγ := polynomialWitness.aspectPlus d
  have hA : dualRatio hγ * (∑ j, positiveLocalizedOffspringCoefficients K j^2) ≤ 1 := by
    rw [positiveLocalizedOffspringCoefficients_mass]
    exact hcrit
  have hC : positiveLocalizedOffspringCoefficients K 0 ≠ 0 := by
    have hc := hpar.2.2.2.2.2.2.1
    change 1/2 ≤ positiveLocalizedOffspringCoefficients K 0 at hc
    linarith only [hc]
  have hpmean : (OffspringLaw.ofSquaredCoefficients (fun j : Fin (D+1) =>
      polynomialWitness.dualCoefficients d j.val) hp.1).mean ≤ 8/9 := by
    change (OffspringLaw.ofSquaredCoefficients (fun j : Fin (12*K+2+1) =>
      dualActivationCoefficients K (dualRatio hγ) j.val) _).mean ≤ 8/9
    rw [dualActivationCoefficients_law K _ hρ hA hC]
    exact (dualOffspringLaw_mean_le _ _ hρ hA hC (positiveLocalizedOffspringCoefficients_mass_pos K)).trans hmean.1
  have hg : 0 ≤ hγ := by dsimp only [hγ]; linarith only [hplus.1]
  have hmax := retained_outside_short_mass (polynomialWitness.dualCoefficients d)
    (S:=polynomialWitness.size d) (D:=D) (ρ:=8/9) hcT T hp.1 hg (hplus.2.trans (by norm_num)) hp.2
  exact ⟨(hmin hmmean (by norm_num)).trans (hscalar hpar.1 (hpar.2.1.trans (by norm_num))),
    (hmax hpmean (by norm_num)).trans (hscalar hg hplus.2)⟩

end HorizontalJoin.ShortTrees
end EllipsoidFitting.Graph

end
