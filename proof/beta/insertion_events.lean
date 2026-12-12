import proof.beta.insertion_order
import proof.beta.insertion_transfer
import proof.beta.insertion_created
import proof.beta.insertion_transport
import proof.geometric.word_branch_events
import proof.geometric.word_branch
import proof.vertical.long_single_created

/-!
# Events for the diagonal insertion stage `𝒟₀`

Notation: `P` is the law `gaussianSample d m` of the samples `v : Fin m → Fin d → ℝ`,
`M(σ) = σ.matrix v` is the matrix of a shape `σ` (and `M(τ) = M(τ.toShape)` for a framed shape
`τ`), `H₂ = CompressedLiftGram.centeredSquareCoordinates v`, `L = constraintMap v` and
`𝒟₀ X = Diag(H₂ᵀ L X)`; `L` and `R` also denote the left and right boundary circles of the shape
at hand. `w(σ) = shapeWeight d γ σ` is the weight and `2e(σ) = twiceExponent σ` the doubled
`d`-exponent of a shape `σ`; `‖·‖₂` is the Euclidean norm on `ℝ^d`, `‖Z‖_F² = frobInner Z Z` the
Frobenius norm of a `d × d` matrix `Z`, `Tr` the trace and `1` the identity matrix. A shape
satisfies (H\*) "no zeroable row" if every square whose row is odd at `L` and at `R` and vanishes
off `{L, R, c'}` for some circle `c'` has row sum `≥ 6`, and (Hncl) "no square is the only
neighbor of both boundary circles" if for every square `u` some square `u' ≠ u` has a nonzero
entry at `L` or at `R`.

**The `𝒟₀` event for two families** (`eventually_closure_frob_failure_le`). Fix `Δ, I, r, p` and
`A, B, C, F`. Eventually in `d`, for all `m, γ` with `m/d² = γ/2` and `1/4 ≤ γ ≤ 3/4`, every
`S > 0` and every combination `X = Σ_i c_i M(σ_i) + Σ_j a_j M(ρ_j)` of admissible shapes with
distinct boundary circles, active degrees `≤ Δ`, indices `≤ I` and at most `A log d + B`
vertices, with traversals with at most `r` roots and branch weights with factors `≤ F f_i` resp.
`≤ F g_j`, `f, g ≥ 0`, where the family `σ` satisfies (H\*) and has mass
`Σ_i |c_i| w(σ_i) f_i ≤ S C (log d + 1)^p d^{-1/2}` and the family `ρ` satisfies (Hncl) and has
mass `Σ_j |a_j| w(ρ_j) g_j ≤ S C (log d + 1)^p d^{-1}`,

  `P(‖H₂ᵀ L X‖₂ > 3 S d^{-15/32}) ≤ 3 d^{-5}`.

The threshold in `d` depends only on `Δ, I, r, p, A, B, C, F`; `m`, `γ`, `S` and the families are
quantified after it.

Proof. By `diagonal_closure_eq_terms`, `Diag(H₂ᵀ L X)` is a combination of the diagonal term
shapes `d0Shape σ π β b` of the terms `(π, β, b)` of the sources, with the coefficients `d0Coeff`.
A term is valid if its coefficient is nonzero; its output circle is the boundary circle of the raw
term shape `d0Raw`, and the term is isolated if it is valid and the output circle has no edge
there. A term whose output circle keeps an edge has an admissible term shape
(`admissible_d0Shape`). The raw term shape of an isolated term still has an edge
(`d0Raw_exists_index_ne_zero`), since under (H\*) no square is removed
(`d0RemovedSquares_eq_zero_of_noZeroableRow`) and under (Hncl) the source has two squares. So its
term shape `θ` keeps a circle `y₀` other than the boundary circle (`card_erase_left_pos`), and `θ`
is redesignated, `M(θ) = Tr M(θ_{y₀}) · 1 − Σ_y M(θ_y)` with `θ_y = withoutLeft θ y` and `y`
running over the circles of `θ` other than the boundary circle
(`matrix_eq_trace_smul_sub_of_isolated`). Hence `Diag(H₂ᵀ L X) = Z₀ + Tr(Z₁) · 1 − Z₂`, where `Z₀`
collects the terms that are not isolated, `Z₁` the shapes `θ_{y₀}` and `Z₂` all `θ_y`: three
combinations of diagonal shapes, admissible where their coefficients are nonzero. Each gets one
Frobenius event of probability `≤ d^{-5}` (`eventually_combination_frob_failure_le_scaled` with
`q = 128`, mass exponent `1`, radius exponent `15/32`, failure exponent `5` and
polylog degree `p + 3`), `Z₀` and `Z₂` at scale `S` and `Z₁` at scale `S/d`. Outside the three
events, `‖Z₀ + Tr(Z₁) · 1 − Z₂‖_F ≤ S d^{-15/32} + d (S/d) d^{-15/32} + S d^{-15/32}`
(`frobInner_add_trace_smul_sub_le`), which is the radius `3 S d^{-15/32}` for
`‖Diag z‖_F = ‖z‖₂`, `z = H₂ᵀ L X`.

The order rules bound `d0EffTwice`, twice the `d`-exponent of `|d0Coeff| d^{e(d0Shape)}`, by
`2e(σ) − 1` for a valid term of a source `σ` of either family (`d0EffTwice_le_of_noZeroableRow`,
`d0EffTwice_le_of_noCommonLeaf`), and for an isolated term by `2e(σ) − 2` under (H\*) (its
output circle is old, `d0_old_of_isolated`) and by `2e(σ) − 1` under (Hncl); the redesignation
costs `d^{-1/2}` more (`shapeWeight_withoutLeft`). So every term has mass `d^{-1/2}` relative to
its source (`d0Mass_le`) and the redesignated ones `d^{-3/2}` resp. `d^{-1}`: up to constants and
powers of `log d + 1`, `Z₀` has mass `S d^{-1}`, and `Z₁` and `Z₂` mass `S d^{-2}`, times the at
most `n + 2` choices of `y` for `Z₂`, where `n ≤ A log d + B` is the number of vertices of the
source. With `n + 1 ≤ (|A| + |B| + 1)(log d + 1)`, these choices and the at most `12 (n + 1)²`
terms of a source raise the polylog degree from `p` to `p + 3`; their constants, the mass constant
`2C`, the term constant `(2I + 4)⁴((I + 3)!)²` and the constant `max(F, 0) (Δ + 3)!⁴` of the
factors of the branch weights `d0Weights` (relative to `f`, `g`) go into the constant of the
event, so the radius is exactly `3 S d^{-15/32}`. The term shapes have active degrees `≤ Δ + 3`,
indices `≤ I + 3`, at most `A log d + B + 2` vertices and traversals with at most `r + 6` roots
(`d0Traversal`, `withoutLeftTraversal`).

**`𝒟₀` on the wrapped created family** (`eventually_signedCreated_insertion_frob_failure_le`).
For a source combination `H : FramedCombination` and `T : ℕ`, the signed created family has the
framed terms `τ_p = signedCreatedFrame H T p`, the coefficients
`c_p = signedCreatedCoefficient H T d m p` and the factors `f_p = signedCreatedFactor H T p`,
`p : SignedCreatedIndex H T`. Its wrapped family
`𝒦 = familyWrap v (signedCreatedFrame H T) (signedCreatedCoefficient H T d m)` has the terms
`𝒦_k = Σ_p c_p framedWrap v τ_p k`, and `W_K(𝒦) = Σ_{k ≤ K} (k + 1)(−1)^k 𝒦_k`
(`JacobiKernel.weightedSeries 𝒦 K`). Fix `κ`. Eventually in `d`, for all `m, γ` with
`m/d² = γ/2` and `1/4 ≤ γ ≤ 3/4`, every `H` with `HorizontalBudget H Dv A` (`H` lies in the
horizontal space, its sources have at most `Dv` vertices and `Σ_τ |H τ| ≤ A`) and `Dv ≤ log d`,
and all `T, K ≤ κ log d`,

  `P(‖H₂ᵀ L W_K(𝒦)‖₂ > 3 A 16^{Dv} (Dv + T + 3)³ d^{-15/32}) ≤ 3 d^{-5}`;

the threshold depends only on `κ`. Here `framedWrap v τ k` is `M(stem k τ)` for `k ≥ 1`, with
`stem k τ = FramedShape.stem k τ` the `k`-fold wrap of `τ`, and `½(M(τ) + M(τ)ᵀ)` for `k = 0`;
since `L(Xᵀ) = L(X)`, `L(𝒦_k) = Σ_p c_p L(M(stem k τ_p))`. So
`L(W_K(𝒦)) = L(Σ_{k ≤ K} Σ_p (k + 1)(−1)^k c_p M(stem k τ_p))`, a combination of the shapes
`stem k τ_p` with the factors `f_p`. The pairs `(k, p)` with `k ≥ 1` or `p` a single hit (a
created term `(x, none, b)`) satisfy (H\*) (`stem_succ_row_sum_ge_six`,
`signedCreatedFrame_row_sum_ge_six`) and carry the mass
`(K + 1)² A 16^{Dv} (Dv + T + 3)³ createdMassConstant d^{-1/2}` (`signedCreated_mass_le`); the
double hits (created terms `(x, some y, b)`) at `k = 0` satisfy (Hncl)
(`signedCreatedFrame_noCommonLeaf`) and carry the mass
`A 16^{Dv} (Dv + T + 3)³ createdMassConstant d^{-1}` (`signedDouble_mass_le`). With
`(K + 1)² ≤ (|κ| + 1)² (log d + 1)²`, the event for two families applies with polylog degree `2`.
`A = 0` forces `H = 0` and a zero family.

On the MP window `QFBound (G − (1 + γ) 1) (2.002 √γ)`, `G = CompressedLiftGram.offdiagGram v`, and
the H2 gate `‖H₂ᵀ H₂‖ ≤ 2` (operator norm), this bounds `‖𝓘 W_K(𝒦)‖_F` for the trace-free
insertion `𝓘 = traceFreeInsertion v` with the factor `√8`
(`eventually_signedCreated_traceFreeInsertion_failure_le`, from `frobInner_traceFreeInsertion_le`):
eventually in `d`, under the same hypotheses, the window and the gate hold and
`‖𝓘 W_K(𝒦)‖_F² > 8 (3 A 16^{Dv} (Dv + T + 3)³ d^{-15/32})²` with probability at most `3 d^{-5}`.
-/

open Matrix Polynomial MeasureTheory Filter
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted

variable {d m : ℕ}

/-! ## Algebra of the expansion -/

/-- `‖Diag x‖_F² = ‖x‖₂²`. -/
private theorem frobInner_diagonal_self (x : Fin d → ℝ) :
    frobInner (Matrix.diagonal x) (Matrix.diagonal x) = x ⬝ᵥ x := by
  simp only [frobInner_eq_sum, Matrix.diagonal_apply, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, dotProduct]

/-- `Diag(H₂ᵀ L ·)` is linear. -/
private theorem diagonal_mulVec_constraintMap_sum {ι : Type} [Fintype ι]
    (v : Fin m → Fin d → ℝ) (c : ι → ℝ) (X : ι → Mat d) :
    Matrix.diagonal ((CompressedLiftGram.centeredSquareCoordinates v)ᵀ *ᵥ
        constraintMap v (∑ i, c i • X i)) =
      ∑ i, c i • Matrix.diagonal ((CompressedLiftGram.centeredSquareCoordinates v)ᵀ *ᵥ
        constraintMap v (X i)) := by
  ext a b
  simp only [map_sum, map_smul, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.diagonal_apply]
  split_ifs <;> simp [Finset.sum_apply]

/-- The terms of the `𝒟₀` expansion of a family of shapes: a source and one of its terms. -/
private abbrev Term {ι : Type} (σ : ι → BipartiteShape) : Type :=
  Σ i, D0Pattern (σ i) × Fin 3 × (Fin 2 → Bool)

/-- **The `𝒟₀` expansion of a combination**, over the terms `(i, π, β, b)` of all sources:
`Diag(H₂ᵀ L Σ_i c_i M(σ_i)) = Σ_{(i, π, β, b)} c_i d0Coeff σ_i d m π β b • M(d0Shape σ_i π β b)`. -/
private theorem diagonal_combination_eq_terms {ι : Type} [Fintype ι] (σ : ι → BipartiteShape)
    (c : ι → ℝ) (v : Fin m → Fin d → ℝ) :
    Matrix.diagonal ((CompressedLiftGram.centeredSquareCoordinates v)ᵀ *ᵥ
        constraintMap v (∑ i, c i • (σ i).matrix v)) =
      ∑ t : Term σ, (c t.1 * d0Coeff (σ t.1) d m t.2.1 t.2.2.1 t.2.2.2) •
        (d0Shape (σ t.1) t.2.1 t.2.2.1 t.2.2.2).matrix v := by
  rw [diagonal_mulVec_constraintMap_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagonal_closure_eq_terms]
  simp only [Fintype.sum_prod_type, Finset.smul_sum, smul_smul]

/-- The redesignated part of a combination:
`Σ_j a_j (Tr(X_j) 1 − Σ_w Y_{j,w}) = Tr(Σ_j a_j X_j) 1 − Σ_{(j, w)} a_j Y_{j,w}`. -/
private theorem sum_smul_trace_smul_sub {J : Type} [Fintype J] {n : J → ℕ} (a : J → ℝ)
    (X : J → Mat d) (Y : ∀ j, Fin (n j) → Mat d) :
    ∑ j, a j • ((X j).trace • (1 : Mat d) - ∑ w, Y j w) =
      (∑ j, a j • X j).trace • (1 : Mat d) - ∑ q : Σ j, Fin (n j), a q.1 • Y q.1 q.2 := by
  simp only [smul_sub, Finset.sum_sub_distrib, Fintype.sum_sigma, Finset.smul_sum]
  congr 1
  rw [Matrix.trace_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_smul, smul_smul, smul_eq_mul]

/-! ## Counting and masses -/

/-- A shape has at most `12 (n + 1)²` terms, `n` its number of vertices. -/
private theorem card_term_le (σ : BipartiteShape) :
    (Fintype.card (D0Pattern σ × Fin 3 × (Fin 2 → Bool)) : ℝ) ≤
      12 * (((σ.squares + σ.circles : ℕ) : ℝ) + 1) ^ 2 := by
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool]
  push_cast
  have h1 : (0 : ℝ) ≤ σ.squares := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ σ.circles := Nat.cast_nonneg _
  nlinarith

/-- For `h ≥ 0`, a sum of `h(i)` over some of the terms `(i, π, β, b)` is at most
`Σ_i 12 (n_i + 1)² h(i)`, `n_i` the number of vertices of `σ_i` (`card_term_le`). -/
private theorem sum_subtype_term_le {ι : Type} [Fintype ι] (σ : ι → BipartiteShape)
    (P : Term σ → Prop) [DecidablePred P] (h : ι → ℝ) (hh : ∀ i, 0 ≤ h i) :
    ∑ t : {t : Term σ // P t}, h t.1.1 ≤
      ∑ i, 12 * ((((σ i).squares + (σ i).circles : ℕ) : ℝ) + 1) ^ 2 * h i := by
  have h1 : ∑ t : {t : Term σ // P t}, h t.1.1 ≤ ∑ t : Term σ, h t.1 := by
    rw [← Fintype.sum_subtype_add_sum_subtype P (fun t => h t.1)]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => hh _)
  refine h1.trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum fun i _ => ?_
  show ∑ _x : D0Pattern (σ i) × Fin 3 × (Fin 2 → Bool), h i ≤ _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_term_le (σ i)) (hh i)

/-- The constant of one term's mass in `d0Mass_le`, `(2I + 4)⁴ ((I + 3)!)²`. -/
private noncomputable def massConst (I : ℕ) : ℝ :=
  ((2 * I + 4 : ℕ) : ℝ) ^ 4 * (((I + 3).factorial : ℕ) : ℝ) ^ 2

private theorem massConst_nonneg (I : ℕ) : 0 ≤ massConst I := by
  unfold massConst
  positivity

/-- One summand of a mass: for reals with `0 ≤ w`, `0 ≤ φ`, `|b| w ≤ K w₀ δ` and `φ ≤ F f D`,
`|a b| (w φ) ≤ |a| (w₀ f) δ (K (F D))`. -/
private theorem abs_mul_mul_le {a b w φ K w₀ δ F f D : ℝ} (hw : 0 ≤ w) (hφ0 : 0 ≤ φ)
    (hb : |b| * w ≤ K * w₀ * δ) (hφ : φ ≤ F * f * D) :
    |a * b| * (w * φ) ≤ |a| * (w₀ * f) * δ * (K * (F * D)) := by
  have h0 : 0 ≤ |b| * w := mul_nonneg (abs_nonneg b) hw
  calc |a * b| * (w * φ) = |a| * ((|b| * w) * φ) := by rw [abs_mul]; ring
    _ ≤ |a| * ((K * w₀ * δ) * (F * f * D)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hb hφ hφ0 (h0.trans hb)) (abs_nonneg a)
    _ = _ := by ring

/-! ## Redesignation of the isolated terms -/

/-- A term is *isolated* when it is valid and its output circle carries no edge; it is then
redesignated (`matrix_eq_trace_smul_sub_of_isolated`). -/
private abbrev IsolatedTerm {ι : Type} (σ : ι → BipartiteShape) (d m : ℕ) (t : Term σ) : Prop :=
  d0Coeff (σ t.1) d m t.2.1 t.2.2.1 t.2.2.2 ≠ 0 ∧
    ∀ u, (d0Raw (σ t.1) t.2.1 t.2.2.1 t.2.2.2).index u
      (d0Raw (σ t.1) t.2.1 t.2.2.1 t.2.2.2).left = 0

/-- **The redesignated expansion** `Diag(H₂ᵀ L X) = (Tr Z₁ · 1 − Z₂) + Z₀` of `X = Σ_i c_i M(σ_i)`,
for any choice `w₀` of a circle other than the boundary circle in the term shape of each isolated
term: `Z₀` collects the terms that are not isolated, `Z₁` the isolated ones redesignated at `w₀`
and `Z₂` all their redesignations `withoutLeft (d0Shape σ_i π β b) w`. -/
private theorem diagonal_eq_redesignated {ι : Type} [Fintype ι] (σ : ι → BipartiteShape)
    (c : ι → ℝ)
    (w₀ : ∀ t : {t : Term σ // IsolatedTerm σ d m t},
      Fin (Finset.univ.erase (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2).left).card)
    (v : Fin m → Fin d → ℝ) :
    Matrix.diagonal ((CompressedLiftGram.centeredSquareCoordinates v)ᵀ *ᵥ
        constraintMap v (∑ i, c i • (σ i).matrix v)) =
      ((∑ t : {t : Term σ // IsolatedTerm σ d m t},
          (c t.1.1 * d0Coeff (σ t.1.1) d m t.1.2.1 t.1.2.2.1 t.1.2.2.2) •
            (withoutLeft (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2) (w₀ t)).matrix v).trace •
          (1 : Mat d) -
        ∑ q : Σ t : {t : Term σ // IsolatedTerm σ d m t},
            Fin (Finset.univ.erase (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2).left).card,
          (c q.1.1.1 * d0Coeff (σ q.1.1.1) d m q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2) •
            (withoutLeft (d0Shape (σ q.1.1.1) q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2) q.2).matrix v) +
        ∑ t : {t : Term σ // ¬IsolatedTerm σ d m t},
          (c t.1.1 * d0Coeff (σ t.1.1) d m t.1.2.1 t.1.2.2.1 t.1.2.2.2) •
            (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2).matrix v := by
  rw [diagonal_combination_eq_terms,
    ← Fintype.sum_subtype_add_sum_subtype (IsolatedTerm σ d m)]
  congr 1
  refine (Finset.sum_congr rfl fun t _ => ?_).trans (sum_smul_trace_smul_sub
    (fun t : {t : Term σ // IsolatedTerm σ d m t} =>
      c t.1.1 * d0Coeff (σ t.1.1) d m t.1.2.1 t.1.2.2.1 t.1.2.2.2)
    (fun t => (withoutLeft (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2) (w₀ t)).matrix v)
    (fun t w => (withoutLeft (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2) w).matrix v))
  rw [matrix_eq_trace_smul_sub_of_isolated (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2)
    (d0Shape_left_eq_right _ _ _ _)
    ((prune_left_column_eq_zero_iff (d0Raw (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2)).mpr t.2.2)
    (w₀ t) v]

/-- A mass of an event, summand by summand: if `|a_j| w(σ_j) factor(W_j) ≤ g_j` for every `j` and
`Σ_j g_j ≤ R`, then `Σ_j |a_j| d^{e(σ_j)} geometricWeight γ σ_j T_j W_j ≤ R`, since
`d^{e(σ)} geometricWeight γ σ T W = w(σ) factor(W)` (`geometricMass_eq_shapeWeight_mul_factor`). -/
private theorem mass_le_of_summand_le {J : Type} [Fintype J] {γ : ℝ} (σ : J → BipartiteShape)
    (T : ∀ j, Traversal (σ j)) (W : ∀ j, BranchWeights (T j)) (a g : J → ℝ)
    (h : ∀ j, |a j| * (shapeWeight d γ (σ j) * ((W j).factor : ℝ)) ≤ g j) {R : ℝ}
    (hR : ∑ j, g j ≤ R) :
    ∑ j, |a j| * ((d : ℝ) ^ ((twiceExponent (σ j) : ℝ) / 2) *
      geometricWeight γ (σ j) (T j) (W j)) ≤ R := by
  refine (Finset.sum_le_sum fun j _ => ?_).trans hR
  show |a j| * geometricMass d γ (σ j) (T j) (W j) ≤ g j
  rw [geometricMass_eq_shapeWeight_mul_factor]
  exact h j

/-! ## The core event: one family, three Frobenius events -/

/-- **The `𝒟₀` event for one family of sources.** Fix `Δ, I, r, p`, `A, B, C` and `F ≥ 0`.
Eventually in `d`, for all `m, γ` with `m/d² = γ/2` and `1/4 ≤ γ ≤ 3/4`, every `S > 0` and every
finite family of shapes `σ_i` with distinct boundary circles, active degrees `≤ Δ`, indices `≤ I`
and at most `A log d + B` vertices, with coefficients `c_i`, traversals `T_i` with at most `r`
roots, branch weights `W_i` with factors `≤ F f_i`, `f_i ≥ 0`, and integers `s_i`: if every valid
term of `σ_i` has `d0EffTwice ≤ 2e(σ_i) − 1`, every valid term of `σ_i` whose output circle has
no edge in `d0Raw` has `d0EffTwice ≤ 2e(σ_i) + s_i` and a raw term shape `d0Raw` with an edge, and
`Σ_i |c_i| w(σ_i) f_i d^{-1/2} ≤ S C (log d + 1)^p d^{-1}`,
`Σ_i |c_i| w(σ_i) f_i d^{s_i/2} ≤ S C (log d + 1)^p d^{-3/2}`, then
`‖H₂ᵀ L(Σ_i c_i M(σ_i))‖₂ ≤ 3 S d^{-15/32}` outside probability `3 d^{-5}`. -/
private theorem eventually_closure_core (Δ I r p : ℕ) (A B C F : ℝ) (hF : 0 ≤ F) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ {ι : Type} [Fintype ι] (σ : ι → BipartiteShape)
        (T : ∀ i, Traversal (σ i)) (W : ∀ i, BranchWeights (T i)) (c f : ι → ℝ) (s : ι → ℤ)
        (S : ℝ), 0 < S → (∀ i, (σ i).left ≠ (σ i).right) →
        (∀ i π β b, d0Coeff (σ i) d m π β b ≠ 0 →
          d0EffTwice (σ i) π β b ≤ twiceExponent (σ i) - 1) →
        (∀ i π β b, d0Coeff (σ i) d m π β b ≠ 0 →
          (∀ u, (d0Raw (σ i) π β b).index u (d0Raw (σ i) π β b).left = 0) →
          d0EffTwice (σ i) π β b ≤ twiceExponent (σ i) + s i ∧
            ∃ u w, (d0Raw (σ i) π β b).index u w ≠ 0) →
        (∀ i x, activeDegree (σ i) x ≤ Δ) → (∀ i s t, (σ i).index s t ≤ I) →
        (∀ i, (((σ i).squares + (σ i).circles : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ i, ((W i).factor : ℝ) ≤ F * f i) → (∀ i, (T i).roots.card ≤ r) → (∀ i, 0 ≤ f i) →
        ∑ i, |c i| * (shapeWeight d γ (σ i) * f i) * (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          S * (C * (Real.log d + 1) ^ p * (d : ℝ) ^ (-1 : ℝ)) →
        ∑ i, |c i| * (shapeWeight d γ (σ i) * f i) * (d : ℝ) ^ ((s i : ℝ) / 2) ≤
          S * (C * (Real.log d + 1) ^ p * (d : ℝ) ^ (-(3 / 2) : ℝ)) →
        gaussianSample d m {v | ¬(((CompressedLiftGram.centeredSquareCoordinates v)ᵀ *ᵥ
            constraintMap v (∑ i, c i • (σ i).matrix v)) ⬝ᵥ
          ((CompressedLiftGram.centeredSquareCoordinates v)ᵀ *ᵥ
            constraintMap v (∑ i, c i • (σ i).matrix v)) ≤
            (3 * S * (d : ℝ) ^ (-(15 / 32) : ℝ)) ^ 2)} ≤
          ENNReal.ofReal (3 * (d : ℝ) ^ (-5 : ℝ)) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = |A| + |B| + 1 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hL]; linarith [abs_nonneg A, abs_nonneg B]
  obtain ⟨Kf, hKf⟩ : ∃ Kf : ℝ, Kf = massConst I * (F * (((Δ + 3).factorial : ℕ) : ℝ) ^ 4) :=
    ⟨_, rfl⟩
  have hKf0 : 0 ≤ Kf := by rw [hKf]; have := massConst_nonneg I; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 12 * L ^ 2 * Kf := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  filter_upwards [eventually_combination_frob_failure_le_scaled (Δ + 3) (I + 3) (r + 6) 128
      (p + 3) (by norm_num) A (B + 2) (2 * L * Q * C) 1 (15 / 32) 5 (by norm_num),
    Filter.eventually_ge_atTop 1] with d hE hd1
  intro m γ hcal hγ hγ1 ι _ σ T W c f s S hS hLR hrule hiso hdeg hidx hsize hfactor hroots hf
    hM0 hM1
  have hx1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hx0 : (0 : ℝ) < d := by linarith
  have hlog0 : 0 ≤ Real.log d := Real.log_nonneg hx1
  have hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2 := (div_eq_iff (ne_of_gt (pow_pos hx0 2))).mp hcal
  have hγ0 : 0 < γ := by linarith
  have hγ1' : γ ≤ 1 := by linarith
  have hw0 : ∀ i, 0 ≤ |c i| * (shapeWeight d γ (σ i) * f i) := fun i =>
    mul_nonneg (abs_nonneg _) (mul_nonneg (shapeWeight_nonneg d hγ0.le _) (hf i))
  have hC : 0 ≤ C := by
    have h0 : 0 ≤ ∑ i, |c i| * (shapeWeight d γ (σ i) * f i) * (d : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (Real.rpow_nonneg hx0.le _)
    have h2 : 0 < (Real.log d + 1) ^ p * (d : ℝ) ^ (-1 : ℝ) := by positivity
    by_contra hneg
    push Not at hneg
    have h3 : C * (Real.log d + 1) ^ p * (d : ℝ) ^ (-1 : ℝ) < 0 := by
      rw [mul_assoc]; exact mul_neg_of_neg_of_pos hneg h2
    linarith [mul_neg_of_pos_of_neg hS h3]
  -- sizes and counts
  have hn : ∀ i, (((σ i).squares + (σ i).circles : ℕ) : ℝ) + 1 ≤ L * (Real.log d + 1) := by
    intro i
    have h1 : A * Real.log d ≤ |A| * Real.log d :=
      mul_le_mul_of_nonneg_right (le_abs_self A) hlog0
    have h3 : 0 ≤ |B| * Real.log d := mul_nonneg (abs_nonneg B) hlog0
    rw [hL]
    nlinarith [hsize i, le_abs_self B, abs_nonneg A]
  have hcount : ∀ i, 12 * ((((σ i).squares + (σ i).circles : ℕ) : ℝ) + 1) ^ 2 ≤
      12 * L ^ 2 * (Real.log d + 1) ^ 2 := by
    intro i
    have h0 : 0 ≤ (((σ i).squares + (σ i).circles : ℕ) : ℝ) + 1 := by positivity
    have := pow_le_pow_left₀ h0 (hn i) 2
    rw [mul_pow] at this
    linarith
  have hsum_count : ∀ g : ι → ℝ, (∀ i, 0 ≤ g i) →
      ∑ i, 12 * ((((σ i).squares + (σ i).circles : ℕ) : ℝ) + 1) ^ 2 * g i ≤
        12 * L ^ 2 * (Real.log d + 1) ^ 2 * ∑ i, g i := by
    intro g hg
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcount i) (hg i)
  -- the term data
  have hD : ∀ t : Term σ, ∀ x, activeDegree (d0Shape (σ t.1) t.2.1 t.2.2.1 t.2.2.2) x ≤ Δ + 3 :=
    fun t => d0Shape_activeDegree_le (σ t.1) (hdeg t.1) t.2.1 t.2.2.1 t.2.2.2
  have hfac0 : ∀ t : Term σ, ((d0Weights (W t.1) t.2.1 t.2.2.1 t.2.2.2 (hD t)).factor : ℝ) ≤
      F * f t.1 * (((Δ + 3).factorial : ℕ) : ℝ) ^ 4 := by
    intro t
    have h := d0Weights_factor_le (W t.1) t.2.1 t.2.2.1 t.2.2.2 (hD t)
    have h' : ((d0Weights (W t.1) t.2.1 t.2.2.1 t.2.2.2 (hD t)).factor : ℝ) ≤
        ((W t.1).factor : ℝ) * (((Δ + 3).factorial : ℕ) : ℝ) ^ 4 := by exact_mod_cast h
    exact h'.trans (mul_le_mul_of_nonneg_right (hfactor t.1) (by positivity))
  have hidxT : ∀ t : Term σ, ∀ u w, (d0Shape (σ t.1) t.2.1 t.2.2.1 t.2.2.2).index u w ≤ I + 3 :=
    fun t => d0Shape_index_le (σ t.1) (hLR t.1) (hidx t.1) t.2.1 t.2.2.1 t.2.2.2
  have hsizeT : ∀ t : Term σ, (((d0Shape (σ t.1) t.2.1 t.2.2.1 t.2.2.2).squares +
      (d0Shape (σ t.1) t.2.1 t.2.2.1 t.2.2.2).circles : ℕ) : ℝ) ≤ A * Real.log d + (B + 2) := by
    intro t
    have h := d0Shape_size_le (σ t.1) t.2.1 t.2.2.1 t.2.2.2
    have h' : (((d0Shape (σ t.1) t.2.1 t.2.2.1 t.2.2.2).squares +
        (d0Shape (σ t.1) t.2.1 t.2.2.1 t.2.2.2).circles : ℕ) : ℝ) ≤
          (((σ t.1).squares + (σ t.1).circles : ℕ) : ℝ) + 2 := by exact_mod_cast h
    linarith [hsize t.1]
  have hrootsT : ∀ t : Term σ,
      (d0Traversal (σ t.1) (T t.1) t.2.1 t.2.2.1 t.2.2.2).roots.card ≤ r + 6 :=
    fun t => (d0Traversal_roots_card_le _ _ _ _ _).trans (Nat.add_le_add_right (hroots t.1) 6)
  have hterm : ∀ t : Term σ, |d0Coeff (σ t.1) d m t.2.1 t.2.2.1 t.2.2.2| *
      shapeWeight d γ (d0Shape (σ t.1) t.2.1 t.2.2.1 t.2.2.2) ≤
        massConst I * shapeWeight d γ (σ t.1) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro t
    have h := d0Mass_le (σ t.1) (hidx t.1) hx1 hm hγ0 hγ1' t.2.1 t.2.2.1 t.2.2.2 (-1)
      (fun hc => by have := hrule t.1 _ _ _ hc; omega)
    have he : (((-1 : ℤ) : ℝ) / 2) = -(1 / 2 : ℝ) := by norm_num
    rwa [he] at h
  -- the isolated terms
  have hisoS : ∀ t : {t : Term σ // IsolatedTerm σ d m t},
      ∀ u, (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2).index u
        (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2).left = 0 :=
    fun t => (prune_left_column_eq_zero_iff (d0Raw (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2)).mpr t.2.2
  have hpos : ∀ t : {t : Term σ // IsolatedTerm σ d m t},
      0 < (Finset.univ.erase (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2).left).card :=
    fun t => card_erase_left_pos (hisoS t)
      ((prune_exists_index_ne_zero_iff (d0Raw (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2)).mpr
        (hiso t.1.1 _ _ _ t.2.1 t.2.2).2)
  have hadmW : ∀ (t : {t : Term σ // IsolatedTerm σ d m t})
      (w : Fin (Finset.univ.erase (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2).left).card),
      GeometricWord.Admissible
        (withoutLeft (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2) w) := by
    intro t w
    have hLR' := d0Shape_left_eq_right (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2
    exact admissible_withoutLeft (hisoS t)
      (prune_square_active (d0Raw (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2))
      (fun x hx => prune_circle_active (d0Raw (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2) x hx
        (fun h => hx (h.trans hLR'.symm))) w
  have hsizeW : ∀ (t : {t : Term σ // IsolatedTerm σ d m t})
      (w : Fin (Finset.univ.erase (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2).left).card),
      (((withoutLeft (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2) w).squares +
        (withoutLeft (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2) w).circles : ℕ) : ℝ) ≤
          A * Real.log d + (B + 2) := by
    intro t w
    have h := withoutLeft_size (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2) w
    have h' : (((withoutLeft (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2) w).squares +
        (withoutLeft (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2) w).circles : ℕ) : ℝ) ≤
          (((d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2).squares +
            (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2).circles : ℕ) : ℝ) := by
      exact_mod_cast (show _ ≤ _ by omega)
    exact h'.trans (hsizeT t.1)
  have htermW : ∀ (t : {t : Term σ // IsolatedTerm σ d m t})
      (w : Fin (Finset.univ.erase (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2).left).card),
      |d0Coeff (σ t.1.1) d m t.1.2.1 t.1.2.2.1 t.1.2.2.2| *
        shapeWeight d γ (withoutLeft (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2) w) ≤
          massConst I * shapeWeight d γ (σ t.1.1) *
            ((d : ℝ) ^ ((s t.1.1 : ℝ) / 2) * (d : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro t w
    have h := d0Mass_le (σ t.1.1) (hidx t.1.1) hx1 hm hγ0 hγ1' t.1.2.1 t.1.2.2.1
      t.1.2.2.2 (s t.1.1) (fun _ => (hiso t.1.1 _ _ _ t.2.1 t.2.2).1)
    rw [shapeWeight_withoutLeft (hisoS t) w hx1]
    have hr : 0 ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx0.le _
    calc _ = (d : ℝ) ^ (-(1 / 2 : ℝ)) * (|d0Coeff (σ t.1.1) d m t.1.2.1 t.1.2.2.1 t.1.2.2.2| *
          shapeWeight d γ (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2)) := by ring
      _ ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) * (massConst I * shapeWeight d γ (σ t.1.1) *
          (d : ℝ) ^ ((s t.1.1 : ℝ) / 2)) := mul_le_mul_of_nonneg_left h hr
      _ = _ := by ring
  have hfacW : ∀ (t : {t : Term σ // IsolatedTerm σ d m t})
      (w : Fin (Finset.univ.erase (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2).left).card),
      ((withoutLeftWeights (d0Weights (W t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2 (hD t.1)) w).factor :
        ℝ) ≤ F * f t.1.1 * (((Δ + 3).factorial : ℕ) : ℝ) ^ 4 :=
    fun t _ => (Nat.cast_le.mpr withoutLeftWeights_factor_le).trans (hfac0 t.1)
  have hcard : ∀ t : {t : Term σ // IsolatedTerm σ d m t},
      ((Finset.univ.erase (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2).left).card : ℝ) ≤
        2 * L * (Real.log d + 1) := by
    intro t
    have h1 : (Finset.univ.erase (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2).left).card ≤
        (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2).squares +
          (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2).circles := by
      refine (Finset.card_erase_le).trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.le_add_left _ _
    have h2 := d0Shape_size_le (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2
    have h3 : ((Finset.univ.erase (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2).left).card :
        ℝ) ≤ (((σ t.1.1).squares + (σ t.1.1).circles : ℕ) : ℝ) + 2 := by
      exact_mod_cast h1.trans h2
    nlinarith [hn t.1.1]
  have hbump : ∀ δ : ℝ, 0 ≤ δ → Q * C * (Real.log d + 1) ^ (p + 2) * δ ≤
      2 * L * Q * C * (Real.log d + 1) ^ (p + 3) * δ := by
    intro δ hδ
    have h1 : (Real.log d + 1) ^ (p + 2) ≤ 2 * L * (Real.log d + 1) ^ (p + 3) := by
      have h0 : 0 ≤ (Real.log d + 1) ^ (p + 2) := by positivity
      have h4 : 1 ≤ 2 * L * (Real.log d + 1) := by nlinarith
      calc (Real.log d + 1) ^ (p + 2) = (Real.log d + 1) ^ (p + 2) * 1 := (mul_one _).symm
        _ ≤ (Real.log d + 1) ^ (p + 2) * (2 * L * (Real.log d + 1)) :=
            mul_le_mul_of_nonneg_left h4 h0
        _ = 2 * L * (Real.log d + 1) ^ (p + 3) := by ring
    have h2 : 0 ≤ Q * C * δ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  -- the masses
  have hg0 : ∀ i, 0 ≤ |c i| * (shapeWeight d γ (σ i) * f i) * (d : ℝ) ^ (-(1 / 2 : ℝ)) * Kf :=
    fun i => mul_nonneg (mul_nonneg (hw0 i) (Real.rpow_nonneg hx0.le _)) hKf0
  have hmass0 : ∑ t : {t : Term σ // ¬IsolatedTerm σ d m t},
      |c t.1.1| * (shapeWeight d γ (σ t.1.1) * f t.1.1) * (d : ℝ) ^ (-(1 / 2 : ℝ)) * Kf ≤
        S * (2 * L * Q * C * (Real.log d + 1) ^ (p + 3) * (d : ℝ) ^ (-1 : ℝ)) := by
    refine (sum_subtype_term_le σ _ _ hg0).trans ((hsum_count _ hg0).trans ?_)
    rw [← Finset.sum_mul]
    calc 12 * L ^ 2 * (Real.log d + 1) ^ 2 * ((∑ i, |c i| * (shapeWeight d γ (σ i) * f i) *
          (d : ℝ) ^ (-(1 / 2 : ℝ))) * Kf)
        ≤ 12 * L ^ 2 * (Real.log d + 1) ^ 2 *
          ((S * (C * (Real.log d + 1) ^ p * (d : ℝ) ^ (-1 : ℝ))) * Kf) := by gcongr
      _ = S * (Q * C * (Real.log d + 1) ^ (p + 2) * (d : ℝ) ^ (-1 : ℝ)) := by rw [hQ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbump _ (Real.rpow_nonneg hx0.le _)) hS.le
  have hg1 : ∀ i, 0 ≤ |c i| * (shapeWeight d γ (σ i) * f i) *
      ((d : ℝ) ^ ((s i : ℝ) / 2) * (d : ℝ) ^ (-(1 / 2 : ℝ))) * Kf := fun i =>
    mul_nonneg (mul_nonneg (hw0 i) (mul_nonneg (Real.rpow_nonneg hx0.le _)
      (Real.rpow_nonneg hx0.le _))) hKf0
  have hsum1 : ∑ i, |c i| * (shapeWeight d γ (σ i) * f i) *
      ((d : ℝ) ^ ((s i : ℝ) / 2) * (d : ℝ) ^ (-(1 / 2 : ℝ))) * Kf ≤
        S * (C * (Real.log d + 1) ^ p * ((d : ℝ) ^ (-1 : ℝ) * (d : ℝ) ^ (-1 : ℝ))) * Kf := by
    have h32 : (d : ℝ) ^ (-(3 / 2) : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) =
        (d : ℝ) ^ (-1 : ℝ) * (d : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      norm_num
    calc _ = (∑ i, |c i| * (shapeWeight d γ (σ i) * f i) * (d : ℝ) ^ ((s i : ℝ) / 2)) *
          ((d : ℝ) ^ (-(1 / 2 : ℝ)) * Kf) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ S * (C * (Real.log d + 1) ^ p * (d : ℝ) ^ (-(3 / 2) : ℝ)) *
          ((d : ℝ) ^ (-(1 / 2 : ℝ)) * Kf) :=
          mul_le_mul_of_nonneg_right hM1 (mul_nonneg (Real.rpow_nonneg hx0.le _) hKf0)
      _ = _ := by rw [← h32]; ring
  have hJ1 : ∑ t : {t : Term σ // IsolatedTerm σ d m t},
      |c t.1.1| * (shapeWeight d γ (σ t.1.1) * f t.1.1) *
        ((d : ℝ) ^ ((s t.1.1 : ℝ) / 2) * (d : ℝ) ^ (-(1 / 2 : ℝ))) * Kf ≤
      S * (Q * C * (Real.log d + 1) ^ (p + 2) * ((d : ℝ) ^ (-1 : ℝ) * (d : ℝ) ^ (-1 : ℝ))) := by
    refine (sum_subtype_term_le σ _ _ hg1).trans ((hsum_count _ hg1).trans ?_)
    calc _ ≤ 12 * L ^ 2 * (Real.log d + 1) ^ 2 *
          (S * (C * (Real.log d + 1) ^ p * ((d : ℝ) ^ (-1 : ℝ) * (d : ℝ) ^ (-1 : ℝ))) * Kf) := by
          gcongr
      _ = _ := by rw [hQ]; ring
  have hdd : 0 ≤ (d : ℝ) ^ (-1 : ℝ) * (d : ℝ) ^ (-1 : ℝ) := by positivity
  have hmass1 : ∑ t : {t : Term σ // IsolatedTerm σ d m t},
      |c t.1.1| * (shapeWeight d γ (σ t.1.1) * f t.1.1) *
        ((d : ℝ) ^ ((s t.1.1 : ℝ) / 2) * (d : ℝ) ^ (-(1 / 2 : ℝ))) * Kf ≤
      S / d * (2 * L * Q * C * (Real.log d + 1) ^ (p + 3) * (d : ℝ) ^ (-1 : ℝ)) := by
    refine hJ1.trans ((mul_le_mul_of_nonneg_left (hbump _ hdd) hS.le).trans_eq ?_)
    rw [Real.rpow_neg_one]
    ring
  have hmass2 : ∑ q : Σ t : {t : Term σ // IsolatedTerm σ d m t},
      Fin (Finset.univ.erase (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2).left).card,
      |c q.1.1.1| * (shapeWeight d γ (σ q.1.1.1) * f q.1.1.1) *
        ((d : ℝ) ^ ((s q.1.1.1 : ℝ) / 2) * (d : ℝ) ^ (-(1 / 2 : ℝ))) * Kf ≤
      S * (2 * L * Q * C * (Real.log d + 1) ^ (p + 3) * (d : ℝ) ^ (-1 : ℝ)) := by
    rw [Fintype.sum_sigma]
    have hd1' : (d : ℝ) ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
    have hd0' : 0 ≤ (d : ℝ) ^ (-1 : ℝ) := Real.rpow_nonneg hx0.le _
    calc _ = ∑ t : {t : Term σ // IsolatedTerm σ d m t},
          ((Finset.univ.erase (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2).left).card : ℝ) *
            (|c t.1.1| * (shapeWeight d γ (σ t.1.1) * f t.1.1) *
              ((d : ℝ) ^ ((s t.1.1 : ℝ) / 2) * (d : ℝ) ^ (-(1 / 2 : ℝ))) * Kf) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ t : {t : Term σ // IsolatedTerm σ d m t}, 2 * L * (Real.log d + 1) *
            (|c t.1.1| * (shapeWeight d γ (σ t.1.1) * f t.1.1) *
              ((d : ℝ) ^ ((s t.1.1 : ℝ) / 2) * (d : ℝ) ^ (-(1 / 2 : ℝ))) * Kf) :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hcard t) (hg1 _)
      _ = 2 * L * (Real.log d + 1) * ∑ t : {t : Term σ // IsolatedTerm σ d m t},
            |c t.1.1| * (shapeWeight d γ (σ t.1.1) * f t.1.1) *
              ((d : ℝ) ^ ((s t.1.1 : ℝ) / 2) * (d : ℝ) ^ (-(1 / 2 : ℝ))) * Kf := by
          rw [Finset.mul_sum]
      _ ≤ 2 * L * (Real.log d + 1) * (S * (Q * C * (Real.log d + 1) ^ (p + 2) *
            ((d : ℝ) ^ (-1 : ℝ) * (d : ℝ) ^ (-1 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hJ1 (by positivity)
      _ = S * (2 * L * Q * C * (Real.log d + 1) ^ (p + 3) * (d : ℝ) ^ (-1 : ℝ)) *
            (d : ℝ) ^ (-1 : ℝ) := by ring
      _ ≤ S * (2 * L * Q * C * (Real.log d + 1) ^ (p + 3) * (d : ℝ) ^ (-1 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hd1' (by positivity)
      _ = _ := mul_one _
  -- the three events
  have hE₀ := hE m γ hcal hγ hγ1 (J := {t : Term σ // ¬IsolatedTerm σ d m t})
    (fun t => d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2)
    (fun t => d0Traversal (σ t.1.1) (T t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2)
    (fun t => d0Weights (W t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2 (hD t.1))
    (fun t => c t.1.1 * d0Coeff (σ t.1.1) d m t.1.2.1 t.1.2.2.1 t.1.2.2.2) S hS
    (fun v => combination_isSymm_of_left_eq_right _ (fun t => d0Shape_left_eq_right _ _ _ _) _ v)
    (fun t ht => by
      apply admissible_d0Shape
      by_contra hno
      push Not at hno
      exact t.2 ⟨right_ne_zero_of_mul ht, hno⟩)
    (fun t => hD t.1) (fun t => hidxT t.1) (fun t => hsizeT t.1) (fun t => hrootsT t.1)
    (mass_le_of_summand_le _ _ _ _ _ (fun t => by
      rw [hKf]
      exact abs_mul_mul_le (shapeWeight_nonneg d hγ0.le _) (Nat.cast_nonneg _) (hterm t.1)
        (hfac0 t.1)) hmass0)
  have hE₁ := hE m γ hcal hγ hγ1 (J := {t : Term σ // IsolatedTerm σ d m t})
    (fun t => withoutLeft (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2) ⟨0, hpos t⟩)
    (fun t => withoutLeftTraversal
      (d0Traversal (σ t.1.1) (T t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2) ⟨0, hpos t⟩)
    (fun t => withoutLeftWeights
      (d0Weights (W t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2 (hD t.1)) ⟨0, hpos t⟩)
    (fun t => c t.1.1 * d0Coeff (σ t.1.1) d m t.1.2.1 t.1.2.2.1 t.1.2.2.2) (S / d)
    (div_pos hS hx0)
    (fun v => combination_isSymm_of_left_eq_right _ (fun _ => rfl) _ v)
    (fun t _ => hadmW t _) (fun t => withoutLeft_activeDegree_le (hD t.1) _)
    (fun t => withoutLeft_index_le (hidxT t.1) _) (fun t => hsizeW t _)
    (fun t => (withoutLeftTraversal_roots_card_le (hisoS t)).trans (hrootsT t.1))
    (mass_le_of_summand_le _ _ _ _ _ (fun t => by
      rw [hKf]
      exact abs_mul_mul_le (shapeWeight_nonneg d hγ0.le _) (Nat.cast_nonneg _) (htermW t _)
        (hfacW t _)) hmass1)
  have hE₂ := hE m γ hcal hγ hγ1
    (J := Σ t : {t : Term σ // IsolatedTerm σ d m t},
      Fin (Finset.univ.erase (d0Shape (σ t.1.1) t.1.2.1 t.1.2.2.1 t.1.2.2.2).left).card)
    (fun q => withoutLeft (d0Shape (σ q.1.1.1) q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2) q.2)
    (fun q => withoutLeftTraversal
      (d0Traversal (σ q.1.1.1) (T q.1.1.1) q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2) q.2)
    (fun q => withoutLeftWeights
      (d0Weights (W q.1.1.1) q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 (hD q.1.1)) q.2)
    (fun q => c q.1.1.1 * d0Coeff (σ q.1.1.1) d m q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2) S hS
    (fun v => combination_isSymm_of_left_eq_right _ (fun _ => rfl) _ v)
    (fun q _ => hadmW q.1 q.2) (fun q => withoutLeft_activeDegree_le (hD q.1.1) q.2)
    (fun q => withoutLeft_index_le (hidxT q.1.1) q.2) (fun q => hsizeW q.1 q.2)
    (fun q => (withoutLeftTraversal_roots_card_le (hisoS q.1)).trans (hrootsT q.1.1))
    (mass_le_of_summand_le _ _ _ _ _ (fun q => by
      rw [hKf]
      exact abs_mul_mul_le (shapeWeight_nonneg d hγ0.le _) (Nat.cast_nonneg _)
        (htermW q.1 q.2) (hfacW q.1 q.2)) hmass2)
  -- the union bound
  have hrad : S * (d : ℝ) ^ (-(15 / 32 : ℝ)) + (d : ℝ) * (S / d * (d : ℝ) ^ (-(15 / 32 : ℝ))) +
      S * (d : ℝ) ^ (-(15 / 32 : ℝ)) = 3 * S * (d : ℝ) ^ (-(15 / 32) : ℝ) := by
    field_simp
    ring
  have hU := (measure_union_le (μ := gaussianSample d m) _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hE₀ hE₁)) hE₂)
  refine (measure_mono ?_).trans (hU.trans ?_)
  · intro v hv
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra hno
    simp only [not_or, not_not] at hno
    obtain ⟨⟨h₀, h₁⟩, h₂⟩ := hno
    apply hv
    rw [← frobInner_diagonal_self, diagonal_eq_redesignated σ c (fun t => ⟨0, hpos t⟩) v]
    have h := frobInner_add_trace_smul_sub_le _ _ _ h₀ h₁ h₂ (by positivity) (by positivity)
      (by positivity)
    rw [hrad] at h
    convert h using 2 <;> abel
  · have h5 : 0 ≤ (d : ℝ) ^ (-5 : ℝ) := Real.rpow_nonneg hx0.le _
    rw [← ENNReal.ofReal_add h5 h5, ← ENNReal.ofReal_add (by positivity) h5]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ## The `𝒟₀` event for two families -/

/-- (Hncl) on an admissible shape needs two squares. -/
private theorem two_le_squares_of_noCommonLeaf {ρ : BipartiteShape}
    (hρ : GeometricWord.Admissible ρ)
    (hncl : ∀ u : Fin ρ.squares, (∃ u', u' ≠ u ∧ ρ.index u' ρ.left ≠ 0) ∨
      (∃ u', u' ≠ u ∧ ρ.index u' ρ.right ≠ 0)) : 2 ≤ ρ.squares := by
  obtain ⟨u, -⟩ := hρ.circle_active ρ.left
  have hne : ∃ u' : Fin ρ.squares, u' ≠ u := by
    rcases hncl u with ⟨u', hu', -⟩ | ⟨u', hu', -⟩ <;> exact ⟨u', hu'⟩
  obtain ⟨u', hu'⟩ := hne
  have h1 := u.isLt
  have h2 := u'.isLt
  have h3 : u'.val ≠ u.val := fun h => hu' (Fin.ext h)
  omega

/-- **The `𝒟₀` event for two families** (H\* with mass `d^{-1/2}`, Hncl with mass `d^{-1}`).
Fix `Δ, I, r, p` and `A, B, C, F`. Eventually in `d`, for all `m, γ` with `m/d² = γ/2` and
`1/4 ≤ γ ≤ 3/4`, every `S > 0` and all finite families `σ`, `ρ` of admissible shapes with distinct
boundary circles, active degrees `≤ Δ`, indices `≤ I` and at most `A log d + B` vertices, with
coefficients `c_i`, `e_j`, traversals `T_i`, `U_j` with at most `r` roots and branch weights `W_i`,
`V_j` with factors `≤ F f_i`, `≤ F g_j`, where `f_i, g_j ≥ 0`: if `σ` satisfies (H\*) "no
zeroable row" (every square whose row vanishes off `{L, R, c'}` for some circle `c'` and is odd at
`L` and at `R` has row sum `≥ 6`) and has mass `Σ_i |c_i| w(σ_i) f_i ≤ S C (log d + 1)^p d^{-1/2}`,
and `ρ` satisfies (Hncl) "no square is the only neighbor of both boundary circles" (for every
square `u`, some square `u' ≠ u` has a nonzero entry at `L` or at `R`) and has mass
`Σ_j |e_j| w(ρ_j) g_j ≤ S C (log d + 1)^p d^{-1}`, with `w = shapeWeight d γ` and
`M(σ) = σ.matrix v`, then `z = H₂ᵀ L(Σ_i c_i M(σ_i) + Σ_j e_j M(ρ_j))` satisfies
`‖z‖₂ ≤ 3 S d^{-15/32}` outside probability `3 d^{-5}`. -/
theorem eventually_closure_frob_failure_le (Δ I r p : ℕ) (A B C F : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
        (σ : ι → BipartiteShape) (T : ∀ i, Traversal (σ i)) (W : ∀ i, BranchWeights (T i))
        (c f : ι → ℝ) (ρ : κ → BipartiteShape) (U : ∀ j, Traversal (ρ j))
        (V : ∀ j, BranchWeights (U j)) (e g : κ → ℝ) (S : ℝ), 0 < S →
        (∀ i, GeometricWord.Admissible (σ i)) → (∀ i, (σ i).left ≠ (σ i).right) →
        (∀ i (u : Fin (σ i).squares) (c' : Fin (σ i).circles),
          (∀ w, w ≠ (σ i).left → w ≠ (σ i).right → w ≠ c' → (σ i).index u w = 0) →
          Odd ((σ i).index u (σ i).left) → Odd ((σ i).index u (σ i).right) →
          6 ≤ ∑ w, (σ i).index u w) →
        (∀ j, GeometricWord.Admissible (ρ j)) → (∀ j, (ρ j).left ≠ (ρ j).right) →
        (∀ j (u : Fin (ρ j).squares), (∃ u', u' ≠ u ∧ (ρ j).index u' (ρ j).left ≠ 0) ∨
          (∃ u', u' ≠ u ∧ (ρ j).index u' (ρ j).right ≠ 0)) →
        (∀ i x, activeDegree (σ i) x ≤ Δ) → (∀ j x, activeDegree (ρ j) x ≤ Δ) →
        (∀ i s t, (σ i).index s t ≤ I) → (∀ j s t, (ρ j).index s t ≤ I) →
        (∀ i, (((σ i).squares + (σ i).circles : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ j, (((ρ j).squares + (ρ j).circles : ℕ) : ℝ) ≤ A * Real.log d + B) →
        (∀ i, ((W i).factor : ℝ) ≤ F * f i) → (∀ j, ((V j).factor : ℝ) ≤ F * g j) →
        (∀ i, (T i).roots.card ≤ r) → (∀ j, (U j).roots.card ≤ r) →
        (∀ i, 0 ≤ f i) → (∀ j, 0 ≤ g j) →
        ∑ i, |c i| * (shapeWeight d γ (σ i) * f i) ≤
          S * (C * (Real.log d + 1) ^ p * (d : ℝ) ^ (-(1 / 2 : ℝ))) →
        ∑ j, |e j| * (shapeWeight d γ (ρ j) * g j) ≤
          S * (C * (Real.log d + 1) ^ p * (d : ℝ) ^ (-1 : ℝ)) →
        gaussianSample d m {v | ¬(((CompressedLiftGram.centeredSquareCoordinates v)ᵀ *ᵥ
            constraintMap v (∑ i, c i • (σ i).matrix v + ∑ j, e j • (ρ j).matrix v)) ⬝ᵥ
          ((CompressedLiftGram.centeredSquareCoordinates v)ᵀ *ᵥ
            constraintMap v (∑ i, c i • (σ i).matrix v + ∑ j, e j • (ρ j).matrix v)) ≤
            (3 * S * (d : ℝ) ^ (-(15 / 32) : ℝ)) ^ 2)} ≤
          ENNReal.ofReal (3 * (d : ℝ) ^ (-5 : ℝ)) := by
  filter_upwards [eventually_closure_core Δ I r p A B (2 * C) (max F 0) (le_max_right F 0),
    Filter.eventually_ge_atTop 1] with d hcore hd1
  intro m γ hcal hγ hγ1 ι κ _ _ σ T W c f ρ U V e g S hS hσ hσLR hrow hρ hρLR hncl hσdeg hρdeg
    hσidx hρidx hσsize hρsize hσfac hρfac hσroots hρroots hf hg hσmass hρmass
  have hx1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hx0 : (0 : ℝ) < d := by linarith
  have hγ0 : 0 < γ := by linarith
  have hC : 0 ≤ C := by
    have h0 : 0 ≤ ∑ i, |c i| * (shapeWeight d γ (σ i) * f i) :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (abs_nonneg _) (mul_nonneg (shapeWeight_nonneg d hγ0.le _) (hf i))
    have h2 : 0 < (Real.log d + 1) ^ p * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have : 0 ≤ Real.log d := Real.log_nonneg hx1
      positivity
    by_contra hneg
    push Not at hneg
    have h3 : C * (Real.log d + 1) ^ p * (d : ℝ) ^ (-(1 / 2 : ℝ)) < 0 := by
      rw [mul_assoc]; exact mul_neg_of_neg_of_pos hneg h2
    linarith [mul_neg_of_pos_of_neg hS h3]
  have hlog0 : 0 ≤ Real.log d := Real.log_nonneg hx1
  have hX : 0 ≤ S * (C * (Real.log d + 1) ^ p) := by positivity
  have hd12 : 0 ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx0.le _
  have hd1' : 0 ≤ (d : ℝ) ^ (-1 : ℝ) := Real.rpow_nonneg hx0.le _
  have key := hcore m γ hcal hγ hγ1 (ι := ι ⊕ κ) (Sum.elim σ ρ)
    (fun k => match k with | .inl i => T i | .inr j => U j)
    (fun k => match k with | .inl i => W i | .inr j => V j)
    (Sum.elim c e) (Sum.elim f g) (Sum.elim (fun _ => -2) (fun _ => -1)) S hS
    (by rintro (i | j); exacts [hσLR i, hρLR j])
    (by
      rintro (i | j) π β b hc
      · have h := d0EffTwice_le_of_noZeroableRow (σ i) (hσ i) (hσLR i) (hrow i) π β b hc
        show d0EffTwice (σ i) π β b ≤ twiceExponent (σ i) - 1
        split_ifs at h <;> omega
      · exact d0EffTwice_le_of_noCommonLeaf (ρ j) (hρ j) (hρLR j) (hncl j) π β b hc)
    (by
      rintro (i | j) π β b hc hiso
      · have hold := d0_old_of_isolated (σ i) (hσ i) π β b hc hiso
        have h := d0EffTwice_le_of_noZeroableRow (σ i) (hσ i) (hσLR i) (hrow i) π β b hc
        refine ⟨?_, d0Raw_exists_index_ne_zero (σ i) (hσ i) π β b (Or.inl
          (d0RemovedSquares_eq_zero_of_noZeroableRow (σ i) (hσ i) (hσLR i) (hrow i) π β b hc))⟩
        rw [ite_eq_right hold.2] at h
        show d0EffTwice (σ i) π β b ≤ twiceExponent (σ i) + (-2 : ℤ)
        linarith
      · have h := d0EffTwice_le_of_noCommonLeaf (ρ j) (hρ j) (hρLR j) (hncl j) π β b hc
        refine ⟨?_, d0Raw_exists_index_ne_zero (ρ j) (hρ j) π β b
          (Or.inr (two_le_squares_of_noCommonLeaf (hρ j) (hncl j)))⟩
        show d0EffTwice (ρ j) π β b ≤ twiceExponent (ρ j) + (-1 : ℤ)
        linarith)
    (by rintro (i | j); exacts [hσdeg i, hρdeg j])
    (by rintro (i | j); exacts [hσidx i, hρidx j])
    (by rintro (i | j); exacts [hσsize i, hρsize j])
    (by
      rintro (i | j)
      exacts [(hσfac i).trans (mul_le_mul_of_nonneg_right (le_max_left F 0) (hf i)),
        (hρfac j).trans (mul_le_mul_of_nonneg_right (le_max_left F 0) (hg j))])
    (by rintro (i | j); exacts [hσroots i, hρroots j])
    (by rintro (i | j); exacts [hf i, hg j])
    (by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have e1 : (d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) = (d : ℝ) ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hx0]; norm_num
      have e2 : (d : ℝ) ^ (-1 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (d : ℝ) ^ (-1 : ℝ) :=
        mul_le_of_le_one_right hd1' (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num))
      calc _ ≤ S * (C * (Real.log d + 1) ^ p * (d : ℝ) ^ (-(1 / 2 : ℝ))) *
              (d : ℝ) ^ (-(1 / 2 : ℝ)) +
            S * (C * (Real.log d + 1) ^ p * (d : ℝ) ^ (-1 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_right hσmass hd12)
              (mul_le_mul_of_nonneg_right hρmass hd12)
        _ = S * (C * (Real.log d + 1) ^ p) *
              ((d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ))) +
            S * (C * (Real.log d + 1) ^ p) *
              ((d : ℝ) ^ (-1 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ S * (C * (Real.log d + 1) ^ p) * (d : ℝ) ^ (-1 : ℝ) +
            S * (C * (Real.log d + 1) ^ p) * (d : ℝ) ^ (-1 : ℝ) := by
            rw [e1]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left e2 hX)
        _ = _ := by ring)
    (by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have e3 : ((-2 : ℤ) : ℝ) / 2 = -1 := by norm_num
      have e4 : ((-1 : ℤ) : ℝ) / 2 = -(1 / 2) := by norm_num
      rw [e3, e4, ← Finset.sum_mul, ← Finset.sum_mul]
      have e5 : (d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-1 : ℝ) = (d : ℝ) ^ (-(3 / 2) : ℝ) := by
        rw [← Real.rpow_add hx0]; norm_num
      calc _ ≤ S * (C * (Real.log d + 1) ^ p * (d : ℝ) ^ (-(1 / 2 : ℝ))) * (d : ℝ) ^ (-1 : ℝ) +
            S * (C * (Real.log d + 1) ^ p * (d : ℝ) ^ (-1 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_right hσmass hd1')
              (mul_le_mul_of_nonneg_right hρmass hd12)
        _ = S * (2 * C * (Real.log d + 1) ^ p *
              ((d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-1 : ℝ))) := by ring
        _ = _ := by rw [e5])
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using key

/-! ## `𝒟₀` on the wrapped created family -/

section CreatedFamily

open ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport JacobiKernel

/-- `L(framedWrap v τ k) = L(M(stem k τ))`: the `k = 0` term `½(M(τ) + M(τ)ᵀ)` has the constraint
image of `M(τ)`, since `L(Xᵀ) = L(X)`. -/
theorem constraintMap_framedWrap (v : Fin m → Fin d → ℝ) (τ : FramedShape) (k : ℕ) :
    constraintMap v (framedWrap v τ k) =
      constraintMap v ((FramedShape.stem k τ).toShape.matrix v) := by
  rcases k with _ | k
  · show constraintMap v ((1 / 2 : ℝ) • (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ)) =
      constraintMap v (τ.toShape.matrix v)
    rw [map_smul, map_add, HorizontalMPEvolution.constraintMap_transpose_eq]
    ext a
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  · rfl

/-- **`𝒟₀` on the wrapped created family.** Fix `κ`. Eventually in `d`, for all `m, γ` with
`m/d² = γ/2` and `1/4 ≤ γ ≤ 3/4`, every source combination `H` with `HorizontalBudget H Dv A` and
`Dv ≤ log d`, and all `T, K ≤ κ log d`, the wrapped signed created family
`W_K(𝒦) = Σ_{k ≤ K} (k + 1)(−1)^k 𝒦_k`,
`𝒦 = familyWrap v (signedCreatedFrame H T) (signedCreatedCoefficient H T d m)`, satisfies
`‖H₂ᵀ L W_K(𝒦)‖₂ ≤ 3 A 16^{Dv} (Dv + T + 3)³ d^{-15/32}` outside probability `3 d^{-5}`. -/
theorem eventually_signedCreated_insertion_frob_failure_le (κ : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ (H : FramedCombination) (Dv : ℕ) (A : ℝ), HorizontalBudget H Dv A →
      (Dv : ℝ) ≤ Real.log d → ∀ T K : ℕ, (T : ℝ) ≤ κ * Real.log d →
      (K : ℝ) ≤ κ * Real.log d →
        gaussianSample d m {v | ¬(((CompressedLiftGram.centeredSquareCoordinates v)ᵀ *ᵥ
            constraintMap v (weightedSeries (familyWrap v (signedCreatedFrame H T)
              (signedCreatedCoefficient H T d m)) K)) ⬝ᵥ
          ((CompressedLiftGram.centeredSquareCoordinates v)ᵀ *ᵥ
            constraintMap v (weightedSeries (familyWrap v (signedCreatedFrame H T)
              (signedCreatedCoefficient H T d m)) K)) ≤
            (3 * (A * 16 ^ Dv * ((Dv : ℝ) + T + 3) ^ 3) * (d : ℝ) ^ (-(15 / 32) : ℝ)) ^ 2)} ≤
          ENNReal.ofReal (3 * (d : ℝ) ^ (-5 : ℝ)) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = createdMassConstant * (|κ| + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = ((12 ^ 7 * Nat.factorial 8 ^ 5 : ℕ) : ℝ) *
      (((max (8 + 1) 4).factorial : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  filter_upwards [eventually_closure_frob_failure_le (max (8 + 1) 4) (max 6 1) 9 2 (1 + 6 * κ) 3
      M F, Filter.eventually_ge_atTop 1] with d hev hd1
  intro m γ hcal hγ hγ1 H Dv A hH hDv T K hT hK
  have hA : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hH.2.2
  have hx1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hx0 : (0 : ℝ) < d := by linarith
  have hlog0 : 0 ≤ Real.log d := Real.log_nonneg hx1
  have hγ0 : 0 < γ := by linarith
  have hm : (m : ℝ) = γ / 2 * (d : ℝ) ^ 2 := (div_eq_iff (ne_of_gt (pow_pos hx0 2))).mp hcal
  by_cases hAz : A = 0
  · have hHz : H = 0 := VerticalLongFiniteCoefficients.eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hH.2.2)
    subst hHz
    refine le_trans (measure_mono (t := ∅) ?_) (by simp)
    intro v hv
    apply hv
    have h0 : familyWrap v (signedCreatedFrame 0 T) (signedCreatedCoefficient 0 T d m) =
        fun _ => 0 := by
      funext k
      simp [familyWrap, signedCreatedCoefficient]
    rw [h0]
    simp [weightedSeries]
    positivity
  have hA0 : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  set S : ℝ := A * 16 ^ Dv * ((Dv : ℝ) + T + 3) ^ 3 with hSdef
  have hS : 0 < S := by positivity
  have hgr := horizontalSpace_support hH.1
  have hmeta := signedCreatedFrame_metadata H hgr T Dv hH.2.1
  -- the index sets: the (H*) family and the double hits at `k = 0`
  let P : Fin (K + 1) × SignedCreatedIndex H T → Prop := fun x =>
    x.1.val ≠ 0 ∨ x.2.2.2.val.2.1 = none
  -- the coefficient of `M(stem k τ_p)` in `W_K(𝒦)`
  have hcoef : ∀ x : Fin (K + 1) × SignedCreatedIndex H T,
      |((x.1.val : ℝ) + 1) * (-1 : ℝ) ^ x.1.val * signedCreatedCoefficient H T d m x.2| =
        ((x.1.val : ℝ) + 1) * |signedCreatedCoefficient H T d m x.2| := by
    intro x
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_nonneg (by positivity)]
  have hsw : ∀ (k : ℕ) (τ : FramedShape),
      shapeWeight d γ (FramedShape.stem k τ).toShape ≤ shapeWeight d γ τ.toShape := by
    intro k τ
    rw [FramedShape.shapeWeight_stem d k hγ0 τ]
    have hg1 : γ ^ ((k : ℝ) / 2) ≤ 1 := Real.rpow_le_one hγ0.le (by linarith) (by positivity)
    have hw := shapeWeight_nonneg d hγ0.le τ.toShape
    calc γ ^ ((k : ℝ) / 2) * shapeWeight d γ τ.toShape ≤ 1 * shapeWeight d γ τ.toShape :=
          mul_le_mul_of_nonneg_right hg1 hw
      _ = _ := one_mul _
  have hf0 : ∀ p : SignedCreatedIndex H T, 0 ≤ signedCreatedFactor H T p := fun p => by
    unfold signedCreatedFactor; positivity
  have hG0 : ∀ p : SignedCreatedIndex H T, 0 ≤ |signedCreatedCoefficient H T d m p| *
      (shapeWeight d γ (signedCreatedFrame H T p).toShape * signedCreatedFactor H T p) :=
    fun p => mul_nonneg (abs_nonneg _) (mul_nonneg (shapeWeight_nonneg d hγ0.le _) (hf0 p))
  have hsz : ∀ x : Fin (K + 1) × SignedCreatedIndex H T,
      (((FramedShape.stem x.1.val (signedCreatedFrame H T x.2)).toShape.squares +
        (FramedShape.stem x.1.val (signedCreatedFrame H T x.2)).toShape.circles : ℕ) : ℝ) ≤
          (1 + 6 * κ) * Real.log d + 3 := by
    intro x
    rw [← BipartiteShape.vertexCount, FramedShape.stem_vertexCount, BipartiteShape.vertexCount]
    have h1 := (hmeta x.2).2.2.2
    have h2 : x.1.val ≤ K := Nat.lt_succ_iff.mp x.1.isLt
    have h3 : (((signedCreatedFrame H T x.2).toShape.squares +
        (signedCreatedFrame H T x.2).toShape.circles : ℕ) : ℝ) ≤ (Dv : ℝ) + 3 * T + 3 := by
      exact_mod_cast h1
    have h4 : (x.1.val : ℝ) ≤ K := by exact_mod_cast h2
    push_cast at h3 ⊢
    linarith
  have hfac : ∀ x : Fin (K + 1) × SignedCreatedIndex H T,
      (((signedCreatedWeights H hgr T x.2).stem (hmeta x.2).2.1 x.1.val).factor : ℝ) ≤
        F * signedCreatedFactor H T x.2 := by
    intro x
    have h1 : (((signedCreatedWeights H hgr T x.2).stem (hmeta x.2).2.1 x.1.val).factor : ℝ) ≤
        ((signedCreatedWeights H hgr T x.2).factor : ℝ) *
          (((max (8 + 1) 4).factorial : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast BranchWeights.factor_stem_le (signedCreatedWeights H hgr T x.2)
        (hmeta x.2).2.1 x.1.val
    have h2 := signedCreatedWeights_factor_le H hgr T x.2
    rw [hF]
    unfold signedCreatedFactor
    calc _ ≤ _ := h1
      _ ≤ ((12 ^ 7 * Nat.factorial 8 ^ 5 : ℕ) : ℝ) * (12 : ℝ) ^ x.2.2.1.val.toShape.vertexCount *
          (((max (8 + 1) 4).factorial : ℕ) : ℝ) ^ 2 :=
          by
            have hp : (0 : ℝ) ≤ (((max (8 + 1) 4).factorial : ℕ) : ℝ) ^ 2 := by positivity
            exact mul_le_mul_of_nonneg_right h2 hp
      _ = _ := by ring
  -- the masses
  have hK1 : ((K : ℝ) + 1) * ((K : ℝ) + 1) ≤ (|κ| + 1) ^ 2 * (Real.log d + 1) ^ 2 := by
    have h1 : (K : ℝ) + 1 ≤ (|κ| + 1) * (Real.log d + 1) := by
      have h2 : κ * Real.log d ≤ |κ| * Real.log d :=
        mul_le_mul_of_nonneg_right (le_abs_self κ) hlog0
      nlinarith [abs_nonneg κ]
    have h0 : 0 ≤ (K : ℝ) + 1 := by positivity
    calc ((K : ℝ) + 1) * ((K : ℝ) + 1) ≤ ((|κ| + 1) * (Real.log d + 1)) *
          ((|κ| + 1) * (Real.log d + 1)) := mul_le_mul h1 h1 h0 (h0.trans h1)
      _ = _ := by ring
  have hmass := signedCreated_mass_le H Dv T A hH hA hx1 hm hγ0 (by linarith)
  have hdouble := signedDouble_mass_le H Dv T A hH hx1 hm hγ0 (by linarith)
  have hσmass : ∑ x : {x // P x},
      |((x.1.1.val : ℝ) + 1) * (-1 : ℝ) ^ x.1.1.val * signedCreatedCoefficient H T d m x.1.2| *
        (shapeWeight d γ (FramedShape.stem x.1.1.val (signedCreatedFrame H T x.1.2)).toShape *
          signedCreatedFactor H T x.1.2) ≤
        S * (M * (Real.log d + 1) ^ 2 * (d : ℝ) ^ (-(1 / 2 : ℝ))) := by
    have hall : ∀ x : Fin (K + 1) × SignedCreatedIndex H T,
        0 ≤ |((x.1.val : ℝ) + 1) * (-1 : ℝ) ^ x.1.val * signedCreatedCoefficient H T d m x.2| *
          (shapeWeight d γ (FramedShape.stem x.1.val (signedCreatedFrame H T x.2)).toShape *
            signedCreatedFactor H T x.2) := fun x =>
      mul_nonneg (abs_nonneg _) (mul_nonneg (shapeWeight_nonneg d hγ0.le _) (hf0 _))
    calc _ ≤ ∑ x : Fin (K + 1) × SignedCreatedIndex H T,
          |((x.1.val : ℝ) + 1) * (-1 : ℝ) ^ x.1.val * signedCreatedCoefficient H T d m x.2| *
            (shapeWeight d γ (FramedShape.stem x.1.val (signedCreatedFrame H T x.2)).toShape *
              signedCreatedFactor H T x.2) := by
          rw [← Fintype.sum_subtype_add_sum_subtype P]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hall _)
      _ ≤ ∑ x : Fin (K + 1) × SignedCreatedIndex H T, ((K : ℝ) + 1) *
          (|signedCreatedCoefficient H T d m x.2| *
            (shapeWeight d γ (signedCreatedFrame H T x.2).toShape *
              signedCreatedFactor H T x.2)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [hcoef]
          have h2 : (x.1.val : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp x.1.isLt
          have h3 := hsw x.1.val (signedCreatedFrame H T x.2)
          have h4 := hf0 x.2
          have h5 : 0 ≤ (x.1.val : ℝ) + 1 := by positivity
          have h6 : 0 ≤ shapeWeight d γ (signedCreatedFrame H T x.2).toShape *
              signedCreatedFactor H T x.2 := mul_nonneg (shapeWeight_nonneg d hγ0.le _) h4
          calc ((x.1.val : ℝ) + 1) * |signedCreatedCoefficient H T d m x.2| *
                (shapeWeight d γ (FramedShape.stem x.1.val (signedCreatedFrame H T x.2)).toShape *
                  signedCreatedFactor H T x.2)
              ≤ ((x.1.val : ℝ) + 1) * |signedCreatedCoefficient H T d m x.2| *
                (shapeWeight d γ (signedCreatedFrame H T x.2).toShape *
                  signedCreatedFactor H T x.2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 h4)
                  (mul_nonneg h5 (abs_nonneg _))
            _ ≤ ((K : ℝ) + 1) * |signedCreatedCoefficient H T d m x.2| *
                (shapeWeight d γ (signedCreatedFrame H T x.2).toShape *
                  signedCreatedFactor H T x.2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
                  (abs_nonneg _)) h6
            _ = _ := by ring
      _ = ((K : ℝ) + 1) * ((K : ℝ) + 1) * ∑ p : SignedCreatedIndex H T,
          |signedCreatedCoefficient H T d m p| *
            (shapeWeight d γ (signedCreatedFrame H T p).toShape * signedCreatedFactor H T p) := by
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
          push_cast
          ring
      _ ≤ ((K : ℝ) + 1) * ((K : ℝ) + 1) *
          (S * (createdMassConstant * (d : ℝ) ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hmass (by positivity)
      _ ≤ (|κ| + 1) ^ 2 * (Real.log d + 1) ^ 2 *
          (S * (createdMassConstant * (d : ℝ) ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_right hK1 (by unfold createdMassConstant; positivity)
      _ = _ := by rw [hM]; ring
  have hρmass : ∑ x : {x // ¬P x},
      |((x.1.1.val : ℝ) + 1) * (-1 : ℝ) ^ x.1.1.val * signedCreatedCoefficient H T d m x.1.2| *
        (shapeWeight d γ (FramedShape.stem x.1.1.val (signedCreatedFrame H T x.1.2)).toShape *
          signedCreatedFactor H T x.1.2) ≤
        S * (M * (Real.log d + 1) ^ 2 * (d : ℝ) ^ (-1 : ℝ)) := by
    have hzero : ∀ x : {x // ¬P x}, x.1.1.val = 0 ∧ x.1.2.2.2.val.2.1 ≠ none := fun x => by
      have h := x.2
      simp only [P, not_or, not_not] at h
      exact h
    have hinj : ∀ x ∈ (Finset.univ : Finset {x // ¬P x}), ∀ y ∈ (Finset.univ : Finset {x // ¬P x}),
        x.1.2 = y.1.2 → x = y := by
      intro x _ y _ hxy
      exact Subtype.ext (Prod.ext (Fin.ext ((hzero x).1.trans (hzero y).1.symm)) hxy)
    obtain ⟨Hf, hHf⟩ : ∃ Hf : SignedCreatedIndex H T → ℝ, Hf = fun p =>
        if p.2.2.val.2.1 = none then 0 else |signedCreatedCoefficient H T d m p| *
          (shapeWeight d γ (signedCreatedFrame H T p).toShape * signedCreatedFactor H T p) :=
      ⟨_, rfl⟩
    have hG : ∀ x : {x // ¬P x},
        |((x.1.1.val : ℝ) + 1) * (-1 : ℝ) ^ x.1.1.val * signedCreatedCoefficient H T d m x.1.2| *
          (shapeWeight d γ (FramedShape.stem x.1.1.val (signedCreatedFrame H T x.1.2)).toShape *
            signedCreatedFactor H T x.1.2) = Hf x.1.2 := by
      intro x
      rw [hHf]
      dsimp only
      rw [(hzero x).1, ite_eq_right (hzero x).2]
      simp [FramedShape.stem]
    have hHnn : ∀ p : SignedCreatedIndex H T, 0 ≤ Hf p := fun p => by
      rw [hHf]
      dsimp only
      split_ifs
      exacts [le_rfl, hG0 p]
    have hdouble' : ∑ p : SignedCreatedIndex H T, Hf p ≤
        S * (createdMassConstant * (d : ℝ) ^ (-(1 : ℝ))) := by
      rw [hHf]
      exact hdouble
    calc _ = ∑ x : {x // ¬P x}, Hf x.1.2 := Finset.sum_congr rfl fun x _ => hG x
      _ = ∑ p ∈ Finset.univ.image (fun x : {x // ¬P x} => x.1.2), Hf p :=
          (Finset.sum_image (f := Hf) (g := fun x : {x // ¬P x} => x.1.2) hinj).symm
      _ ≤ ∑ p : SignedCreatedIndex H T, Hf p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => hHnn p
      _ ≤ S * (createdMassConstant * (d : ℝ) ^ (-(1 : ℝ))) := hdouble'
      _ ≤ S * (M * (Real.log d + 1) ^ 2 * (d : ℝ) ^ (-1 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hS.le
          have h2 : 1 ≤ (|κ| + 1) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg κ])
          have h3 : 1 ≤ (Real.log d + 1) ^ 2 := one_le_pow₀ (by linarith)
          have h1 : 1 ≤ (|κ| + 1) ^ 2 * (Real.log d + 1) ^ 2 :=
            one_le_mul_of_one_le_of_one_le h2 h3
          have h4 : 0 ≤ createdMassConstant * (d : ℝ) ^ (-1 : ℝ) := by
            unfold createdMassConstant; positivity
          rw [hM]
          calc createdMassConstant * (d : ℝ) ^ (-(1 : ℝ)) =
                createdMassConstant * (d : ℝ) ^ (-1 : ℝ) * 1 := by ring
            _ ≤ createdMassConstant * (d : ℝ) ^ (-1 : ℝ) *
                ((|κ| + 1) ^ 2 * (Real.log d + 1) ^ 2) := mul_le_mul_of_nonneg_left h1 h4
            _ = _ := by ring
  -- `L(W_K(𝒦))` as the constraint image of the two families
  have hsplit : ∀ v : Fin m → Fin d → ℝ,
      constraintMap v (weightedSeries (familyWrap v (signedCreatedFrame H T)
        (signedCreatedCoefficient H T d m)) K) =
      constraintMap v (∑ x : {x // P x},
          (((x.1.1.val : ℝ) + 1) * (-1 : ℝ) ^ x.1.1.val *
            signedCreatedCoefficient H T d m x.1.2) •
            (FramedShape.stem x.1.1.val (signedCreatedFrame H T x.1.2)).toShape.matrix v +
        ∑ x : {x // ¬P x},
          (((x.1.1.val : ℝ) + 1) * (-1 : ℝ) ^ x.1.1.val *
            signedCreatedCoefficient H T d m x.1.2) •
            (FramedShape.stem x.1.1.val (signedCreatedFrame H T x.1.2)).toShape.matrix v) := by
    intro v
    rw [Fintype.sum_subtype_add_sum_subtype P (fun x =>
      (((x.1.val : ℝ) + 1) * (-1 : ℝ) ^ x.1.val * signedCreatedCoefficient H T d m x.2) •
        (FramedShape.stem x.1.val (signedCreatedFrame H T x.2)).toShape.matrix v)]
    simp only [weightedSeries, familyWrap, map_sum, map_smul, constraintMap_framedWrap,
      Fintype.sum_prod_type, Finset.smul_sum, smul_smul]
    rw [Finset.sum_range]
  have key := hev m γ hcal hγ hγ1 (ι := {x // P x}) (κ := {x // ¬P x})
    (fun x => (FramedShape.stem x.1.1.val (signedCreatedFrame H T x.1.2)).toShape)
    (fun x => stemTraversal (signedCreatedFrame H T x.1.2)
      (signedCreatedTraversal H hgr T x.1.2) x.1.1.val)
    (fun x => (signedCreatedWeights H hgr T x.1.2).stem (hmeta x.1.2).2.1 x.1.1.val)
    (fun x => ((x.1.1.val : ℝ) + 1) * (-1 : ℝ) ^ x.1.1.val *
      signedCreatedCoefficient H T d m x.1.2)
    (fun x => signedCreatedFactor H T x.1.2)
    (fun x => (FramedShape.stem x.1.1.val (signedCreatedFrame H T x.1.2)).toShape)
    (fun x => stemTraversal (signedCreatedFrame H T x.1.2)
      (signedCreatedTraversal H hgr T x.1.2) x.1.1.val)
    (fun x => (signedCreatedWeights H hgr T x.1.2).stem (hmeta x.1.2).2.1 x.1.1.val)
    (fun x => ((x.1.1.val : ℝ) + 1) * (-1 : ℝ) ^ x.1.1.val *
      signedCreatedCoefficient H T d m x.1.2)
    (fun x => signedCreatedFactor H T x.1.2) S hS
    (fun x => FramedShape.admissible_stem _ (hmeta x.1.2).1)
    (fun x => FramedShape.boundary_distinct _)
    (by
      rintro ⟨⟨⟨_ | k, hk⟩, p⟩, hx⟩ u c' hsupp hLo hRo
      · exact signedCreatedFrame_row_sum_ge_six H T p (hx.resolve_left fun h => h rfl) u c'
          hsupp hLo hRo
      · exact stem_succ_row_sum_ge_six (signedCreatedFrame H T p) k u c' hsupp hLo)
    (fun x => FramedShape.admissible_stem _ (hmeta x.1.2).1)
    (fun x => FramedShape.boundary_distinct _)
    (by
      rintro ⟨⟨⟨_ | k, hk⟩, p⟩, hx⟩ u
      · exact signedCreatedFrame_noCommonLeaf H hgr T p (fun h => hx (Or.inr h)) u
      · exact (hx (Or.inl (Nat.succ_ne_zero k))).elim)
    (fun x => FramedShape.activeDegree_stem_le _ _ (hmeta x.1.2).2.1)
    (fun x => FramedShape.activeDegree_stem_le _ _ (hmeta x.1.2).2.1)
    (fun x => FramedShape.index_stem_le _ _ (hmeta x.1.2).2.2.1)
    (fun x => FramedShape.index_stem_le _ _ (hmeta x.1.2).2.2.1)
    (fun x => hsz x.1) (fun x => hsz x.1) (fun x => hfac x.1) (fun x => hfac x.1)
    (fun x => (stemTraversal_roots_card_le _ _ _).trans
      (signedCreatedTraversal_roots_card_le H hgr T x.1.2))
    (fun x => (stemTraversal_roots_card_le _ _ _).trans
      (signedCreatedTraversal_roots_card_le H hgr T x.1.2))
    (fun x => hf0 _) (fun x => hf0 _) hσmass hρmass
  simp only [hsplit]
  exact key

/-- **`𝒟₀` on the wrapped created family, through the trace-free insertion.** Fix `κ`.
Eventually in `d`, for all `m, γ` with `m/d² = γ/2` and `1/4 ≤ γ ≤ 3/4`, every source combination
`H` with `HorizontalBudget H Dv A` and `Dv ≤ log d`, and all `T, K ≤ κ log d`, the probability
that the MP window `QFBound (G − (1 + γ) 1) (2.002 √γ)` and the H2 gate `‖H₂ᵀ H₂‖ ≤ 2` (operator
norm) hold and `‖𝓘 W_K(𝒦)‖_F² > 8 (3 A 16^{Dv} (Dv + T + 3)³ d^{-15/32})²` is at most `3 d^{-5}`.
Here `W_K(𝒦) = Σ_{k ≤ K} (k + 1)(−1)^k 𝒦_k`,
`𝒦 = familyWrap v (signedCreatedFrame H T) (signedCreatedCoefficient H T d m)`, is the wrapped
signed created family, `𝓘 = traceFreeInsertion v` and `G = CompressedLiftGram.offdiagGram v`. -/
theorem eventually_signedCreated_traceFreeInsertion_failure_le (κ : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ →
      γ ≤ 3 / 4 → ∀ (H : FramedCombination) (Dv : ℕ) (A : ℝ), HorizontalBudget H Dv A →
      (Dv : ℝ) ≤ Real.log d → ∀ T K : ℕ, (T : ℝ) ≤ κ * Real.log d →
      (K : ℝ) ≤ κ * Real.log d →
        gaussianSample d m {v | QFBound (CompressedLiftGram.offdiagGram v - (1 + γ) • (1 : Mat m))
            (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧ ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
          ¬frobInner (traceFreeInsertion v (weightedSeries (familyWrap v (signedCreatedFrame H T)
              (signedCreatedCoefficient H T d m)) K))
            (traceFreeInsertion v (weightedSeries (familyWrap v (signedCreatedFrame H T)
              (signedCreatedCoefficient H T d m)) K)) ≤
            8 * (3 * (A * 16 ^ Dv * ((Dv : ℝ) + T + 3) ^ 3) * (d : ℝ) ^ (-(15 / 32) : ℝ)) ^ 2} ≤
          ENNReal.ofReal (3 * (d : ℝ) ^ (-5 : ℝ)) := by
  filter_upwards [eventually_signedCreated_insertion_frob_failure_le κ] with d hd
  intro m γ hcal hγ hγ1 H Dv A hH hDv T K hT hK
  refine (measure_mono ?_).trans (hd m γ hcal hγ hγ1 H Dv A hH hDv T K hT hK)
  rintro v ⟨hG, hH2, hbad⟩ hz
  exact hbad ((frobInner_traceFreeInsertion_le v hγ hγ1 hG hH2 _).trans
    (mul_le_mul_of_nonneg_left hz (by norm_num)))

end CreatedFamily

end EllipsoidFitting.Graph.BetaInsertion
