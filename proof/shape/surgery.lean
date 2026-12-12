import proof.geometric.word_basic
import graph.exact_horizontal_chain_labels

/-!
# Shape surgery: fresh vertices, one-edge linearization, pruning

Operations on bipartite shapes for the pattern expansion of the off-diagonal lift constraint
`P(M_σ)` (`offdiagLiftConstraint`): a fresh isolated square or circle in position `0` (`addSquare`,
`addCircle`), a new row of indices (`setRow`), restriction
to some of the vertices (`restrict`) and a new boundary (`withBoundary`). One lift factor is
absorbed by `x · h_n = h_{n+1} + (n/d) h_{n-1}` (`wt_mul_coord`). Isolated vertices
are removed with their exact falling-factorial label counts (`matrix_eq_restrict`,
`matrix_eq_prune`); the pruning factor is at most `m^{removed squares} · d^{removed circles}`
(`pruneFactor_le`). Pruning keeps the total index and the Hermite factorial weight, lowers the
doubled exponent by the removed vertices, does not raise active degrees, and gives an admissible
shape when both boundary circles are active and joined (`admissible_prune`); `pruneVertexEquiv`
identifies the vertices of the pruned shape with the kept vertices. Reachability passes through
squares with two positive entries, and the fresh circles of `addCircle` are isolated.

Also: a fresh square or circle keeps the total index, the Hermite factorial weight and bounds on
the indices and the active degrees, and adds `2`, resp. `1`, to the doubled exponent
(`twiceExponent_addSquare`, `twiceExponent_addCircle`); a new boundary keeps a bound on the
active degrees; and replacing a row changes the doubled exponent by the old row sum minus the new
one (`twiceExponent_setRow`), multiplies the Hermite factorial weight by the product of the
factorials of the new row over that of the old one (`hermiteFactorialWeight_setRow_mul`), and
raises every active degree by at most the number of changed circles (`activeDegree_setRow_le`).
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

namespace BipartiteShape

/-- `σ` with a fresh isolated square in position `0`. -/
def addSquare (σ : BipartiteShape) : BipartiteShape where
  squares := σ.squares + 1
  circles := σ.circles
  index u w := Fin.cases (motive := fun _ => ℕ) 0 (fun u' => σ.index u' w) u
  left := σ.left
  right := σ.right

/-- `σ` with a fresh isolated circle in position `0`. -/
def addCircle (σ : BipartiteShape) : BipartiteShape where
  squares := σ.squares
  circles := σ.circles + 1
  index u w := Fin.cases (motive := fun _ => ℕ) 0 (fun w' => σ.index u w') w
  left := σ.left.succ
  right := σ.right.succ

/-- `σ` with the row of the square `u` replaced by `r`. -/
def setRow (σ : BipartiteShape) (u : Fin σ.squares) (r : Fin σ.circles → ℕ) : BipartiteShape :=
  { σ with index := fun u' w => if u' = u then r w else σ.index u' w }

/-- The restriction of `σ` to the squares `es` and the circles `ec`, with boundary circles
`L, R`. -/
def restrict (σ : BipartiteShape) {n c : ℕ} (es : Fin n ↪ Fin σ.squares)
    (ec : Fin c ↪ Fin σ.circles) (L R : Fin c) : BipartiteShape where
  squares := n
  circles := c
  index u w := σ.index (es u) (ec w)
  left := L
  right := R

/-- `σ` with the boundary circles `L, R`. -/
def withBoundary (σ : BipartiteShape) (L R : Fin σ.circles) : BipartiteShape :=
  { σ with left := L, right := R }

variable {d m : ℕ}

/-- A fresh isolated square does not change the labeling weight. -/
theorem labelingWeight_addSquare (σ : BipartiteShape) (v : Fin m → Fin d → ℝ)
    (S : Fin (σ.squares + 1) ↪ Fin m) (C : Fin σ.circles ↪ Fin d) :
    σ.addSquare.labelingWeight v S C = σ.labelingWeight v (Fin.Embedding.tail S) C := by
  change (∏ u : Fin (σ.squares + 1), ∏ w : Fin σ.circles,
    (sampleHermite d (Fin.cases (motive := fun _ => ℕ) 0 (fun u' => σ.index u' w) u)).eval
      (v (S u) (C w))) = _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, sampleHermite_zero, eval_one,
    Finset.prod_const_one, one_mul]
  rfl

/-- A fresh isolated circle does not change the labeling weight. -/
theorem labelingWeight_addCircle (σ : BipartiteShape) (v : Fin m → Fin d → ℝ)
    (S : Fin σ.squares ↪ Fin m) (C : Fin (σ.circles + 1) ↪ Fin d) :
    σ.addCircle.labelingWeight v S C = σ.labelingWeight v S (Fin.Embedding.tail C) := by
  change (∏ u : Fin σ.squares, ∏ w : Fin (σ.circles + 1),
    (sampleHermite d (Fin.cases (motive := fun _ => ℕ) 0 (fun w' => σ.index u w') w)).eval
      (v (S u) (C w))) = _
  refine Finset.prod_congr rfl (fun u _ => ?_)
  rw [Fin.prod_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, sampleHermite_zero, eval_one, one_mul]
  rfl

theorem setRow_index_self (σ : BipartiteShape) (u : Fin σ.squares) (r : Fin σ.circles → ℕ) :
    (σ.setRow u r).index u = r := by
  funext w
  simp [setRow]

/-- The rows other than the replaced one are unchanged by `setRow`. -/
theorem setRow_index_of_ne (ρ : BipartiteShape) (u : Fin ρ.squares)
    (r : Fin ρ.circles → ℕ) {a : Fin ρ.squares} (ha : a ≠ u) (w : Fin ρ.circles) :
    (ρ.setRow u r).index a w = ρ.index a w :=
  ite_eq_right ha

/-- The three-term recurrence `X h_n = h_{n+1} + (n/d) h_{n−1}` of the sample Hermite
polynomials. -/
theorem X_mul_sampleHermite (d n : ℕ) :
    X * sampleHermite d n =
      sampleHermite d (n + 1) + C ((n : ℝ) / d) * sampleHermite d (n - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [show sampleHermite d (n + 1 + 1) =
        X * sampleHermite d (n + 1) - C ((n + 1 : ℝ) / d) * sampleHermite d n from rfl]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

/-- The labeling weight as a function of the index matrix. -/
noncomputable def wt {S C : ℕ} (d : ℕ) (x : Fin S → Fin C → ℝ)
    (idx : Fin S → Fin C → ℕ) : ℝ :=
  ∏ u, ∏ w, (sampleHermite d (idx u w)).eval (x u w)

/-- One factor `x_{uw}` is absorbed by the entry `(u, w)`:
`x h_n(x) = h_{n+1}(x) + (n/d) h_{n−1}(x)`. -/
theorem wt_mul_coord {S C : ℕ} (d : ℕ) (x : Fin S → Fin C → ℝ)
    (idx : Fin S → Fin C → ℕ) (u : Fin S) (w : Fin C) :
    x u w * wt d x idx =
      wt d x (fun u' w' => if u' = u then Function.update (idx u) w (idx u w + 1) w'
        else idx u' w') +
      ((idx u w : ℝ) / d) *
        wt d x (fun u' w' => if u' = u then Function.update (idx u) w (idx u w - 1) w'
          else idx u' w') := by
  unfold wt
  rw [Fintype.prod_eq_mul_prod_compl u, Fintype.prod_eq_mul_prod_compl u,
    Fintype.prod_eq_mul_prod_compl u, Fintype.prod_eq_mul_prod_compl w,
    Fintype.prod_eq_mul_prod_compl w, Fintype.prod_eq_mul_prod_compl w]
  have hrest : ∀ k, (∏ u' ∈ ({u}ᶜ : Finset (Fin S)), ∏ w',
      (sampleHermite d (if u' = u then Function.update (idx u) w k w' else idx u' w')).eval
        (x u' w')) = ∏ u' ∈ ({u}ᶜ : Finset (Fin S)), ∏ w',
          (sampleHermite d (idx u' w')).eval (x u' w') := by
    intro k
    refine Finset.prod_congr rfl (fun u' hu' => ?_)
    have : u' ≠ u := by simpa using hu'
    simp [this]
  have hrow : ∀ k, (∏ w' ∈ ({w}ᶜ : Finset (Fin C)),
      (sampleHermite d (if u = u then Function.update (idx u) w k w' else idx u w')).eval
        (x u w')) = ∏ w' ∈ ({w}ᶜ : Finset (Fin C)),
          (sampleHermite d (idx u w')).eval (x u w') := by
    intro k
    refine Finset.prod_congr rfl (fun w' hw' => ?_)
    have : w' ≠ w := by simpa using hw'
    simp [Function.update_of_ne this]
  rw [hrest, hrest, hrow, hrow]
  simp only [ite_true, Function.update_self]
  have hX := congrArg (Polynomial.eval (x u w)) (X_mul_sampleHermite d (idx u w))
  simp only [eval_mul, eval_X, eval_add, eval_C] at hX
  set P := ∏ i ∈ ({w}ᶜ : Finset (Fin C)), (sampleHermite d (idx u i)).eval (x u i)
  set Q := ∏ i ∈ ({u}ᶜ : Finset (Fin S)), ∏ w, (sampleHermite d (idx i w)).eval (x i w)
  linear_combination P * Q * hX

/-- Restricting to vertices that contain every edge keeps the labeling weight. -/
theorem labelingWeight_restrict (σ : BipartiteShape) {n c : ℕ} (es : Fin n ↪ Fin σ.squares)
    (ec : Fin c ↪ Fin σ.circles) (L R : Fin c)
    (hs : ∀ u, u ∉ Set.range es → ∀ w, σ.index u w = 0)
    (hc : ∀ w, w ∉ Set.range ec → ∀ u, σ.index u w = 0) (v : Fin m → Fin d → ℝ)
    (S : Fin σ.squares ↪ Fin m) (C : Fin σ.circles ↪ Fin d) :
    σ.labelingWeight v S C = (σ.restrict es ec L R).labelingWeight v (es.trans S) (ec.trans C) := by
  unfold labelingWeight
  have hsq : (∏ u, ∏ w, (sampleHermite d (σ.index u w)).eval (v (S u) (C w))) =
      ∏ u ∈ Finset.univ.map es, ∏ w, (sampleHermite d (σ.index u w)).eval (v (S u) (C w)) := by
    refine (Finset.prod_subset (Finset.subset_univ _) (fun u _ hu => ?_)).symm
    have hu' : u ∉ Set.range es := by simpa [Set.mem_range] using hu
    simp [hs u hu']
  rw [hsq, Finset.prod_map]
  refine Finset.prod_congr rfl (fun u' _ => ?_)
  have hci : (∏ w, (sampleHermite d (σ.index (es u') w)).eval (v (S (es u')) (C w))) =
      ∏ w ∈ Finset.univ.map ec,
        (sampleHermite d (σ.index (es u') w)).eval (v (S (es u')) (C w)) := by
    refine (Finset.prod_subset (Finset.subset_univ _) (fun w _ hw => ?_)).symm
    have hw' : w ∉ Set.range ec := by simpa [Set.mem_range] using hw
    simp [hc w hw']
  rw [hci, Finset.prod_map]
  rfl

/-- If the squares `es` and the circles `ec` contain every edge and the boundary, `M(σ)` is the
falling-factorial label count of the removed vertices times the matrix of the restriction. -/
theorem matrix_eq_restrict (σ : BipartiteShape) {n c : ℕ} (es : Fin n ↪ Fin σ.squares)
    (ec : Fin c ↪ Fin σ.circles) (L R : Fin c) (hL : ec L = σ.left) (hR : ec R = σ.right)
    (hs : ∀ u, u ∉ Set.range es → ∀ w, σ.index u w = 0)
    (hc : ∀ w, w ∉ Set.range ec → ∀ u, σ.index u w = 0) (v : Fin m → Fin d → ℝ) :
    σ.matrix v = (((m - n).descFactorial (σ.squares - n) *
        (d - c).descFactorial (σ.circles - c) : ℕ) : ℝ) •
      (σ.restrict es ec L R).matrix v := by
  ext i j
  have h := sum_two_embeddings_restrict es ec (fun e f =>
    if f L = i ∧ f R = j then (σ.restrict es ec L R).labelingWeight v e f else 0)
  simp only [Fintype.card_fin] at h
  calc σ.matrix v i j
      = ∑ S : Fin σ.squares ↪ Fin m, ∑ C : Fin σ.circles ↪ Fin d,
          (fun (e : Fin n ↪ Fin m) (f : Fin c ↪ Fin d) =>
            if f L = i ∧ f R = j then (σ.restrict es ec L R).labelingWeight v e f else 0)
            (es.trans S) (ec.trans C) := by
        unfold matrix
        refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun C _ => ?_))
        simp only [Function.Embedding.trans_apply, hL, hR]
        rw [labelingWeight_restrict σ es ec L R hs hc v S C]
    _ = _ := h
    _ = _ := by
        simp only [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul]
        rfl

/-! ## Shape statistics under the operations -/

/-- A fresh square keeps the total index. -/
private theorem totalIndex_addSquare (ρ : BipartiteShape) :
    GeometricWord.totalIndex ρ.addSquare = GeometricWord.totalIndex ρ := by
  show (∑ u : Fin (ρ.squares + 1), ∑ w : Fin ρ.circles,
      Fin.cases (motive := fun _ => ℕ) 0 (fun u' => ρ.index u' w) u) =
    ∑ u : Fin ρ.squares, ∑ w : Fin ρ.circles, ρ.index u w
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, Finset.sum_const_zero, zero_add]

/-- A fresh circle keeps the total index. -/
private theorem totalIndex_addCircle (ρ : BipartiteShape) :
    GeometricWord.totalIndex ρ.addCircle = GeometricWord.totalIndex ρ := by
  show (∑ u : Fin ρ.squares, ∑ w : Fin (ρ.circles + 1),
      Fin.cases (motive := fun _ => ℕ) 0 (fun w' => ρ.index u w') w) =
    ∑ u : Fin ρ.squares, ∑ w : Fin ρ.circles, ρ.index u w
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, zero_add]

/-- A fresh square adds `2` to the doubled exponent. -/
theorem twiceExponent_addSquare (ρ : BipartiteShape) :
    GeometricWord.twiceExponent ρ.addSquare = GeometricWord.twiceExponent ρ + 2 := by
  have h := totalIndex_addSquare ρ
  show 2 * ((ρ.squares + 1 : ℕ) : ℤ) + (ρ.circles : ℤ) - 1 -
      (GeometricWord.totalIndex ρ.addSquare : ℤ) =
    2 * (ρ.squares : ℤ) + (ρ.circles : ℤ) - 1 - (GeometricWord.totalIndex ρ : ℤ) + 2
  omega

/-- A fresh circle adds `1` to the doubled exponent. -/
theorem twiceExponent_addCircle (ρ : BipartiteShape) :
    GeometricWord.twiceExponent ρ.addCircle = GeometricWord.twiceExponent ρ + 1 := by
  have h := totalIndex_addCircle ρ
  show 2 * (ρ.squares : ℤ) + ((ρ.circles + 1 : ℕ) : ℤ) - 1 -
      (GeometricWord.totalIndex ρ.addCircle : ℤ) =
    2 * (ρ.squares : ℤ) + (ρ.circles : ℤ) - 1 - (GeometricWord.totalIndex ρ : ℤ) + 1
  omega

/-- Replacing a row changes the total index by the new row sum minus the old one. -/
private theorem totalIndex_setRow_add (ρ : BipartiteShape) (u : Fin ρ.squares)
    (r : Fin ρ.circles → ℕ) :
    GeometricWord.totalIndex (ρ.setRow u r) + ∑ w, ρ.index u w =
      GeometricWord.totalIndex ρ + ∑ w, r w := by
  have hF : (∑ s : Fin ρ.squares, ∑ c : Fin ρ.circles, (if s = u then r c else ρ.index s c)) =
      (∑ c, r c) + ∑ s ∈ ({u}ᶜ : Finset (Fin ρ.squares)), ∑ c, ρ.index s c := by
    rw [Fintype.sum_eq_add_sum_compl u]
    congr 1
    · simp
    · refine Finset.sum_congr rfl (fun s hs => ?_)
      have hsu : s ≠ u := by simpa using hs
      simp [hsu]
  have hG := Fintype.sum_eq_add_sum_compl u (fun s => ∑ c : Fin ρ.circles, ρ.index s c)
  show (∑ s : Fin ρ.squares, ∑ c : Fin ρ.circles, (if s = u then r c else ρ.index s c)) +
      ∑ w, ρ.index u w = (∑ s : Fin ρ.squares, ∑ c : Fin ρ.circles, ρ.index s c) + ∑ w, r w
  rw [hF, hG]
  ring

/-- Replacing a row changes the doubled exponent by the old row sum minus the new one. -/
theorem twiceExponent_setRow (ρ : BipartiteShape) (u : Fin ρ.squares)
    (r : Fin ρ.circles → ℕ) :
    GeometricWord.twiceExponent (ρ.setRow u r) =
      GeometricWord.twiceExponent ρ + ((∑ w, ρ.index u w : ℕ) : ℤ) - ((∑ w, r w : ℕ) : ℤ) := by
  have h := totalIndex_setRow_add ρ u r
  show 2 * (ρ.squares : ℤ) + (ρ.circles : ℤ) - 1 -
      (GeometricWord.totalIndex (ρ.setRow u r) : ℤ) =
    2 * (ρ.squares : ℤ) + (ρ.circles : ℤ) - 1 - (GeometricWord.totalIndex ρ : ℤ) +
      ((∑ w, ρ.index u w : ℕ) : ℤ) - ((∑ w, r w : ℕ) : ℤ)
  omega

/-- A fresh square keeps the Hermite factorial weight. -/
theorem hermiteFactorialWeight_addSquare (ρ : BipartiteShape) :
    GeometricWord.hermiteFactorialWeight ρ.addSquare =
      GeometricWord.hermiteFactorialWeight ρ := by
  show (∏ u : Fin (ρ.squares + 1), ∏ w : Fin ρ.circles,
      (Fin.cases (motive := fun _ => ℕ) 0 (fun u' => ρ.index u' w) u).factorial) =
    ∏ u : Fin ρ.squares, ∏ w : Fin ρ.circles, (ρ.index u w).factorial
  rw [Fin.prod_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, Nat.factorial_zero, Finset.prod_const_one, one_mul]

/-- A fresh circle keeps the Hermite factorial weight. -/
theorem hermiteFactorialWeight_addCircle (ρ : BipartiteShape) :
    GeometricWord.hermiteFactorialWeight ρ.addCircle =
      GeometricWord.hermiteFactorialWeight ρ := by
  show (∏ u : Fin ρ.squares, ∏ w : Fin (ρ.circles + 1),
      (Fin.cases (motive := fun _ => ℕ) 0 (fun w' => ρ.index u w') w).factorial) =
    ∏ u : Fin ρ.squares, ∏ w : Fin ρ.circles, (ρ.index u w).factorial
  refine Finset.prod_congr rfl (fun u _ => ?_)
  rw [Fin.prod_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, Nat.factorial_zero, one_mul]

/-- Replacing the row of `u` by `r`: with `W = GeometricWord.hermiteFactorialWeight`,
`W(ρ.setRow u r) · ∏_w (ρ.index u w)! = W(ρ) · ∏_w (r w)!`. -/
theorem hermiteFactorialWeight_setRow_mul (ρ : BipartiteShape) (u : Fin ρ.squares)
    (r : Fin ρ.circles → ℕ) :
    GeometricWord.hermiteFactorialWeight (ρ.setRow u r) * ∏ w, (ρ.index u w).factorial =
      GeometricWord.hermiteFactorialWeight ρ * ∏ w, (r w).factorial := by
  have e1 : GeometricWord.hermiteFactorialWeight (ρ.setRow u r) =
      (∏ w, (r w).factorial) *
        ∏ u' ∈ ({u}ᶜ : Finset (Fin ρ.squares)), ∏ w, (ρ.index u' w).factorial := by
    show (∏ u', ∏ w, (if u' = u then r w else ρ.index u' w).factorial) = _
    rw [Fintype.prod_eq_mul_prod_compl u]
    congr 1
    · exact Finset.prod_congr rfl (fun w _ => by rw [ite_eq_left rfl])
    · refine Finset.prod_congr rfl (fun u' hu' => ?_)
      have hne : u' ≠ u := by simpa using hu'
      exact Finset.prod_congr rfl (fun w _ => by rw [ite_eq_right hne])
  have e2 : GeometricWord.hermiteFactorialWeight ρ =
      (∏ w, (ρ.index u w).factorial) *
        ∏ u' ∈ ({u}ᶜ : Finset (Fin ρ.squares)), ∏ w, (ρ.index u' w).factorial :=
    Fintype.prod_eq_mul_prod_compl u _
  rw [e1, e2]
  ring

/-- A fresh square keeps a bound on the indices. -/
theorem index_addSquare_le (ρ : BipartiteShape) {I : ℕ}
    (h : ∀ u w, ρ.index u w ≤ I) : ∀ u w, ρ.addSquare.index u w ≤ I := by
  show ∀ (u : Fin (ρ.squares + 1)) (w : Fin ρ.circles),
    Fin.cases (motive := fun _ => ℕ) 0 (fun u' => ρ.index u' w) u ≤ I
  intro u w
  rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨u', rfl⟩
  · rw [Fin.cases_zero]
    exact Nat.zero_le _
  · rw [Fin.cases_succ]
    exact h u' w

/-- A fresh circle keeps a bound on the indices. -/
theorem index_addCircle_le (ρ : BipartiteShape) {I : ℕ}
    (h : ∀ u w, ρ.index u w ≤ I) : ∀ u w, ρ.addCircle.index u w ≤ I := by
  show ∀ (u : Fin ρ.squares) (w : Fin (ρ.circles + 1)),
    Fin.cases (motive := fun _ => ℕ) 0 (fun w' => ρ.index u w') w ≤ I
  intro u w
  rcases Fin.eq_zero_or_eq_succ w with rfl | ⟨w', rfl⟩
  · rw [Fin.cases_zero]
    exact Nat.zero_le _
  · rw [Fin.cases_succ]
    exact h u w'

/-- A bound on the active degrees transfers along an injective, adjacency-reflecting vertex map
whose range contains every non-isolated vertex. -/
private theorem activeDegree_le_of_map {τ₁ τ₂ : BipartiteShape}
    (f : τ₁.Vertex → τ₂.Vertex) (hf : Function.Injective f)
    (hadj : ∀ x y, τ₂.Adjacent (f x) (f y) → τ₁.Adjacent x y)
    (hrange : ∀ z y, τ₂.Adjacent z y → ∃ z₀, f z₀ = z) {Δ : ℕ}
    (h : ∀ x, GeometricWord.activeDegree τ₁ x ≤ Δ) :
    ∀ x, GeometricWord.activeDegree τ₂ x ≤ Δ := by
  intro x
  by_cases hx : ∃ x₀, f x₀ = x
  · obtain ⟨x₀, rfl⟩ := hx
    refine le_trans ?_ (h x₀)
    unfold GeometricWord.activeDegree
    calc (Finset.univ.filter (fun y => τ₂.Adjacent (f x₀) y)).card
        ≤ ((Finset.univ.filter (fun y => τ₁.Adjacent x₀ y)).map ⟨f, hf⟩).card := by
          apply Finset.card_le_card
          intro y hy
          have hy' : τ₂.Adjacent (f x₀) y := (Finset.mem_filter.mp hy).2
          obtain ⟨y₀, rfl⟩ := hrange y (f x₀) hy'.symm
          exact Finset.mem_map.mpr
            ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj _ _ hy'⟩, rfl⟩
      _ = (Finset.univ.filter (fun y => τ₁.Adjacent x₀ y)).card := Finset.card_map _
  · unfold GeometricWord.activeDegree
    have hempty : Finset.univ.filter (fun y => τ₂.Adjacent x y) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun y _ hxy => hx (hrange x y hxy))
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- A fresh square keeps a bound on the active degrees. -/
theorem activeDegree_addSquare_le (ρ : BipartiteShape) {Δ : ℕ}
    (h : ∀ x, GeometricWord.activeDegree ρ x ≤ Δ) :
    ∀ x, GeometricWord.activeDegree ρ.addSquare x ≤ Δ := by
  refine activeDegree_le_of_map (τ₁ := ρ) (τ₂ := ρ.addSquare)
    (Sum.map Fin.succ id) (Sum.map_injective.mpr ⟨Fin.succ_injective _, Function.injective_id⟩)
    ?_ ?_ h
  · rintro (a | a) (c | c) hac <;> exact hac
  · rintro (u | w) y hzy
    · rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨u', rfl⟩
      · rcases y with a | c
        · exact (hzy : False).elim
        · exact absurd (rfl : (0 : ℕ) = 0) hzy
      · exact ⟨Sum.inl u', rfl⟩
    · exact ⟨Sum.inr w, rfl⟩

/-- A fresh circle keeps a bound on the active degrees. -/
theorem activeDegree_addCircle_le (ρ : BipartiteShape) {Δ : ℕ}
    (h : ∀ x, GeometricWord.activeDegree ρ x ≤ Δ) :
    ∀ x, GeometricWord.activeDegree ρ.addCircle x ≤ Δ := by
  refine activeDegree_le_of_map (τ₁ := ρ) (τ₂ := ρ.addCircle)
    (Sum.map id Fin.succ) (Sum.map_injective.mpr ⟨Function.injective_id, Fin.succ_injective _⟩)
    ?_ ?_ h
  · rintro (a | a) (c | c) hac <;> exact hac
  · rintro (u | w) y hzy
    · exact ⟨Sum.inl u, rfl⟩
    · rcases Fin.eq_zero_or_eq_succ w with rfl | ⟨w', rfl⟩
      · rcases y with a | c
        · exact absurd (rfl : (0 : ℕ) = 0) hzy
        · exact (hzy : False).elim
      · exact ⟨Sum.inr w', rfl⟩

/-- A new boundary keeps a bound on the active degrees. -/
theorem activeDegree_withBoundary_le (ρ : BipartiteShape) (L R : Fin ρ.circles)
    {Δ : ℕ} (h : ∀ x, GeometricWord.activeDegree ρ x ≤ Δ) :
    ∀ x, GeometricWord.activeDegree (ρ.withBoundary L R) x ≤ Δ := by
  refine activeDegree_le_of_map (τ₁ := ρ) (τ₂ := ρ.withBoundary L R) id
    Function.injective_id ?_ (fun z _ _ => ⟨z, rfl⟩) h
  rintro (a | a) (c | c) hac <;> exact hac

/-- Changing one row only at the circles of `S` raises every active degree by at most `#S`. -/
theorem activeDegree_setRow_le (ρ : BipartiteShape) (u : Fin ρ.squares)
    (r : Fin ρ.circles → ℕ) (S : Finset (Fin ρ.circles))
    (hr : ∀ w, w ∉ S → r w = ρ.index u w) (x : ρ.Vertex) :
    GeometricWord.activeDegree (ρ.setRow u r) x ≤ GeometricWord.activeDegree ρ x + S.card := by
  -- every new edge joins `u` to a circle of `S`
  have hnew : ∀ a w, (ρ.setRow u r).index a w ≠ 0 → ρ.index a w ≠ 0 ∨ (a = u ∧ w ∈ S) := by
    intro a w haw
    by_cases ha : a = u
    · by_cases hw : w ∈ S
      · exact Or.inr ⟨ha, hw⟩
      · subst a
        rw [setRow_index_self, hr w hw] at haw
        exact Or.inl haw
    · rw [setRow_index_of_ne ρ u r ha w] at haw
      exact Or.inl haw
  -- so it suffices that every new neighbor of `x` is an old one or lies in some `T`, `#T ≤ #S`
  have key : ∀ T : Finset ρ.Vertex, T.card ≤ S.card →
      (∀ y, (ρ.setRow u r).Adjacent x y → ρ.Adjacent x y ∨ y ∈ T) →
      GeometricWord.activeDegree (ρ.setRow u r) x ≤ GeometricWord.activeDegree ρ x + S.card := by
    intro T hT hxT
    have hsub : (Finset.univ.filter fun y => (ρ.setRow u r).Adjacent x y) ⊆
        (Finset.univ.filter fun y => ρ.Adjacent x y) ∪ T := by
      intro y hy
      rcases hxT y (Finset.mem_filter.mp hy).2 with hy' | hy'
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'⟩)
      · exact Finset.mem_union_right _ hy'
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hT _))
  rcases x with a | w
  · -- a square gains at most the circles of `S`
    refine key (S.image Sum.inr) Finset.card_image_le ?_
    rintro (_ | c) hac
    · exact (hac : False).elim
    · rcases hnew a c hac with hac | ⟨-, hc⟩
      · exact Or.inl hac
      · exact Or.inr (Finset.mem_image_of_mem _ hc)
  · -- a circle gains at most the square `u`, and only if it lies in `S`
    refine key (S.image fun _ => Sum.inl u) Finset.card_image_le ?_
    rintro (a | _) haw
    · rcases hnew a w haw with haw | ⟨ha, hw⟩
      · exact Or.inl haw
      · subst a
        exact Or.inr (Finset.mem_image_of_mem _ hw)
    · exact (haw : False).elim

/-! ## Pruning isolated vertices -/

/-- The squares kept by pruning: the active squares. -/
noncomputable def keptSquares (σ : BipartiteShape) : Finset (Fin σ.squares) :=
  Finset.univ.filter fun u => ∃ w, σ.index u w ≠ 0

/-- The circles kept by pruning: the active circles and the two boundary circles. -/
noncomputable def keptCircles (σ : BipartiteShape) : Finset (Fin σ.circles) :=
  Finset.univ.filter fun w => (∃ u, σ.index u w ≠ 0) ∨ w = σ.left ∨ w = σ.right

theorem left_mem_keptCircles (σ : BipartiteShape) : σ.left ∈ σ.keptCircles := by
  simp [keptCircles]

theorem right_mem_keptCircles (σ : BipartiteShape) : σ.right ∈ σ.keptCircles := by
  simp [keptCircles]

/-- A square is removed iff it is isolated. -/
theorem notMem_keptSquares_iff (ρ : BipartiteShape) (u : Fin ρ.squares) :
    u ∉ ρ.keptSquares ↔ ∀ w, ρ.index u w = 0 := by
  simp [keptSquares]

/-- A circle is removed iff it is isolated and not on the boundary. -/
theorem notMem_keptCircles_iff (ρ : BipartiteShape) (w : Fin ρ.circles) :
    w ∉ ρ.keptCircles ↔ (∀ u, ρ.index u w = 0) ∧ w ≠ ρ.left ∧ w ≠ ρ.right := by
  simp [keptCircles]

/-- The pruned shape: `σ` restricted to its kept vertices, in increasing order. -/
noncomputable def prune (σ : BipartiteShape) : BipartiteShape :=
  σ.restrict (σ.keptSquares.orderEmbOfFin rfl).toEmbedding
    (σ.keptCircles.orderEmbOfFin rfl).toEmbedding
    ((σ.keptCircles.orderIsoOfFin rfl).symm ⟨σ.left, σ.left_mem_keptCircles⟩)
    ((σ.keptCircles.orderIsoOfFin rfl).symm ⟨σ.right, σ.right_mem_keptCircles⟩)

/-- The label count of the vertices removed by pruning: `(m − #kept squares)` to the falling power
`#removed squares`, times `(d − #kept circles)` to the falling power `#removed circles`. -/
noncomputable def pruneFactor (σ : BipartiteShape) (d m : ℕ) : ℕ :=
  (m - σ.keptSquares.card).descFactorial (σ.squares - σ.keptSquares.card) *
    (d - σ.keptCircles.card).descFactorial (σ.circles - σ.keptCircles.card)

/-- The pruning factor is at most `m ^ (removed squares) · d ^ (removed circles)`. -/
theorem pruneFactor_le (ρ : BipartiteShape) (d m : ℕ) :
    ρ.pruneFactor d m ≤
      m ^ (ρ.squares - ρ.keptSquares.card) * d ^ (ρ.circles - ρ.keptCircles.card) := by
  unfold pruneFactor
  exact Nat.mul_le_mul
    ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
    ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _))

/-- The increasing enumeration of the kept circles sends the left boundary of the pruned shape to
the left boundary. -/
theorem orderEmbOfFin_keptCircles_prune_left (σ : BipartiteShape) :
    σ.keptCircles.orderEmbOfFin rfl σ.prune.left = σ.left :=
  congrArg Subtype.val ((σ.keptCircles.orderIsoOfFin rfl).apply_symm_apply
    ⟨σ.left, σ.left_mem_keptCircles⟩)

/-- The increasing enumeration of the kept circles sends the right boundary of the pruned shape
to the right boundary. -/
theorem orderEmbOfFin_keptCircles_prune_right (σ : BipartiteShape) :
    σ.keptCircles.orderEmbOfFin rfl σ.prune.right = σ.right :=
  congrArg Subtype.val ((σ.keptCircles.orderIsoOfFin rfl).apply_symm_apply
    ⟨σ.right, σ.right_mem_keptCircles⟩)

/-- `M(σ) = pruneFactor · M(prune σ)`. -/
theorem matrix_eq_prune (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) :
    σ.matrix v = (σ.pruneFactor d m : ℝ) • σ.prune.matrix v := by
  refine matrix_eq_restrict σ _ _ _ _ σ.orderEmbOfFin_keptCircles_prune_left
    σ.orderEmbOfFin_keptCircles_prune_right ?_ ?_ v
  · exact fun u hu => (notMem_keptSquares_iff σ u).mp
      (fun hm => hu ((Finset.range_orderEmbOfFin _ _).ge hm))
  · exact fun w hw => ((notMem_keptCircles_iff σ w).mp
      (fun hm => hw ((Finset.range_orderEmbOfFin _ _).ge hm))).1

/-! ## Prune bookkeeping -/

/-- Products of a function of the indices equal to `1` at `0` are unchanged by pruning. -/
@[to_additive /-- Sums of a function of the indices vanishing at `0` are unchanged by pruning. -/]
private theorem prune_prod_index_eq {M : Type*} [CommMonoid M] (σ : BipartiteShape)
    (g : ℕ → M) (hg : g 0 = 1) :
    ∏ u : Fin σ.prune.squares, ∏ w : Fin σ.prune.circles, g (σ.prune.index u w) =
      ∏ u, ∏ w, g (σ.index u w) := by
  have hsq : (∏ u, ∏ w, g (σ.index u w)) =
      ∏ u ∈ Finset.univ.map (σ.keptSquares.orderEmbOfFin rfl).toEmbedding,
        ∏ w, g (σ.index u w) := by
    refine (Finset.prod_subset (Finset.subset_univ _) (fun u _ hu => ?_)).symm
    rw [Finset.map_orderEmbOfFin_univ] at hu
    simp only [(notMem_keptSquares_iff σ u).mp hu, hg, Finset.prod_const_one]
  rw [hsq, Finset.prod_map]
  refine Finset.prod_congr rfl (fun u _ => ?_)
  have hci : (∏ w, g (σ.index ((σ.keptSquares.orderEmbOfFin rfl).toEmbedding u) w)) =
      ∏ w ∈ Finset.univ.map (σ.keptCircles.orderEmbOfFin rfl).toEmbedding,
        g (σ.index ((σ.keptSquares.orderEmbOfFin rfl).toEmbedding u) w) := by
    refine (Finset.prod_subset (Finset.subset_univ _) (fun w _ hw => ?_)).symm
    rw [Finset.map_orderEmbOfFin_univ] at hw
    simp only [((notMem_keptCircles_iff σ w).mp hw).1, hg]
  rw [hci, Finset.prod_map]
  rfl

/-- Pruning removes only zero indices, so it keeps the total index. -/
theorem totalIndex_prune (σ : BipartiteShape) :
    GeometricWord.totalIndex σ.prune = GeometricWord.totalIndex σ :=
  prune_sum_index_eq σ id rfl

/-- Pruning lowers the doubled exponent by twice the removed squares plus the removed circles. -/
theorem twiceExponent_prune (σ : BipartiteShape) :
    GeometricWord.twiceExponent σ.prune =
      GeometricWord.twiceExponent σ - 2 * ((σ.squares - σ.keptSquares.card : ℕ) : ℤ) -
        ((σ.circles - σ.keptCircles.card : ℕ) : ℤ) := by
  have hs : σ.keptSquares.card ≤ σ.squares := by
    simpa using Finset.card_le_univ σ.keptSquares
  have hc : σ.keptCircles.card ≤ σ.circles := by
    simpa using Finset.card_le_univ σ.keptCircles
  unfold GeometricWord.twiceExponent
  rw [totalIndex_prune]
  change 2 * (σ.keptSquares.card : ℤ) + (σ.keptCircles.card : ℤ) - 1 -
      (GeometricWord.totalIndex σ : ℤ) = _
  rw [Nat.cast_sub hs, Nat.cast_sub hc]
  ring

/-- Pruning keeps the Hermite factorial weight. -/
theorem hermiteFactorialWeight_prune (σ : BipartiteShape) :
    GeometricWord.hermiteFactorialWeight σ.prune = GeometricWord.hermiteFactorialWeight σ :=
  prune_prod_index_eq σ Nat.factorial rfl

/-- If both boundary circles of `σ` are active and the right one is reachable from the left one, the
pruned shape is admissible. -/
theorem admissible_prune (σ : BipartiteShape)
    (hLa : ∃ u, σ.index u σ.left ≠ 0) (hRa : ∃ u, σ.index u σ.right ≠ 0)
    (hreach : GeometricWord.Reach σ σ.right) : GeometricWord.Admissible σ.prune := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    have hs : σ.keptSquares.orderEmbOfFin rfl s ∈ σ.keptSquares :=
      Finset.orderEmbOfFin_mem _ _ _
    obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hs).2
    have hwk : w ∈ σ.keptCircles :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨_, hw⟩⟩
    obtain ⟨c, hc⟩ := (Finset.range_orderEmbOfFin _ rfl).ge hwk
    refine ⟨c, ?_⟩
    change σ.index (σ.keptSquares.orderEmbOfFin rfl s) (σ.keptCircles.orderEmbOfFin rfl c) ≠ 0
    rw [hc]
    exact hw
  · intro c
    have hc : σ.keptCircles.orderEmbOfFin rfl c ∈ σ.keptCircles :=
      Finset.orderEmbOfFin_mem _ _ _
    have hact : ∃ u, σ.index u (σ.keptCircles.orderEmbOfFin rfl c) ≠ 0 := by
      rcases (Finset.mem_filter.mp hc).2 with h | h | h
      · exact h
      · rw [h]
        exact hLa
      · rw [h]
        exact hRa
    obtain ⟨u, hu⟩ := hact
    have huk : u ∈ σ.keptSquares := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, hu⟩⟩
    obtain ⟨s, hs⟩ := (Finset.range_orderEmbOfFin _ rfl).ge huk
    refine ⟨s, ?_⟩
    change σ.index (σ.keptSquares.orderEmbOfFin rfl s) (σ.keptCircles.orderEmbOfFin rfl c) ≠ 0
    rw [hs]
    exact hu
  · have key : ∀ w, GeometricWord.Reach σ w → ∀ c : Fin σ.keptCircles.card,
        σ.keptCircles.orderEmbOfFin rfl c = w → GeometricWord.Reach σ.prune c := by
      intro w hw
      induction hw with
      | base =>
        intro c hc
        have hceq : c = σ.prune.left := by
          apply (σ.keptCircles.orderEmbOfFin rfl).injective
          rw [hc, orderEmbOfFin_keptCircles_prune_left]
        rw [hceq]
        exact GeometricWord.Reach.base
      | @step c₀ c₁ s _ hpos hpos' ih =>
        intro c hc
        have hc₀ : c₀ ∈ σ.keptCircles :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨s, hpos.ne'⟩⟩
        obtain ⟨c₀', hc₀'⟩ := (Finset.range_orderEmbOfFin _ rfl).ge hc₀
        have hs : s ∈ σ.keptSquares := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c₀, hpos.ne'⟩⟩
        obtain ⟨s', hs'⟩ := (Finset.range_orderEmbOfFin _ rfl).ge hs
        refine GeometricWord.Reach.step (c := c₀') s' (ih c₀' hc₀') ?_ ?_
        · change 0 < σ.index (σ.keptSquares.orderEmbOfFin rfl s')
            (σ.keptCircles.orderEmbOfFin rfl c₀')
          rw [hs', hc₀']
          exact hpos
        · change 0 < σ.index (σ.keptSquares.orderEmbOfFin rfl s')
            (σ.keptCircles.orderEmbOfFin rfl c)
          rw [hs', hc]
          exact hpos'
    exact key _ hreach σ.prune.right σ.orderEmbOfFin_keptCircles_prune_right

/-- Pruning does not raise active degrees. -/
theorem activeDegree_prune_le (σ : BipartiteShape) {Δ : ℕ}
    (h : ∀ x, GeometricWord.activeDegree σ x ≤ Δ) :
    ∀ x, GeometricWord.activeDegree σ.prune x ≤ Δ := by
  intro x
  let f : σ.prune.Vertex → σ.Vertex :=
    Sum.map (σ.keptSquares.orderEmbOfFin rfl) (σ.keptCircles.orderEmbOfFin rfl)
  have hf : Function.Injective f :=
    Sum.map_injective.mpr ⟨(σ.keptSquares.orderEmbOfFin rfl).injective,
      (σ.keptCircles.orderEmbOfFin rfl).injective⟩
  have hadj : ∀ y z, σ.prune.Adjacent y z → σ.Adjacent (f y) (f z) := by
    rintro (a | a) (b | b) hyz <;> exact hyz
  refine le_trans ?_ (h (f x))
  unfold GeometricWord.activeDegree
  calc (Finset.univ.filter (fun y => σ.prune.Adjacent x y)).card
      = ((Finset.univ.filter (fun y => σ.prune.Adjacent x y)).map ⟨f, hf⟩).card :=
        (Finset.card_map _).symm
    _ ≤ (Finset.univ.filter (fun y => σ.Adjacent (f x) y)).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp hy
        rw [← hzy]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj x z (Finset.mem_filter.mp hz).2⟩

/-! ## The vertices of the pruned shape

The vertices of the pruned shape are the kept vertices, so a traversal of the kept vertices of a
shape transfers to its pruned shape. -/

/-- Kept vertices: active ones and the two boundary circles. -/
def IsKept (ρ : BipartiteShape) : ρ.Vertex → Prop
  | .inl u => u ∈ ρ.keptSquares
  | .inr w => w ∈ ρ.keptCircles

/-- An endpoint of an edge is kept. -/
theorem isKept_of_adjacent (ρ : BipartiteShape) (x y : ρ.Vertex)
    (h : ρ.Adjacent x y) : IsKept ρ x := by
  rcases x with a | c <;> rcases y with a' | c'
  · exact False.elim h
  · show a ∈ ρ.keptSquares
    simp only [keptSquares, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨c', h⟩
  · show c ∈ ρ.keptCircles
    simp only [keptCircles, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inl ⟨a', h⟩
  · exact False.elim h

/-- The vertices of the pruned shape are the kept vertices, in increasing order. -/
noncomputable def pruneVertexEquiv (ρ : BipartiteShape) :
    ρ.prune.Vertex ≃ {x : ρ.Vertex // IsKept ρ x} where
  toFun
    | .inl u => ⟨.inl (ρ.keptSquares.orderIsoOfFin rfl u).1, (ρ.keptSquares.orderIsoOfFin rfl u).2⟩
    | .inr w => ⟨.inr (ρ.keptCircles.orderIsoOfFin rfl w).1, (ρ.keptCircles.orderIsoOfFin rfl w).2⟩
  invFun
    | ⟨.inl u, h⟩ => .inl ((ρ.keptSquares.orderIsoOfFin rfl).symm ⟨u, h⟩)
    | ⟨.inr w, h⟩ => .inr ((ρ.keptCircles.orderIsoOfFin rfl).symm ⟨w, h⟩)
  left_inv x := by
    rcases x with u | w
    · change Sum.inl ((ρ.keptSquares.orderIsoOfFin rfl).symm
        ⟨(ρ.keptSquares.orderIsoOfFin rfl u).1, (ρ.keptSquares.orderIsoOfFin rfl u).2⟩) = Sum.inl u
      rw [Subtype.coe_eta]
      exact congrArg Sum.inl ((ρ.keptSquares.orderIsoOfFin rfl).symm_apply_apply u)
    · change Sum.inr ((ρ.keptCircles.orderIsoOfFin rfl).symm
        ⟨(ρ.keptCircles.orderIsoOfFin rfl w).1, (ρ.keptCircles.orderIsoOfFin rfl w).2⟩) = Sum.inr w
      rw [Subtype.coe_eta]
      exact congrArg Sum.inr ((ρ.keptCircles.orderIsoOfFin rfl).symm_apply_apply w)
  right_inv x := by
    rcases x with ⟨u | w, h⟩
    · change (⟨.inl ((ρ.keptSquares.orderIsoOfFin rfl) ((ρ.keptSquares.orderIsoOfFin rfl).symm
        ⟨u, h⟩)).1, _⟩ : {x : ρ.Vertex // IsKept ρ x}) = ⟨.inl u, h⟩
      simp only [OrderIso.apply_symm_apply]
    · change (⟨.inr ((ρ.keptCircles.orderIsoOfFin rfl) ((ρ.keptCircles.orderIsoOfFin rfl).symm
        ⟨w, h⟩)).1, _⟩ : {x : ρ.Vertex // IsKept ρ x}) = ⟨.inr w, h⟩
      simp only [OrderIso.apply_symm_apply]

/-- `pruneVertexEquiv` preserves the kind of a vertex. -/
theorem pruneVertexEquiv_isLeft (ρ : BipartiteShape) (x : ρ.prune.Vertex) :
    (pruneVertexEquiv ρ x).1.isLeft = x.isLeft := by
  rcases x with u | w <;> rfl

/-- Two vertices of the pruned shape are adjacent iff the corresponding kept vertices are. -/
theorem prune_adjacent_iff (ρ : BipartiteShape) (x y : ρ.prune.Vertex) :
    ρ.prune.Adjacent x y ↔ ρ.Adjacent (pruneVertexEquiv ρ x).1 (pruneVertexEquiv ρ y).1 := by
  rcases x with a | a <;> rcases y with b | b <;> exact Iff.rfl

end BipartiteShape

/-! ## Reachability and fresh circles -/

namespace PatternExpansion

open BipartiteShape GeometricWord

/-- Circles sharing a square have the same reachability. -/
theorem reach_iff_of_index_pos {ρ : BipartiteShape} (s : Fin ρ.squares) {c c' : Fin ρ.circles}
    (h : 0 < ρ.index s c) (h' : 0 < ρ.index s c') : Reach ρ c ↔ Reach ρ c' :=
  ⟨fun hc => Reach.step s hc h h', fun hc => Reach.step s hc h' h⟩

/-- A reachable circle other than the left boundary makes the left boundary active. -/
theorem eq_left_or_exists_index_left_pos_of_reach {ρ : BipartiteShape} {c : Fin ρ.circles}
    (h : Reach ρ c) : c = ρ.left ∨ ∃ u, 0 < ρ.index u ρ.left := by
  induction h with
  | base => exact Or.inl rfl
  | @step c c' s _ h1 _ ih =>
    rcases ih with hc | hc
    · exact Or.inr ⟨s, hc ▸ h1⟩
    · exact Or.inr hc

/-- A reachable circle other than the left boundary is active. -/
theorem eq_left_or_exists_index_pos_of_reach {ρ : BipartiteShape} {c : Fin ρ.circles}
    (h : Reach ρ c) : c = ρ.left ∨ ∃ u, 0 < ρ.index u c := by
  cases h with
  | base => exact Or.inl rfl
  | step s _ _ h2 => exact Or.inr ⟨s, h2⟩

/-- A circle of `addCircle` off the old ones is isolated. -/
theorem addCircle_index_eq_zero_of_forall_succ_ne (σ : BipartiteShape) (u : Fin σ.squares)
    (w' : Fin (σ.circles + 1)) (h : ∀ w : Fin σ.circles, w.succ ≠ w') :
    σ.addCircle.index u w' = 0 := by
  rcases Fin.eq_zero_or_eq_succ w' with rfl | ⟨w, rfl⟩
  · rfl
  · exact absurd rfl (h w)

/-- The two circles of `addCircle (addCircle σ)` off the old ones are isolated. -/
theorem addCircle_addCircle_index_eq_zero_of_forall_succ_succ_ne (σ : BipartiteShape)
    (u : Fin σ.squares) (w' : Fin (σ.circles + 1 + 1))
    (h : ∀ w : Fin σ.circles, w.succ.succ ≠ w') :
    σ.addCircle.addCircle.index u w' = 0 := by
  rcases Fin.eq_zero_or_eq_succ w' with rfl | ⟨w, rfl⟩
  · rfl
  · rcases Fin.eq_zero_or_eq_succ w with rfl | ⟨w₂, rfl⟩
    · rfl
    · exact absurd rfl (h w₂)

end PatternExpansion

end EllipsoidFitting.Graph
