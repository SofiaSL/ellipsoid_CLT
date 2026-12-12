import proof.shape.surgery
import graph.wrap

/-!
# Pattern expansion of `P(M_σ)` into Hermite shapes

One generic theorem over a pattern type, proved by three elementary one-label splits
(`sum_sample_split`, `sum_coord_split`, `sum_circle_stage`). A fresh vertex is an *isolated*
`BipartiteShape` vertex, and a merged vertex is an existing vertex. The four lift factors
`v a i · v a j · v a (c L) · v a (c R)` are kept as a *decoration* of the decorated square
(`dmatrix`). They are absorbed one factor at a time by
`x · h_n = h_{n+1} + (n/d) h_{n-1}` (`dmatrix_eq_sum`), and the isolated vertices that remain are
pruned with their exact falling-factorial counts. For every `BipartiteShape σ`:

  `offdiagLiftConstraint_eq_patterns : P(M_σ) = offDiag (Σ_{π : Pattern σ} dmatrix π)`
  `offdiagLiftConstraint_eq_terms    : P(M_σ) = Σ_{π, b} termCoeff π b • M(termShape π b)`

Invalid raise/lower choices have coefficient zero. A valid linearization changes the row sum by the
raises minus the lowerings, and each entry by `h − 2·low` for some `low ≤ h`, where `h` counts the
decorations at it. Any linearization raises an entry by at most `h` (`linIndex_le_add_card`). If
every entry plus its number of decorations is at most `M + 1`, a coefficient is at most
`(M/d)^{lowerings}` in absolute value (`abs_linCoeff_le`).
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

namespace PatternExpansion

private def headTailEquiv (n : ℕ) (α : Type*) :
    (Fin (n + 1) ↪ α) ≃ Σ a : α, {s : Fin n ↪ α // a ∉ Set.range s} where
  toFun S := ⟨S 0, Fin.Embedding.tail S, by
    rintro ⟨b, hb⟩
    have hh := congrArg Fin.val (S.injective hb)
    change (b : ℕ) + 1 = 0 at hh
    omega⟩
  invFun p := Fin.Embedding.cons p.2.val p.2.property
  left_inv S := by
    apply Function.Embedding.ext
    intro b
    refine Fin.cases ?_ (fun r => ?_) b
    · rfl
    · rfl
  right_inv p := by
    rcases p with ⟨a, s, hs⟩
    rfl

/-- Sum over an extended injective labeling = sum over a fresh first label. -/
theorem sum_cons_eq {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (G : α → (Fin n ↪ α) → ℝ) :
    (∑ S : Fin (n + 1) ↪ α, G (S 0) (Fin.Embedding.tail S)) =
      ∑ a : α, ∑ s : Fin n ↪ α, if a ∉ Set.range s then G a s else 0 := by
  calc
    _ = ∑ p : Σ a : α, {s : Fin n ↪ α // a ∉ Set.range s}, G p.1 p.2.val :=
        Fintype.sum_equiv (headTailEquiv n α) _ _ (fun _ => rfl)
    _ = ∑ a : α, ∑ s : {s : Fin n ↪ α // a ∉ Set.range s}, G a s.val := Fintype.sum_sigma _
    _ = _ := Finset.sum_congr rfl fun a _ => by
        rw [← Finset.sum_filter]
        exact (Finset.sum_subtype _ (by simp) (G a)).symm

/-- The sum of `F` over the labels in the range of `s` is the sum of `F (s t)` over the old
vertices `t`: a repeated label is carried by a unique old vertex. -/
theorem sum_mem_range {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (s : Fin n ↪ α) (F : α → ℝ) :
    (∑ a : α, if a ∈ Set.range s then F a else 0) = ∑ t : Fin n, F (s t) := by
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (fun a => a ∈ Set.range s) = Finset.univ.map s := by
    ext a
    simp [Set.mem_range]
  rw [h, Finset.sum_map]

theorem sum_sample_split {m n : ℕ} (F : Fin m → (Fin n ↪ Fin m) → ℝ) :
    (∑ a : Fin m, ∑ s : Fin n ↪ Fin m, F a s) =
      (∑ S : Fin (n + 1) ↪ Fin m, F (S 0) (Fin.Embedding.tail S)) +
        ∑ t : Fin n, ∑ s : Fin n ↪ Fin m, F (s t) s := by
  have hsplit : ∀ a (s : Fin n ↪ Fin m), F a s =
      (if a ∉ Set.range s then F a s else 0) + (if a ∈ Set.range s then F a s else 0) := by
    intro a s
    by_cases h : a ∈ Set.range s <;> simp [h]
  have h1 : (∑ a : Fin m, ∑ s : Fin n ↪ Fin m, F a s) =
      (∑ a : Fin m, ∑ s : Fin n ↪ Fin m, if a ∉ Set.range s then F a s else 0) +
        ∑ a : Fin m, ∑ s : Fin n ↪ Fin m, if a ∈ Set.range s then F a s else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun s _ => hsplit a s))
  have h2 : (∑ a : Fin m, ∑ s : Fin n ↪ Fin m, if a ∈ Set.range s then F a s else 0) =
      ∑ t : Fin n, ∑ s : Fin n ↪ Fin m, F (s t) s := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun t s => F (s t) s)]
    exact Finset.sum_congr rfl (fun s _ => sum_mem_range s (fun a => F a s))
  rw [h1, h2, sum_cons_eq]

theorem sum_coord_split {d n : ℕ} (i : Fin d) (F : Fin d → (Fin n ↪ Fin d) → ℝ) :
    (∑ c : Fin n ↪ Fin d, F i c) =
      (∑ C : Fin (n + 1) ↪ Fin d, if C 0 = i then F (C 0) (Fin.Embedding.tail C) else 0) +
        ∑ x : Fin n, ∑ c : Fin n ↪ Fin d, if c x = i then F (c x) c else 0 := by
  have hfresh : (∑ a : Fin d, ∑ s : Fin n ↪ Fin d,
      if a ∉ Set.range s then (if a = i then F a s else 0) else 0) =
      ∑ s : Fin n ↪ Fin d, if i ∉ Set.range s then F i s else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have : ∀ a, (if a ∉ Set.range s then (if a = i then F a s else 0) else 0) =
        if a = i then (if i ∉ Set.range s then F i s else 0) else 0 := by
      intro a
      by_cases ha : a = i
      · subst ha; simp
      · simp [ha]
    simp_rw [this]
    simp
  have hold : (∑ x : Fin n, ∑ c : Fin n ↪ Fin d, if c x = i then F (c x) c else 0) =
      ∑ c : Fin n ↪ Fin d, if i ∈ Set.range c then F i c else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases hi : i ∈ Set.range c
    · obtain ⟨x₀, hx₀⟩ := hi
      rw [ite_eq_left ⟨x₀, hx₀⟩]
      have : ∀ x, (if c x = i then F (c x) c else 0) = if x = x₀ then F i c else 0 := by
        intro x
        by_cases hx : x = x₀
        · subst hx; simp [hx₀]
        · have : c x ≠ i := fun h => hx (c.injective (h.trans hx₀.symm))
          simp [hx, this]
      simp_rw [this]
      simp
    · rw [ite_eq_right hi]
      refine Finset.sum_eq_zero (fun x _ => ?_)
      have : c x ≠ i := fun h => hi ⟨x, h⟩
      simp [this]
  have hc := sum_cons_eq (fun a s => if a = i then F a s else 0)
  calc (∑ c : Fin n ↪ Fin d, F i c)
      = (∑ s : Fin n ↪ Fin d, if i ∉ Set.range s then F i s else 0) +
          ∑ c : Fin n ↪ Fin d, if i ∈ Set.range c then F i c else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        by_cases hi : i ∈ Set.range c <;> simp [hi]
    _ = _ := by rw [hc, hfresh, hold]

end PatternExpansion

/-! ## Decorated matrices -/

namespace BipartiteShape

variable {d m : ℕ}

/-- The decorated matrix: the matrix of `σ` with the extra lift factors `∏ₜ v_{s(u)}(c(D t))` of the
decorations `D` at the square `u`. -/
noncomputable def dmatrix (σ : BipartiteShape) {k : ℕ} (u : Fin σ.squares)
    (D : Fin k → Fin σ.circles) (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => ∑ s : Fin σ.squares ↪ Fin m, ∑ c : Fin σ.circles ↪ Fin d,
    if c σ.left = i ∧ c σ.right = j then
      (∏ t, v (s u) (c (D t))) * σ.labelingWeight v s c else 0

/-- The decorated labeling sum with all shape data explicit: every row operation keeps the
labeling types fixed, which avoids dependent rewriting. -/
private noncomputable def dsum {S C : ℕ} (v : Fin m → Fin d → ℝ) (L R : Fin C)
    (idx : Fin S → Fin C → ℕ) (u : Fin S) {k : ℕ} (D : Fin k → Fin C) : Mat d :=
  fun i j => ∑ s : Fin S ↪ Fin m, ∑ c : Fin C ↪ Fin d,
    if c L = i ∧ c R = j then
      (∏ t, v (s u) (c (D t))) * wt d (fun u' w' => v (s u') (c w')) idx else 0

private def rowSet {S C : ℕ} (idx : Fin S → Fin C → ℕ) (u : Fin S) (r : Fin C → ℕ) :
    Fin S → Fin C → ℕ :=
  fun u' w => if u' = u then r w else idx u' w

private theorem rowSet_self {S C : ℕ} (idx : Fin S → Fin C → ℕ) (u : Fin S) (r : Fin C → ℕ) :
    rowSet idx u r u = r := by
  funext w; simp [rowSet]

private theorem rowSet_rowSet {S C : ℕ} (idx : Fin S → Fin C → ℕ) (u : Fin S)
    (r r' : Fin C → ℕ) : rowSet (rowSet idx u r) u r' = rowSet idx u r' := by
  funext u' w; by_cases h : u' = u <;> simp [rowSet, h]

private theorem rowSet_index {S C : ℕ} (idx : Fin S → Fin C → ℕ) (u : Fin S) :
    rowSet idx u (idx u) = idx := by
  funext u' w; by_cases h : u' = u <;> simp [rowSet, h]

private theorem dsum_succ {S C : ℕ} (v : Fin m → Fin d → ℝ) (L R : Fin C)
    (idx : Fin S → Fin C → ℕ) (u : Fin S) {k : ℕ} (D : Fin (k + 1) → Fin C) :
    dsum v L R idx u D =
      dsum v L R (rowSet idx u (Function.update (idx u) (D 0) (idx u (D 0) + 1))) u
          (Fin.tail D) +
        ((idx u (D 0) : ℝ) / d) •
          dsum v L R (rowSet idx u (Function.update (idx u) (D 0) (idx u (D 0) - 1))) u
            (Fin.tail D) := by
  ext i j
  simp only [dsum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  by_cases hb : c L = i ∧ c R = j
  · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left hb, Fin.prod_univ_succ]
    have hw : v (s u) (c (D 0)) * wt d (fun u' w' => v (s u') (c w')) idx =
        wt d (fun u' w' => v (s u') (c w'))
            (rowSet idx u (Function.update (idx u) (D 0) (idx u (D 0) + 1))) +
          ((idx u (D 0) : ℝ) / d) * wt d (fun u' w' => v (s u') (c w'))
            (rowSet idx u (Function.update (idx u) (D 0) (idx u (D 0) - 1))) :=
      wt_mul_coord d (fun u' w' => v (s u') (c w')) idx u (D 0)
    simp only [Fin.tail]
    linear_combination (∏ i : Fin k, v (s u) (c (D i.succ))) * hw
  · rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right hb]
    ring

theorem dmatrix_zero (σ : BipartiteShape) (u : Fin σ.squares) (D : Fin 0 → Fin σ.circles)
    (v : Fin m → Fin d → ℝ) : σ.dmatrix u D v = σ.matrix v := by
  ext i j
  simp [dmatrix, matrix]

/-- The row after absorbing the decorations `D` with raise/lower choices `b`. -/
def linIndex {n : ℕ} : (k : ℕ) → (Fin n → ℕ) → (Fin k → Fin n) → (Fin k → Bool) → (Fin n → ℕ)
  | 0, r, _, _ => r
  | k + 1, r, D, b =>
      linIndex k (Function.update r (D 0) (if b 0 then r (D 0) + 1 else r (D 0) - 1))
        (Fin.tail D) (Fin.tail b)

/-- The coefficient of absorbing the decorations `D` into the row `r` with the raise/lower choices
`b`: a lowering at the current index `n` costs `n/d`. -/
noncomputable def linCoeff (d : ℕ) {n : ℕ} :
    (k : ℕ) → (Fin n → ℕ) → (Fin k → Fin n) → (Fin k → Bool) → ℝ
  | 0, _, _, _ => 1
  | k + 1, r, D, b =>
      (if b 0 then 1 else (r (D 0) : ℝ) / d) *
        linCoeff d k (Function.update r (D 0) (if b 0 then r (D 0) + 1 else r (D 0) - 1))
          (Fin.tail D) (Fin.tail b)

/-- Linearizing raises an entry by at most the number of decorations at it. -/
theorem linIndex_le_add_card {n : ℕ} :
    ∀ (k : ℕ) (r : Fin n → ℕ) (D : Fin k → Fin n) (b : Fin k → Bool) (w : Fin n),
      linIndex k r D b w ≤ r w + (Finset.univ.filter fun t => D t = w).card
  | 0, r, _, _, w => by simp [linIndex]
  | k + 1, r, D, b, w => by
      show linIndex k (Function.update r (D 0) (if b 0 then r (D 0) + 1 else r (D 0) - 1))
        (Fin.tail D) (Fin.tail b) w ≤ _
      have h1 := linIndex_le_add_card k
        (Function.update r (D 0) (if b 0 then r (D 0) + 1 else r (D 0) - 1))
        (Fin.tail D) (Fin.tail b) w
      have h2 : Function.update r (D 0) (if b 0 then r (D 0) + 1 else r (D 0) - 1) w ≤
          r w + (if D 0 = w then 1 else 0) := by
        by_cases hw : D 0 = w
        · subst hw
          rw [Function.update_self, ite_eq_left rfl]
          split_ifs <;> omega
        · rw [Function.update_of_ne (Ne.symm hw), ite_eq_right hw]
          omega
      have htail : (Finset.univ.filter fun t : Fin k => Fin.tail D t = w).card =
          (Finset.univ.filter fun t : Fin k => D t.succ = w).card := rfl
      rw [Fin.card_filter_univ_succ' (fun t => D t = w)]
      omega

/-- If every entry of `r` plus its number of decorations is at most `M + 1`, then
`|linCoeff| ≤ (M/d)^(lowerings)`: every lowering happens at a current index `≤ M`. -/
theorem abs_linCoeff_le (d M : ℕ) {n : ℕ} :
    ∀ (k : ℕ) (r : Fin n → ℕ) (D : Fin k → Fin n) (b : Fin k → Bool),
      (∀ w, r w + (Finset.univ.filter fun t => D t = w).card ≤ M + 1) →
      |linCoeff d k r D b| ≤ ((M : ℝ) / d) ^ (Finset.univ.filter fun t => b t = false).card
  | 0, _, _, b, _ => by
      have h0 : (Finset.univ.filter fun t : Fin 0 => b t = false).card = 0 := by simp
      rw [h0, pow_zero]
      show |(1 : ℝ)| ≤ 1
      rw [abs_one]
  | k + 1, r, D, b, h => by
      have hD0 : r (D 0) ≤ M := by
        have h0 := h (D 0)
        rw [Fin.card_filter_univ_succ' (fun t => D t = D 0)] at h0
        have h1 : (if D 0 = D 0 then 1 else 0) = 1 := ite_eq_left rfl
        omega
      have hIH := abs_linCoeff_le d M k
        (Function.update r (D 0) (if b 0 then r (D 0) + 1 else r (D 0) - 1))
        (Fin.tail D) (Fin.tail b) (by
          intro w
          have hw := h w
          rw [Fin.card_filter_univ_succ' (fun t => D t = w)] at hw
          have hu : Function.update r (D 0) (if b 0 then r (D 0) + 1 else r (D 0) - 1) w ≤
              r w + (if D 0 = w then 1 else 0) := by
            by_cases h0w : D 0 = w
            · subst h0w
              rw [Function.update_self, ite_eq_left rfl]
              split_ifs <;> omega
            · rw [Function.update_of_ne (Ne.symm h0w), ite_eq_right h0w]
              omega
          have htail : (Finset.univ.filter fun t : Fin k => Fin.tail D t = w).card =
              (Finset.univ.filter fun t : Fin k => D t.succ = w).card := rfl
          omega)
      have htail : (Finset.univ.filter fun t : Fin k => Fin.tail b t = false).card =
          (Finset.univ.filter fun t : Fin k => b t.succ = false).card := rfl
      rw [htail] at hIH
      show |(if b 0 then 1 else (r (D 0) : ℝ) / d) *
          linCoeff d k (Function.update r (D 0) (if b 0 then r (D 0) + 1 else r (D 0) - 1))
            (Fin.tail D) (Fin.tail b)| ≤ _
      rw [abs_mul, Fin.card_filter_univ_succ' (fun t => b t = false), pow_add]
      refine mul_le_mul ?_ hIH (abs_nonneg _) (by positivity)
      cases hb : b 0
      · have e1 : (if false = true then (1 : ℝ) else (r (D 0) : ℝ) / d) = (r (D 0) : ℝ) / d :=
          ite_eq_right (by decide)
        have e2 : (if false = false then 1 else 0) = 1 := ite_eq_left rfl
        rw [e1, e2, pow_one, abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hD0) (Nat.cast_nonneg _)
      · have e1 : (if true = true then (1 : ℝ) else (r (D 0) : ℝ) / d) = 1 := ite_eq_left rfl
        have e2 : (if true = false then 1 else 0) = 0 := ite_eq_right (by decide)
        rw [e1, e2, pow_zero, abs_one]

private theorem sum_fin_succ_bool {k : ℕ} (f : (Fin (k + 1) → Bool) → Mat d) :
    (∑ b : Fin (k + 1) → Bool, f b) =
      (∑ b : Fin k → Bool, f (Fin.cons true b)) + ∑ b : Fin k → Bool, f (Fin.cons false b) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool)) (fun p => f (Fin.cons p.1 p.2)) f
    (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool]

private theorem dsum_eq_sum {S C : ℕ} (v : Fin m → Fin d → ℝ) (L R : Fin C) (u : Fin S) :
    ∀ {k : ℕ} (idx : Fin S → Fin C → ℕ) (D : Fin k → Fin C),
      dsum v L R idx u D = ∑ b : Fin k → Bool,
        linCoeff d k (idx u) D b • dsum v L R (rowSet idx u (linIndex k (idx u) D b)) u
          (Fin.elim0 : Fin 0 → Fin C)
  | 0, idx, D => by
      rw [Fintype.sum_unique]
      simp only [linCoeff, linIndex, rowSet_index, one_smul]
      ext i j
      simp [dsum]
  | k + 1, idx, D => by
      rw [dsum_succ, dsum_eq_sum v L R u _ (Fin.tail D), dsum_eq_sum v L R u _ (Fin.tail D),
        sum_fin_succ_bool, Finset.smul_sum]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl (fun b _ => ?_)
        simp [linCoeff, linIndex, rowSet_self, rowSet_rowSet]
      · refine Finset.sum_congr rfl (fun b _ => ?_)
        simp [linCoeff, linIndex, rowSet_self, rowSet_rowSet, smul_smul]

theorem dmatrix_eq_sum (σ : BipartiteShape) (u : Fin σ.squares) {k : ℕ}
    (D : Fin k → Fin σ.circles) (v : Fin m → Fin d → ℝ) :
    σ.dmatrix u D v = ∑ b : Fin k → Bool,
      linCoeff d k (σ.index u) D b • (σ.setRow u (linIndex k (σ.index u) D b)).matrix v := by
  rw [show σ.dmatrix u D v = dsum v σ.left σ.right σ.index u D from rfl, dsum_eq_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [← dmatrix_zero (σ.setRow u (linIndex k (σ.index u) D b)) u Fin.elim0 v]
  rfl

end BipartiteShape

/-! ## The pattern expansion -/

namespace PatternExpansion

open BipartiteShape WrapTelescope

variable {d m : ℕ}

/-- A lift pattern of `σ`: the lift sample (an old square, or `none` when fresh) and the outer
labels `i`, `j` (old circles, or `none` when fresh). -/
abbrev Pattern (σ : BipartiteShape) :=
  Option (Fin σ.squares) × Option (Fin σ.circles) × Option (Fin σ.circles)

/-- A shape with a decorated square and four decorated circles. -/
structure Decorated where
  shape : BipartiteShape
  sq : Fin shape.squares
  dec : Fin 4 → Fin shape.circles

/-- The decorated shape of a pattern: the fresh vertices are added in position `0`, the new boundary
is `(i, j)` and the decorations are `i, j, L, R` at the lift sample. -/
def decorated (σ : BipartiteShape) : Pattern σ → Decorated
  | (none, none, none) =>
      ⟨σ.addSquare.addCircle.addCircle.withBoundary (0 : Fin (σ.circles + 1 + 1))
          (1 : Fin (σ.circles + 1 + 1)), (0 : Fin (σ.squares + 1)),
        ![(0 : Fin (σ.circles + 1 + 1)), (1 : Fin (σ.circles + 1 + 1)), σ.left.succ.succ,
          σ.right.succ.succ]⟩
  | (none, some x, none) =>
      ⟨σ.addSquare.addCircle.withBoundary x.succ (0 : Fin (σ.circles + 1)),
        (0 : Fin (σ.squares + 1)), ![x.succ, (0 : Fin (σ.circles + 1)), σ.left.succ, σ.right.succ]⟩
  | (none, none, some y) =>
      ⟨σ.addSquare.addCircle.withBoundary (0 : Fin (σ.circles + 1)) y.succ,
        (0 : Fin (σ.squares + 1)), ![(0 : Fin (σ.circles + 1)), y.succ, σ.left.succ, σ.right.succ]⟩
  | (none, some x, some y) =>
      ⟨σ.addSquare.withBoundary x y, (0 : Fin (σ.squares + 1)), ![x, y, σ.left, σ.right]⟩
  | (some t, none, none) =>
      ⟨σ.addCircle.addCircle.withBoundary (0 : Fin (σ.circles + 1 + 1))
          (1 : Fin (σ.circles + 1 + 1)), t,
        ![(0 : Fin (σ.circles + 1 + 1)), (1 : Fin (σ.circles + 1 + 1)), σ.left.succ.succ,
          σ.right.succ.succ]⟩
  | (some t, some x, none) =>
      ⟨σ.addCircle.withBoundary x.succ (0 : Fin (σ.circles + 1)), t,
        ![x.succ, (0 : Fin (σ.circles + 1)), σ.left.succ, σ.right.succ]⟩
  | (some t, none, some y) =>
      ⟨σ.addCircle.withBoundary (0 : Fin (σ.circles + 1)) y.succ, t,
        ![(0 : Fin (σ.circles + 1)), y.succ, σ.left.succ, σ.right.succ]⟩
  | (some t, some x, some y) => ⟨σ.withBoundary x y, t, ![x, y, σ.left, σ.right]⟩

/-- The new boundary of the decorated shape is `(dec 0, dec 1)`. -/
theorem decorated_boundary_eq_dec (σ : BipartiteShape) :
    ∀ π : Pattern σ, (decorated σ π).shape.left = (decorated σ π).dec 0 ∧
      (decorated σ π).shape.right = (decorated σ π).dec 1 := by
  rintro ⟨_ | t, _ | x, _ | y⟩ <;> exact ⟨rfl, rfl⟩

/-- For admissible `σ`, every square of the decorated shape other than the decorated one is an old,
active square. -/
theorem decorated_square_active (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ) :
    ∀ (π : Pattern σ) (u : Fin (decorated σ π).shape.squares), u ≠ (decorated σ π).sq →
      ∃ w, (decorated σ π).shape.index u w ≠ 0 := by
  rintro ⟨_ | t, _ | x, _ | y⟩ u hu
  · obtain ⟨s, rfl⟩ := (Fin.exists_succ_eq (n := σ.squares)).mpr hu
    obtain ⟨c, hc⟩ := hσ.square_active s
    exact ⟨c.succ.succ, hc⟩
  · obtain ⟨s, rfl⟩ := (Fin.exists_succ_eq (n := σ.squares)).mpr hu
    obtain ⟨c, hc⟩ := hσ.square_active s
    exact ⟨c.succ, hc⟩
  · obtain ⟨s, rfl⟩ := (Fin.exists_succ_eq (n := σ.squares)).mpr hu
    obtain ⟨c, hc⟩ := hσ.square_active s
    exact ⟨c.succ, hc⟩
  · obtain ⟨s, rfl⟩ := (Fin.exists_succ_eq (n := σ.squares)).mpr hu
    obtain ⟨c, hc⟩ := hσ.square_active s
    exact ⟨c, hc⟩
  · obtain ⟨c, hc⟩ := hσ.square_active u
    exact ⟨c.succ.succ, hc⟩
  · obtain ⟨c, hc⟩ := hσ.square_active u
    exact ⟨c.succ, hc⟩
  · obtain ⟨c, hc⟩ := hσ.square_active u
    exact ⟨c.succ, hc⟩
  · obtain ⟨c, hc⟩ := hσ.square_active u
    exact ⟨c, hc⟩

/-- For admissible `σ`, a circle of the decorated shape other than the new boundary is an old
circle: it has an active edge, at an old square when the sample is fresh. -/
theorem exists_index_ne_zero_of_ne_dec (σ : BipartiteShape)
    (hσ : GeometricWord.Admissible σ) :
    ∀ (π : Pattern σ) (w : Fin (decorated σ π).shape.circles), w ≠ (decorated σ π).dec 0 →
      w ≠ (decorated σ π).dec 1 →
        ∃ u, (decorated σ π).shape.index u w ≠ 0 ∧ (π.1 = none → u ≠ (decorated σ π).sq) := by
  rintro ⟨_ | t, _ | x, _ | y⟩ w h0 h1
  · obtain ⟨w', rfl⟩ := (Fin.exists_succ_eq (n := σ.circles + 1)).mpr h0
    have h1' : w' ≠ 0 := by
      intro h
      subst h
      exact h1 rfl
    obtain ⟨c, rfl⟩ := (Fin.exists_succ_eq (n := σ.circles)).mpr h1'
    obtain ⟨s, hs⟩ := hσ.circle_active c
    exact ⟨s.succ, hs, fun _ => Fin.succ_ne_zero s⟩
  · obtain ⟨c, rfl⟩ := (Fin.exists_succ_eq (n := σ.circles)).mpr h0
    obtain ⟨s, hs⟩ := hσ.circle_active c
    exact ⟨s.succ, hs, fun _ => Fin.succ_ne_zero s⟩
  · obtain ⟨c, rfl⟩ := (Fin.exists_succ_eq (n := σ.circles)).mpr h1
    obtain ⟨s, hs⟩ := hσ.circle_active c
    exact ⟨s.succ, hs, fun _ => Fin.succ_ne_zero s⟩
  · obtain ⟨s, hs⟩ := hσ.circle_active w
    exact ⟨s.succ, hs, fun _ => Fin.succ_ne_zero s⟩
  · obtain ⟨w', rfl⟩ := (Fin.exists_succ_eq (n := σ.circles + 1)).mpr h0
    have h1' : w' ≠ 0 := by
      intro h
      subst h
      exact h1 rfl
    obtain ⟨c, rfl⟩ := (Fin.exists_succ_eq (n := σ.circles)).mpr h1'
    obtain ⟨s, hs⟩ := hσ.circle_active c
    exact ⟨s, hs, fun h => by simp at h⟩
  · obtain ⟨c, rfl⟩ := (Fin.exists_succ_eq (n := σ.circles)).mpr h0
    obtain ⟨s, hs⟩ := hσ.circle_active c
    exact ⟨s, hs, fun h => by simp at h⟩
  · obtain ⟨c, rfl⟩ := (Fin.exists_succ_eq (n := σ.circles)).mpr h1
    obtain ⟨s, hs⟩ := hσ.circle_active c
    exact ⟨s, hs, fun h => by simp at h⟩
  · obtain ⟨s, hs⟩ := hσ.circle_active w
    exact ⟨s, hs, fun h => by simp at h⟩

/-- Number of fresh squares of a pattern (the new decorated square, numbered first). -/
def freshSquares {σ : BipartiteShape} (π : Pattern σ) : ℕ := if π.1 = none then 1 else 0

/-- Number of fresh circles of a pattern (fresh outer labels `i`, `j`, numbered first). -/
def freshCircles {σ : BipartiteShape} (π : Pattern σ) : ℕ :=
  (if π.2.1 = none then 1 else 0) + (if π.2.2 = none then 1 else 0)

theorem decorated_squares (σ : BipartiteShape) (π : Pattern σ) :
    (decorated σ π).shape.squares = σ.squares + freshSquares π := by
  rcases π with ⟨_ | t, _ | x, _ | y⟩ <;> rfl

theorem decorated_circles (σ : BipartiteShape) (π : Pattern σ) :
    (decorated σ π).shape.circles = σ.circles + freshCircles π := by
  rcases π with ⟨_ | t, _ | x, _ | y⟩ <;> rfl

/-- The decorated matrix of a pattern. -/
noncomputable def patternMatrix (σ : BipartiteShape) (π : Pattern σ) (v : Fin m → Fin d → ℝ) :
    Mat d :=
  (decorated σ π).shape.dmatrix (decorated σ π).sq (decorated σ π).dec v

theorem offdiagLiftConstraint_matrix_apply (σ : BipartiteShape) (v : Fin m → Fin d → ℝ)
    (i j : Fin d) (hij : i ≠ j) :
    offdiagLiftConstraint v (σ.matrix v) i j =
      ∑ a : Fin m, ∑ s : Fin σ.squares ↪ Fin m, ∑ c : Fin σ.circles ↪ Fin d,
        v a i * v a j * v a (c σ.left) * v a (c σ.right) * σ.labelingWeight v s c := by
  rw [offdiagLiftConstraint_apply]
  simp only [SeedAlgebra.seedOffDiag, ite_eq_right hij, liftMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    WrapProductBridge.constraint_graph_labeling_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun s _ =>
    Finset.sum_congr rfl (fun c _ => by ring)))

/-! ### The circle stage: both outer labels, against a fixed injective labeling -/

/-- The circle stage with both outer labels fresh. -/
noncomputable def T1 {n : ℕ} (i j : Fin d) (L R : Fin n) (x : Fin d → ℝ)
    (W : (Fin n ↪ Fin d) → ℝ) : ℝ :=
  ∑ C : Fin (n + 1 + 1) ↪ Fin d, if C 0 = i ∧ C 1 = j then
    x (C 0) * x (C 1) * x (C L.succ.succ) * x (C R.succ.succ) *
      W (Fin.Embedding.tail (Fin.Embedding.tail C)) else 0

/-- The circle stage with `i` fresh and `j` an old circle. -/
noncomputable def T2 {n : ℕ} (i j : Fin d) (L R : Fin n) (x : Fin d → ℝ)
    (W : (Fin n ↪ Fin d) → ℝ) : ℝ :=
  ∑ y : Fin n, ∑ C : Fin (n + 1) ↪ Fin d, if C 0 = i ∧ C y.succ = j then
    x (C 0) * x (C y.succ) * x (C L.succ) * x (C R.succ) * W (Fin.Embedding.tail C) else 0

/-- The circle stage with `i` an old circle and `j` fresh. -/
noncomputable def T3 {n : ℕ} (i j : Fin d) (L R : Fin n) (x : Fin d → ℝ)
    (W : (Fin n ↪ Fin d) → ℝ) : ℝ :=
  ∑ z : Fin n, ∑ C : Fin (n + 1) ↪ Fin d, if C z.succ = i ∧ C 0 = j then
    x (C z.succ) * x (C 0) * x (C L.succ) * x (C R.succ) * W (Fin.Embedding.tail C) else 0

/-- The circle stage with both outer labels old circles. -/
noncomputable def T4 {n : ℕ} (i j : Fin d) (L R : Fin n) (x : Fin d → ℝ)
    (W : (Fin n ↪ Fin d) → ℝ) : ℝ :=
  ∑ z : Fin n, ∑ y : Fin n, ∑ c : Fin n ↪ Fin d, if c z = i ∧ c y = j then
    x (c z) * x (c y) * x (c L) * x (c R) * W c else 0

theorem sum_circle_stage {n : ℕ} (i j : Fin d) (hij : i ≠ j) (L R : Fin n) (x : Fin d → ℝ)
    (W : (Fin n ↪ Fin d) → ℝ) :
    (∑ c : Fin n ↪ Fin d, x i * x j * x (c L) * x (c R) * W c) =
      T1 i j L R x W + T2 i j L R x W + T3 i j L R x W + T4 i j L R x W := by
  rw [sum_coord_split j (fun j' c => x i * x j' * x (c L) * x (c R) * W c)]
  rw [sum_coord_split i (fun i' (C : Fin (n + 1) ↪ Fin d) => if C 0 = j then
    x i' * x (C 0) * x ((Fin.Embedding.tail C) L) * x ((Fin.Embedding.tail C) R) *
      W (Fin.Embedding.tail C) else 0)]
  have h2 : ∀ y : Fin n, (∑ c : Fin n ↪ Fin d,
      if c y = j then x i * x (c y) * x (c L) * x (c R) * W c else 0) =
      (∑ C : Fin (n + 1) ↪ Fin d, if C 0 = i then
        (if (Fin.Embedding.tail C) y = j then
          x (C 0) * x ((Fin.Embedding.tail C) y) * x ((Fin.Embedding.tail C) L) *
            x ((Fin.Embedding.tail C) R) * W (Fin.Embedding.tail C) else 0) else 0) +
      ∑ z : Fin n, ∑ c : Fin n ↪ Fin d, if c z = i then
        (if c y = j then x (c z) * x (c y) * x (c L) * x (c R) * W c else 0) else 0 :=
    fun y => sum_coord_split i (fun i' c => if c y = j then
      x i' * x (c y) * x (c L) * x (c R) * W c else 0)
  simp_rw [h2]
  rw [Finset.sum_add_distrib, Fin.sum_univ_succ]
  have hzero : (∑ C : Fin (n + 1) ↪ Fin d, if C 0 = i then
      (if C 0 = j then x (C 0) * x (C 0) * x ((Fin.Embedding.tail C) L) *
        x ((Fin.Embedding.tail C) R) * W (Fin.Embedding.tail C) else 0) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun C _ => ?_)
    by_cases h : C 0 = i
    · have : C 0 ≠ j := fun h' => hij (h.symm.trans h')
      rw [ite_eq_left h, ite_eq_right this]
    · rw [ite_eq_right h]
  simp only [hzero, zero_add]
  unfold T1 T2 T3 T4
  have e1 : (∑ C : Fin (n + 1 + 1) ↪ Fin d, if C 0 = i then
      (if (Fin.Embedding.tail C) 0 = j then
        x (C 0) * x ((Fin.Embedding.tail C) 0) *
          x ((Fin.Embedding.tail (Fin.Embedding.tail C)) L) *
          x ((Fin.Embedding.tail (Fin.Embedding.tail C)) R) *
          W (Fin.Embedding.tail (Fin.Embedding.tail C)) else 0) else 0) =
      ∑ C : Fin (n + 1 + 1) ↪ Fin d, if C 0 = i ∧ C 1 = j then
        x (C 0) * x (C 1) * x (C L.succ.succ) * x (C R.succ.succ) *
          W (Fin.Embedding.tail (Fin.Embedding.tail C)) else 0 := by
    refine Finset.sum_congr rfl (fun C _ => ?_)
    rw [ite_and]
    rfl
  have e3 : (∑ z : Fin n, ∑ C : Fin (n + 1) ↪ Fin d, if C z.succ = i then
      (if C 0 = j then x (C z.succ) * x (C 0) * x ((Fin.Embedding.tail C) L) *
        x ((Fin.Embedding.tail C) R) * W (Fin.Embedding.tail C) else 0) else 0) =
      ∑ z : Fin n, ∑ C : Fin (n + 1) ↪ Fin d, if C z.succ = i ∧ C 0 = j then
        x (C z.succ) * x (C 0) * x (C L.succ) * x (C R.succ) * W (Fin.Embedding.tail C)
          else 0 := by
    refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun C _ => ?_))
    rw [ite_and]
    rfl
  have e2 : (∑ y : Fin n, ∑ C : Fin (n + 1) ↪ Fin d, if C 0 = i then
      (if (Fin.Embedding.tail C) y = j then
        x (C 0) * x ((Fin.Embedding.tail C) y) * x ((Fin.Embedding.tail C) L) *
          x ((Fin.Embedding.tail C) R) * W (Fin.Embedding.tail C) else 0) else 0) =
      ∑ y : Fin n, ∑ C : Fin (n + 1) ↪ Fin d, if C 0 = i ∧ C y.succ = j then
        x (C 0) * x (C y.succ) * x (C L.succ) * x (C R.succ) * W (Fin.Embedding.tail C)
          else 0 := by
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun C _ => ?_))
    rw [ite_and]
    rfl
  have e4 : (∑ y : Fin n, ∑ z : Fin n, ∑ c : Fin n ↪ Fin d, if c z = i then
      (if c y = j then x (c z) * x (c y) * x (c L) * x (c R) * W c else 0) else 0) =
      ∑ z : Fin n, ∑ y : Fin n, ∑ c : Fin n ↪ Fin d, if c z = i ∧ c y = j then
        x (c z) * x (c y) * x (c L) * x (c R) * W c else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun y _ =>
      Finset.sum_congr rfl (fun c _ => ?_)))
    rw [ite_and]
  rw [← e1, ← e2, ← e3, ← e4]
  ring

/-! ### Matching the eight decorated shapes -/

theorem patternMatrix_nnn (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    patternMatrix σ (none, none, none) v i j =
      ∑ S : Fin (σ.squares + 1) ↪ Fin m, T1 i j σ.left σ.right (v (S 0))
        (fun c => σ.labelingWeight v (Fin.Embedding.tail S) c) := by
  show (∑ S : Fin (σ.squares + 1) ↪ Fin m, ∑ C : Fin (σ.circles + 1 + 1) ↪ Fin d,
      if C 0 = i ∧ C 1 = j then
        (∏ t, v (S 0) (C (![(0 : Fin (σ.circles + 1 + 1)), (1 : Fin (σ.circles + 1 + 1)),
          σ.left.succ.succ, σ.right.succ.succ] t))) *
          σ.addSquare.addCircle.addCircle.labelingWeight v S C else 0) = _
  refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun C _ => ?_))
  rw [Fin.prod_univ_four]
  erw [labelingWeight_addCircle, labelingWeight_addCircle, labelingWeight_addSquare]
  rfl

theorem patternMatrix_nsn (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    ∑ z : Fin σ.circles, patternMatrix σ (none, some z, none) v i j =
      ∑ S : Fin (σ.squares + 1) ↪ Fin m, T3 i j σ.left σ.right (v (S 0))
        (fun c => σ.labelingWeight v (Fin.Embedding.tail S) c) := by
  unfold T3
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  show (∑ S : Fin (σ.squares + 1) ↪ Fin m, ∑ C : Fin (σ.circles + 1) ↪ Fin d,
      if C z.succ = i ∧ C 0 = j then
        (∏ t, v (S 0) (C (![z.succ, (0 : Fin (σ.circles + 1)), σ.left.succ, σ.right.succ] t))) *
          σ.addSquare.addCircle.labelingWeight v S C else 0) = _
  refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun C _ => ?_))
  rw [Fin.prod_univ_four]
  erw [labelingWeight_addCircle, labelingWeight_addSquare]
  rfl

theorem patternMatrix_nns (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    ∑ y : Fin σ.circles, patternMatrix σ (none, none, some y) v i j =
      ∑ S : Fin (σ.squares + 1) ↪ Fin m, T2 i j σ.left σ.right (v (S 0))
        (fun c => σ.labelingWeight v (Fin.Embedding.tail S) c) := by
  unfold T2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  show (∑ S : Fin (σ.squares + 1) ↪ Fin m, ∑ C : Fin (σ.circles + 1) ↪ Fin d,
      if C 0 = i ∧ C y.succ = j then
        (∏ t, v (S 0) (C (![(0 : Fin (σ.circles + 1)), y.succ, σ.left.succ, σ.right.succ] t))) *
          σ.addSquare.addCircle.labelingWeight v S C else 0) = _
  refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun C _ => ?_))
  rw [Fin.prod_univ_four]
  erw [labelingWeight_addCircle, labelingWeight_addSquare]
  rfl

theorem patternMatrix_nss (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    ∑ z : Fin σ.circles, ∑ y : Fin σ.circles, patternMatrix σ (none, some z, some y) v i j =
      ∑ S : Fin (σ.squares + 1) ↪ Fin m, T4 i j σ.left σ.right (v (S 0))
        (fun c => σ.labelingWeight v (Fin.Embedding.tail S) c) := by
  unfold T4
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext z; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun y _ => ?_))
  show (∑ S : Fin (σ.squares + 1) ↪ Fin m, ∑ C : Fin σ.circles ↪ Fin d,
      if C z = i ∧ C y = j then
        (∏ t, v (S 0) (C (![z, y, σ.left, σ.right] t))) *
          σ.addSquare.labelingWeight v S C else 0) = _
  refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun C _ => ?_))
  rw [Fin.prod_univ_four]
  erw [labelingWeight_addSquare]
  rfl

theorem patternMatrix_snn (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i j : Fin d)
    (t : Fin σ.squares) :
    patternMatrix σ (some t, none, none) v i j =
      ∑ s : Fin σ.squares ↪ Fin m, T1 i j σ.left σ.right (v (s t))
        (fun c => σ.labelingWeight v s c) := by
  show (∑ s : Fin σ.squares ↪ Fin m, ∑ C : Fin (σ.circles + 1 + 1) ↪ Fin d,
      if C 0 = i ∧ C 1 = j then
        (∏ t', v (s t) (C (![(0 : Fin (σ.circles + 1 + 1)), (1 : Fin (σ.circles + 1 + 1)),
          σ.left.succ.succ, σ.right.succ.succ] t'))) *
          σ.addCircle.addCircle.labelingWeight v s C else 0) = _
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun C _ => ?_))
  rw [Fin.prod_univ_four]
  erw [labelingWeight_addCircle, labelingWeight_addCircle]
  rfl

theorem patternMatrix_ssn (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i j : Fin d)
    (t : Fin σ.squares) :
    ∑ z : Fin σ.circles, patternMatrix σ (some t, some z, none) v i j =
      ∑ s : Fin σ.squares ↪ Fin m, T3 i j σ.left σ.right (v (s t))
        (fun c => σ.labelingWeight v s c) := by
  unfold T3
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  show (∑ s : Fin σ.squares ↪ Fin m, ∑ C : Fin (σ.circles + 1) ↪ Fin d,
      if C z.succ = i ∧ C 0 = j then
        (∏ t', v (s t) (C (![z.succ, (0 : Fin (σ.circles + 1)), σ.left.succ, σ.right.succ] t'))) *
          σ.addCircle.labelingWeight v s C else 0) = _
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun C _ => ?_))
  rw [Fin.prod_univ_four]
  erw [labelingWeight_addCircle]
  rfl

theorem patternMatrix_sns (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i j : Fin d)
    (t : Fin σ.squares) :
    ∑ y : Fin σ.circles, patternMatrix σ (some t, none, some y) v i j =
      ∑ s : Fin σ.squares ↪ Fin m, T2 i j σ.left σ.right (v (s t))
        (fun c => σ.labelingWeight v s c) := by
  unfold T2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  show (∑ s : Fin σ.squares ↪ Fin m, ∑ C : Fin (σ.circles + 1) ↪ Fin d,
      if C 0 = i ∧ C y.succ = j then
        (∏ t', v (s t) (C (![(0 : Fin (σ.circles + 1)), y.succ, σ.left.succ, σ.right.succ] t'))) *
          σ.addCircle.labelingWeight v s C else 0) = _
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun C _ => ?_))
  rw [Fin.prod_univ_four]
  erw [labelingWeight_addCircle]
  rfl

theorem patternMatrix_sss (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) (i j : Fin d)
    (t : Fin σ.squares) :
    ∑ z : Fin σ.circles, ∑ y : Fin σ.circles, patternMatrix σ (some t, some z, some y) v i j =
      ∑ s : Fin σ.squares ↪ Fin m, T4 i j σ.left σ.right (v (s t))
        (fun c => σ.labelingWeight v s c) := by
  unfold T4
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext z; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun y _ => ?_))
  show (∑ s : Fin σ.squares ↪ Fin m, ∑ C : Fin σ.circles ↪ Fin d,
      if C z = i ∧ C y = j then
        (∏ t', v (s t) (C (![z, y, σ.left, σ.right] t'))) *
          σ.labelingWeight v s C else 0) = _
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun C _ => ?_))
  rw [Fin.prod_univ_four]
  rfl

/-- **Pattern expansion (exact, any shape).** -/
theorem offdiagLiftConstraint_eq_patterns (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) :
    offdiagLiftConstraint v (σ.matrix v) =
      SeedAlgebra.seedOffDiag (∑ π : Pattern σ, patternMatrix σ π v) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [offdiagLiftConstraint_apply, SeedAlgebra.seedOffDiag]
  rw [offdiagLiftConstraint_matrix_apply σ v i j hij]
  simp only [SeedAlgebra.seedOffDiag, ite_eq_right hij, Matrix.sum_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_option,
    Fintype.sum_option]
  simp only [Fintype.sum_prod_type, Fintype.sum_option, Finset.sum_add_distrib]
  rw [sum_sample_split (fun a s => ∑ c : Fin σ.circles ↪ Fin d,
    v a i * v a j * v a (c σ.left) * v a (c σ.right) * σ.labelingWeight v s c)]
  simp only [sum_circle_stage i j hij, Finset.sum_add_distrib]
  rw [patternMatrix_nnn, patternMatrix_nsn, patternMatrix_nns, patternMatrix_nss]
  simp only [patternMatrix_snn, patternMatrix_ssn, patternMatrix_sns, patternMatrix_sss]
  ring

/-! ## The expansion into Hermite shapes -/

theorem seedOffDiag_dmatrix_of_left_eq (ρ : BipartiteShape) (u : Fin ρ.squares) {k : ℕ}
    (D : Fin k → Fin ρ.circles) (h : ρ.left = ρ.right) (v : Fin m → Fin d → ℝ) :
    SeedAlgebra.seedOffDiag (ρ.dmatrix u D v) = 0 := by
  ext i j
  simp only [SeedAlgebra.seedOffDiag, Matrix.zero_apply]
  split_ifs with hij
  · rfl
  · refine Finset.sum_eq_zero (fun s _ => Finset.sum_eq_zero (fun c _ => ?_))
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact hij (h1.symm.trans ((congrArg c h).trans h2))

theorem seedOffDiag_dmatrix_of_left_ne (ρ : BipartiteShape) (u : Fin ρ.squares) {k : ℕ}
    (D : Fin k → Fin ρ.circles) (h : ρ.left ≠ ρ.right) (v : Fin m → Fin d → ℝ) :
    SeedAlgebra.seedOffDiag (ρ.dmatrix u D v) = ρ.dmatrix u D v := by
  ext i j
  simp only [SeedAlgebra.seedOffDiag]
  split_ifs with hij
  · subst hij
    symm
    refine Finset.sum_eq_zero (fun s _ => Finset.sum_eq_zero (fun c _ => ?_))
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact h (c.injective (h1.trans h2.symm))
  · rfl

private theorem seedOffDiag_sum {ι : Type*} [Fintype ι] (X : ι → Mat d) :
    SeedAlgebra.seedOffDiag (∑ t, X t) = ∑ t, SeedAlgebra.seedOffDiag (X t) := by
  ext i j
  simp only [SeedAlgebra.seedOffDiag, Matrix.sum_apply]
  split_ifs <;> simp

/-- The linearized row of a term: the row of the decorated square after absorbing the four
decorations with the choices `b`. -/
def termRow (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool) :
    Fin (decorated σ π).shape.circles → ℕ :=
  linIndex 4 ((decorated σ π).shape.index (decorated σ π).sq) (decorated σ π).dec b

/-- The raw term shape: the decorated shape with the linearized row at the decorated square. -/
def termRaw (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool) : BipartiteShape :=
  (decorated σ π).shape.setRow (decorated σ π).sq (termRow σ π b)

/-- At the decorated square, the index of `termRaw` is the linearized row. -/
theorem termRaw_index_of_eq (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool)
    {u : Fin (termRaw σ π b).squares} (h : u = (decorated σ π).sq)
    (w : Fin (termRaw σ π b).circles) :
    (termRaw σ π b).index u w = termRow σ π b w :=
  ite_eq_left h

/-- Off the decorated square, `termRaw` has the index of the decorated shape. -/
theorem termRaw_index_of_ne (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool)
    (u : Fin (termRaw σ π b).squares) (w : Fin (termRaw σ π b).circles)
    (h : u ≠ (decorated σ π).sq) :
    (termRaw σ π b).index u w = (decorated σ π).shape.index u w :=
  ite_eq_right h

/-- The term shape: the raw term shape with its isolated vertices pruned. -/
noncomputable def termShape (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool) :
    BipartiteShape :=
  (termRaw σ π b).prune

/-- The coefficient of a term: zero for a pattern with equal boundary circles, otherwise the
linearization coefficient times the pruning factor. -/
noncomputable def termCoeff (σ : BipartiteShape) (d m : ℕ) (π : Pattern σ) (b : Fin 4 → Bool) : ℝ :=
  if (decorated σ π).shape.left = (decorated σ π).shape.right then 0 else
    linCoeff d 4 ((decorated σ π).shape.index (decorated σ π).sq) (decorated σ π).dec b *
      ((termRaw σ π b).pruneFactor d m : ℝ)

/-- **Full expansion into Hermite shapes (exact, any shape).** -/
theorem offdiagLiftConstraint_eq_terms (σ : BipartiteShape) (v : Fin m → Fin d → ℝ) :
    offdiagLiftConstraint v (σ.matrix v) =
      ∑ π : Pattern σ, ∑ b : Fin 4 → Bool, termCoeff σ d m π b • (termShape σ π b).matrix v := by
  rw [offdiagLiftConstraint_eq_patterns, seedOffDiag_sum]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  by_cases h : (decorated σ π).shape.left = (decorated σ π).shape.right
  · rw [patternMatrix, seedOffDiag_dmatrix_of_left_eq _ _ _ h]
    symm
    refine Finset.sum_eq_zero (fun b _ => ?_)
    simp [termCoeff, h]
  · rw [patternMatrix, seedOffDiag_dmatrix_of_left_ne _ _ _ h, dmatrix_eq_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [matrix_eq_prune (σ := (decorated σ π).shape.setRow (decorated σ π).sq
      (linIndex 4 ((decorated σ π).shape.index (decorated σ π).sq) (decorated σ π).dec b)) v,
      smul_smul]
    simp only [termCoeff, ite_eq_right h]
    rfl

end PatternExpansion

/-! ## Linearization bookkeeping -/

namespace BipartiteShape

variable {d m : ℕ}

/-- Every lowering happens at a positive current index. -/
def LinValid {n : ℕ} : (k : ℕ) → (Fin n → ℕ) → (Fin k → Fin n) → (Fin k → Bool) → Prop
  | 0, _, _, _ => True
  | k + 1, r, D, b =>
      (b 0 = false → 0 < r (D 0)) ∧
        LinValid k (Function.update r (D 0) (if b 0 then r (D 0) + 1 else r (D 0) - 1))
          (Fin.tail D) (Fin.tail b)

/-- Invalid choices have coefficient zero. -/
theorem linCoeff_eq_zero_of_not_valid (d : ℕ) {n k : ℕ} (r : Fin n → ℕ) (D : Fin k → Fin n)
    (b : Fin k → Bool) (h : ¬LinValid k r D b) : linCoeff d k r D b = 0 := by
  induction k generalizing r with
  | zero => exact (h trivial).elim
  | succ k ih =>
    rw [linCoeff]
    by_cases h0 : b 0 = false → 0 < r (D 0)
    · have h1 : ¬LinValid k
          (Function.update r (D 0) (if b 0 then r (D 0) + 1 else r (D 0) - 1))
          (Fin.tail D) (Fin.tail b) := fun h1 => h ⟨h0, h1⟩
      rw [ih _ _ _ h1, mul_zero]
    · have hb : b 0 = false := by
        by_contra hb
        exact h0 (fun hf => absurd hf hb)
      have hr : r (D 0) = 0 := by
        by_contra hr
        exact h0 (fun _ => Nat.pos_of_ne_zero hr)
      rw [hb, hr]
      simp

private theorem sum_update_add {n : ℕ} (r : Fin n → ℕ) (j : Fin n) (x : ℕ) :
    (∑ w, Function.update r j x w) + r j = (∑ w, r w) + x := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ j),
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j) r]
  ring

/-- A valid linearization changes the row sum by the number of raises minus the number of
lowerings. -/
theorem sum_linIndex {n k : ℕ} (r : Fin n → ℕ) (D : Fin k → Fin n) (b : Fin k → Bool)
    (h : LinValid k r D b) :
    ((∑ w, linIndex k r D b w : ℕ) : ℤ) =
      (∑ w, r w : ℕ) + (Finset.univ.filter fun t => b t = true).card -
        (Finset.univ.filter fun t => b t = false).card := by
  induction k generalizing r with
  | zero => simp [linIndex]
  | succ k ih =>
    obtain ⟨h0, h1⟩ := h
    rw [linIndex, ih _ _ _ h1]
    have hct : (Finset.univ.filter fun t => b t = true).card =
        (if b 0 = true then 1 else 0) + (Finset.univ.filter fun t => Fin.tail b t = true).card :=
      Fin.card_filter_univ_succ' _
    have hcf : (Finset.univ.filter fun t => b t = false).card =
        (if b 0 = false then 1 else 0) + (Finset.univ.filter fun t => Fin.tail b t = false).card :=
      Fin.card_filter_univ_succ' _
    cases hb : b 0 with
    | false =>
      have hpos : 0 < r (D 0) := h0 hb
      have hs := sum_update_add r (D 0) (r (D 0) - 1)
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hct hcf ⊢
      omega
    | true =>
      have hs := sum_update_add r (D 0) (r (D 0) + 1)
      simp only [hb, Bool.true_eq_false, ↓reduceIte] at hct hcf ⊢
      omega

end BipartiteShape

namespace PatternExpansion

open BipartiteShape

/-- Positions not hit by the decorations keep their index. -/
theorem linIndex_of_forall_ne {n : ℕ} : ∀ (k : ℕ) (r : Fin n → ℕ)
    (D : Fin k → Fin n) (b : Fin k → Bool) (w : Fin n), (∀ t, D t ≠ w) →
      linIndex k r D b w = r w
  | 0, _, _, _, _, _ => rfl
  | k + 1, r, D, b, w, h => by
      show linIndex k (Function.update r (D 0) (if b 0 then r (D 0) + 1 else r (D 0) - 1))
        (Fin.tail D) (Fin.tail b) w = r w
      rw [linIndex_of_forall_ne k _ (Fin.tail D) (Fin.tail b) w (fun t => h t.succ)]
      exact Function.update_of_ne (Ne.symm (h 0)) _ _

/-- A valid linearization changes the entry of `w` by `h − 2·low` for some `low ≤ h`, where `h` is
the number of decorations at `w`. -/
theorem exists_linIndex_add_two_mul_eq_of_valid {n : ℕ} :
    ∀ (k : ℕ) (r : Fin n → ℕ) (D : Fin k → Fin n) (b : Fin k → Bool), LinValid k r D b →
      ∀ w, ∃ low : ℕ, low ≤ ∑ i, (if D i = w then (1 : ℕ) else 0) ∧
        linIndex k r D b w + 2 * low = r w + ∑ i, (if D i = w then (1 : ℕ) else 0)
  | 0, r, D, b, _, w => ⟨0, by simp, by simp [linIndex]⟩
  | k + 1, r, D, b, hv, w => by
    obtain ⟨h0, hv'⟩ := hv
    obtain ⟨low, hlow, hl⟩ := exists_linIndex_add_two_mul_eq_of_valid k (Function.update r (D 0)
        (if b 0 then r (D 0) + 1 else r (D 0) - 1)) (Fin.tail D) (Fin.tail b) hv' w
    have hlin : linIndex (k + 1) r D b w = linIndex k (Function.update r (D 0)
        (if b 0 then r (D 0) + 1 else r (D 0) - 1)) (Fin.tail D) (Fin.tail b) w := rfl
    have hS : (∑ i : Fin (k + 1), if D i = w then (1 : ℕ) else 0) =
        (if D 0 = w then (1 : ℕ) else 0) + ∑ i : Fin k, if Fin.tail D i = w then (1 : ℕ) else 0 :=
      Fin.sum_univ_succ _
    rw [hlin, hS]
    generalize linIndex k (Function.update r (D 0)
        (if b 0 then r (D 0) + 1 else r (D 0) - 1)) (Fin.tail D) (Fin.tail b) w = L at hl ⊢
    generalize (∑ i : Fin k, if Fin.tail D i = w then (1 : ℕ) else 0) = S at hl hlow ⊢
    by_cases hw : D 0 = w
    · subst hw
      rw [Function.update_self] at hl
      rw [ite_eq_left rfl]
      cases hb : b 0
      · have hpos := h0 hb
        rw [hb, ite_eq_right Bool.false_ne_true] at hl
        exact ⟨low + 1, by omega, by omega⟩
      · rw [hb, ite_eq_left rfl] at hl
        exact ⟨low, by omega, by omega⟩
    · rw [Function.update_of_ne (Ne.symm hw)] at hl
      rw [ite_eq_right hw]
      exact ⟨low, by omega, by omega⟩

end PatternExpansion

end EllipsoidFitting.Graph
