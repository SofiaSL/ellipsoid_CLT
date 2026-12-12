import proof.lift.pattern_order

/-!
# Leading terms of wraps

The fresh term of a framed shape `τ` is `M(wrap τ)`; for a shape `σ` with `L ≠ R`, the boundary
pairs `(L, R)` and `(R, L)` are `(m − sq)/d²` times `M(σ)` and `M(σ)ᵀ`, and the root return at a
root `t` (both boundary circles are `h₁`-leaves of `t`) is `(d − circles)^{(2)}/d²` times `M(σ)`,
with the falling factorial `x^{(k)} = x(x − 1)⋯(x − k + 1)`. For an admissible `σ = wrap τ`, a valid
term is leading iff it is one of the six terms of `wrapLeading` (`isLeading_wrap_iff`): the fresh
term `wrap² τ`, the root return, two boundary pairs and two inner pairs. For every framed shape `τ`,
splitting off these six terms gives the MP recurrence with an explicit remainder,
`offdiagLiftConstraint_wrap_eq`.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

namespace PatternExpansion

open BipartiteShape WrapTelescope

variable {d m : ℕ}

/-! ## Wraps -/

/-- With every choice a raise, the linearized row is the old row plus the number of decorations at
each circle. -/
private theorem linIndex_all_true {n : ℕ} :
    ∀ (k : ℕ) (r : Fin n → ℕ) (D : Fin k → Fin n) (w : Fin n),
      linIndex k r D (fun _ => true) w = r w + ∑ t, if D t = w then 1 else 0
  | 0, r, D, w => by simp [linIndex]
  | k + 1, r, D, w => by
      rw [Fin.sum_univ_succ]
      show linIndex k (Function.update r (D 0) (r (D 0) + 1)) (Fin.tail D) (fun _ => true) w =
        r w + ((if D 0 = w then 1 else 0) + ∑ t : Fin k, if Fin.tail D t = w then 1 else 0)
      rw [linIndex_all_true k]
      by_cases h : D 0 = w
      · subst h
        rw [Function.update_self, ite_eq_left rfl]
        omega
      · rw [Function.update_of_ne (Ne.symm h), ite_eq_right h]
        omega

/-- Two shapes with the same fields (up to the identification of their vertex types) are equal. -/
private theorem shape_ext_heq {σ σ' : BipartiteShape} (hs : σ.squares = σ'.squares)
    (hc : σ.circles = σ'.circles) (hi : HEq σ.index σ'.index) (hl : HEq σ.left σ'.left)
    (hr : HEq σ.right σ'.right) : σ = σ' := by
  obtain ⟨s, c, i, l, r⟩ := σ
  obtain ⟨s', c', i', l', r'⟩ := σ'
  dsimp only at hs hc hi hl hr
  subst hs hc
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hr
  rfl

/-- With all choices raises, the raw term of the fresh pattern is the wrap: `addSquare` and
`addCircle` number the vertices as `FramedShape.wrap` does. -/
theorem termRaw_fresh (τ : FramedShape) :
    termRaw τ.toShape (none, none, none) (fun _ => true) = τ.wrap.toShape := by
  have h0 : ∀ w : Fin (decorated τ.toShape (none, none, none)).shape.circles,
      (decorated τ.toShape (none, none, none)).shape.index
        (decorated τ.toShape (none, none, none)).sq w = 0 := by
    show ∀ w : Fin (τ.interior + 2 + 1 + 1), _
    intro w
    refine Fin.cases ?_ (fun w' => Fin.cases ?_ (fun w'' => ?_) w') w <;> rfl
  have hD0 : ((decorated τ.toShape (none, none, none)).dec 0 : ℕ) = 0 := rfl
  have hD1 : ((decorated τ.toShape (none, none, none)).dec 1 : ℕ) = 1 := rfl
  have hD2 : ((decorated τ.toShape (none, none, none)).dec 2 : ℕ) = 2 := rfl
  have hD3 : ((decorated τ.toShape (none, none, none)).dec 3 : ℕ) = 3 := rfl
  have hrow : ∀ w : Fin (decorated τ.toShape (none, none, none)).shape.circles,
      termRow τ.toShape (none, none, none) (fun _ => true) w = if (w : ℕ) < 4 then 1 else 0 := by
    intro w
    unfold termRow
    rw [linIndex_all_true, h0, zero_add, Fin.sum_univ_four]
    simp only [Fin.ext_iff, hD0, hD1, hD2, hD3]
    split_ifs <;> omega
  have hidx : ∀ (u : Fin (τ.squares + 1)) (w : Fin (τ.interior + 2 + 1 + 1)),
      (termRaw τ.toShape (none, none, none) (fun _ => true)).index u w = τ.wrap.edge u w := by
    intro u w
    refine Fin.cases ?_ (fun u' => ?_) u
    · exact (hrow w).trans rfl
    · refine Fin.cases ?_ (fun w' => Fin.cases ?_ (fun w'' => ?_) w') w
      · show 0 = τ.wrap.edge (u'.val + 1) 0
        simp [FramedShape.wrap]
      · show 0 = τ.wrap.edge (u'.val + 1) 1
        simp [FramedShape.wrap]
      · show τ.edge u'.val w''.val = τ.wrap.edge (u'.val + 1) (w''.val + 2)
        simp [FramedShape.wrap, FramedShape.value, u'.isLt, w''.isLt]
  refine shape_ext_heq rfl rfl (heq_of_eq ?_) (heq_of_eq rfl) (heq_of_eq rfl)
  funext u w
  exact hidx u w

/-- The six leading terms of a wrap, as patterns of `σ = wrap τ` (root square `0`, outer
circles `0, 1`, inner boundary `2, 3`). -/
noncomputable def wrapLeading (τ : FramedShape) :
    Finset (Pattern τ.wrap.toShape × (Fin 4 → Bool)) :=
  { ((none, none, none), fun _ => true),
    ((some (0 : Fin (τ.squares + 1)), none, none), ![true, true, false, false]),
    ((none, some (0 : Fin (τ.interior + 2 + 2)), some (1 : Fin (τ.interior + 2 + 2))),
      ![true, true, false, false]),
    ((none, some (1 : Fin (τ.interior + 2 + 2)), some (0 : Fin (τ.interior + 2 + 2))),
      ![true, true, false, false]),
    ((some (0 : Fin (τ.squares + 1)), some (2 : Fin (τ.interior + 2 + 2)),
      some (3 : Fin (τ.interior + 2 + 2))), fun _ => false),
    ((some (0 : Fin (τ.squares + 1)), some (3 : Fin (τ.interior + 2 + 2)),
      some (2 : Fin (τ.interior + 2 + 2))), fun _ => false) }

/-! ### Linearized rows and removed vertices -/

/-- The sign `±1` of a raise or lowering choice. -/
def choiceSign (c : Bool) : ℤ := if c then 1 else -1

/-- Under validity the linearized row is the old row plus the signed decoration count. -/
theorem linIndex_eq_add_sum_of_valid {n : ℕ} : ∀ (k : ℕ) (r : Fin n → ℕ) (D : Fin k → Fin n)
    (b : Fin k → Bool), LinValid k r D b → ∀ w : Fin n,
      (linIndex k r D b w : ℤ) = r w + ∑ t, if D t = w then choiceSign (b t) else 0
  | 0, r, D, b, _, w => by simp [linIndex]
  | k + 1, r, D, b, hv, w => by
      obtain ⟨hv0, hv1⟩ := hv
      have ih := linIndex_eq_add_sum_of_valid k _ (Fin.tail D) (Fin.tail b) hv1 w
      have hs : (∑ t : Fin k, if Fin.tail D t = w then choiceSign (Fin.tail b t) else 0) =
          ∑ t : Fin k, if D t.succ = w then choiceSign (b t.succ) else 0 := rfl
      rw [hs] at ih
      rw [show (linIndex (k + 1) r D b w : ℤ) = (linIndex k (Function.update r (D 0)
        (if b 0 then r (D 0) + 1 else r (D 0) - 1)) (Fin.tail D) (Fin.tail b) w : ℤ) from rfl,
        ih, Fin.sum_univ_succ]
      by_cases h : D 0 = w
      · subst h
        rw [Function.update_self, ite_eq_left rfl]
        cases hb : b 0
        · have h1 := hv0 hb
          simp only [choiceSign, Bool.false_eq_true, ↓reduceIte]
          omega
        · simp only [choiceSign, ↓reduceIte]
          push_cast
          ring
      · rw [Function.update_of_ne (Ne.symm h), ite_eq_right h, zero_add]

/-- A first hit at a zero index must be a raise. -/
theorem eq_true_of_valid_of_first_hit_zero {n : ℕ} : ∀ (k : ℕ) (r : Fin n → ℕ) (D : Fin k → Fin n)
    (b : Fin k → Bool) (t₀ : Fin k), LinValid k r D b →
      (∀ s : Fin k, s < t₀ → D s ≠ D t₀) → r (D t₀) = 0 → b t₀ = true
  | 0, _, _, _, t₀, _, _, _ => t₀.elim0
  | k + 1, r, D, b, t₀, hv, hfirst, hr => by
      obtain ⟨hv0, hv1⟩ := hv
      rcases Fin.eq_zero_or_eq_succ t₀ with rfl | ⟨s, rfl⟩
      · cases hb : b 0
        · have h := hv0 hb
          rw [hr] at h
          exact absurd h (lt_irrefl 0)
        · rfl
      · have hne : D 0 ≠ D s.succ := hfirst 0 (Fin.succ_pos s)
        exact eq_true_of_valid_of_first_hit_zero k
          (Function.update r (D 0) (if b 0 then r (D 0) + 1 else r (D 0) - 1))
          (Fin.tail D) (Fin.tail b) s hv1
          (fun s' hs' => hfirst s'.succ (Fin.succ_lt_succ_iff.mpr hs'))
          (by
            show Function.update r (D 0) _ (D s.succ) = 0
            rw [Function.update_of_ne (Ne.symm hne)]
            exact hr)

/-- If every square but `u₀` is active, one square is removed iff `u₀` is isolated. -/
theorem squares_sub_card_keptSquares_eq_one_iff (ρ : BipartiteShape) (u₀ : Fin ρ.squares)
    (hother : ∀ u, u ≠ u₀ → ∃ w, ρ.index u w ≠ 0) :
    ρ.squares - ρ.keptSquares.card = 1 ↔ ∀ w, ρ.index u₀ w = 0 := by
  have hmem : ∀ u, u ∈ ρ.keptSquares ↔ ∃ w, ρ.index u w ≠ 0 := by
    intro u
    simp [BipartiteShape.keptSquares]
  constructor
  · intro h w
    by_contra hw
    have hall : ρ.keptSquares = Finset.univ := Finset.eq_univ_of_forall (fun u => by
      rw [hmem]
      by_cases hu : u = u₀
      · subst hu
        exact ⟨w, hw⟩
      · exact hother u hu)
    rw [hall, Finset.card_univ, Fintype.card_fin] at h
    omega
  · intro h
    have heq : ρ.keptSquares = Finset.univ.erase u₀ := by
      ext u
      rw [hmem, Finset.mem_erase]
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨fun hu => ?_, Finset.mem_univ _⟩
        subst hu
        exact hw (h w)
      · rintro ⟨hu, -⟩
        exact hother u hu
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have := u₀.isLt
    omega

/-- If every circle but `a`, `c` is kept, two circles are removed iff `a ≠ c` are both isolated and
off the boundary. -/
theorem circles_sub_card_keptCircles_eq_two_iff (ρ : BipartiteShape) (a c : Fin ρ.circles)
    (hK : ∀ w, w ≠ a → w ≠ c → w ∈ ρ.keptCircles) :
    ρ.circles - ρ.keptCircles.card = 2 ↔ a ≠ c ∧
      ((∀ u, ρ.index u a = 0) ∧ a ≠ ρ.left ∧ a ≠ ρ.right) ∧
      ((∀ u, ρ.index u c = 0) ∧ c ≠ ρ.left ∧ c ≠ ρ.right) := by
  rw [← notMem_keptCircles_iff, ← notMem_keptCircles_iff]
  constructor
  · intro h
    refine ⟨fun hac => ?_, fun ha => ?_, fun hc => ?_⟩
    · have hsub : Finset.univ.erase a ⊆ ρ.keptCircles :=
        fun w hw => hK w (Finset.ne_of_mem_erase hw) (hac ▸ Finset.ne_of_mem_erase hw)
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        at this
      omega
    · have hsub : Finset.univ.erase c ⊆ ρ.keptCircles := by
        intro w hw
        by_cases hwa : w = a
        · rw [hwa]
          exact ha
        · exact hK w hwa (Finset.ne_of_mem_erase hw)
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        at this
      omega
    · have hsub : Finset.univ.erase a ⊆ ρ.keptCircles := by
        intro w hw
        by_cases hwc : w = c
        · rw [hwc]
          exact hc
        · exact hK w (Finset.ne_of_mem_erase hw) hwc
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        at this
      omega
  · rintro ⟨hac, ha, hc⟩
    have heq : ρ.keptCircles = (Finset.univ.erase a).erase c := by
      ext w
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hw
        exact ⟨fun h => hc (h ▸ hw), fun h => ha (h ▸ hw)⟩
      · rintro ⟨h3, h2⟩
        exact hK w h2 h3
    rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hac, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have h1 := Fin.val_ne_of_ne hac
    have h2 := a.isLt
    have h3 := c.isLt
    omega

/-- With an admissible shape, one square is removed iff the linearized row vanishes. -/
theorem removedSquares_eq_one_iff (σ : BipartiteShape)
    (hσ : GeometricWord.Admissible σ) (π : Pattern σ) (b : Fin 4 → Bool) :
    removedSquares σ π b = 1 ↔ ∀ w, termRow σ π b w = 0 := by
  have e := termRaw_index_of_eq σ π b rfl
  have h := squares_sub_card_keptSquares_eq_one_iff (termRaw σ π b) (decorated σ π).sq
    (fun u hu => by
      obtain ⟨w, hw⟩ := decorated_square_active σ hσ π u hu
      exact ⟨w, fun h => hw ((termRaw_index_of_ne σ π b u w hu).symm.trans h)⟩)
  unfold removedSquares
  rw [h]
  exact ⟨fun h w => (e w).symm.trans (h w), fun h w => (e w).trans (h w)⟩

/-- With an admissible shape, two circles are removed iff `dec 2 ≠ dec 3` are both removed. -/
theorem removedCircles_eq_two_iff (σ : BipartiteShape)
    (hσ : GeometricWord.Admissible σ) (π : Pattern σ) (b : Fin 4 → Bool) :
    removedCircles σ π b = 2 ↔ (decorated σ π).dec 2 ≠ (decorated σ π).dec 3 ∧
      ((∀ u, (termRaw σ π b).index u ((decorated σ π).dec 2) = 0) ∧
        (decorated σ π).dec 2 ≠ (termRaw σ π b).left ∧
        (decorated σ π).dec 2 ≠ (termRaw σ π b).right) ∧
      ((∀ u, (termRaw σ π b).index u ((decorated σ π).dec 3) = 0) ∧
        (decorated σ π).dec 3 ≠ (termRaw σ π b).left ∧
        (decorated σ π).dec 3 ≠ (termRaw σ π b).right) :=
  circles_sub_card_keptCircles_eq_two_iff (termRaw σ π b) ((decorated σ π).dec 2)
    ((decorated σ π).dec 3) (fun w h2 h3 => mem_keptCircles_termRaw_of_ne σ hσ π b w h2 h3)

/-- The linearized row of a valid term is the decorated row plus the signed decoration count. -/
theorem termRow_eq_add_of_valid (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool)
    (hv : TermValid σ π b) (w : Fin (decorated σ π).shape.circles) :
    (termRow σ π b w : ℤ) = (decorated σ π).shape.index (decorated σ π).sq w +
      ((if ((decorated σ π).dec 0 : ℕ) = (w : ℕ) then choiceSign (b 0) else 0) +
        (if ((decorated σ π).dec 1 : ℕ) = (w : ℕ) then choiceSign (b 1) else 0) +
        (if ((decorated σ π).dec 2 : ℕ) = (w : ℕ) then choiceSign (b 2) else 0) +
        (if ((decorated σ π).dec 3 : ℕ) = (w : ℕ) then choiceSign (b 3) else 0)) := by
  have h := linIndex_eq_add_sum_of_valid 4 _ _ b hv w
  rw [Fin.sum_univ_four] at h
  simp only [Fin.ext_iff] at h
  exact h

/-- The sign of a choice is `1`, or `-1` for a lowering. -/
theorem choiceSign_eq_one_or_eq_neg_one (c : Bool) :
    choiceSign c = 1 ∨ (choiceSign c = -1 ∧ c = false) := by
  cases c <;> simp [choiceSign]

/-- A function on `Fin 4` is determined by its four values. -/
theorem funext_fin_four {α : Type*} {b c : Fin 4 → α} (h0 : b 0 = c 0) (h1 : b 1 = c 1)
    (h2 : b 2 = c 2) (h3 : b 3 = c 3) : b = c := by
  funext i
  fin_cases i <;> assumption

/-! ### The ℕ-level model of the linearization -/

/-- ℕ-level model of one raise/lower step of the linearization. -/
def linStepNat (R : ℕ → ℕ) (x : ℕ) (b : Bool) : ℕ → ℕ :=
  fun j => if j = x then (if b then R x + 1 else R x - 1) else R j

/-- ℕ-level model of `linIndex`. -/
def linIndexNat : (k : ℕ) → (ℕ → ℕ) → (Fin k → ℕ) → (Fin k → Bool) → (ℕ → ℕ)
  | 0, R, _, _ => R
  | k + 1, R, D, b => linIndexNat k (linStepNat R (D 0) (b 0)) (Fin.tail D) (Fin.tail b)

/-- ℕ-level model of `linCoeff`. -/
noncomputable def linCoeffNat (d : ℕ) :
    (k : ℕ) → (ℕ → ℕ) → (Fin k → ℕ) → (Fin k → Bool) → ℝ
  | 0, _, _, _ => 1
  | k + 1, R, D, b => (if b 0 then 1 else (R (D 0) : ℝ) / d) *
      linCoeffNat d k (linStepNat R (D 0) (b 0)) (Fin.tail D) (Fin.tail b)

/-- One raise/lower step of a row `r = R ∘ val` is the ℕ-level step of `R`. -/
theorem update_eq_linStepNat {n : ℕ} (r : Fin n → ℕ) (R : ℕ → ℕ)
    (hr : ∀ w, r w = R w.val) (x : Fin n) (b : Bool) (w : Fin n) :
    Function.update r x (if b then r x + 1 else r x - 1) w = linStepNat R x.val b w.val := by
  rw [Function.update_apply, linStepNat, hr x, hr w]
  by_cases h : w = x
  · rw [ite_eq_left h, ite_eq_left (congrArg Fin.val h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (Fin.ext h'))]

/-- The linearized row of a row `r = R ∘ val` is its ℕ-level model. -/
theorem linIndex_eq_linIndexNat {n : ℕ} : ∀ (k : ℕ) (r : Fin n → ℕ) (R : ℕ → ℕ),
    (∀ w, r w = R w.val) → ∀ (D : Fin k → Fin n) (b : Fin k → Bool) (w : Fin n),
      linIndex k r D b w = linIndexNat k R (fun t => (D t).val) b w.val
  | 0, _, _, hr, _, _, w => hr w
  | k + 1, r, R, hr, D, b, w =>
      linIndex_eq_linIndexNat k _ _ (update_eq_linStepNat r R hr (D 0) (b 0)) (Fin.tail D)
        (Fin.tail b) w

/-- The decorated row through the ℕ-level model. -/
private theorem termRow_eq_linIndexNat (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool)
    (R : ℕ → ℕ) (hR : ∀ w, (decorated σ π).shape.index (decorated σ π).sq w = R w.val)
    (w : Fin (decorated σ π).shape.circles) :
    termRow σ π b w = linIndexNat 4 R (fun t => ((decorated σ π).dec t).val) b w.val :=
  linIndex_eq_linIndexNat 4 _ R hR _ b w

/-- The linearization coefficient of a row `r = R ∘ val` is its ℕ-level model. -/
theorem linCoeff_eq_linCoeffNat {n : ℕ} : ∀ (k : ℕ) (r : Fin n → ℕ) (R : ℕ → ℕ),
    (∀ w, r w = R w.val) → ∀ (D : Fin k → Fin n) (b : Fin k → Bool),
      linCoeff d k r D b = linCoeffNat d k R (fun t => (D t).val) b
  | 0, _, _, _, _, _ => rfl
  | k + 1, r, R, hr, D, b => by
      have ih := linCoeff_eq_linCoeffNat k _ _ (update_eq_linStepNat r R hr (D 0) (b 0))
        (Fin.tail D) (Fin.tail b)
      show (if b 0 then 1 else (r (D 0) : ℝ) / d) *
          linCoeff d k (Function.update r (D 0) (if b 0 then r (D 0) + 1 else r (D 0) - 1))
            (Fin.tail D) (Fin.tail b) =
        (if b 0 then 1 else (R (D 0).val : ℝ) / d) *
          linCoeffNat d k (linStepNat R (D 0).val (b 0))
            (fun t => (Fin.tail D t).val) (Fin.tail b)
      rw [ih, hr (D 0)]

/-- With every choice a raise, the linearization coefficient is `1`. -/
theorem linCoeff_four_true {n : ℕ} (r : Fin n → ℕ) (D : Fin 4 → Fin n) :
    linCoeff d 4 r D (fun _ => true) = 1 := by
  simp [linCoeff, Fin.tail]

/-! ### Removed circles of a valid term -/

/-- A valid term of an admissible shape removes two circles iff the old boundary circles `dec 2`,
`dec 3` are distinct and off the new boundary, meet the decorated square once and no other square,
and are both lowered. -/
theorem removedCircles_eq_two_iff_of_valid (σ : BipartiteShape)
    (hσ : GeometricWord.Admissible σ) (π : Pattern σ) (b : Fin 4 → Bool) (hv : TermValid σ π b) :
    removedCircles σ π b = 2 ↔
      (((decorated σ π).dec 2 : ℕ) ≠ (decorated σ π).dec 3 ∧
        ((decorated σ π).dec 2 : ℕ) ≠ (decorated σ π).dec 0 ∧
        ((decorated σ π).dec 2 : ℕ) ≠ (decorated σ π).dec 1 ∧
        ((decorated σ π).dec 3 : ℕ) ≠ (decorated σ π).dec 0 ∧
        ((decorated σ π).dec 3 : ℕ) ≠ (decorated σ π).dec 1) ∧
      ((decorated σ π).shape.index (decorated σ π).sq ((decorated σ π).dec 2) = 1 ∧
        (decorated σ π).shape.index (decorated σ π).sq ((decorated σ π).dec 3) = 1 ∧
        ∀ u, u ≠ (decorated σ π).sq →
          (decorated σ π).shape.index u ((decorated σ π).dec 2) = 0 ∧
            (decorated σ π).shape.index u ((decorated σ π).dec 3) = 0) ∧
      b 2 = false ∧ b 3 = false := by
  have hl : (termRaw σ π b).left = (decorated σ π).dec 0 := (decorated_boundary_eq_dec σ π).1
  have hr : (termRaw σ π b).right = (decorated σ π).dec 1 := (decorated_boundary_eq_dec σ π).2
  -- an old boundary circle hit by no other decoration moves by its own choice only
  have hT2 : ((decorated σ π).dec 0 : ℕ) ≠ (decorated σ π).dec 2 →
      ((decorated σ π).dec 1 : ℕ) ≠ (decorated σ π).dec 2 →
      ((decorated σ π).dec 3 : ℕ) ≠ (decorated σ π).dec 2 →
      (termRow σ π b ((decorated σ π).dec 2) : ℤ) =
        (decorated σ π).shape.index (decorated σ π).sq ((decorated σ π).dec 2) +
          choiceSign (b 2) := fun h0 h1 h3 => by
    rw [termRow_eq_add_of_valid _ _ b hv, ite_eq_right h0, ite_eq_right h1, ite_eq_right h3,
      ite_eq_left rfl]
    ring
  have hT3 : ((decorated σ π).dec 0 : ℕ) ≠ (decorated σ π).dec 3 →
      ((decorated σ π).dec 1 : ℕ) ≠ (decorated σ π).dec 3 →
      ((decorated σ π).dec 2 : ℕ) ≠ (decorated σ π).dec 3 →
      (termRow σ π b ((decorated σ π).dec 3) : ℤ) =
        (decorated σ π).shape.index (decorated σ π).sq ((decorated σ π).dec 3) +
          choiceSign (b 3) := fun h0 h1 h2 => by
    rw [termRow_eq_add_of_valid _ _ b hv, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
      ite_eq_left rfl]
    ring
  rw [removedCircles_eq_two_iff _ hσ _ b, hl, hr]
  constructor
  · rintro ⟨h23, ⟨h2u, h20, h21⟩, ⟨h3u, h30, h31⟩⟩
    replace h23 := Fin.val_ne_of_ne h23
    replace h20 := Fin.val_ne_of_ne h20
    replace h21 := Fin.val_ne_of_ne h21
    replace h30 := Fin.val_ne_of_ne h30
    replace h31 := Fin.val_ne_of_ne h31
    have r2 : termRow σ π b ((decorated σ π).dec 2) = 0 :=
      (termRaw_index_of_eq σ π b rfl _).symm.trans (h2u _)
    have r3 : termRow σ π b ((decorated σ π).dec 3) = 0 :=
      (termRaw_index_of_eq σ π b rfl _).symm.trans (h3u _)
    have e2 := hT2 (Ne.symm h20) (Ne.symm h21) (Ne.symm h23)
    have e3 := hT3 (Ne.symm h30) (Ne.symm h31) h23
    rw [r2, Nat.cast_zero] at e2
    rw [r3, Nat.cast_zero] at e3
    have hb2 : b 2 = false ∧
        (decorated σ π).shape.index (decorated σ π).sq ((decorated σ π).dec 2) = 1 := by
      rcases choiceSign_eq_one_or_eq_neg_one (b 2) with e | ⟨e, e'⟩
      · rw [e] at e2
        omega
      · rw [e] at e2
        exact ⟨e', by omega⟩
    have hb3 : b 3 = false ∧
        (decorated σ π).shape.index (decorated σ π).sq ((decorated σ π).dec 3) = 1 := by
      rcases choiceSign_eq_one_or_eq_neg_one (b 3) with e | ⟨e, e'⟩
      · rw [e] at e3
        omega
      · rw [e] at e3
        exact ⟨e', by omega⟩
    refine ⟨⟨h23, h20, h21, h30, h31⟩, ⟨hb2.2, hb3.2, fun u hu => ⟨?_, ?_⟩⟩, hb2.1, hb3.1⟩
    · exact (termRaw_index_of_ne σ π b u _ hu).symm.trans (h2u u)
    · exact (termRaw_index_of_ne σ π b u _ hu).symm.trans (h3u u)
  · rintro ⟨⟨h23, h20, h21, h30, h31⟩, ⟨h2, h3, hu⟩, hb2, hb3⟩
    have e2 := hT2 (Ne.symm h20) (Ne.symm h21) (Ne.symm h23)
    have e3 := hT3 (Ne.symm h30) (Ne.symm h31) h23
    rw [h2, hb2] at e2
    rw [h3, hb3] at e3
    norm_num [choiceSign] at e2 e3
    refine ⟨fun e => h23 (congrArg Fin.val e), ⟨fun u => ?_, fun e => h20 (congrArg Fin.val e),
      fun e => h21 (congrArg Fin.val e)⟩, ⟨fun u => ?_, fun e => h30 (congrArg Fin.val e),
      fun e => h31 (congrArg Fin.val e)⟩⟩
    · by_cases hus : u = (decorated σ π).sq
      · subst hus
        exact (termRaw_index_of_eq σ π b rfl _).trans e2
      · exact (termRaw_index_of_ne σ π b u _ hus).trans (hu u hus).1
    · by_cases hus : u = (decorated σ π).sq
      · subst hus
        exact (termRaw_index_of_eq σ π b rfl _).trans e3
      · exact (termRaw_index_of_ne σ π b u _ hus).trans (hu u hus).2

/-- Root return `(t, fresh, fresh)` of an admissible framed shape: a valid term removes two circles
iff `t` is a root (both boundary circles are `h₁`-leaves of `t`) and the choices are raise, raise,
lower, lower. -/
theorem removedCircles_rootReturn_eq_two_iff (τ : FramedShape)
    (hσ : GeometricWord.Admissible τ.toShape) (t : Fin τ.toShape.squares) (b : Fin 4 → Bool)
    (hv : TermValid τ.toShape (some t, none, none) b) :
    removedCircles τ.toShape (some t, none, none) b = 2 ↔
      (τ.toShape.index t τ.toShape.left = 1 ∧ τ.toShape.index t τ.toShape.right = 1 ∧
        ∀ u, u ≠ t → τ.toShape.index u τ.toShape.left = 0 ∧
          τ.toShape.index u τ.toShape.right = 0) ∧ b = ![true, true, false, false] := by
  have hD : ∀ k : Fin 4, ((decorated τ.toShape (some t, none, none)).dec k : ℕ) = k := by
    intro k
    fin_cases k <;> rfl
  -- the fresh outer circles are first hit at index zero, so both are raised
  have hb0 : b 0 = true :=
    eq_true_of_valid_of_first_hit_zero 4 _ _ b 0 hv (fun s hs => absurd hs (Fin.not_lt_zero s)) rfl
  have hb1 : b 1 = true := eq_true_of_valid_of_first_hit_zero 4 _ _ b 1 hv (fun s hs => by
    rw [(Fin.lt_one_iff s).mp hs]
    exact fun h => absurd (congrArg Fin.val h) (by rw [hD, hD]; decide)) rfl
  rw [removedCircles_eq_two_iff_of_valid _ hσ _ b hv]
  constructor
  · rintro ⟨-, hroot, hb2, hb3⟩
    exact ⟨hroot, funext_fin_four (hb0.trans rfl) (hb1.trans rfl) (hb2.trans rfl) (hb3.trans rfl)⟩
  · rintro ⟨hroot, rfl⟩
    exact ⟨by simp only [hD]; decide, hroot, rfl, rfl⟩

/-! ### The fresh term and the boundary pairs of a framed shape -/

/-- Fresh pattern of a framed shape: every choice of a valid term is a raise. -/
theorem eq_all_true_of_termValid_fresh (φ : FramedShape) (b : Fin 4 → Bool)
    (hv : TermValid φ.toShape (none, none, none) b) : b = fun _ => true := by
  have hD : ∀ t : Fin 4, ((decorated φ.toShape (none, none, none)).dec t : ℕ) = t := by
    intro t
    fin_cases t <;> rfl
  have hr : ∀ w : Fin (φ.interior + 2 + 1 + 1),
      (decorated φ.toShape (none, none, none)).shape.index
        (decorated φ.toShape (none, none, none)).sq w = 0 := by
    intro w
    refine Fin.cases ?_ (fun w' => Fin.cases ?_ (fun w'' => ?_) w') w <;> rfl
  funext t₀
  refine eq_true_of_valid_of_first_hit_zero 4 _ _ b t₀ hv (fun s hs h => ?_) (hr _)
  have h' := congrArg Fin.val h
  rw [hD, hD] at h'
  exact absurd (Fin.ext h') (ne_of_lt hs)

/-- For `a ≠ c` and the decorations `a, c, a, c` or `a, c, c, a` of the zero row, two raises
followed by two lowerings have coefficient `1/d²`. -/
private theorem linCoeffNat_boundaryPair (a c : ℕ) (hac : a ≠ c) (D : Fin 4 → ℕ)
    (hD : D = ![a, c, a, c] ∨ D = ![a, c, c, a]) :
    linCoeffNat d 4 (fun _ => 0) D ![true, true, false, false] = 1 / (d : ℝ) ^ 2 := by
  rcases hD with rfl | rfl <;> simp [linCoeffNat, linStepNat, Fin.tail, hac, Ne.symm hac] <;> ring

/-- For `a ≠ c` and the decorations `a, c, a, c` or `a, c, c, a` of the zero row, two raises
followed by two lowerings give the zero row. -/
private theorem linIndexNat_boundaryPair (a c : ℕ) (hac : a ≠ c) (D : Fin 4 → ℕ)
    (hD : D = ![a, c, a, c] ∨ D = ![a, c, c, a]) (j : ℕ) :
    linIndexNat 4 (fun _ => 0) D ![true, true, false, false] j = 0 := by
  rcases hD with rfl | rfl <;> simp [linIndexNat, linStepNat, Fin.tail, hac, Ne.symm hac] <;>
    split_ifs <;> omega

/-- For `L ≠ R`, the decorations `x, y, L, R` of a boundary pair `(x, y) = (L, R)` or `(R, L)` are
`a, c, a, c` or `a, c, c, a` with `a ≠ c`. -/
private theorem exists_dec_boundaryPair (σ : BipartiteShape) (x y : Fin σ.circles)
    (hxy : (x = σ.left ∧ y = σ.right) ∨ (x = σ.right ∧ y = σ.left)) (h : σ.left ≠ σ.right) :
    ∃ a c : ℕ, a ≠ c ∧
      ((fun t => ((decorated σ (none, some x, some y)).dec t).val) = ![a, c, a, c] ∨
        (fun t => ((decorated σ (none, some x, some y)).dec t).val) = ![a, c, c, a]) := by
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨σ.left.val, σ.right.val, fun e => h (Fin.ext e), Or.inl ?_⟩
    funext i
    fin_cases i <;> rfl
  · refine ⟨σ.right.val, σ.left.val, fun e => h (Fin.ext e).symm, Or.inr ?_⟩
    funext i
    fin_cases i <;> rfl

/-- The linearized row of a boundary pair `(x, y) = (L, R)` or `(R, L)` vanishes: the fresh square
is removed. -/
private theorem termRow_boundaryPair_eq_zero (σ : BipartiteShape) (x y : Fin σ.circles)
    (hxy : (x = σ.left ∧ y = σ.right) ∨ (x = σ.right ∧ y = σ.left)) (h : σ.left ≠ σ.right)
    (w : Fin (decorated σ (none, some x, some y)).shape.circles) :
    termRow σ (none, some x, some y) ![true, true, false, false] w = 0 := by
  have hr : ∀ w, (decorated σ (none, some x, some y)).shape.index
      (decorated σ (none, some x, some y)).sq w = (fun _ => 0) w.val := fun _ => rfl
  obtain ⟨a, c, hac, hdec⟩ := exists_dec_boundaryPair σ x y hxy h
  rw [termRow_eq_linIndexNat _ _ _ (fun _ => 0) hr]
  exact linIndexNat_boundaryPair a c hac _ hdec _

/-- Boundary pair `(fresh, x, y)` of a framed shape: the linearized row of a valid term vanishes iff
`(x, y)` is `(L, R)` or `(R, L)` and the choices are raise, raise, lower, lower. -/
theorem termRow_eq_zero_iff_boundaryPair (τ : FramedShape) (x y : Fin τ.toShape.circles)
    (b : Fin 4 → Bool) (hv : TermValid τ.toShape (none, some x, some y) b) :
    (∀ w, termRow τ.toShape (none, some x, some y) b w = 0) ↔
      ((x = τ.toShape.left ∧ y = τ.toShape.right) ∨ (x = τ.toShape.right ∧ y = τ.toShape.left)) ∧
        b = ![true, true, false, false] := by
  refine ⟨fun hrow => ?_, fun ⟨hxy, hb⟩ =>
    hb ▸ termRow_boundaryPair_eq_zero _ x y hxy (FramedShape.boundary_distinct τ)⟩
  have hr : ∀ w, (decorated τ.toShape (none, some x, some y)).shape.index
      (decorated τ.toShape (none, some x, some y)).sq w = 0 := fun w => rfl
  have hD0 : ((decorated τ.toShape (none, some x, some y)).dec 0 : ℕ) = (x : ℕ) := rfl
  have hD1 : ((decorated τ.toShape (none, some x, some y)).dec 1 : ℕ) = (y : ℕ) := rfl
  have hD2 : ((decorated τ.toShape (none, some x, some y)).dec 2 : ℕ) = 0 := rfl
  have hD3 : ((decorated τ.toShape (none, some x, some y)).dec 3 : ℕ) = 1 := rfl
  have hb0 : b 0 = true := eq_true_of_valid_of_first_hit_zero 4 _ _ b 0 hv
    (fun s hs => absurd hs (Fin.not_lt_zero s)) (hr _)
  have hT : ∀ w : Fin τ.toShape.circles,
      (termRow τ.toShape (none, some x, some y) b w : ℤ) =
      ((if (x : ℕ) = (w : ℕ) then 1 else 0) +
        (if (y : ℕ) = (w : ℕ) then choiceSign (b 1) else 0) +
        (if 0 = (w : ℕ) then choiceSign (b 2) else 0) +
        (if 1 = (w : ℕ) then choiceSign (b 3) else 0)) := by
    intro w
    have h := termRow_eq_add_of_valid _ _ b hv w
    rw [hr w, hD0, hD1, hD2, hD3, hb0, Nat.cast_zero, zero_add] at h
    exact h
  have hL0 : ((τ.toShape.left : Fin τ.toShape.circles) : ℕ) = 0 := rfl
  have hR1 : ((τ.toShape.right : Fin τ.toShape.circles) : ℕ) = 1 := rfl
  by_cases hxy : x = y
  · -- `x = y`: the rows of `L` and `R` cannot both vanish
    subst hxy
    exfalso
    have e0 := hT τ.toShape.left
    have e1 := hT τ.toShape.right
    rw [hrow τ.toShape.left, Nat.cast_zero, hL0] at e0
    rw [hrow τ.toShape.right, Nat.cast_zero, hR1] at e1
    rcases choiceSign_eq_one_or_eq_neg_one (b 1) with s1 | ⟨s1, -⟩ <;>
      rcases choiceSign_eq_one_or_eq_neg_one (b 2) with s2 | ⟨s2, -⟩ <;>
      rcases choiceSign_eq_one_or_eq_neg_one (b 3) with s3 | ⟨s3, -⟩ <;>
      rw [s1, s2, s3] at e0 e1 <;> split_ifs at e0 e1 <;> omega
  have hb1 : b 1 = true := eq_true_of_valid_of_first_hit_zero 4 _ _ b 1 hv (fun s hs => by
    rw [(Fin.lt_one_iff s).mp hs]
    exact hxy) (hr _)
  have hT' : ∀ w : Fin τ.toShape.circles,
      (termRow τ.toShape (none, some x, some y) b w : ℤ) =
      ((if (x : ℕ) = (w : ℕ) then 1 else 0) + (if (y : ℕ) = (w : ℕ) then 1 else 0) +
        (if 0 = (w : ℕ) then choiceSign (b 2) else 0) +
        (if 1 = (w : ℕ) then choiceSign (b 3) else 0)) := by
    intro w
    rw [hT w, hb1]
    rfl
  have hxy' : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
  have hx := hT' x
  have hy := hT' y
  rw [hrow x, Nat.cast_zero, ite_eq_left rfl, ite_eq_right (Ne.symm hxy')] at hx
  rw [hrow y, Nat.cast_zero, ite_eq_left rfl, ite_eq_right hxy'] at hy
  have key : (((x : ℕ) = 0 ∧ (y : ℕ) = 1) ∨ ((x : ℕ) = 1 ∧ (y : ℕ) = 0)) ∧
      b 2 = false ∧ b 3 = false := by
    rcases choiceSign_eq_one_or_eq_neg_one (b 2) with e2 | ⟨e2, hb2⟩ <;>
      rcases choiceSign_eq_one_or_eq_neg_one (b 3) with e3 | ⟨e3, hb3⟩ <;>
      rw [e2, e3] at hx hy
    · exfalso
      split_ifs at hx hy <;> omega
    · exfalso
      split_ifs at hx hy <;> omega
    · exfalso
      split_ifs at hx hy <;> omega
    · refine ⟨?_, hb2, hb3⟩
      split_ifs at hx hy <;> omega
  refine ⟨key.1.imp (fun h => ⟨Fin.ext h.1, Fin.ext h.2⟩) (fun h => ⟨Fin.ext h.1, Fin.ext h.2⟩),
    funext_fin_four ?_ ?_ ?_ ?_⟩
  · rw [hb0]; rfl
  · rw [hb1]; rfl
  · rw [key.2.1]; rfl
  · rw [key.2.2]; rfl

/-! ### The leading terms of a wrap -/

/-- The index of `wrap τ`. -/
private theorem wrap_index (τ : FramedShape) (u : Fin τ.wrap.toShape.squares)
    (w : Fin τ.wrap.toShape.circles) :
    τ.wrap.toShape.index u w =
      if u.val = 0 then (if w.val < 4 then 1 else 0)
      else if 2 ≤ w.val then τ.value (u.val - 1) (w.val - 2) else 0 := rfl

/-- The outer circles `0, 1` of `wrap τ` are joined to the root square only. -/
private theorem wrap_index_of_lt_two (τ : FramedShape) (u : Fin τ.wrap.toShape.squares)
    (w : Fin τ.wrap.toShape.circles) (hw : (w : ℕ) < 2) :
    τ.wrap.toShape.index u w = if (u : ℕ) = 0 then 1 else 0 := by
  rw [wrap_index]
  split_ifs <;> omega

/-- The six leading terms, as explicit alternatives. -/
private theorem eq_of_mem_wrapLeading (τ : FramedShape)
    (p : Pattern τ.wrap.toShape × (Fin 4 → Bool)) (h : p ∈ wrapLeading τ) :
    p = ((none, none, none), fun _ => true) ∨
    p = ((some (0 : Fin (τ.squares + 1)), none, none), ![true, true, false, false]) ∨
    p = ((none, some (0 : Fin (τ.interior + 2 + 2)), some (1 : Fin (τ.interior + 2 + 2))),
      ![true, true, false, false]) ∨
    p = ((none, some (1 : Fin (τ.interior + 2 + 2)), some (0 : Fin (τ.interior + 2 + 2))),
      ![true, true, false, false]) ∨
    p = ((some (0 : Fin (τ.squares + 1)), some (2 : Fin (τ.interior + 2 + 2)),
      some (3 : Fin (τ.interior + 2 + 2))), fun _ => false) ∨
    p = ((some (0 : Fin (τ.squares + 1)), some (3 : Fin (τ.interior + 2 + 2)),
      some (2 : Fin (τ.interior + 2 + 2))), fun _ => false) := by
  unfold wrapLeading at h
  rcases Finset.mem_insert.1 h with h | h
  · exact Or.inl h
  rcases Finset.mem_insert.1 h with h | h
  · exact Or.inr (Or.inl h)
  rcases Finset.mem_insert.1 h with h | h
  · exact Or.inr (Or.inr (Or.inl h))
  rcases Finset.mem_insert.1 h with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  rcases Finset.mem_insert.1 h with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_singleton.1 h)))))

private theorem rootReturn_mem_wrapLeading (τ : FramedShape) (t : Fin τ.wrap.toShape.squares)
    (ht : (t : ℕ) = 0) : ((some t, none, none), ![true, true, false, false]) ∈ wrapLeading τ := by
  obtain rfl : t = (0 : Fin (τ.squares + 1)) := Fin.ext ht
  unfold wrapLeading
  exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

private theorem boundaryPair_mem_wrapLeading (τ : FramedShape) (x y : Fin τ.wrap.toShape.circles)
    (hxy : (x = τ.wrap.toShape.left ∧ y = τ.wrap.toShape.right) ∨
      (x = τ.wrap.toShape.right ∧ y = τ.wrap.toShape.left)) :
    ((none, some x, some y), ![true, true, false, false]) ∈ wrapLeading τ := by
  unfold wrapLeading
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_self _ _)))

private theorem innerPair_mem_wrapLeading (τ : FramedShape) (t : Fin τ.wrap.toShape.squares)
    (x y : Fin τ.wrap.toShape.circles) (ht : (t : ℕ) = 0)
    (hxy : ((x : ℕ) = 2 ∧ (y : ℕ) = 3) ∨ ((x : ℕ) = 3 ∧ (y : ℕ) = 2)) :
    ((some t, some x, some y), fun _ => false) ∈ wrapLeading τ := by
  obtain rfl : t = (0 : Fin (τ.squares + 1)) := Fin.ext ht
  unfold wrapLeading
  rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · obtain rfl : x = (2 : Fin (τ.interior + 2 + 2)) := Fin.ext hx
    obtain rfl : y = (3 : Fin (τ.interior + 2 + 2)) := Fin.ext hy
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
  · obtain rfl : x = (3 : Fin (τ.interior + 2 + 2)) := Fin.ext hx
    obtain rfl : y = (2 : Fin (τ.interior + 2 + 2)) := Fin.ext hy
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))

/-- Root return of an admissible wrap: a valid term removes two circles iff the decorated square is
the root and both old boundary edges are lowered. -/
private theorem removedCircles_eq_two_iff_rootReturn (τ : FramedShape)
    (hσ : GeometricWord.Admissible τ.wrap.toShape)
    (t : Fin τ.wrap.toShape.squares) (b : Fin 4 → Bool)
    (hv : TermValid τ.wrap.toShape (some t, none, none) b) :
    removedCircles τ.wrap.toShape (some t, none, none) b = 2 ↔
      (t : ℕ) = 0 ∧ b = ![true, true, false, false] := by
  have hL := wrap_index_of_lt_two τ t τ.wrap.toShape.left Nat.zero_lt_two
  have hR := wrap_index_of_lt_two τ t τ.wrap.toShape.right Nat.one_lt_two
  rw [removedCircles_rootReturn_eq_two_iff τ.wrap hσ t b hv, hL, hR]
  refine and_congr_left' ⟨fun h => ?_, fun ht => ⟨ite_eq_left ht, ite_eq_left ht, fun u hu => ?_⟩⟩
  · by_contra ht
    rw [ite_eq_right ht] at h
    exact absurd h.1 (by decide)
  · have hu0 : ¬(u : ℕ) = 0 := fun h => hu (Fin.ext (h.trans ht.symm))
    rw [wrap_index_of_lt_two τ u _ Nat.zero_lt_two, wrap_index_of_lt_two τ u _ Nat.one_lt_two]
    exact ⟨ite_eq_right hu0, ite_eq_right hu0⟩

/-- Inner pair of an admissible wrap: a valid term removes one square and two circles iff the
decorated square is the root, the new boundary is the inner pair `{2, 3}` and all four choices are
lowerings. -/
private theorem removed_eq_iff_innerPair (τ : FramedShape)
    (hσ : GeometricWord.Admissible τ.wrap.toShape)
    (t : Fin τ.wrap.toShape.squares) (x y : Fin τ.wrap.toShape.circles) (b : Fin 4 → Bool)
    (hv : TermValid τ.wrap.toShape (some t, some x, some y) b) :
    (removedSquares τ.wrap.toShape (some t, some x, some y) b = 1 ∧
      removedCircles τ.wrap.toShape (some t, some x, some y) b = 2) ↔
      (t : ℕ) = 0 ∧ (((x : ℕ) = 2 ∧ (y : ℕ) = 3) ∨ ((x : ℕ) = 3 ∧ (y : ℕ) = 2)) ∧
        b = fun _ => false := by
  have hD0 : ((decorated τ.wrap.toShape (some t, some x, some y)).dec 0 : ℕ) = (x : ℕ) := rfl
  have hD1 : ((decorated τ.wrap.toShape (some t, some x, some y)).dec 1 : ℕ) = (y : ℕ) := rfl
  have hD2 : ((decorated τ.wrap.toShape (some t, some x, some y)).dec 2 : ℕ) = 0 := rfl
  have hD3 : ((decorated τ.wrap.toShape (some t, some x, some y)).dec 3 : ℕ) = 1 := rfl
  have hl : ((termRaw τ.wrap.toShape (some t, some x, some y) b).left : ℕ) = (x : ℕ) := rfl
  have hr : ((termRaw τ.wrap.toShape (some t, some x, some y) b).right : ℕ) = (y : ℕ) := rfl
  have hL0 : (τ.wrap.toShape.left : ℕ) = 0 := rfl
  have hR1 : (τ.wrap.toShape.right : ℕ) = 1 := rfl
  have hrow : ∀ w : Fin τ.wrap.toShape.circles,
      (decorated τ.wrap.toShape (some t, some x, some y)).shape.index
        (decorated τ.wrap.toShape (some t, some x, some y)).sq w = τ.wrap.toShape.index t w :=
    fun w => rfl
  have hu2 : ∀ u : Fin τ.wrap.toShape.squares,
      (decorated τ.wrap.toShape (some t, some x, some y)).shape.index u
        ((decorated τ.wrap.toShape (some t, some x, some y)).dec 2) =
        if (u : ℕ) = 0 then 1 else 0 :=
    fun u => wrap_index_of_lt_two τ u τ.wrap.toShape.left Nat.zero_lt_two
  have hu3 : ∀ u : Fin τ.wrap.toShape.squares,
      (decorated τ.wrap.toShape (some t, some x, some y)).shape.index u
        ((decorated τ.wrap.toShape (some t, some x, some y)).dec 3) =
        if (u : ℕ) = 0 then 1 else 0 :=
    fun u => wrap_index_of_lt_two τ u τ.wrap.toShape.right Nat.one_lt_two
  obtain ⟨u0, hu0⟩ : ∃ u : Fin τ.wrap.toShape.squares, (u : ℕ) = 0 :=
    ⟨⟨0, by show 0 < τ.squares + 1; omega⟩, rfl⟩
  rw [removedSquares_eq_one_iff _ hσ, removedCircles_eq_two_iff _ hσ]
  by_cases ht : (t : ℕ) = 0
  · have hT : ∀ w : Fin τ.wrap.toShape.circles,
        (termRow τ.wrap.toShape (some t, some x, some y) b w : ℤ) =
        (if (w : ℕ) < 4 then 1 else 0) +
          ((if (x : ℕ) = (w : ℕ) then choiceSign (b 0) else 0) +
            (if (y : ℕ) = (w : ℕ) then choiceSign (b 1) else 0) +
            (if 0 = (w : ℕ) then choiceSign (b 2) else 0) +
            (if 1 = (w : ℕ) then choiceSign (b 3) else 0)) := by
      intro w
      have h := termRow_eq_add_of_valid _ _ b hv w
      rw [hrow w, wrap_index, ite_eq_left ht, hD0, hD1, hD2, hD3] at h
      push_cast at h
      exact h
    constructor
    · rintro ⟨hrow0, -, -, -⟩
      obtain ⟨w2, hw2⟩ : ∃ w : Fin τ.wrap.toShape.circles, (w : ℕ) = 2 :=
        ⟨⟨2, by show 2 < τ.interior + 2 + 2; omega⟩, rfl⟩
      obtain ⟨w3, hw3⟩ : ∃ w : Fin τ.wrap.toShape.circles, (w : ℕ) = 3 :=
        ⟨⟨3, by show 3 < τ.interior + 2 + 2; omega⟩, rfl⟩
      have h2 := hT w2
      have h3 := hT w3
      have hwL := hT τ.wrap.toShape.left
      have hwR := hT τ.wrap.toShape.right
      rw [hrow0 w2, Nat.cast_zero, hw2, ite_eq_left (by decide : (2 : ℕ) < 4),
        ite_eq_right (by decide : ¬(0 : ℕ) = 2), ite_eq_right (by decide : ¬(1 : ℕ) = 2)] at h2
      rw [hrow0 w3, Nat.cast_zero, hw3, ite_eq_left (by decide : (3 : ℕ) < 4),
        ite_eq_right (by decide : ¬(0 : ℕ) = 3), ite_eq_right (by decide : ¬(1 : ℕ) = 3)] at h3
      rw [hrow0 τ.wrap.toShape.left, Nat.cast_zero, hL0, ite_eq_left (by decide : (0 : ℕ) < 4),
        ite_eq_left (rfl : (0 : ℕ) = 0), ite_eq_right (by decide : ¬(1 : ℕ) = 0)] at hwL
      rw [hrow0 τ.wrap.toShape.right, Nat.cast_zero, hR1, ite_eq_left (by decide : (1 : ℕ) < 4),
        ite_eq_right (by decide : ¬(0 : ℕ) = 1), ite_eq_left (rfl : (1 : ℕ) = 1)] at hwR
      have key : (((x : ℕ) = 2 ∧ (y : ℕ) = 3) ∨ ((x : ℕ) = 3 ∧ (y : ℕ) = 2)) ∧
          b 0 = false ∧ b 1 = false := by
        rcases choiceSign_eq_one_or_eq_neg_one (b 0) with e0 | ⟨e0, hb0⟩ <;>
          rcases choiceSign_eq_one_or_eq_neg_one (b 1) with e1 | ⟨e1, hb1⟩ <;>
          rw [e0, e1] at h2 h3
        · exfalso
          split_ifs at h2 h3 <;> omega
        · exfalso
          split_ifs at h2 h3 <;> omega
        · exfalso
          split_ifs at h2 h3 <;> omega
        · refine ⟨?_, hb0, hb1⟩
          split_ifs at h2 h3 <;> omega
      obtain ⟨hxy23, hb0, hb1⟩ := key
      have hx0 : ¬(x : ℕ) = 0 := by omega
      have hy0 : ¬(y : ℕ) = 0 := by omega
      have hx1 : ¬(x : ℕ) = 1 := by omega
      have hy1 : ¬(y : ℕ) = 1 := by omega
      rw [ite_eq_right hx0, ite_eq_right hy0] at hwL
      rw [ite_eq_right hx1, ite_eq_right hy1] at hwR
      have hb2 : b 2 = false := by
        rcases choiceSign_eq_one_or_eq_neg_one (b 2) with e2 | ⟨-, e2⟩
        · exfalso
          rw [e2] at hwL
          omega
        · exact e2
      have hb3 : b 3 = false := by
        rcases choiceSign_eq_one_or_eq_neg_one (b 3) with e3 | ⟨-, e3⟩
        · exfalso
          rw [e3] at hwR
          omega
        · exact e3
      exact ⟨ht, hxy23, funext_fin_four hb0 hb1 hb2 hb3⟩
    · rintro ⟨-, hxy23, rfl⟩
      have hrow0 : ∀ w : Fin τ.wrap.toShape.circles,
          termRow τ.wrap.toShape (some t, some x, some y) (fun _ => false) w = 0 := by
        intro w
        have h := hT w
        simp only [choiceSign, Bool.false_eq_true, ↓reduceIte] at h
        have h0 : (termRow τ.wrap.toShape (some t, some x, some y) (fun _ => false) w : ℤ)
            = 0 := by
          rw [h]
          rcases hxy23 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> omega
        exact_mod_cast h0
      refine ⟨hrow0, ?_, ⟨fun u => ?_, ?_, ?_⟩, ⟨fun u => ?_, ?_, ?_⟩⟩
      · exact fun h => absurd (congrArg Fin.val h) (by rw [hD2, hD3]; decide)
      · by_cases hu : u = t
        · exact (termRaw_index_of_eq τ.wrap.toShape (some t, some x, some y) _ hu _).trans
            (hrow0 _)
        · exact (termRaw_index_of_ne τ.wrap.toShape (some t, some x, some y) _ u _ hu).trans
            ((hu2 u).trans (ite_eq_right fun h => hu (Fin.ext (h.trans ht.symm))))
      · exact fun h => absurd (congrArg Fin.val h) (by rw [hD2, hl]; omega)
      · exact fun h => absurd (congrArg Fin.val h) (by rw [hD2, hr]; omega)
      · by_cases hu : u = t
        · exact (termRaw_index_of_eq τ.wrap.toShape (some t, some x, some y) _ hu _).trans
            (hrow0 _)
        · exact (termRaw_index_of_ne τ.wrap.toShape (some t, some x, some y) _ u _ hu).trans
            ((hu3 u).trans (ite_eq_right fun h => hu (Fin.ext (h.trans ht.symm))))
      · exact fun h => absurd (congrArg Fin.val h) (by rw [hD3, hl]; omega)
      · exact fun h => absurd (congrArg Fin.val h) (by rw [hD3, hr]; omega)
  · refine iff_of_false ?_ (fun h => ht h.1)
    rintro ⟨-, -, ⟨h2u, -, -⟩, -⟩
    have hne : u0 ≠ t := fun h => ht (by rw [← h]; exact hu0)
    have h0 := (termRaw_index_of_ne τ.wrap.toShape (some t, some x, some y) b u0 _ hne).symm.trans
      (h2u u0)
    rw [hu2 u0, hu0] at h0
    simp at h0

/-- For an admissible wrap, a valid term is leading iff it is one of the six terms of
`wrapLeading`. -/
theorem isLeading_wrap_iff (τ : FramedShape) (hσ : GeometricWord.Admissible τ.wrap.toShape)
    (π : Pattern τ.wrap.toShape) (b : Fin 4 → Bool)
    (hv : TermValid τ.wrap.toShape π b) :
    IsLeading τ.wrap.toShape π b ↔ (π, b) ∈ wrapLeading τ := by
  rcases π with ⟨_ | t, _ | x, _ | y⟩
  · -- the fresh term
    obtain rfl := eq_all_true_of_termValid_fresh τ.wrap b hv
    exact iff_of_true (Or.inl rfl) (Finset.mem_insert_self _ _)
  · -- mixed kind
    refine iff_of_false ?_ (fun h => ?_)
    · rintro (h | ⟨-, h2, -, -⟩ | ⟨h1, -, -, -⟩ | ⟨h1, -, -, -, -⟩)
      · cases h
      · exact h2 rfl
      · exact h1 rfl
      · exact h1 rfl
    · rcases eq_of_mem_wrapLeading τ _ h with h | h | h | h | h | h <;> cases h
  · -- mixed kind
    refine iff_of_false ?_ (fun h => ?_)
    · rintro (h | ⟨-, -, h3, -⟩ | ⟨h1, -, -, -⟩ | ⟨h1, -, -, -, -⟩)
      · cases h
      · exact h3 rfl
      · exact h1 rfl
      · exact h1 rfl
    · rcases eq_of_mem_wrapLeading τ _ h with h | h | h | h | h | h <;> cases h
  · -- boundary pair
    have hL : IsLeading τ.wrap.toShape (none, some x, some y) b ↔
        removedSquares τ.wrap.toShape (none, some x, some y) b = 1 := by
      constructor
      · rintro (h | ⟨-, -, -, h⟩ | ⟨h1, -, -, -⟩ | ⟨h1, -, -, -, -⟩)
        · cases h
        · exact h
        · exact absurd rfl h1
        · exact absurd rfl h1
      · intro h
        exact Or.inr (Or.inl ⟨rfl, Option.some_ne_none x, Option.some_ne_none y, h⟩)
    rw [hL, removedSquares_eq_one_iff _ hσ, termRow_eq_zero_iff_boundaryPair τ.wrap x y b hv]
    constructor
    · rintro ⟨hxy01, rfl⟩
      exact boundaryPair_mem_wrapLeading τ x y hxy01
    · intro h
      rcases eq_of_mem_wrapLeading τ _ h with h | h | h | h | h | h
      all_goals cases h
      · exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩
  · -- root return
    have hL : IsLeading τ.wrap.toShape (some t, none, none) b ↔
        removedCircles τ.wrap.toShape (some t, none, none) b = 2 := by
      constructor
      · rintro (h | ⟨h1, -, -, -⟩ | ⟨-, -, -, h⟩ | ⟨-, h2, -, -, -⟩)
        · cases h
        · cases h1
        · exact h
        · exact absurd rfl h2
      · intro h
        exact Or.inr (Or.inr (Or.inl ⟨Option.some_ne_none t, rfl, rfl, h⟩))
    rw [hL, removedCircles_eq_two_iff_rootReturn τ hσ t b hv]
    constructor
    · rintro ⟨ht, rfl⟩
      exact rootReturn_mem_wrapLeading τ t ht
    · intro h
      rcases eq_of_mem_wrapLeading τ _ h with h | h | h | h | h | h
      all_goals cases h
      exact ⟨rfl, rfl⟩
  · -- mixed kind
    refine iff_of_false ?_ (fun h => ?_)
    · rintro (h | ⟨h1, -, -, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, h2, -, -, -⟩)
      · cases h
      · cases h1
      · cases h3
      · exact h2 rfl
    · rcases eq_of_mem_wrapLeading τ _ h with h | h | h | h | h | h <;> cases h
  · -- mixed kind
    refine iff_of_false ?_ (fun h => ?_)
    · rintro (h | ⟨h1, -, -, -⟩ | ⟨-, h2, -, -⟩ | ⟨-, -, h3, -, -⟩)
      · cases h
      · cases h1
      · cases h2
      · exact h3 rfl
    · rcases eq_of_mem_wrapLeading τ _ h with h | h | h | h | h | h <;> cases h
  · -- inner pair
    have hL : IsLeading τ.wrap.toShape (some t, some x, some y) b ↔
        (removedSquares τ.wrap.toShape (some t, some x, some y) b = 1 ∧
          removedCircles τ.wrap.toShape (some t, some x, some y) b = 2) := by
      constructor
      · rintro (h | ⟨h1, -, -, -⟩ | ⟨-, h2, -, -⟩ | ⟨-, -, -, hs, hc⟩)
        · cases h
        · cases h1
        · cases h2
        · exact ⟨hs, hc⟩
      · rintro ⟨hs, hc⟩
        exact Or.inr (Or.inr (Or.inr ⟨Option.some_ne_none t, Option.some_ne_none x,
          Option.some_ne_none y, hs, hc⟩))
    rw [hL, removed_eq_iff_innerPair τ hσ t x y b hv]
    constructor
    · rintro ⟨ht, hxy23, rfl⟩
      exact innerPair_mem_wrapLeading τ t x y ht hxy23
    · intro h
      rcases eq_of_mem_wrapLeading τ _ h with h | h | h | h | h | h
      all_goals cases h
      · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨rfl, Or.inr ⟨rfl, rfl⟩, rfl⟩

/-! ### Identification of the leading terms -/

/-- An off-diagonal term is its linearization coefficient times the unpruned matrix. -/
theorem termCoeff_smul_eq_linCoeff_smul (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool)
    (v : Fin m → Fin d → ℝ)
    (h : (decorated σ π).shape.left ≠ (decorated σ π).shape.right) :
    termCoeff σ d m π b • (termShape σ π b).matrix v =
      linCoeff d 4 ((decorated σ π).shape.index (decorated σ π).sq) (decorated σ π).dec b •
        (termRaw σ π b).matrix v := by
  rw [termCoeff, ite_eq_right h, matrix_eq_prune (termRaw σ π b) v, smul_smul]
  rfl

/-- If `ρ` is `σ'` with `a` more squares and `c` more circles, all isolated and off the boundary,
along embeddings `es`, `ec` that keep the indices and the boundary, then
`M(ρ) = (m − |σ'|_□)^{(a)} (d − |σ'|_○)^{(c)} M(σ')`. -/
theorem matrix_eq_of_embed (ρ σ' : BipartiteShape) {a c : ℕ}
    (hsq : ρ.squares = σ'.squares + a) (hci : ρ.circles = σ'.circles + c)
    (es : Fin σ'.squares ↪ Fin ρ.squares) (ec : Fin σ'.circles ↪ Fin ρ.circles)
    (hidx : ∀ u w, ρ.index (es u) (ec w) = σ'.index u w)
    (hL : ec σ'.left = ρ.left) (hR : ec σ'.right = ρ.right)
    (hs : ∀ u, u ∉ Set.range es → ∀ w, ρ.index u w = 0)
    (hc : ∀ w, w ∉ Set.range ec → ∀ u, ρ.index u w = 0) (v : Fin m → Fin d → ℝ) :
    ρ.matrix v = (((m - σ'.squares).descFactorial a *
        (d - σ'.circles).descFactorial c : ℕ) : ℝ) • σ'.matrix v := by
  have h1 : ρ.squares - σ'.squares = a := by omega
  have h2 : ρ.circles - σ'.circles = c := by omega
  rw [matrix_eq_restrict ρ es ec σ'.left σ'.right hL hR hs hc v, h1, h2]
  congr 1
  have e : Iso (ρ.restrict es ec σ'.left σ'.right) σ' :=
    { square := Equiv.refl _, circle := Equiv.refl _, left := rfl, right := rfl,
      edge := fun a b => (hidx a b).symm }
  exact e.matrix_eq v

/-- The shift `u ↦ u + k`. -/
def shiftEmb {n N : ℕ} (k : ℕ) (h : n + k ≤ N) : Fin n ↪ Fin N :=
  ⟨fun u => ⟨u.val + k, by omega⟩, fun a b hab => Fin.ext (by
    have := congrArg Fin.val hab
    simp only at this
    omega)⟩

/-- The shift embedding adds `k` to the value. -/
theorem shiftEmb_val {n N : ℕ} (k : ℕ) (h : n + k ≤ N) (u : Fin n) :
    (shiftEmb k h u).val = u.val + k := rfl

/-! #### The decorations of a framed shape -/

/-- With both outer labels old, the decorations of a framed shape are `x, y, 0, 1`. -/
private theorem dec_val_old_outer (φ : FramedShape) (α : Option (Fin φ.toShape.squares))
    (x y : Fin φ.toShape.circles) :
    (fun i => ((decorated φ.toShape (α, some x, some y)).dec i).val) = ![x.val, y.val, 0, 1] := by
  rcases α with _ | t <;> funext i <;> fin_cases i <;> rfl

/-! #### The fresh term -/

/-- The fresh term of any framed shape is its wrap. -/
theorem termCoeff_smul_fresh (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    termCoeff τ.toShape d m (none, none, none) (fun _ => true) •
        (termShape τ.toShape (none, none, none) (fun _ => true)).matrix v =
      τ.wrap.toShape.matrix v := by
  have hnd : (decorated τ.toShape (none, none, none)).shape.left ≠
      (decorated τ.toShape (none, none, none)).shape.right := fun h =>
    absurd (congrArg Fin.val h) (show (0 : ℕ) ≠ 1 by omega)
  rw [termCoeff_smul_eq_linCoeff_smul _ _ _ v hnd, linCoeff_four_true, one_smul, termRaw_fresh τ]

/-! #### The boundary pairs -/

/-- For `L ≠ R`, a boundary pair `(x, y) = (L, R)` or `(R, L)` is `(m − sq)/d²` times the matrix
of `σ` with boundary `x, y`. -/
private theorem termCoeff_smul_boundaryPair_withBoundary (σ : BipartiteShape)
    (x y : Fin σ.circles) (hxy : (x = σ.left ∧ y = σ.right) ∨ (x = σ.right ∧ y = σ.left))
    (h : σ.left ≠ σ.right) (v : Fin m → Fin d → ℝ) :
    termCoeff σ d m (none, some x, some y) ![true, true, false, false] •
        (termShape σ (none, some x, some y) ![true, true, false, false]).matrix v =
      (((m - σ.squares : ℕ) : ℝ) / (d : ℝ) ^ 2) • (σ.withBoundary x y).matrix v := by
  have hne : x ≠ y := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact Ne.symm h
  have hnd : (decorated σ (none, some x, some y)).shape.left ≠
      (decorated σ (none, some x, some y)).shape.right := hne
  have hr : ∀ w, (decorated σ (none, some x, some y)).shape.index
      (decorated σ (none, some x, some y)).sq w = (fun _ => 0) w.val := fun _ => rfl
  obtain ⟨a, c, hac, hdec⟩ := exists_dec_boundaryPair σ x y hxy h
  rw [termCoeff_smul_eq_linCoeff_smul _ _ _ v hnd, linCoeff_eq_linCoeffNat 4 _ (fun _ => 0) hr,
    linCoeffNat_boundaryPair a c hac _ hdec]
  have hs1 : (σ.withBoundary x y).squares + 1 ≤
      (termRaw σ (none, some x, some y) ![true, true, false, false]).squares := le_refl _
  have hc0 : (σ.withBoundary x y).circles + 0 ≤
      (termRaw σ (none, some x, some y) ![true, true, false, false]).circles := le_refl _
  rw [matrix_eq_of_embed (termRaw σ (none, some x, some y) ![true, true, false, false])
    (σ.withBoundary x y) (a := 1) (c := 0) rfl rfl (shiftEmb 1 hs1) (shiftEmb 0 hc0)
    (fun u w => ?_) (Fin.ext rfl) (Fin.ext rfl) (fun u hu w => ?_) (fun w hw u => ?_) v]
  · rw [Nat.descFactorial_one, Nat.descFactorial_zero, mul_one, smul_smul,
      show (σ.withBoundary x y).squares = σ.squares from rfl]
    congr 1
    ring
  · rw [termRaw_index_of_ne _ _ _ _ _ (fun h' => by
      have h'' := congrArg Fin.val h'
      change u.val + 1 = 0 at h''
      omega)]
    show σ.addSquare.index (shiftEmb 1 hs1 u) (shiftEmb 0 hc0 w) = σ.index u w
    have hu : (shiftEmb 1 hs1 u : Fin (σ.squares + 1)) = Fin.succ u := Fin.ext rfl
    have hw : (shiftEmb 0 hc0 w : Fin σ.circles) = w := Fin.ext rfl
    rw [hu, hw]
    rfl
  · have hu0 : u = (decorated σ (none, some x, some y)).sq := by
      by_contra hne'
      apply hu
      obtain ⟨u', rfl⟩ := Fin.exists_succ_eq.mpr hne'
      exact ⟨u', Fin.ext rfl⟩
    rw [hu0, termRaw_index_of_eq _ _ _ rfl]
    exact termRow_boundaryPair_eq_zero σ x y hxy h w
  · exact absurd ⟨w, Fin.ext rfl⟩ hw

/-- Boundary pair `(L, R)` with `L ≠ R`: the fresh square is removed; coefficient `(m − sq)/d²`,
shape `σ`. -/
theorem termCoeff_smul_boundaryPair (σ : BipartiteShape) (h : σ.left ≠ σ.right)
    (v : Fin m → Fin d → ℝ) :
    termCoeff σ d m (none, some σ.left, some σ.right) ![true, true, false, false] •
        (termShape σ (none, some σ.left, some σ.right) ![true, true, false, false]).matrix v =
      (((m - σ.squares : ℕ) : ℝ) / (d : ℝ) ^ 2) • σ.matrix v :=
  termCoeff_smul_boundaryPair_withBoundary σ σ.left σ.right (Or.inl ⟨rfl, rfl⟩) h v

/-- Boundary pair `(R, L)` with `L ≠ R`: the transpose, `(m − sq)/d²` times `M(σ)ᵀ`. -/
theorem termCoeff_smul_boundaryPair_swap (σ : BipartiteShape) (h : σ.left ≠ σ.right)
    (v : Fin m → Fin d → ℝ) :
    termCoeff σ d m (none, some σ.right, some σ.left) ![true, true, false, false] •
        (termShape σ (none, some σ.right, some σ.left) ![true, true, false, false]).matrix v =
      (((m - σ.squares : ℕ) : ℝ) / (d : ℝ) ^ 2) • (σ.matrix v)ᵀ := by
  rw [termCoeff_smul_boundaryPair_withBoundary σ σ.right σ.left (Or.inr ⟨rfl, rfl⟩) h v,
    ← matrix_transpose]
  rfl

/-! #### The root return -/

/-- Root return at a root `t` (the boundary circles `L ≠ R` are both `h₁`-leaves of `t`): the old
boundary circles are removed and the fresh ones take their place; coefficient
`(d − circles)^{(2)}/d²`, shape `≅ σ`. -/
theorem termCoeff_smul_rootReturn (σ : BipartiteShape) (t : Fin σ.squares)
    (h : σ.left ≠ σ.right) (hL : σ.index t σ.left = 1) (hR : σ.index t σ.right = 1)
    (hu : ∀ u, u ≠ t → σ.index u σ.left = 0 ∧ σ.index u σ.right = 0)
    (v : Fin m → Fin d → ℝ) :
    termCoeff σ d m (some t, none, none) ![true, true, false, false] •
        (termShape σ (some t, none, none) ![true, true, false, false]).matrix v =
      ((((d - σ.circles).descFactorial 2 : ℕ) : ℝ) / (d : ℝ) ^ 2) • σ.matrix v := by
  have hLv : σ.left.val ≠ σ.right.val := fun e => h (Fin.ext e)
  have hLc := σ.left.isLt
  have hRc := σ.right.isLt
  -- the row of `t` in the decorated shape, as a function of the circle value
  let Rt : ℕ → ℕ := fun j => if hj : 2 ≤ j ∧ j - 2 < σ.circles then σ.index t ⟨j - 2, hj.2⟩ else 0
  have hRt2 : ∀ w : Fin σ.circles, Rt (w.val + 2) = σ.index t w := by
    intro w
    have hw := w.isLt
    simp only [Rt, show 2 ≤ w.val + 2 ∧ w.val + 2 - 2 < σ.circles from ⟨by omega, by omega⟩]
    rfl
  have hRt0 : Rt 0 = 0 := by simp [Rt]
  have hRt1 : Rt 1 = 0 := by simp [Rt]
  have hRt : ∀ w, (decorated σ (some t, none, none)).shape.index
      (decorated σ (some t, none, none)).sq w = Rt w.val := by
    intro w
    obtain ⟨w, hw⟩ := w
    rcases w with _ | _ | w
    · exact hRt0.symm
    · exact hRt1.symm
    · have hw' : w < σ.circles := by
        change w + 1 + 1 < σ.circles + 1 + 1 at hw
        omega
      exact (hRt2 ⟨w, hw'⟩).symm
  have hRL : Rt (σ.left.val + 2) = 1 := (hRt2 σ.left).trans hL
  have hRR : Rt (σ.right.val + 2) = 1 := (hRt2 σ.right).trans hR
  have hdec : (fun i => ((decorated σ (some t, none, none)).dec i).val) =
      ![0, 1, σ.left.val + 2, σ.right.val + 2] := by
    funext i
    fin_cases i <;> rfl
  have hnd : (decorated σ (some t, none, none)).shape.left ≠
      (decorated σ (some t, none, none)).shape.right := fun e =>
    absurd (congrArg Fin.val e) (show (0 : ℕ) ≠ 1 by omega)
  have hcoeff : linCoeffNat d 4 Rt ![0, 1, σ.left.val + 2, σ.right.val + 2]
      ![true, true, false, false] = 1 / (d : ℝ) ^ 2 := by
    simp [linCoeffNat, linStepNat, Fin.tail, hRL, hRR, Ne.symm hLv]
    ring
  -- the linearized row at the relevant circles
  have hrowL : linIndexNat 4 Rt ![0, 1, σ.left.val + 2, σ.right.val + 2]
      ![true, true, false, false] (σ.left.val + 2) = 0 := by
    simp [linIndexNat, linStepNat, Fin.tail, hRL, hLv]
  have hrowR : linIndexNat 4 Rt ![0, 1, σ.left.val + 2, σ.right.val + 2]
      ![true, true, false, false] (σ.right.val + 2) = 0 := by
    simp [linIndexNat, linStepNat, Fin.tail, hRR, Ne.symm hLv]
  have hrow0 : linIndexNat 4 Rt ![0, 1, σ.left.val + 2, σ.right.val + 2]
      ![true, true, false, false] 0 = 1 := by
    simp [linIndexNat, linStepNat, Fin.tail, hRt0]
  have hrow1 : linIndexNat 4 Rt ![0, 1, σ.left.val + 2, σ.right.val + 2]
      ![true, true, false, false] 1 = 1 := by
    simp [linIndexNat, linStepNat, Fin.tail, hRt1]
  have hrowO : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ σ.left.val + 2 → j ≠ σ.right.val + 2 →
      linIndexNat 4 Rt ![0, 1, σ.left.val + 2, σ.right.val + 2] ![true, true, false, false] j =
        Rt j := by
    intro j h0 h1' h2 h3
    simp [linIndexNat, linStepNat, Fin.tail, h0, h1', h2, h3]
  have hrowv : ∀ w, termRow σ (some t, none, none) ![true, true, false, false] w =
      linIndexNat 4 Rt ![0, 1, σ.left.val + 2, σ.right.val + 2] ![true, true, false, false]
        w.val := by
    intro w
    rw [termRow_eq_linIndexNat _ _ _ Rt hRt, hdec]
  rw [termCoeff_smul_eq_linCoeff_smul _ _ _ v hnd, linCoeff_eq_linCoeffNat 4 _ Rt hRt, hdec,
    hcoeff]
  -- the circle embedding: `L ↦ 0`, `R ↦ 1`, the others shifted by two
  let ecf : Fin σ.circles → Fin (σ.circles + 1 + 1) := fun w =>
    if w = σ.left then ⟨0, by omega⟩ else if w = σ.right then ⟨1, by omega⟩
      else ⟨w.val + 2, by omega⟩
  have hec : ∀ w, (ecf w).val = if w = σ.left then 0 else if w = σ.right then 1 else w.val + 2 := by
    intro w
    simp only [ecf]
    split_ifs <;> rfl
  have hinj : Function.Injective ecf := by
    intro a c hac
    have hv := congrArg Fin.val hac
    rw [hec, hec] at hv
    by_cases ha : a = σ.left <;> by_cases hc : c = σ.left
    · rw [ha, hc]
    · rw [ite_eq_left ha] at hv
      by_cases hc' : c = σ.right
      · rw [ite_eq_right hc, ite_eq_left hc'] at hv
        omega
      · rw [ite_eq_right hc, ite_eq_right hc'] at hv
        omega
    · rw [ite_eq_left hc] at hv
      by_cases ha' : a = σ.right
      · rw [ite_eq_right ha, ite_eq_left ha'] at hv
        omega
      · rw [ite_eq_right ha, ite_eq_right ha'] at hv
        omega
    · rw [ite_eq_right ha, ite_eq_right hc] at hv
      by_cases ha' : a = σ.right <;> by_cases hc' : c = σ.right
      · rw [ha', hc']
      · rw [ite_eq_left ha', ite_eq_right hc'] at hv
        omega
      · rw [ite_eq_right ha', ite_eq_left hc'] at hv
        omega
      · rw [ite_eq_right ha', ite_eq_right hc'] at hv
        exact Fin.ext (by omega)
  let ec : Fin σ.circles ↪
      Fin (termRaw σ (some t, none, none) ![true, true, false, false]).circles := ⟨ecf, hinj⟩
  have hs0 : σ.squares + 0 ≤
      (termRaw σ (some t, none, none) ![true, true, false, false]).squares := le_refl _
  have hsu : ∀ u : Fin σ.squares, (shiftEmb 0 hs0 u : Fin σ.squares) = u := fun u => Fin.ext rfl
  -- the undecorated rows of the decorated shape
  have hold : ∀ (u : Fin σ.squares) (w' : Fin (σ.circles + 1 + 1)),
      σ.addCircle.addCircle.index u w' =
        if hw : 2 ≤ w'.val then σ.index u ⟨w'.val - 2, by omega⟩ else 0 := by
    intro u w'
    obtain ⟨w', hw'⟩ := w'
    rcases w' with _ | _ | w'
    · rfl
    · rfl
    · simp only [show 2 ≤ w' + 1 + 1 from by omega, dite_true]
      rfl
  rw [matrix_eq_of_embed (termRaw σ (some t, none, none) ![true, true, false, false]) σ
    (a := 0) (c := 2) rfl rfl (shiftEmb 0 hs0) ec (fun u w => ?_)
    (Fin.ext (by show (ecf σ.left).val = 0; rw [hec, ite_eq_left rfl]))
    (Fin.ext (by show (ecf σ.right).val = 1; rw [hec, ite_eq_right (Ne.symm h), ite_eq_left rfl]))
    (fun u hu' w => absurd ⟨u, Fin.ext rfl⟩ hu') (fun w' hw u => ?_) v]
  · rw [Nat.descFactorial_zero, one_mul, smul_smul]
    congr 1
    ring
  · -- the rows agree under the embedding
    by_cases hut : u = t
    · subst hut
      rw [show (shiftEmb 0 hs0 u) = (decorated σ (some u, none, none)).sq from hsu u,
        termRaw_index_of_eq _ _ _ rfl]
      refine (hrowv (ec w)).trans ?_
      show linIndexNat 4 Rt _ _ (ecf w).val = _
      rw [hec]
      by_cases hwL : w = σ.left
      · rw [ite_eq_left hwL, hrow0, hwL, hL]
      by_cases hwR : w = σ.right
      · rw [ite_eq_right hwL, ite_eq_left hwR, hrow1, hwR, hR]
      · rw [ite_eq_right hwL, ite_eq_right hwR, hrowO _ (by omega) (by omega)
          (fun e => hwL (Fin.ext (by omega))) (fun e => hwR (Fin.ext (by omega))), hRt2]
    · rw [termRaw_index_of_ne _ _ _ _ _ (by rw [hsu u]; exact hut)]
      show σ.addCircle.addCircle.index (shiftEmb 0 hs0 u) (ecf w) = σ.index u w
      rw [hsu u, hold]
      by_cases hwL : w = σ.left
      · have : ¬ 2 ≤ (ecf w).val := by rw [hec, ite_eq_left hwL]; omega
        rw [dite_eq_right this, hwL, (hu u hut).1]
      by_cases hwR : w = σ.right
      · have : ¬ 2 ≤ (ecf w).val := by rw [hec, ite_eq_right hwL, ite_eq_left hwR]; omega
        rw [dite_eq_right this, hwR, (hu u hut).2]
      · have h2 : 2 ≤ (ecf w).val := by rw [hec, ite_eq_right hwL, ite_eq_right hwR]; omega
        rw [dite_eq_left h2]
        congr 1
        exact Fin.ext (show (ecf w).val - 2 = w.val by
          rw [hec, ite_eq_right hwL, ite_eq_right hwR]; omega)
  · -- the circles off the embedding are the old boundary circles, isolated in `termRaw`
    have hw2 : w'.val = σ.left.val + 2 ∨ w'.val = σ.right.val + 2 := by
      by_contra hne
      push Not at hne
      apply hw
      have hw' : w'.val < σ.circles + 1 + 1 := w'.isLt
      by_cases h0 : w'.val = 0
      · exact ⟨σ.left, Fin.ext (by show (ecf σ.left).val = w'.val; rw [hec, ite_eq_left rfl, h0])⟩
      by_cases h1' : w'.val = 1
      · exact ⟨σ.right, Fin.ext (by
          show (ecf σ.right).val = w'.val
          rw [hec, ite_eq_right (Ne.symm h), ite_eq_left rfl, h1'])⟩
      · refine ⟨⟨w'.val - 2, by omega⟩, Fin.ext ?_⟩
        show (ecf ⟨w'.val - 2, _⟩).val = w'.val
        have hL' : (⟨w'.val - 2, by omega⟩ : Fin σ.circles) ≠ σ.left :=
          fun e => hne.1 (by have := congrArg Fin.val e; simp at this; omega)
        have hR' : (⟨w'.val - 2, by omega⟩ : Fin σ.circles) ≠ σ.right :=
          fun e => hne.2 (by have := congrArg Fin.val e; simp at this; omega)
        rw [hec, ite_eq_right hL', ite_eq_right hR']
        show w'.val - 2 + 2 = w'.val
        omega
    by_cases hut : u = t
    · rw [hut]
      refine (termRaw_index_of_eq σ (some t, none, none) _ rfl w').trans ((hrowv w').trans ?_)
      rcases hw2 with e | e
      · rw [e, hrowL]
      · rw [e, hrowR]
    · rw [termRaw_index_of_ne _ _ _ _ _ hut]
      show σ.addCircle.addCircle.index u w' = 0
      refine (hold u w').trans ?_
      rw [dite_eq_left (show 2 ≤ w'.val by rcases hw2 with e | e <;> omega)]
      rcases hw2 with e | e
      · have : (⟨w'.val - 2, by omega⟩ : Fin σ.circles) = σ.left := Fin.ext (by simp; omega)
        rw [this, (hu u hut).1]
      · have : (⟨w'.val - 2, by omega⟩ : Fin σ.circles) = σ.right := Fin.ext (by simp; omega)
        rw [this, (hu u hut).2]

/-! #### The inner pairs of a wrap: `τ` and `τᵀ`; the root square and the outer circles removed -/

/-- The root row of `wrap τ`. -/
private def innerPairRow (j : ℕ) : ℕ := if j < 4 then 1 else 0

private theorem innerPair_row (τ : FramedShape) (t : Fin τ.wrap.toShape.squares)
    (ht : t.val = 0) (x y : Fin τ.wrap.toShape.circles) :
    ∀ w, (decorated τ.wrap.toShape (some t, some x, some y)).shape.index
        (decorated τ.wrap.toShape (some t, some x, some y)).sq w = innerPairRow w.val := by
  intro w
  show τ.wrap.edge t.val w.val = innerPairRow w.val
  rw [ht]
  rfl

/-- The rows of an inner pair: the root square is isolated, the others are `wrap τ`'s. -/
private theorem innerPair_index (τ : FramedShape) (t : Fin τ.wrap.toShape.squares)
    (ht : t.val = 0) (x y : Fin τ.wrap.toShape.circles)
    (hxy : (x.val = 2 ∧ y.val = 3) ∨ (x.val = 3 ∧ y.val = 2)) :
    ∀ u w, (termRaw τ.wrap.toShape (some t, some x, some y) (fun _ => false)).index u w =
      if u.val = 0 then 0 else τ.wrap.edge u.val w.val := by
  intro u w
  by_cases hu : u.val = 0
  · rw [termRaw_index_of_eq _ _ _ (Fin.ext (hu.trans ht.symm)) w, ite_eq_left hu,
      termRow_eq_linIndexNat _ _ _ _ (innerPair_row τ t ht x y) w, dec_val_old_outer]
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      simp [linIndexNat, linStepNat, innerPairRow, Fin.tail, hx, hy] <;> omega
  · rw [termRaw_index_of_ne _ _ _ u w (fun h => hu ((congrArg Fin.val h).trans ht)),
      ite_eq_right hu]
    rfl

/-- An inner pair `{a, b} = {2, 3}` has coefficient `1/d⁴`: four lowerings at index one. -/
private theorem innerPair_coeff (a b : ℕ) (hab : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) :
    linCoeffNat d 4 innerPairRow ![a, b, 0, 1] (fun _ => false) = 1 / (d : ℝ) ^ 4 := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [linCoeffNat, linStepNat, innerPairRow, Fin.tail] <;> ring

/-- Removing the isolated root square and outer circles of an inner pair leaves `τ` with the new
boundary: `M(ρ) = (m − |τ|_□)(d − |τ|_○)^{(2)} M(σ')`. -/
private theorem innerPair_matrix (τ : FramedShape) (ρ σ' : BipartiteShape)
    (hsq : ρ.squares = τ.squares + 1) (hci : ρ.circles = τ.interior + 2 + 2)
    (hidx : ∀ u w, ρ.index u w = if u.val = 0 then 0 else τ.wrap.edge u.val w.val)
    (hsq' : σ'.squares = τ.squares) (hci' : σ'.circles = τ.interior + 2)
    (hidx' : ∀ u w, σ'.index u w = τ.edge u.val w.val)
    (hL : ρ.left.val = σ'.left.val + 2) (hR : ρ.right.val = σ'.right.val + 2)
    (v : Fin m → Fin d → ℝ) :
    ρ.matrix v = (((m - τ.squares) * (d - (τ.interior + 2)).descFactorial 2 : ℕ) : ℝ) •
      σ'.matrix v := by
  have hs1 : σ'.squares + 1 ≤ ρ.squares := by omega
  have hc2 : σ'.circles + 2 ≤ ρ.circles := by omega
  rw [matrix_eq_of_embed ρ σ' (a := 1) (c := 2) (by omega) (by omega)
    (shiftEmb 1 hs1) (shiftEmb 2 hc2)
    (fun u w => ?_) (Fin.ext (by rw [shiftEmb_val, hL]))
    (Fin.ext (by rw [shiftEmb_val, hR]))
    (fun u hu w => ?_) (fun w hw u => ?_) v]
  · rw [hsq', hci', Nat.descFactorial_one]
  · have hu : u.val < τ.squares := by
      have := u.isLt
      omega
    have hw : w.val < τ.interior + 2 := by
      have := w.isLt
      omega
    rw [hidx, hidx', shiftEmb_val, shiftEmb_val, ite_eq_right (by omega)]
    show (if u.val + 1 = 0 then (if w.val + 2 < 4 then 1 else 0) else
      if 2 ≤ w.val + 2 then τ.value (u.val + 1 - 1) (w.val + 2 - 2) else 0) = τ.edge u.val w.val
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact ite_eq_left ⟨hu, hw⟩
  · have hu0 : u.val = 0 := by
      by_contra hne
      apply hu
      refine ⟨⟨u.val - 1, ?_⟩, Fin.ext ?_⟩
      · have := u.isLt
        omega
      · rw [shiftEmb_val]
        show u.val - 1 + 1 = u.val
        omega
    rw [hidx, ite_eq_left hu0]
  · have hw2 : w.val < 2 := by
      by_contra hne
      apply hw
      refine ⟨⟨w.val - 2, ?_⟩, Fin.ext ?_⟩
      · have := w.isLt
        omega
      · rw [shiftEmb_val]
        show w.val - 2 + 2 = w.val
        omega
    rw [hidx]
    by_cases hu0 : u.val = 0
    · exact ite_eq_left hu0
    · rw [ite_eq_right hu0]
      show (if u.val = 0 then (if w.val < 4 then 1 else 0) else
        if 2 ≤ w.val then τ.value (u.val - 1) (w.val - 2) else 0) = 0
      rw [ite_eq_right hu0, ite_eq_right (by omega)]

/-- An inner pair `{x, y} = {2, 3}` of `wrap τ` is `(m − |τ|_□)(d − |τ|_○)^{(2)}/d⁴` times the
matrix `M` of `τ` with boundary `(x − 2, y − 2)`. -/
private theorem termCoeff_smul_innerPair (τ : FramedShape) (t : Fin τ.wrap.toShape.squares)
    (ht : t.val = 0) (x y : Fin τ.wrap.toShape.circles)
    (hxy : (x.val = 2 ∧ y.val = 3) ∨ (x.val = 3 ∧ y.val = 2)) (σ' : BipartiteShape)
    (hsq' : σ'.squares = τ.squares) (hci' : σ'.circles = τ.interior + 2)
    (hidx' : ∀ u w, σ'.index u w = τ.edge u.val w.val)
    (hL : x.val = σ'.left.val + 2) (hR : y.val = σ'.right.val + 2) (v : Fin m → Fin d → ℝ)
    (M : Mat d) (hM : σ'.matrix v = M) :
    termCoeff τ.wrap.toShape d m (some t, some x, some y) (fun _ => false) •
        (termShape τ.wrap.toShape (some t, some x, some y) (fun _ => false)).matrix v =
      ((((m - τ.squares) * (d - (τ.interior + 2)).descFactorial 2 : ℕ) : ℝ) / (d : ℝ) ^ 4) •
        M := by
  have hnd : (decorated τ.wrap.toShape (some t, some x, some y)).shape.left ≠
      (decorated τ.wrap.toShape (some t, some x, some y)).shape.right := fun h => by
    have h' := congrArg Fin.val h
    change x.val = y.val at h'
    omega
  rw [termCoeff_smul_eq_linCoeff_smul _ _ _ v hnd,
    linCoeff_eq_linCoeffNat 4 _ _ (innerPair_row τ t ht x y), dec_val_old_outer,
    innerPair_coeff _ _ hxy,
    innerPair_matrix τ _ σ' rfl rfl (innerPair_index τ t ht x y hxy) hsq' hci' hidx'
      hL hR v,
    smul_smul, hM]
  congr 1
  ring

/-! #### The six leading terms of a wrap together -/

/-- `wrapLeading` with its elements at the pattern type. -/
private theorem wrapLeading_eq_insert (τ : FramedShape) :
    wrapLeading τ =
      insert (((none, none, none), fun _ => true) : Pattern τ.wrap.toShape × (Fin 4 → Bool))
        (insert (((some ⟨0, Nat.succ_pos _⟩, none, none), ![true, true, false, false]) :
            Pattern τ.wrap.toShape × (Fin 4 → Bool))
          (insert (((none, some ⟨0, by show 0 < τ.interior + 2 + 2; omega⟩,
              some ⟨1, by show 1 < τ.interior + 2 + 2; omega⟩), ![true, true, false, false]) :
              Pattern τ.wrap.toShape × (Fin 4 → Bool))
            (insert (((none, some ⟨1, by show 1 < τ.interior + 2 + 2; omega⟩,
                some ⟨0, by show 0 < τ.interior + 2 + 2; omega⟩), ![true, true, false, false]) :
                Pattern τ.wrap.toShape × (Fin 4 → Bool))
              (insert (((some ⟨0, Nat.succ_pos _⟩,
                  some ⟨2, by show 2 < τ.interior + 2 + 2; omega⟩,
                  some ⟨3, by show 3 < τ.interior + 2 + 2; omega⟩), fun _ => false) :
                  Pattern τ.wrap.toShape × (Fin 4 → Bool))
                {(((some ⟨0, Nat.succ_pos _⟩, some ⟨3, by show 3 < τ.interior + 2 + 2; omega⟩,
                  some ⟨2, by show 2 < τ.interior + 2 + 2; omega⟩), fun _ => false) :
                  Pattern τ.wrap.toShape × (Fin 4 → Bool))})))) := rfl

/-- The six leading terms of `wrap τ` together. -/
private theorem sum_wrapLeading (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    ∑ j ∈ wrapLeading τ,
        termCoeff τ.wrap.toShape d m j.1 j.2 • (termShape τ.wrap.toShape j.1 j.2).matrix v =
      τ.wrap.wrap.toShape.matrix v +
        (((((d - (τ.interior + 4)).descFactorial 2 : ℕ) : ℝ) +
            2 * ((m - (τ.squares + 1) : ℕ) : ℝ)) / (d : ℝ) ^ 2) • τ.wrap.toShape.matrix v +
        ((((m - τ.squares) * (d - (τ.interior + 2)).descFactorial 2 : ℕ) : ℝ) / (d : ℝ) ^ 4) •
          (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ) := by
  have h4 : (2 : ℕ) < τ.interior + 2 + 2 := by omega
  have h5 : (3 : ℕ) < τ.interior + 2 + 2 := by omega
  have hLR := FramedShape.boundary_distinct τ.wrap
  have e1 := termCoeff_smul_fresh (d := d) (m := m) τ.wrap v
  have e2 : _ = ((((d - (τ.interior + 4)).descFactorial 2 : ℕ) : ℝ) / (d : ℝ) ^ 2) •
      τ.wrap.toShape.matrix v :=
    termCoeff_smul_rootReturn τ.wrap.toShape ⟨0, Nat.succ_pos _⟩ hLR rfl rfl (fun u hu => by
      have hu0 : ¬(u : ℕ) = 0 := fun h => hu (Fin.ext h)
      rw [wrap_index_of_lt_two τ u _ Nat.zero_lt_two, wrap_index_of_lt_two τ u _ Nat.one_lt_two]
      exact ⟨ite_eq_right hu0, ite_eq_right hu0⟩) v
  have e3 : _ = (((m - (τ.squares + 1) : ℕ) : ℝ) / (d : ℝ) ^ 2) • τ.wrap.toShape.matrix v :=
    termCoeff_smul_boundaryPair τ.wrap.toShape hLR v
  -- `wrap τ` is boundary symmetric: `M((wrap τ)ᵀ) = M(wrap τ)`
  have e4 : _ = (((m - (τ.squares + 1) : ℕ) : ℝ) / (d : ℝ) ^ 2) • τ.wrap.toShape.matrix v :=
    (termCoeff_smul_boundaryPair_swap τ.wrap.toShape hLR v).trans (by
      rw [← matrix_transpose,
        ← (τ.wrap.transposeIso (FramedShape.wrap_boundarySymmetric τ)).matrix_eq v]
      rfl)
  have e5 := termCoeff_smul_innerPair τ ⟨0, Nat.succ_pos _⟩ rfl ⟨2, h4⟩ ⟨3, h5⟩ (Or.inl ⟨rfl, rfl⟩)
    τ.toShape rfl rfl (fun _ _ => rfl) rfl rfl v _ rfl
  have e6 := termCoeff_smul_innerPair τ ⟨0, Nat.succ_pos _⟩ rfl ⟨3, h5⟩ ⟨2, h4⟩ (Or.inr ⟨rfl, rfl⟩)
    τ.toShape.transpose rfl rfl (fun _ _ => rfl) rfl rfl v _ (matrix_transpose τ.toShape v)
  rw [wrapLeading_eq_insert, Finset.sum_insert ?h1, Finset.sum_insert ?h2,
    Finset.sum_insert ?h3, Finset.sum_insert ?h4, Finset.sum_insert ?h5, Finset.sum_singleton]
  · refine (congrArg₂ (· + ·) e1 (congrArg₂ (· + ·) e2 (congrArg₂ (· + ·) e3
      (congrArg₂ (· + ·) e4 (congrArg₂ (· + ·) e5 e6))))).trans ?_
    module
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    repeat' constructor
    all_goals
      intro h
      have h' := congrArg (fun j : Pattern τ.wrap.toShape × (Fin 4 → Bool) =>
        (j.1.1.map Fin.val, j.1.2.1.map Fin.val, j.1.2.2.map Fin.val)) h
      simp at h'

/-- **MP recurrence with an explicit remainder (exact).** For every framed shape `τ`, `P M(wrap τ)`
is `M(wrap² τ)`, plus `((d − c)^{(2)} + 2(m − s))/d²` times `M(wrap τ)` (the root return and the two
boundary pairs, with `s`, `c` the numbers of squares and circles of `wrap τ`), plus
`(m − |τ|_□)(d − |τ|_○)^{(2)}/d⁴` times `M(τ) + M(τ)ᵀ` (the two inner pairs), plus the non-leading
terms. -/
theorem offdiagLiftConstraint_wrap_eq (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    offdiagLiftConstraint v (τ.wrap.toShape.matrix v) =
      τ.wrap.wrap.toShape.matrix v +
        (((((d - (τ.interior + 4)).descFactorial 2 : ℕ) : ℝ) +
            2 * ((m - (τ.squares + 1) : ℕ) : ℝ)) / (d : ℝ) ^ 2) • τ.wrap.toShape.matrix v +
        ((((m - τ.squares) * (d - (τ.interior + 2)).descFactorial 2 : ℕ) : ℝ) / (d : ℝ) ^ 4) •
          (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ) +
        ∑ j ∈ Finset.univ \ wrapLeading τ,
          termCoeff τ.wrap.toShape d m j.1 j.2 • (termShape τ.wrap.toShape j.1 j.2).matrix v := by
  rw [offdiagLiftConstraint_eq_terms, ← Fintype.sum_prod_type',
    ← Finset.sum_sdiff (Finset.subset_univ (wrapLeading τ)), sum_wrapLeading τ v]
  abel

end PatternExpansion

end EllipsoidFitting.Graph
