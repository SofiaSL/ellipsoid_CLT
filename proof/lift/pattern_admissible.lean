import proof.lift.pattern_order
import proof.wrap_traversal

/-!
# Admissible term shapes of wraps

Detachment (DC): for every square `t` and circle `x`, some circle reachable from `x` avoiding `t`
keeps an edge at `t` in every linearization. Every valid off-diagonal term shape of the pattern
expansion of an admissible detached shape is admissible. A wrap is detached when its base joins its
boundary circles and satisfies (Ci): no component of the base minus a square that avoids both
boundary circles hangs on that square by a single index-one edge; and (Ci) then passes to the wrap.
Hence every valid off-diagonal term shape of an iterated wrap of an admissible (Ci) shape is
admissible. The leaf satisfies both conditions; `M(a,b)` satisfies (Ci), and detachment for odd
`a, b`.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

namespace PatternExpansion

open BipartiteShape

/-! ### Detachment

For a valid term, the decorated row of `termRaw` changes the entry at `w` by `h − 2·low` for some
`low ≤ h`, where `h` counts the decorations at `w` (`exists_linIndex_add_two_mul_eq_of_valid`).
Paths of `σ` survive in `termRaw` through the intact squares (`reach_iff_of_reachAvoid`,
`reach_iff_of_reach`); the detachment hypothesis then keeps an edge at the decorated square in the
component of each new boundary circle (`reach_of_detach`). -/

/-- Paths of `σ` avoiding the square `t` survive in `ρ` when the other squares keep their rows
(through `oS`, `oC`). -/
private theorem reach_iff_of_reachAvoid (σ ρ : BipartiteShape)
    (oS : Fin σ.squares → Fin ρ.squares) (oC : Fin σ.circles → Fin ρ.circles)
    (t : Fin σ.squares) (hint : ∀ u, u ≠ t → ∀ w, ρ.index (oS u) (oC w) = σ.index u w)
    (x w : Fin σ.circles) (h : σ.ReachAvoid (.inl t) (.inr x) (.inr w)) :
    GeometricWord.Reach ρ (oC x) ↔ GeometricWord.Reach ρ (oC w) := by
  -- a square `u ≠ t` is reached in `ρ` together with each circle on it
  have hsq : ∀ u c, u ≠ t → σ.index u c ≠ 0 →
      ((∃ c', σ.index u c' ≠ 0 ∧ GeometricWord.Reach ρ (oC c')) ↔
        GeometricWord.Reach ρ (oC c)) := by
    intro u c hu hc
    refine ⟨fun ⟨c', hc', hc'R⟩ => (reach_iff_of_index_pos (oS u) ?_ ?_).mp hc'R,
      fun hcR => ⟨c, hc, hcR⟩⟩
    · rw [hint u hu]
      exact Nat.pos_of_ne_zero hc'
    · rw [hint u hu]
      exact Nat.pos_of_ne_zero hc
  refine h.partition (Sum.elim (fun u => ∃ c, σ.index u c ≠ 0 ∧ GeometricWord.Reach ρ (oC c))
    fun c => GeometricWord.Reach ρ (oC c)) ?_
  rintro (u | c) (u' | c') ⟨hu, hu', hadj⟩
  · exact False.elim hadj
  · exact hsq u c' (fun he => hu (congrArg Sum.inl he)) hadj
  · exact (hsq u' c (fun he => hu' (congrArg Sum.inl he)) hadj).symm
  · exact False.elim hadj

/-- Reachability in `σ` survives in `ρ` when every square keeps its row (through `oS`, `oC`). -/
private theorem reach_iff_of_reach (σ ρ : BipartiteShape)
    (oS : Fin σ.squares → Fin ρ.squares) (oC : Fin σ.circles → Fin ρ.circles)
    (hint : ∀ u w, ρ.index (oS u) (oC w) = σ.index u w) (c : Fin σ.circles)
    (h : GeometricWord.Reach σ c) :
    GeometricWord.Reach ρ (oC σ.left) ↔ GeometricWord.Reach ρ (oC c) := by
  induction h with
  | base => exact Iff.rfl
  | @step c₀ c₁ s _ hpos hpos' ih =>
    refine ih.trans (reach_iff_of_index_pos (oS s) ?_ ?_)
    · rw [hint]
      exact hpos
    · rw [hint]
      exact hpos'

/-- **The detachment argument**, on an abstract copy `ρ` of `σ`: old squares other than the
decorated one keep their rows (through `oS`, `oC`), the decorated square `Q` carries the
linearized row of `r` (the old row of `t` for an old `Q = t`, zero for a fresh `Q`; `r` vanishes
at the new circles), and the decorations are `D = (I, J, oC L₀, oC R₀)` with `I ≠ J`. Then `J` is
reachable (from the left boundary of `ρ`) whenever `I` is. A fresh `Q` (`α = none`) hangs on every
simply decorated circle, and `L₀ ~ R₀` in `σ`; an old `Q = t` keeps, by (DC), an edge into the
component of each of `I`, `J` in `σ ∖ t`. -/
private theorem reach_of_detach (σ : BipartiteShape) (hR : GeometricWord.Reach σ σ.right)
    (hdet : ∀ (t : Fin σ.squares) (x : Fin σ.circles), ∃ w : Fin σ.circles,
      σ.ReachAvoid (.inl t) (.inr x) (.inr w) ∧
        (Odd (σ.index t w + ((if w = x then 1 else 0) + (if w = σ.left then 1 else 0) +
            (if w = σ.right then 1 else 0))) ∨
          (if w = x then 1 else 0) + (if w = σ.left then 1 else 0) +
            (if w = σ.right then 1 else 0) < σ.index t w))
    (ρ : BipartiteShape) (oS : Fin σ.squares → Fin ρ.squares)
    (oC : Fin σ.circles → Fin ρ.circles) (hoC : Function.Injective oC)
    (α : Option (Fin σ.squares)) (Q : Fin ρ.squares)
    (r : Fin ρ.circles → ℕ) (D : Fin 4 → Fin ρ.circles) (b : Fin 4 → Bool)
    (hint : ∀ u, α ≠ some u → ∀ w, ρ.index (oS u) (oC w) = σ.index u w)
    (hr0 : ∀ w', (α = none ∨ ∀ w, oC w ≠ w') → r w' = 0)
    (hrs : ∀ t, α = some t → ∀ w, r (oC w) = σ.index t w)
    (hrow : ∀ w', ρ.index Q w' = linIndex 4 r D b w') (hv : LinValid 4 r D b)
    (hD2 : D 2 = oC σ.left) (hD3 : D 3 = oC σ.right)
    (hLR : D 0 ≠ D 1) : GeometricWord.Reach ρ (D 0) → GeometricWord.Reach ρ (D 1) := by
  intro h0
  -- an odd total, or a count below the old entry, keeps the edge at `Q`: the entry of `Q` at `w'`
  -- is `r w' + #{i | D i = w'} − 2 low` with `low ≤ #{i | D i = w'}`
  have tpos : ∀ A B, (A = D 0 ∧ B = D 1 ∨ A = D 1 ∧ B = D 0) → ∀ w' (n0 n1 n2 n3 : ℕ),
      (if A = w' then (1 : ℕ) else 0) = n0 → (if B = w' then (1 : ℕ) else 0) = n1 →
      (if D 2 = w' then (1 : ℕ) else 0) = n2 → (if D 3 = w' then (1 : ℕ) else 0) = n3 →
      ((r w' + (n0 + n1 + n2 + n3)) % 2 = 1 ∨ n0 + n1 + n2 + n3 < r w') →
        0 < ρ.index Q w' := by
    intro A B hAB w' n0 n1 n2 n3 e0 e1 e2 e3 h
    obtain ⟨low, hlow, hl⟩ := exists_linIndex_add_two_mul_eq_of_valid 4 r D b hv w'
    simp only [Fin.sum_univ_four] at hlow hl
    rw [hrow]
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hpair : ∀ X Y, (X = D 0 ∧ Y = D 1 ∨ X = D 1 ∧ Y = D 0) → Y ≠ X := by
    rintro X Y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Ne.symm hLR
    · exact hLR
  -- a new boundary circle off `L₀, R₀` where `r` vanishes is decorated once, at index zero
  have fpos : ∀ X Y, (X = D 0 ∧ Y = D 1 ∨ X = D 1 ∧ Y = D 0) → X ≠ oC σ.left →
      X ≠ oC σ.right → r X = 0 → 0 < ρ.index Q X := by
    intro X Y hXY hXL hXR hX0
    refine tpos X Y hXY X 1 0 0 0 (ite_eq_left rfl) (ite_eq_right (hpair X Y hXY)) ?_ ?_
      (Or.inl ?_)
    · rw [hD2]
      exact ite_eq_right (Ne.symm hXL)
    · rw [hD3]
      exact ite_eq_right (Ne.symm hXR)
    · omega
  -- each new boundary circle reaches the other one, or an edge kept at `Q`
  have side : ∀ X Y, (X = D 0 ∧ Y = D 1 ∨ X = D 1 ∧ Y = D 0) →
      (GeometricWord.Reach ρ X ↔ GeometricWord.Reach ρ Y) ∨
        ∃ w', 0 < ρ.index Q w' ∧ (GeometricWord.Reach ρ X ↔ GeometricWord.Reach ρ w') := by
    intro X Y hXY
    rcases α with _ | t
    · -- fresh decorated square: every square is intact and `r = 0`
      have hr : ∀ w', r w' = 0 := fun w' => hr0 w' (Or.inl rfl)
      have hLRc := reach_iff_of_reach σ ρ oS oC
        (fun u w => hint u (Option.some_ne_none u).symm w) σ.right hR
      have inLR : ∀ Z, (Z = oC σ.left ∨ Z = oC σ.right) →
          (GeometricWord.Reach ρ Z ↔ GeometricWord.Reach ρ (oC σ.left)) := by
        rintro Z (rfl | rfl)
        · exact Iff.rfl
        · exact hLRc.symm
      by_cases hX : X = oC σ.left ∨ X = oC σ.right
      · by_cases hY : Y = oC σ.left ∨ Y = oC σ.right
        · exact Or.inl ((inLR X hX).trans (inLR Y hY).symm)
        · -- `Y` is decorated once and `X` is `L₀` or `R₀`: `Q` keeps an edge at `L₀` or `R₀`
          rw [not_or] at hY
          have hYX := hXY.symm.imp And.symm And.symm
          obtain ⟨Z, hZ, hQZ⟩ : ∃ Z, (Z = oC σ.left ∨ Z = oC σ.right) ∧ 0 < ρ.index Q Z := by
            by_cases hLR' : oC σ.left = oC σ.right
            · obtain rfl : X = oC σ.left := by
                rcases hX with h | h
                · exact h
                · exact h.trans hLR'.symm
              refine ⟨oC σ.left, Or.inl rfl, tpos Y (oC σ.left) hYX (oC σ.left) 0 1 1 1
                (ite_eq_right hY.1) (ite_eq_left rfl) ?_ ?_ (Or.inl ?_)⟩
              · rw [hD2]
                exact ite_eq_left rfl
              · rw [hD3]
                exact ite_eq_left hLR'.symm
              · have := hr (oC σ.left)
                omega
            · rcases hX with rfl | rfl
              · refine ⟨oC σ.right, Or.inr rfl, tpos Y (oC σ.left) hYX (oC σ.right) 0 0 0 1
                  (ite_eq_right hY.2) (ite_eq_right hLR') ?_ ?_ (Or.inl ?_)⟩
                · rw [hD2]
                  exact ite_eq_right hLR'
                · rw [hD3]
                  exact ite_eq_left rfl
                · have := hr (oC σ.right)
                  omega
              · refine ⟨oC σ.left, Or.inl rfl, tpos Y (oC σ.right) hYX (oC σ.left) 0 0 1 0
                  (ite_eq_right hY.1) (ite_eq_right (Ne.symm hLR')) ?_ ?_ (Or.inl ?_)⟩
                · rw [hD2]
                  exact ite_eq_left rfl
                · rw [hD3]
                  exact ite_eq_right (Ne.symm hLR')
                · have := hr (oC σ.left)
                  omega
          exact Or.inr ⟨Z, hQZ, (inLR X hX).trans (inLR Z hZ).symm⟩
      · rw [not_or] at hX
        exact Or.inr ⟨X, fpos X Y hXY hX.1 hX.2 (hr X), Iff.rfl⟩
    · -- old decorated square `t`: rows `≠ t` are intact
      have hrt := hrs t rfl
      have hint' : ∀ u, u ≠ t → ∀ w, ρ.index (oS u) (oC w) = σ.index u w :=
        fun u hu w => hint u (fun h => hu (Option.some_injective _ h).symm) w
      by_cases hX : ∃ x, oC x = X
      · obtain ⟨x, rfl⟩ := hX
        obtain ⟨w, hw, hcond⟩ := hdet t x
        have hxw := reach_iff_of_reachAvoid σ ρ oS oC t hint' x w hw
        by_cases hwY : oC w = Y
        · left
          rw [← hwY]
          exact hxw
        · right
          refine ⟨oC w, ?_, hxw⟩
          refine tpos (oC x) Y hXY (oC w) (if w = x then 1 else 0) 0
            (if w = σ.left then 1 else 0) (if w = σ.right then 1 else 0)
            (by simp only [hoC.eq_iff, eq_comm]) (ite_eq_right (Ne.symm hwY)) ?_ ?_ ?_
          · simp only [hD2, hoC.eq_iff, eq_comm]
          · simp only [hD3, hoC.eq_iff, eq_comm]
          · rw [hrt w]
            rcases hcond with hodd | hlt
            · left
              rw [Nat.odd_iff] at hodd
              omega
            · right
              omega
      · -- a new circle, where `r` vanishes
        have hXf : ∀ c, oC c ≠ X := fun c h => hX ⟨c, h⟩
        exact Or.inr ⟨X, fpos X Y hXY (hXf _).symm (hXf _).symm (hr0 X (Or.inr hXf)), Iff.rfl⟩
  rcases side (D 0) (D 1) (Or.inl ⟨rfl, rfl⟩) with h | ⟨w₁, hQ₁, h₁⟩
  · exact h.mp h0
  · rcases side (D 1) (D 0) (Or.inr ⟨rfl, rfl⟩) with h' | ⟨w₂, hQ₂, h₂⟩
    · exact h'.mpr h0
    · exact h₂.mpr ((reach_iff_of_index_pos Q hQ₁ hQ₂).mp (h₁.mp h0))

/-- If `σ` joins its boundary circles and satisfies (DC), then every valid off-diagonal raw term
`termRaw σ π b` joins its boundary circles: each of the eight pattern layouts is a copy of `σ` with
a decorated square. -/
private theorem reach_termRaw_right_of_detach (σ : BipartiteShape)
    (hR : GeometricWord.Reach σ σ.right)
    (hdet : ∀ (t : Fin σ.squares) (x : Fin σ.circles), ∃ w : Fin σ.circles,
      σ.ReachAvoid (.inl t) (.inr x) (.inr w) ∧
        (Odd (σ.index t w + ((if w = x then 1 else 0) + (if w = σ.left then 1 else 0) +
            (if w = σ.right then 1 else 0))) ∨
          (if w = x then 1 else 0) + (if w = σ.left then 1 else 0) +
            (if w = σ.right then 1 else 0) < σ.index t w))
    (π : Pattern σ) (b : Fin 4 → Bool) (hv : TermValid σ π b)
    (hnd : (decorated σ π).shape.left ≠ (decorated σ π).shape.right) :
    GeometricWord.Reach (termRaw σ π b) (termRaw σ π b).right := by
  have hrow : ∀ w', (termRaw σ π b).index (decorated σ π).sq w' =
      linIndex 4 ((decorated σ π).shape.index (decorated σ π).sq) (decorated σ π).dec b w' :=
    fun w' => by simp [termRaw, setRow, termRow]
  rcases π with ⟨_ | t, _ | x, _ | y⟩
  · -- (none, none, none)
    refine reach_of_detach σ hR hdet (termRaw σ (none, none, none) b)
      Fin.succ (fun w => w.succ.succ) ?_ none _ _ _ b ?_ ?_ ?_ hrow hv rfl rfl hnd
      GeometricWord.Reach.base
    · intro a c h
      exact Fin.succ_injective _ (Fin.succ_injective _ h)
    · intro u _ w
      simp [termRaw, setRow, decorated, addSquare, addCircle, withBoundary]
    · intro w' _
      rcases Fin.eq_zero_or_eq_succ w' with rfl | ⟨w₁, rfl⟩
      · rfl
      · rcases Fin.eq_zero_or_eq_succ w₁ with rfl | ⟨w₂, rfl⟩ <;> rfl
    · intro _ h
      exact absurd h.symm (Option.some_ne_none _)
  · -- (none, none, some y)
    refine reach_of_detach σ hR hdet (termRaw σ (none, none, some y) b)
      Fin.succ (fun w => w.succ) ?_ none _ _ _ b ?_ ?_ ?_ hrow hv rfl rfl hnd
      GeometricWord.Reach.base
    · intro a c h
      exact Fin.succ_injective _ h
    · intro u _ w
      simp [termRaw, setRow, decorated, addSquare, addCircle, withBoundary]
    · intro w' _
      rcases Fin.eq_zero_or_eq_succ w' with rfl | ⟨w₁, rfl⟩ <;> rfl
    · intro _ h
      exact absurd h.symm (Option.some_ne_none _)
  · -- (none, some x, none)
    refine reach_of_detach σ hR hdet (termRaw σ (none, some x, none) b)
      Fin.succ (fun w => w.succ) ?_ none _ _ _ b ?_ ?_ ?_ hrow hv rfl rfl hnd
      GeometricWord.Reach.base
    · intro a c h
      exact Fin.succ_injective _ h
    · intro u _ w
      simp [termRaw, setRow, decorated, addSquare, addCircle, withBoundary]
    · intro w' _
      rcases Fin.eq_zero_or_eq_succ w' with rfl | ⟨w₁, rfl⟩ <;> rfl
    · intro _ h
      exact absurd h.symm (Option.some_ne_none _)
  · -- (none, some x, some y)
    refine reach_of_detach σ hR hdet (termRaw σ (none, some x, some y) b)
      Fin.succ (fun w => w) ?_ none _ _ _ b ?_ ?_ ?_ hrow hv rfl rfl hnd
      GeometricWord.Reach.base
    · intro a c h
      exact h
    · intro u _ w
      simp [termRaw, setRow, decorated, addSquare, withBoundary]
    · intro w' _
      rfl
    · intro _ h
      exact absurd h.symm (Option.some_ne_none _)
  · -- (some t, none, none)
    refine reach_of_detach σ hR hdet (termRaw σ (some t, none, none) b)
      (fun u => u) (fun w => w.succ.succ) ?_ (some t) _ _ _ b ?_ ?_ ?_ hrow hv rfl rfl hnd
      GeometricWord.Reach.base
    · intro a c h
      exact Fin.succ_injective _ (Fin.succ_injective _ h)
    · intro u hu w
      have h : u ≠ t := fun h => hu (by rw [h])
      simp [termRaw, setRow, decorated, addCircle, withBoundary, h]
    · rintro w' (h | hw')
      · exact absurd h (Option.some_ne_none _)
      · exact addCircle_addCircle_index_eq_zero_of_forall_succ_succ_ne _ t w' hw'
    · intro t' h w
      cases h
      rfl
  · -- (some t, none, some y)
    refine reach_of_detach σ hR hdet (termRaw σ (some t, none, some y) b)
      (fun u => u) (fun w => w.succ) ?_ (some t) _ _ _ b ?_ ?_ ?_ hrow hv rfl rfl hnd
      GeometricWord.Reach.base
    · intro a c h
      exact Fin.succ_injective _ h
    · intro u hu w
      have h : u ≠ t := fun h => hu (by rw [h])
      simp [termRaw, setRow, decorated, addCircle, withBoundary, h]
    · rintro w' (h | hw')
      · exact absurd h (Option.some_ne_none _)
      · exact addCircle_index_eq_zero_of_forall_succ_ne _ t w' hw'
    · intro t' h w
      cases h
      rfl
  · -- (some t, some x, none)
    refine reach_of_detach σ hR hdet (termRaw σ (some t, some x, none) b)
      (fun u => u) (fun w => w.succ) ?_ (some t) _ _ _ b ?_ ?_ ?_ hrow hv rfl rfl hnd
      GeometricWord.Reach.base
    · intro a c h
      exact Fin.succ_injective _ h
    · intro u hu w
      have h : u ≠ t := fun h => hu (by rw [h])
      simp [termRaw, setRow, decorated, addCircle, withBoundary, h]
    · rintro w' (h | hw')
      · exact absurd h (Option.some_ne_none _)
      · exact addCircle_index_eq_zero_of_forall_succ_ne _ t w' hw'
    · intro t' h w
      cases h
      rfl
  · -- (some t, some x, some y)
    refine reach_of_detach σ hR hdet (termRaw σ (some t, some x, some y) b)
      (fun u => u) (fun w => w) ?_ (some t) _ _ _ b ?_ ?_ ?_ hrow hv rfl rfl hnd
      GeometricWord.Reach.base
    · intro a c h
      exact h
    · intro u hu w
      have h : u ≠ t := fun h => hu (by rw [h])
      simp [termRaw, setRow, decorated, withBoundary, h]
    · rintro w' (h | hw')
      · exact absurd h (Option.some_ne_none _)
      · exact absurd rfl (hw' w')
    · intro t' h w
      cases h
      rfl

/-- **Detachment criterion ⇒ admissible terms (any admissible shape).** (DC): for every square
`t` and circle `x` some circle `w` reachable from `x` avoiding `t` keeps an edge at `t` in every
linearization: with `k` the number of decorations `x, L, R` at `w`, `σ.index t w + k` is odd or
`k < σ.index t w`. Then every valid off-diagonal term shape of `P(M_σ)` is admissible. -/
theorem admissible_termShape_of_detach (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (hdet : ∀ (t : Fin σ.squares) (x : Fin σ.circles), ∃ w : Fin σ.circles,
      σ.ReachAvoid (.inl t) (.inr x) (.inr w) ∧
        (Odd (σ.index t w + ((if w = x then 1 else 0) + (if w = σ.left then 1 else 0) +
            (if w = σ.right then 1 else 0))) ∨
          (if w = x then 1 else 0) + (if w = σ.left then 1 else 0) +
            (if w = σ.right then 1 else 0) < σ.index t w))
    (π : Pattern σ) (b : Fin 4 → Bool) (hv : TermValid σ π b)
    (hnd : (decorated σ π).shape.left ≠ (decorated σ π).shape.right) :
    GeometricWord.Admissible (termShape σ π b) := by
  have hreach := reach_termRaw_right_of_detach σ hσ.connected hdet π b hv hnd
  have hne : (termRaw σ π b).right ≠ (termRaw σ π b).left := fun h => hnd h.symm
  obtain ⟨u, hu⟩ := (eq_left_or_exists_index_left_pos_of_reach hreach).resolve_left hne
  obtain ⟨u', hu'⟩ := (eq_left_or_exists_index_pos_of_reach hreach).resolve_left hne
  exact admissible_prune _ ⟨u, hu.ne'⟩ ⟨u', hu'.ne'⟩ hreach

/-! ### Wraps

A square of the wrap is its root or an old square, and a circle is a new boundary circle or an old
circle. The root meets exactly the circles `0, 1, 2, 3` (the new and the old boundary circles); old
squares keep their rows (`FramedShape.wrapEmbedding`) and miss the new boundary circles. -/

/-- A circle reachable from the left boundary is joined to it by a path of edges. -/
private theorem reflTransGen_adjacent_of_reach {σ : BipartiteShape} {c : Fin σ.circles}
    (h : GeometricWord.Reach σ c) :
    Relation.ReflTransGen σ.Adjacent (.inr σ.left) (.inr c) := by
  induction h with
  | base => exact .refl
  | @step c c' s _ h1 h2 ih =>
    have e1 : σ.Adjacent (.inr c) (.inl s) := h1.ne'
    have e2 : σ.Adjacent (.inl s) (.inr c') := h2.ne'
    exact (ih.tail e1).tail e2

/-- A square of the wrap is the new root or an old square. -/
private theorem wrap_square_cases (τ : FramedShape) (t : Fin τ.wrap.toShape.squares) :
    (t : ℕ) = 0 ∨ ∃ a : Fin τ.toShape.squares, t = τ.wrapEmbedding.square a := by
  by_cases ht : (t : ℕ) = 0
  · exact Or.inl ht
  · right
    have h := t.isLt
    change (t : ℕ) < τ.squares + 1 at h
    refine ⟨⟨(t : ℕ) - 1, by change (t : ℕ) - 1 < τ.squares; omega⟩, ?_⟩
    apply Fin.ext
    change (t : ℕ) = (t : ℕ) - 1 + 1
    omega

/-- A circle of the wrap is a new boundary circle or an old circle. -/
private theorem wrap_circle_cases (τ : FramedShape) (x : Fin τ.wrap.toShape.circles) :
    x = τ.wrap.toShape.left ∨ x = τ.wrap.toShape.right ∨
      ∃ c : Fin τ.toShape.circles, x = τ.wrapEmbedding.circle c := by
  by_cases h0 : (x : ℕ) = 0
  · exact Or.inl (Fin.ext h0)
  by_cases h1 : (x : ℕ) = 1
  · exact Or.inr (Or.inl (Fin.ext h1))
  right
  right
  have h := x.isLt
  change (x : ℕ) < τ.interior + 2 + 2 at h
  refine ⟨⟨(x : ℕ) - 2, by change (x : ℕ) - 2 < τ.interior + 2; omega⟩, ?_⟩
  apply Fin.ext
  change (x : ℕ) = (x : ℕ) - 2 + 2
  omega

/-- Old circles are not the new left boundary circle. -/
private theorem wrap_circle_ne_left (τ : FramedShape) (c : Fin τ.toShape.circles) :
    τ.wrapEmbedding.circle c ≠ τ.wrap.toShape.left := by
  intro h
  have hv := congrArg Fin.val h
  change (c : ℕ) + 2 = 0 at hv
  omega

/-- Old circles are not the new right boundary circle. -/
private theorem wrap_circle_ne_right (τ : FramedShape) (c : Fin τ.toShape.circles) :
    τ.wrapEmbedding.circle c ≠ τ.wrap.toShape.right := by
  intro h
  have hv := congrArg Fin.val h
  change (c : ℕ) + 2 = 1 at hv
  omega

/-- The root of the wrap has index one at circles `0, 1, 2, 3`. -/
private theorem wrap_index_root_of_lt_four (τ : FramedShape) (t : Fin τ.wrap.toShape.squares)
    (ht : (t : ℕ) = 0) (c : Fin τ.wrap.toShape.circles) (hc : (c : ℕ) < 4) :
    τ.wrap.toShape.index t c = 1 := by
  change τ.wrap.edge (t : ℕ) (c : ℕ) = 1
  rw [ht]
  simp [FramedShape.wrap, hc]

/-- The root of the wrap has index zero at the remaining circles. -/
private theorem wrap_index_root_of_four_le (τ : FramedShape) (t : Fin τ.wrap.toShape.squares)
    (ht : (t : ℕ) = 0) (c : Fin τ.wrap.toShape.circles) (hc : 4 ≤ (c : ℕ)) :
    τ.wrap.toShape.index t c = 0 := by
  change τ.wrap.edge (t : ℕ) (c : ℕ) = 0
  rw [ht]
  simp [FramedShape.wrap, show ¬(c : ℕ) < 4 by omega]

/-- Old squares do not meet the new boundary circles. -/
private theorem wrap_index_old_of_lt_two (τ : FramedShape) (a : Fin τ.toShape.squares)
    (c : Fin τ.wrap.toShape.circles) (hc : (c : ℕ) < 2) :
    τ.wrap.toShape.index (τ.wrapEmbedding.square a) c = 0 := by
  change τ.wrap.edge ((a : ℕ) + 1) (c : ℕ) = 0
  simp [FramedShape.wrap, show ¬2 ≤ (c : ℕ) by omega]

/-- Two of the circles `0, 1, 2, 3` of the wrap are joined through the root, avoiding any old
square. -/
private theorem wrap_reachAvoid_of_lt_four (τ : FramedShape) (a : Fin τ.toShape.squares)
    (c c' : Fin τ.wrap.toShape.circles) (hc : (c : ℕ) < 4) (hc' : (c' : ℕ) < 4) :
    τ.wrap.toShape.ReachAvoid (.inl (τ.wrapEmbedding.square a)) (.inr c) (.inr c') := by
  have h0 : (0 : ℕ) < τ.wrap.toShape.squares := by
    change 0 < τ.squares + 1
    omega
  have hne : (Sum.inl ⟨0, h0⟩ : τ.wrap.toShape.Vertex) ≠
      .inl (τ.wrapEmbedding.square a) := by
    intro h
    have hv := congrArg Fin.val (Sum.inl.inj h)
    change 0 = (a : ℕ) + 1 at hv
    omega
  have e1 : τ.wrap.toShape.Adjacent (.inl ⟨0, h0⟩) (.inr c) := by
    change τ.wrap.toShape.index ⟨0, h0⟩ c ≠ 0
    rw [wrap_index_root_of_lt_four τ _ rfl c hc]
    exact one_ne_zero
  have e2 : τ.wrap.toShape.Adjacent (.inl ⟨0, h0⟩) (.inr c') := by
    change τ.wrap.toShape.index ⟨0, h0⟩ c' ≠ 0
    rw [wrap_index_root_of_lt_four τ _ rfl c' hc']
    exact one_ne_zero
  have h1 : τ.wrap.toShape.AvoidStep (.inl (τ.wrapEmbedding.square a)) (.inr c)
      (.inl ⟨0, h0⟩) :=
    ⟨Sum.inr_ne_inl, hne, e1.symm⟩
  have h2 : τ.wrap.toShape.AvoidStep (.inl (τ.wrapEmbedding.square a)) (.inl ⟨0, h0⟩)
      (.inr c') :=
    ⟨hne, Sum.inr_ne_inl, e2⟩
  exact (Relation.ReflTransGen.single h1).tail h2

/-- If the base joins its boundary circles, the old boundary circles of the wrap are joined
avoiding the root. -/
private theorem wrap_reachAvoid_old_boundary (τ : FramedShape)
    (hR : GeometricWord.Reach τ.toShape τ.toShape.right) (t : Fin τ.wrap.toShape.squares)
    (ht : (t : ℕ) = 0) :
    τ.wrap.toShape.ReachAvoid (.inl t) (.inr (τ.wrapEmbedding.circle τ.toShape.left))
      (.inr (τ.wrapEmbedding.circle τ.toShape.right)) := by
  have hd : ∀ b, τ.wrapEmbedding.square b ≠ t := by
    intro b hb
    have hv := congrArg Fin.val hb
    change (b : ℕ) + 1 = (t : ℕ) at hv
    omega
  exact τ.wrapEmbedding.reachAvoid_of_disjoint t hd (reflTransGen_adjacent_of_reach hR)

/-- **(Ci) ⇒ (DC) for a wrap.** If `τ` joins its boundary circles and satisfies (Ci) (no component
of `τ` minus a square that avoids both boundary circles hangs on the square by a single index-one
edge, in parity form), then `wrap τ` satisfies (DC). -/
theorem detach_wrap (τ : FramedShape) (hR : GeometricWord.Reach τ.toShape τ.toShape.right)
    (hCi : ∀ (s : Fin τ.toShape.squares) (x : Fin τ.toShape.circles),
      ¬τ.toShape.ReachAvoid (.inl s) (.inr x) (.inr τ.toShape.left) →
      ¬τ.toShape.ReachAvoid (.inl s) (.inr x) (.inr τ.toShape.right) →
      ∃ w : Fin τ.toShape.circles, τ.toShape.ReachAvoid (.inl s) (.inr x) (.inr w) ∧
        (Odd (τ.toShape.index s w + if w = x then 1 else 0) ∨
          (if w = x then 1 else 0) < τ.toShape.index s w)) :
    ∀ (t : Fin τ.wrap.toShape.squares) (x : Fin τ.wrap.toShape.circles),
      ∃ w : Fin τ.wrap.toShape.circles, τ.wrap.toShape.ReachAvoid (.inl t) (.inr x) (.inr w) ∧
        (Odd (τ.wrap.toShape.index t w + ((if w = x then 1 else 0) +
            (if w = τ.wrap.toShape.left then 1 else 0) +
            (if w = τ.wrap.toShape.right then 1 else 0))) ∨
          (if w = x then 1 else 0) + (if w = τ.wrap.toShape.left then 1 else 0) +
            (if w = τ.wrap.toShape.right then 1 else 0) < τ.wrap.toShape.index t w) := by
  intro t x
  rcases wrap_square_cases τ t with ht | ⟨a, rfl⟩
  · -- the root: `{0}`, `{1}` survive; the old boundaries are joined by `hR`
    rcases wrap_circle_cases τ x with rfl | rfl | ⟨c, rfl⟩
    · refine ⟨τ.wrap.toShape.left, Relation.ReflTransGen.refl, Or.inl ?_⟩
      rw [wrap_index_root_of_lt_four τ t ht τ.wrap.toShape.left (show (0 : ℕ) < 4 by omega),
        ite_eq_left rfl, ite_eq_right (FramedShape.boundary_distinct τ.wrap)]
      decide
    · refine ⟨τ.wrap.toShape.right, Relation.ReflTransGen.refl, Or.inl ?_⟩
      rw [wrap_index_root_of_lt_four τ t ht τ.wrap.toShape.right (show (1 : ℕ) < 4 by omega),
        ite_eq_left rfl, ite_eq_right (FramedShape.boundary_distinct τ.wrap).symm]
      decide
    · by_cases h0 : (c : ℕ) = 0
      · have hc : c = τ.toShape.left := Fin.ext h0
        subst hc
        refine ⟨τ.wrapEmbedding.circle τ.toShape.right,
          wrap_reachAvoid_old_boundary τ hR t ht, Or.inr ?_⟩
        rw [wrap_index_root_of_lt_four τ t ht (τ.wrapEmbedding.circle τ.toShape.right)
            (show (1 : ℕ) + 2 < 4 by omega),
          ite_eq_right (τ.wrapEmbedding.circle.injective.ne (FramedShape.boundary_distinct τ).symm),
          ite_eq_right (wrap_circle_ne_left τ _), ite_eq_right (wrap_circle_ne_right τ _)]
        decide
      by_cases h1 : (c : ℕ) = 1
      · have hc : c = τ.toShape.right := Fin.ext h1
        subst hc
        refine ⟨τ.wrapEmbedding.circle τ.toShape.left,
          (wrap_reachAvoid_old_boundary τ hR t ht).symm, Or.inr ?_⟩
        rw [wrap_index_root_of_lt_four τ t ht (τ.wrapEmbedding.circle τ.toShape.left)
            (show (0 : ℕ) + 2 < 4 by omega),
          ite_eq_right (τ.wrapEmbedding.circle.injective.ne (FramedShape.boundary_distinct τ)),
          ite_eq_right (wrap_circle_ne_left τ _), ite_eq_right (wrap_circle_ne_right τ _)]
        decide
      · refine ⟨τ.wrapEmbedding.circle c, Relation.ReflTransGen.refl, Or.inl ?_⟩
        rw [wrap_index_root_of_four_le τ t ht (τ.wrapEmbedding.circle c)
            (by change 4 ≤ (c : ℕ) + 2; omega),
          ite_eq_left rfl, ite_eq_right (wrap_circle_ne_left τ c),
          ite_eq_right (wrap_circle_ne_right τ c)]
        decide
  · -- an old square: the new boundary component raises; otherwise (Ci) applies
    rcases wrap_circle_cases τ x with rfl | rfl | ⟨c, rfl⟩
    · refine ⟨τ.wrap.toShape.right, wrap_reachAvoid_of_lt_four τ a τ.wrap.toShape.left
        τ.wrap.toShape.right (show (0 : ℕ) < 4 by omega) (show (1 : ℕ) < 4 by omega),
        Or.inl ?_⟩
      rw [wrap_index_old_of_lt_two τ a τ.wrap.toShape.right (show (1 : ℕ) < 2 by omega),
        ite_eq_right (FramedShape.boundary_distinct τ.wrap).symm, ite_eq_left rfl]
      decide
    · refine ⟨τ.wrap.toShape.left, wrap_reachAvoid_of_lt_four τ a τ.wrap.toShape.right
        τ.wrap.toShape.left (show (1 : ℕ) < 4 by omega) (show (0 : ℕ) < 4 by omega),
        Or.inl ?_⟩
      rw [wrap_index_old_of_lt_two τ a τ.wrap.toShape.left (show (0 : ℕ) < 2 by omega),
        ite_eq_right (FramedShape.boundary_distinct τ.wrap), ite_eq_left rfl]
      decide
    · by_cases hl : τ.wrap.toShape.ReachAvoid (.inl (τ.wrapEmbedding.square a))
          (.inr (τ.wrapEmbedding.circle c)) (.inr τ.wrap.toShape.left)
      · refine ⟨τ.wrap.toShape.left, hl, Or.inl ?_⟩
        rw [wrap_index_old_of_lt_two τ a τ.wrap.toShape.left (show (0 : ℕ) < 2 by omega),
          ite_eq_right (wrap_circle_ne_left τ c).symm, ite_eq_left rfl,
          ite_eq_right (FramedShape.boundary_distinct τ.wrap)]
        decide
      by_cases hr : τ.wrap.toShape.ReachAvoid (.inl (τ.wrapEmbedding.square a))
          (.inr (τ.wrapEmbedding.circle c)) (.inr τ.wrap.toShape.right)
      · refine ⟨τ.wrap.toShape.right, hr, Or.inl ?_⟩
        rw [wrap_index_old_of_lt_two τ a τ.wrap.toShape.right (show (1 : ℕ) < 2 by omega),
          ite_eq_right (wrap_circle_ne_right τ c).symm,
          ite_eq_right (FramedShape.boundary_distinct τ.wrap).symm, ite_eq_left rfl]
        decide
      -- cut off from both new boundary circles, `c` is cut off from both old ones
      have hext : ¬τ.toShape.ExteriorVertex a (.inr c) := by
        intro h
        rcases (FramedShape.wrap_exteriorVertex_iff τ a (.inr c)).mpr h with h' | h'
        · exact hl h'.symm
        · exact hr h'.symm
      obtain ⟨w, hw, hcond⟩ := hCi a c (fun h => hext (Or.inl h.symm))
        (fun h => hext (Or.inr h.symm))
      refine ⟨τ.wrapEmbedding.circle w, τ.wrapEmbedding.reachAvoid_map hw, ?_⟩
      rw [τ.wrapEmbedding.edge, ite_eq_right (wrap_circle_ne_left τ w),
        ite_eq_right (wrap_circle_ne_right τ w)]
      simp only [τ.wrapEmbedding.circle.injective.eq_iff, add_zero]
      exact hcond

/-- **(Ci) is inherited by the wrap.** If `τ` joins its boundary circles and satisfies (Ci), then so
does `wrap τ`. -/
theorem ci_wrap (τ : FramedShape) (hR : GeometricWord.Reach τ.toShape τ.toShape.right)
    (hCi : ∀ (s : Fin τ.toShape.squares) (x : Fin τ.toShape.circles),
      ¬τ.toShape.ReachAvoid (.inl s) (.inr x) (.inr τ.toShape.left) →
      ¬τ.toShape.ReachAvoid (.inl s) (.inr x) (.inr τ.toShape.right) →
      ∃ w : Fin τ.toShape.circles, τ.toShape.ReachAvoid (.inl s) (.inr x) (.inr w) ∧
        (Odd (τ.toShape.index s w + if w = x then 1 else 0) ∨
          (if w = x then 1 else 0) < τ.toShape.index s w)) :
    ∀ (s : Fin τ.wrap.toShape.squares) (x : Fin τ.wrap.toShape.circles),
      ¬τ.wrap.toShape.ReachAvoid (.inl s) (.inr x) (.inr τ.wrap.toShape.left) →
      ¬τ.wrap.toShape.ReachAvoid (.inl s) (.inr x) (.inr τ.wrap.toShape.right) →
      ∃ w : Fin τ.wrap.toShape.circles, τ.wrap.toShape.ReachAvoid (.inl s) (.inr x) (.inr w) ∧
        (Odd (τ.wrap.toShape.index s w + if w = x then 1 else 0) ∨
          (if w = x then 1 else 0) < τ.wrap.toShape.index s w) := by
  intro s x hl hr
  obtain ⟨w, hw, hcond⟩ := detach_wrap τ hR hCi s x
  have hwl : w ≠ τ.wrap.toShape.left := by
    rintro rfl
    exact hl hw
  have hwr : w ≠ τ.wrap.toShape.right := by
    rintro rfl
    exact hr hw
  rw [ite_eq_right hwl, ite_eq_right hwr, add_zero, add_zero] at hcond
  exact ⟨w, hw, hcond⟩

/-- **Term shapes of the wraps of an admissible (Ci) shape are admissible:** every valid
off-diagonal term shape of `wrap^{k+1} τ` is admissible. -/
theorem admissible_termShape_stem (τ : FramedShape) (hτ : GeometricWord.Admissible τ.toShape)
    (hCi : ∀ (s : Fin τ.toShape.squares) (x : Fin τ.toShape.circles),
      ¬τ.toShape.ReachAvoid (.inl s) (.inr x) (.inr τ.toShape.left) →
      ¬τ.toShape.ReachAvoid (.inl s) (.inr x) (.inr τ.toShape.right) →
      ∃ w : Fin τ.toShape.circles, τ.toShape.ReachAvoid (.inl s) (.inr x) (.inr w) ∧
        (Odd (τ.toShape.index s w + if w = x then 1 else 0) ∨
          (if w = x then 1 else 0) < τ.toShape.index s w))
    (k : ℕ) (π : Pattern (FramedShape.stem (k + 1) τ).toShape) (b : Fin 4 → Bool)
    (hv : TermValid _ π b) (hnd : (decorated _ π).shape.left ≠ (decorated _ π).shape.right) :
    GeometricWord.Admissible (termShape (FramedShape.stem (k + 1) τ).toShape π b) := by
  have hCik : ∀ j : ℕ, ∀ (s : Fin (FramedShape.stem j τ).toShape.squares)
      (x : Fin (FramedShape.stem j τ).toShape.circles),
      ¬(FramedShape.stem j τ).toShape.ReachAvoid (.inl s) (.inr x)
        (.inr (FramedShape.stem j τ).toShape.left) →
      ¬(FramedShape.stem j τ).toShape.ReachAvoid (.inl s) (.inr x)
        (.inr (FramedShape.stem j τ).toShape.right) →
      ∃ w : Fin (FramedShape.stem j τ).toShape.circles,
        (FramedShape.stem j τ).toShape.ReachAvoid (.inl s) (.inr x) (.inr w) ∧
          (Odd ((FramedShape.stem j τ).toShape.index s w + if w = x then 1 else 0) ∨
            (if w = x then 1 else 0) < (FramedShape.stem j τ).toShape.index s w) := by
    intro j
    induction j with
    | zero => exact hCi
    | succ j ih =>
      exact ci_wrap (FramedShape.stem j τ) (FramedShape.admissible_stem j hτ).connected ih
  exact admissible_termShape_of_detach _ (FramedShape.admissible_stem (k + 1) hτ)
    (detach_wrap (FramedShape.stem k τ) (FramedShape.admissible_stem k hτ).connected (hCik k))
    π b hv hnd

/-! ### The leaf and `M(a,b)` -/

/-- The left boundary circle of a framed shape is circle number zero. -/
private theorem ite_eq_toShape_left (τ : FramedShape) (x : Fin τ.toShape.circles) :
    (if x = τ.toShape.left then (1 : ℕ) else 0) = if (x : ℕ) = 0 then 1 else 0 := by
  by_cases h : (x : ℕ) = 0
  · rw [ite_eq_left (Fin.ext h : x = τ.toShape.left), ite_eq_left h]
  · rw [ite_eq_right (fun h' : x = τ.toShape.left => h (congrArg Fin.val h')), ite_eq_right h]

/-- The right boundary circle of a framed shape is circle number one. -/
private theorem ite_eq_toShape_right (τ : FramedShape) (x : Fin τ.toShape.circles) :
    (if x = τ.toShape.right then (1 : ℕ) else 0) = if (x : ℕ) = 1 then 1 else 0 := by
  by_cases h : (x : ℕ) = 1
  · rw [ite_eq_left (Fin.ext h : x = τ.toShape.right), ite_eq_left h]
  · rw [ite_eq_right (fun h' : x = τ.toShape.right => h (congrArg Fin.val h')), ite_eq_right h]

/-- (DC) for the leaf (one square: every component is a singleton). -/
theorem leaf_detach : ∀ (t : Fin FramedShape.leaf.toShape.squares)
    (x : Fin FramedShape.leaf.toShape.circles), ∃ w : Fin FramedShape.leaf.toShape.circles,
      FramedShape.leaf.toShape.ReachAvoid (.inl t) (.inr x) (.inr w) ∧
        (Odd (FramedShape.leaf.toShape.index t w + ((if w = x then 1 else 0) +
            (if w = FramedShape.leaf.toShape.left then 1 else 0) +
            (if w = FramedShape.leaf.toShape.right then 1 else 0))) ∨
          (if w = x then 1 else 0) + (if w = FramedShape.leaf.toShape.left then 1 else 0) +
            (if w = FramedShape.leaf.toShape.right then 1 else 0) <
              FramedShape.leaf.toShape.index t w) := by
  intro t x
  refine ⟨x, Relation.ReflTransGen.refl, Or.inl ?_⟩
  have hx : (x : ℕ) < 3 := x.isLt
  rw [GeometricWord.leaf_index_eq, ite_eq_left rfl, ite_eq_toShape_left, ite_eq_toShape_right,
    Nat.odd_iff]
  split_ifs <;> omega

/-- (Ci) for the leaf (the pendant circle has index two). -/
theorem leaf_ci : ∀ (s : Fin FramedShape.leaf.toShape.squares)
    (x : Fin FramedShape.leaf.toShape.circles),
      ¬FramedShape.leaf.toShape.ReachAvoid (.inl s) (.inr x) (.inr FramedShape.leaf.toShape.left) →
      ¬FramedShape.leaf.toShape.ReachAvoid (.inl s) (.inr x)
        (.inr FramedShape.leaf.toShape.right) →
      ∃ w : Fin FramedShape.leaf.toShape.circles,
        FramedShape.leaf.toShape.ReachAvoid (.inl s) (.inr x) (.inr w) ∧
          (Odd (FramedShape.leaf.toShape.index s w + if w = x then 1 else 0) ∨
            (if w = x then 1 else 0) < FramedShape.leaf.toShape.index s w) := by
  intro s x hL hR
  have hx : (x : ℕ) < 3 := x.isLt
  have h0 : (x : ℕ) ≠ 0 := by
    intro h
    obtain rfl : x = FramedShape.leaf.toShape.left := Fin.ext h
    exact hL Relation.ReflTransGen.refl
  have h1 : (x : ℕ) ≠ 1 := by
    intro h
    obtain rfl : x = FramedShape.leaf.toShape.right := Fin.ext h
    exact hR Relation.ReflTransGen.refl
  refine ⟨x, Relation.ReflTransGen.refl, Or.inl ?_⟩
  rw [GeometricWord.leaf_index_eq, ite_eq_left rfl, Nat.odd_iff]
  split_ifs <;> omega

/-- `M(a,b)` has index `a` at the left and `b` at the right boundary. -/
private theorem oneSquare_index_eq (a b : ℕ)
    (t : Fin (GeometricWord.oneSquareFramed a b).toShape.squares)
    (x : Fin (GeometricWord.oneSquareFramed a b).toShape.circles) :
    (GeometricWord.oneSquareFramed a b).toShape.index t x = if (x : ℕ) = 0 then a else b := by
  have ht : (t : ℕ) < 1 := t.isLt
  have hx : (x : ℕ) < 2 := x.isLt
  show (if (t : ℕ) = 0 then (if (x : ℕ) = 0 then a else if (x : ℕ) = 1 then b else 0)
    else 0) = _
  split_ifs <;> omega

/-- (DC) for `M(a,b)` with odd indices. -/
theorem oneSquare_detach (a b : ℕ) (ha : Odd a) (hb : Odd b) :
    ∀ (t : Fin (GeometricWord.oneSquareFramed a b).toShape.squares)
      (x : Fin (GeometricWord.oneSquareFramed a b).toShape.circles),
      ∃ w : Fin (GeometricWord.oneSquareFramed a b).toShape.circles,
        (GeometricWord.oneSquareFramed a b).toShape.ReachAvoid (.inl t) (.inr x) (.inr w) ∧
          (Odd ((GeometricWord.oneSquareFramed a b).toShape.index t w + ((if w = x then 1 else 0) +
              (if w = (GeometricWord.oneSquareFramed a b).toShape.left then 1 else 0) +
              (if w = (GeometricWord.oneSquareFramed a b).toShape.right then 1 else 0))) ∨
            (if w = x then 1 else 0) +
                (if w = (GeometricWord.oneSquareFramed a b).toShape.left then 1 else 0) +
                (if w = (GeometricWord.oneSquareFramed a b).toShape.right then 1 else 0) <
              (GeometricWord.oneSquareFramed a b).toShape.index t w) := by
  intro t x
  refine ⟨x, Relation.ReflTransGen.refl, Or.inl ?_⟩
  have hx : (x : ℕ) < 2 := x.isLt
  have ha' := Nat.odd_iff.mp ha
  have hb' := Nat.odd_iff.mp hb
  rw [oneSquare_index_eq, ite_eq_left rfl, ite_eq_toShape_left, ite_eq_toShape_right, Nat.odd_iff]
  split_ifs <;> omega

/-- (Ci) for `M(a,b)` (vacuous: both components contain a boundary circle). -/
theorem oneSquare_ci (a b : ℕ) :
    ∀ (s : Fin (GeometricWord.oneSquareFramed a b).toShape.squares)
      (x : Fin (GeometricWord.oneSquareFramed a b).toShape.circles),
      ¬(GeometricWord.oneSquareFramed a b).toShape.ReachAvoid (.inl s) (.inr x)
        (.inr (GeometricWord.oneSquareFramed a b).toShape.left) →
      ¬(GeometricWord.oneSquareFramed a b).toShape.ReachAvoid (.inl s) (.inr x)
        (.inr (GeometricWord.oneSquareFramed a b).toShape.right) →
      ∃ w : Fin (GeometricWord.oneSquareFramed a b).toShape.circles,
        (GeometricWord.oneSquareFramed a b).toShape.ReachAvoid (.inl s) (.inr x) (.inr w) ∧
          (Odd ((GeometricWord.oneSquareFramed a b).toShape.index s w + if w = x then 1 else 0) ∨
            (if w = x then 1 else 0) < (GeometricWord.oneSquareFramed a b).toShape.index s w) := by
  intro s x hL hR
  exfalso
  have hx : (x : ℕ) < 2 := x.isLt
  rcases (by omega : (x : ℕ) = 0 ∨ (x : ℕ) = 1) with h | h
  · obtain rfl : x = (GeometricWord.oneSquareFramed a b).toShape.left := Fin.ext h
    exact hL Relation.ReflTransGen.refl
  · obtain rfl : x = (GeometricWord.oneSquareFramed a b).toShape.right := Fin.ext h
    exact hR Relation.ReflTransGen.refl

end PatternExpansion

end EllipsoidFitting.Graph
