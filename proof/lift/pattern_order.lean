import proof.lift.pattern_expansion

/-!
# Second-order classification of the pattern terms

`effTwice` is twice the `d`-exponent of `|termCoeff| · d^{e(termShape)}`: a lowering costs `d⁻¹`,
a removed circle gains `≤ d` and a removed square gains `≤ m = γd²/2`. For a valid term,
`effTwice = 2e(σ) + 2[a fresh] + [i fresh] + [j fresh] − 4 + rc + 2rs` (`effTwice_eq`), with
`2e = twiceExponent` and `rc`, `rs` the numbers of removed circles and squares. For admissible `σ`,
`rs ≤ 1` and `rc ≤ 2`, and every valid term outside the four leading kinds (`IsLeading`) is second
order, `effTwice ≤ 2e(σ) − 1` (`effTwice_le_of_not_leading`). Also: the coefficient bound and the
GW data (size, index, active degree, Hermite factorial weight) of the term shapes.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph

namespace PatternExpansion

open BipartiteShape WrapTelescope

variable {d m : ℕ}

/-- The number of squares of a term removed by pruning. -/
noncomputable def removedSquares (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool) : ℕ :=
  (termRaw σ π b).squares - (termRaw σ π b).keptSquares.card

/-- The number of circles of a term removed by pruning. -/
noncomputable def removedCircles (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool) : ℕ :=
  (termRaw σ π b).circles - (termRaw σ π b).keptCircles.card

/-- The number of lowerings among the choices `b`. -/
def lowerings (b : Fin 4 → Bool) : ℕ := (Finset.univ.filter fun t => b t = false).card

/-- `2·[a fresh] + [i fresh] + [j fresh]`. -/
def freshWeight {σ : BipartiteShape} (π : Pattern σ) : ℕ :=
  2 * (if π.1 = none then 1 else 0) + (if π.2.1 = none then 1 else 0) +
    (if π.2.2 = none then 1 else 0)

/-- The doubled `d`-exponent of `|termCoeff| · d^{e(termShape)}`: lowerings cost `d⁻¹`,
a removed circle gains `≤ d`, a removed square gains `≤ m = γd²/2`. -/
noncomputable def effTwice (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool) : ℤ :=
  GeometricWord.twiceExponent (termShape σ π b) - 2 * (lowerings b : ℤ) +
    2 * (removedCircles σ π b : ℤ) + 4 * (removedSquares σ π b : ℤ)

/-- A term is valid when every lowering of its linearization happens at a positive index; for
`d > 0` this says that the linearization coefficient is nonzero. -/
def TermValid (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool) : Prop :=
  LinValid 4 ((decorated σ π).shape.index (decorated σ π).sq) (decorated σ π).dec b

/-! ## The exponent formula -/

/-- Decorating adds `freshWeight π` to the doubled exponent: `2` per fresh square, `1` per fresh
circle. -/
private theorem twiceExponent_decorated (σ : BipartiteShape) (π : Pattern σ) :
    GeometricWord.twiceExponent (decorated σ π).shape =
      GeometricWord.twiceExponent σ + (freshWeight π : ℤ) := by
  rcases π with ⟨_ | t, _ | x, _ | y⟩
  · show GeometricWord.twiceExponent σ.addSquare.addCircle.addCircle = _
    have hf : freshWeight (σ := σ) (none, none, none) = 4 := rfl
    rw [twiceExponent_addCircle, twiceExponent_addCircle, twiceExponent_addSquare]
    omega
  · show GeometricWord.twiceExponent σ.addSquare.addCircle = _
    have hf : freshWeight (σ := σ) (none, none, some y) = 3 := rfl
    rw [twiceExponent_addCircle, twiceExponent_addSquare]
    omega
  · show GeometricWord.twiceExponent σ.addSquare.addCircle = _
    have hf : freshWeight (σ := σ) (none, some x, none) = 3 := rfl
    rw [twiceExponent_addCircle, twiceExponent_addSquare]
    omega
  · show GeometricWord.twiceExponent σ.addSquare = _
    have hf : freshWeight (σ := σ) (none, some x, some y) = 2 := rfl
    rw [twiceExponent_addSquare]
    omega
  · show GeometricWord.twiceExponent σ.addCircle.addCircle = _
    have hf : freshWeight (σ := σ) (some t, none, none) = 2 := rfl
    rw [twiceExponent_addCircle, twiceExponent_addCircle]
    omega
  · show GeometricWord.twiceExponent σ.addCircle = _
    have hf : freshWeight (σ := σ) (some t, none, some y) = 1 := rfl
    rw [twiceExponent_addCircle]
    omega
  · show GeometricWord.twiceExponent σ.addCircle = _
    have hf : freshWeight (σ := σ) (some t, some x, none) = 1 := rfl
    rw [twiceExponent_addCircle]
    omega
  · show GeometricWord.twiceExponent σ = _
    have hf : freshWeight (σ := σ) (some t, some x, some y) = 0 := rfl
    omega

/-- **Exponent formula.** For a valid term, `effTwice = 2e(σ) + freshWeight − 4 + rc + 2rs`: the
linearization keeps the exponent. -/
theorem effTwice_eq (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool)
    (hv : TermValid σ π b) :
    effTwice σ π b = GeometricWord.twiceExponent σ + freshWeight π - 4 +
      removedCircles σ π b + 2 * removedSquares σ π b := by
  have h0 : effTwice σ π b = GeometricWord.twiceExponent (termShape σ π b) -
      2 * ((Finset.univ.filter fun t => b t = false).card : ℤ) +
      2 * (removedCircles σ π b : ℤ) + 4 * (removedSquares σ π b : ℤ) := rfl
  have h1 : GeometricWord.twiceExponent (termShape σ π b) =
      GeometricWord.twiceExponent (termRaw σ π b) - 2 * (removedSquares σ π b : ℤ) -
        (removedCircles σ π b : ℤ) := twiceExponent_prune (termRaw σ π b)
  have h2 : GeometricWord.twiceExponent (termRaw σ π b) =
      GeometricWord.twiceExponent (decorated σ π).shape +
        ((∑ w, (decorated σ π).shape.index (decorated σ π).sq w : ℕ) : ℤ) -
        ((∑ w, termRow σ π b w : ℕ) : ℤ) :=
    twiceExponent_setRow (decorated σ π).shape (decorated σ π).sq (termRow σ π b)
  have h3 : ((∑ w, termRow σ π b w : ℕ) : ℤ) =
      ((∑ w, (decorated σ π).shape.index (decorated σ π).sq w : ℕ) : ℤ) +
        ((Finset.univ.filter fun t => b t = true).card : ℤ) -
        ((Finset.univ.filter fun t => b t = false).card : ℤ) :=
    sum_linIndex ((decorated σ π).shape.index (decorated σ π).sq) (decorated σ π).dec b hv
  have h4 := twiceExponent_decorated σ π
  have h5 : (Finset.univ.filter fun t => b t = true).card +
      (Finset.univ.filter fun t => b t = false).card = 4 := by
    simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun t => b t = true)
  omega

/-! ## Removal bounds -/

/-- For admissible `σ`, at most one square, the decorated one, is removed. -/
theorem removedSquares_le_one (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (π : Pattern σ) (b : Fin 4 → Bool) : removedSquares σ π b ≤ 1 := by
  have hsub : (Finset.univ : Finset (Fin (termRaw σ π b).squares)).erase (decorated σ π).sq ⊆
      (termRaw σ π b).keptSquares := by
    intro u hu
    have hu' : u ≠ (decorated σ π).sq := Finset.ne_of_mem_erase hu
    obtain ⟨w, hw⟩ := decorated_square_active σ hσ π u hu'
    simp only [BipartiteShape.keptSquares, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w, fun h => hw ((termRaw_index_of_ne σ π b u w hu').symm.trans h)⟩
  have hcard := Finset.card_le_card hsub
  have herase := Finset.card_erase_of_mem
    (s := (Finset.univ : Finset (Fin (termRaw σ π b).squares))) (a := (decorated σ π).sq)
    (Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at herase
  unfold removedSquares
  omega

/-- For admissible `σ`, every circle of `termRaw` other than `dec 2`, `dec 3` is kept. -/
theorem mem_keptCircles_termRaw_of_ne (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (π : Pattern σ) (b : Fin 4 → Bool) (w : Fin (termRaw σ π b).circles)
    (h2 : w ≠ (decorated σ π).dec 2) (h3 : w ≠ (decorated σ π).dec 3) :
    w ∈ (termRaw σ π b).keptCircles := by
  simp only [BipartiteShape.keptCircles, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h0 : w = (decorated σ π).dec 0
  · exact Or.inr (Or.inl (h0.trans (decorated_boundary_eq_dec σ π).1.symm))
  by_cases h1 : w = (decorated σ π).dec 1
  · exact Or.inr (Or.inr (h1.trans (decorated_boundary_eq_dec σ π).2.symm))
  obtain ⟨u, hu, -⟩ := exists_index_ne_zero_of_ne_dec σ hσ π w h0 h1
  refine Or.inl ⟨u, fun h => hu ?_⟩
  by_cases huq : u = (decorated σ π).sq
  · subst huq
    have hne : ∀ t, (decorated σ π).dec t ≠ w := by
      intro t
      fin_cases t
      · exact fun h' => h0 h'.symm
      · exact fun h' => h1 h'.symm
      · exact fun h' => h2 h'.symm
      · exact fun h' => h3 h'.symm
    have e1 : termRow σ π b w = (decorated σ π).shape.index (decorated σ π).sq w :=
      linIndex_of_forall_ne 4 _ _ b w hne
    exact e1.symm.trans ((termRaw_index_of_eq σ π b rfl w).symm.trans h)
  · exact (termRaw_index_of_ne σ π b u w huq).symm.trans h

/-- For admissible `σ`, at most two circles, `dec 2` and `dec 3`, are removed. -/
theorem removedCircles_le_two (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (π : Pattern σ) (b : Fin 4 → Bool) : removedCircles σ π b ≤ 2 := by
  have hsub : (Finset.univ : Finset (Fin (termRaw σ π b).circles)) ⊆
      (termRaw σ π b).keptCircles ∪ {(decorated σ π).dec 2, (decorated σ π).dec 3} := by
    intro w _
    by_cases h2 : w = (decorated σ π).dec 2
    · subst h2
      exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    by_cases h3 : w = (decorated σ π).dec 3
    · subst h3
      exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact Finset.mem_union_left _ (mem_keptCircles_termRaw_of_ne σ hσ π b w h2 h3)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (termRaw σ π b).keptCircles
    ({(decorated σ π).dec 2, (decorated σ π).dec 3} : Finset (Fin (termRaw σ π b).circles))
  have h3 : ({(decorated σ π).dec 2, (decorated σ π).dec 3} :
      Finset (Fin (termRaw σ π b).circles)).card ≤ 2 := Finset.card_le_two
  rw [Finset.card_univ, Fintype.card_fin] at h1
  unfold removedCircles
  omega

/-- For admissible `σ` and a fresh sample, no circle is removed: every old circle keeps its old
edges. -/
theorem removedCircles_eq_zero (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (π : Pattern σ) (b : Fin 4 → Bool) (h : π.1 = none) :
    removedCircles σ π b = 0 := by
  have hall : (termRaw σ π b).keptCircles = Finset.univ := by
    refine Finset.eq_univ_of_forall (fun w => ?_)
    simp only [BipartiteShape.keptCircles, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : w = (decorated σ π).dec 0
    · exact Or.inr (Or.inl (h0.trans (decorated_boundary_eq_dec σ π).1.symm))
    by_cases h1 : w = (decorated σ π).dec 1
    · exact Or.inr (Or.inr (h1.trans (decorated_boundary_eq_dec σ π).2.symm))
    obtain ⟨u, hu, huq⟩ := exists_index_ne_zero_of_ne_dec σ hσ π w h0 h1
    exact Or.inl ⟨u, fun h' => hu ((termRaw_index_of_ne σ π b u w (huq h)).symm.trans h')⟩
  unfold removedCircles
  rw [hall, Finset.card_univ, Fintype.card_fin, Nat.sub_self]

/-- The four leading kinds: fresh (wrap), boundary pair, root return, root return with an
inner boundary pair. -/
def IsLeading (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool) : Prop :=
  π = (none, none, none) ∨
  (π.1 = none ∧ π.2.1 ≠ none ∧ π.2.2 ≠ none ∧ removedSquares σ π b = 1) ∨
  (π.1 ≠ none ∧ π.2.1 = none ∧ π.2.2 = none ∧ removedCircles σ π b = 2) ∨
  (π.1 ≠ none ∧ π.2.1 ≠ none ∧ π.2.2 ≠ none ∧ removedSquares σ π b = 1 ∧
    removedCircles σ π b = 2)

/-- A decoration hit exactly once, at a zero index, ends at index one (the lowering is
invalid there). -/
private theorem linIndex_eq_one_of_hit_once {n k : ℕ} (r : Fin n → ℕ) (D : Fin k → Fin n)
    (b : Fin k → Bool) (t₀ : Fin k) (huniq : ∀ t, D t = D t₀ → t = t₀) (hr : r (D t₀) = 0)
    (hv : LinValid k r D b) : linIndex k r D b (D t₀) = 1 := by
  obtain ⟨low, -, h⟩ := exists_linIndex_add_two_mul_eq_of_valid k r D b hv (D t₀)
  have hone : (∑ i, if D i = D t₀ then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single t₀ (fun t _ ht => ite_eq_right fun h => ht (huniq t h))
      (fun h => absurd (Finset.mem_univ t₀) h), ite_eq_left rfl]
  omega

/-- If `i` is fresh, `dec 0` differs from the other three decorations and has index zero at the
decorated square. -/
private theorem dec_zero_fresh (σ : BipartiteShape) :
    ∀ π : Pattern σ, π.2.1 = none →
      (decorated σ π).dec 1 ≠ (decorated σ π).dec 0 ∧
        (decorated σ π).dec 2 ≠ (decorated σ π).dec 0 ∧
          (decorated σ π).dec 3 ≠ (decorated σ π).dec 0 ∧
            (decorated σ π).shape.index (decorated σ π).sq ((decorated σ π).dec 0) = 0 := by
  rintro ⟨_ | t, _ | x, _ | y⟩ h
  · exact ⟨Fin.succ_ne_zero (0 : Fin (σ.circles + 1)), Fin.succ_ne_zero σ.left.succ,
      Fin.succ_ne_zero σ.right.succ, rfl⟩
  · exact ⟨Fin.succ_ne_zero y, Fin.succ_ne_zero σ.left, Fin.succ_ne_zero σ.right, rfl⟩
  · simp at h
  · simp at h
  · exact ⟨Fin.succ_ne_zero (0 : Fin (σ.circles + 1)), Fin.succ_ne_zero σ.left.succ,
      Fin.succ_ne_zero σ.right.succ, rfl⟩
  · exact ⟨Fin.succ_ne_zero y, Fin.succ_ne_zero σ.left, Fin.succ_ne_zero σ.right, rfl⟩
  · simp at h
  · simp at h

/-- If `i` is old and `j` is fresh, `dec 1` differs from the other three decorations and has index
zero at the decorated square. -/
private theorem dec_one_fresh (σ : BipartiteShape) :
    ∀ π : Pattern σ, π.2.1 ≠ none → π.2.2 = none →
      (decorated σ π).dec 0 ≠ (decorated σ π).dec 1 ∧
        (decorated σ π).dec 2 ≠ (decorated σ π).dec 1 ∧
          (decorated σ π).dec 3 ≠ (decorated σ π).dec 1 ∧
            (decorated σ π).shape.index (decorated σ π).sq ((decorated σ π).dec 1) = 0 := by
  rintro ⟨_ | t, _ | x, _ | y⟩ h1 h2
  · exact (h1 rfl).elim
  · exact (h1 rfl).elim
  · exact ⟨Fin.succ_ne_zero x, Fin.succ_ne_zero σ.left, Fin.succ_ne_zero σ.right, rfl⟩
  · simp at h2
  · exact (h1 rfl).elim
  · exact (h1 rfl).elim
  · exact ⟨Fin.succ_ne_zero x, Fin.succ_ne_zero σ.left, Fin.succ_ne_zero σ.right, rfl⟩
  · simp at h2

/-- With a fresh outer label, the linearized row of a valid term has a nonzero entry (an entry one
at the fresh circle). -/
private theorem exists_termRow_ne_zero_of_fresh (σ : BipartiteShape) (π : Pattern σ)
    (b : Fin 4 → Bool) (hv : TermValid σ π b) (h : π.2.1 = none ∨ π.2.2 = none) :
    ∃ w, termRow σ π b w ≠ 0 := by
  by_cases h1 : π.2.1 = none
  · obtain ⟨e1, e2, e3, hz⟩ := dec_zero_fresh σ π h1
    have huniq : ∀ t, (decorated σ π).dec t = (decorated σ π).dec 0 → t = 0 := by
      intro t
      fin_cases t
      · exact fun _ => rfl
      · exact fun ht => absurd ht e1
      · exact fun ht => absurd ht e2
      · exact fun ht => absurd ht e3
    refine ⟨(decorated σ π).dec 0, ?_⟩
    rw [show termRow σ π b ((decorated σ π).dec 0) = 1 from
      linIndex_eq_one_of_hit_once _ _ b 0 huniq hz hv]
    exact one_ne_zero
  · obtain ⟨e0, e2, e3, hz⟩ := dec_one_fresh σ π h1 (h.resolve_left h1)
    have huniq : ∀ t, (decorated σ π).dec t = (decorated σ π).dec 1 → t = 1 := by
      intro t
      fin_cases t
      · exact fun ht => absurd ht e0
      · exact fun _ => rfl
      · exact fun ht => absurd ht e2
      · exact fun ht => absurd ht e3
    refine ⟨(decorated σ π).dec 1, ?_⟩
    rw [show termRow σ π b ((decorated σ π).dec 1) = 1 from
      linIndex_eq_one_of_hit_once _ _ b 1 huniq hz hv]
    exact one_ne_zero

/-- For admissible `σ` and a fresh outer label, a valid term removes no square. -/
theorem removedSquares_eq_zero (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (π : Pattern σ) (b : Fin 4 → Bool) (hv : TermValid σ π b)
    (h : π.2.1 = none ∨ π.2.2 = none) : removedSquares σ π b = 0 := by
  have hall : (termRaw σ π b).keptSquares = Finset.univ := by
    refine Finset.eq_univ_of_forall (fun u => ?_)
    simp only [BipartiteShape.keptSquares, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hu : u = (decorated σ π).sq
    · obtain ⟨w, hw⟩ := exists_termRow_ne_zero_of_fresh σ π b hv h
      exact ⟨w, fun h' => hw ((termRaw_index_of_eq σ π b hu w).symm.trans h')⟩
    · obtain ⟨w, hw⟩ := decorated_square_active σ hσ π u hu
      exact ⟨w, fun h' => hw ((termRaw_index_of_ne σ π b u w hu).symm.trans h')⟩
  unfold removedSquares
  rw [hall, Finset.card_univ, Fintype.card_fin, Nat.sub_self]

/-! ## The second-order classification -/

/-- **Second-order classification.** For admissible `σ`, every valid term outside the four leading
kinds has `effTwice ≤ 2e(σ) − 1`. -/
theorem effTwice_le_of_not_leading (σ : BipartiteShape) (hσ : GeometricWord.Admissible σ)
    (π : Pattern σ) (b : Fin 4 → Bool) (hv : TermValid σ π b) (hlead : ¬IsLeading σ π b) :
    effTwice σ π b ≤ GeometricWord.twiceExponent σ - 1 := by
  rw [effTwice_eq σ π b hv]
  have hrs := removedSquares_le_one σ hσ π b
  have hrc := removedCircles_le_two σ hσ π b
  rcases π with ⟨_ | t, _ | x, _ | y⟩
  · exact (hlead (Or.inl rfl)).elim
  · have h1 := removedSquares_eq_zero σ hσ _ b hv (Or.inl rfl)
    have h2 := removedCircles_eq_zero σ hσ (none, none, some y) b rfl
    have hf : freshWeight (σ := σ) (none, none, some y) = 3 := rfl
    omega
  · have h1 := removedSquares_eq_zero σ hσ _ b hv (Or.inr rfl)
    have h2 := removedCircles_eq_zero σ hσ (none, some x, none) b rfl
    have hf : freshWeight (σ := σ) (none, some x, none) = 3 := rfl
    omega
  · have h2 := removedCircles_eq_zero σ hσ (none, some x, some y) b rfl
    have h1 : removedSquares σ (none, some x, some y) b ≠ 1 := fun h =>
      hlead (Or.inr (Or.inl ⟨rfl, by simp, by simp, h⟩))
    have hf : freshWeight (σ := σ) (none, some x, some y) = 2 := rfl
    omega
  · have h1 := removedSquares_eq_zero σ hσ _ b hv (Or.inl rfl)
    have h2 : removedCircles σ (some t, none, none) b ≠ 2 := fun h =>
      hlead (Or.inr (Or.inr (Or.inl ⟨by simp, rfl, rfl, h⟩)))
    have hf : freshWeight (σ := σ) (some t, none, none) = 2 := rfl
    omega
  · have h1 := removedSquares_eq_zero σ hσ _ b hv (Or.inl rfl)
    have hf : freshWeight (σ := σ) (some t, none, some y) = 1 := rfl
    omega
  · have h1 := removedSquares_eq_zero σ hσ _ b hv (Or.inr rfl)
    have hf : freshWeight (σ := σ) (some t, some x, none) = 1 := rfl
    omega
  · have hf : freshWeight (σ := σ) (some t, some x, some y) = 0 := rfl
    by_cases hs : removedSquares σ (some t, some x, some y) b = 1
    · have hc : removedCircles σ (some t, some x, some y) b ≠ 2 := fun h =>
        hlead (Or.inr (Or.inr (Or.inr ⟨by simp, by simp, by simp, hs, h⟩)))
      omega
    · omega

/-- A term with a nonzero coefficient is valid and off-diagonal. -/
theorem termValid_and_left_ne_right_of_termCoeff_ne_zero (σ : BipartiteShape) (π : Pattern σ)
    (b : Fin 4 → Bool) (h : termCoeff σ d m π b ≠ 0) :
    TermValid σ π b ∧ (decorated σ π).shape.left ≠ (decorated σ π).shape.right := by
  unfold termCoeff at h
  split_ifs at h with hlr
  · exact absurd rfl h
  · exact ⟨of_not_not fun hv => h (by rw [linCoeff_eq_zero_of_not_valid d _ _ _ hv, zero_mul]),
      hlr⟩

/-! ## The coefficient bound -/

/-- Invariants of `addSquare`, `addCircle` and `withBoundary` hold for every decorated shape. -/
private theorem decorated_shape_induction (P : BipartiteShape → Prop)
    (hS : ∀ ρ, P ρ → P ρ.addSquare) (hC : ∀ ρ, P ρ → P ρ.addCircle)
    (hB : ∀ ρ L R, P ρ → P (ρ.withBoundary L R)) (σ : BipartiteShape) (hσ : P σ)
    (π : Pattern σ) : P (decorated σ π).shape := by
  rcases π with ⟨_ | t, _ | x, _ | y⟩
  · exact hB _ _ _ (hC _ (hC _ (hS _ hσ)))
  · exact hB _ _ _ (hC _ (hS _ hσ))
  · exact hB _ _ _ (hC _ (hS _ hσ))
  · exact hB _ _ _ (hS _ hσ)
  · exact hB _ _ _ (hC _ (hC _ hσ))
  · exact hB _ _ _ (hC _ hσ)
  · exact hB _ _ _ (hC _ hσ)
  · exact hB _ _ _ hσ

/-- Decorating keeps a bound on the indices. -/
private theorem decorated_index_le (σ : BipartiteShape) {I : ℕ}
    (hI : ∀ u w, σ.index u w ≤ I) (π : Pattern σ) :
    ∀ u w, (decorated σ π).shape.index u w ≤ I :=
  decorated_shape_induction (fun ρ => ∀ u w, ρ.index u w ≤ I)
    (fun ρ h => index_addSquare_le ρ h) (fun ρ h => index_addCircle_le ρ h)
    (fun _ _ _ h => h) σ hI π

/-- Four decorations with `D 0 ≠ D 1` hit any circle at most three times. -/
private theorem card_filter_eq_le_three {α : Type*} [DecidableEq α] (D : Fin 4 → α)
    (h01 : D 0 ≠ D 1) (w : α) : (Finset.univ.filter fun t => D t = w).card ≤ 3 := by
  rw [Finset.card_filter, Fin.sum_univ_four]
  by_cases h0 : D 0 = w
  · have h1 : ¬D 1 = w := fun h1 => h01 (h0.trans h1.symm)
    rw [ite_eq_left h0, ite_eq_right h1]
    split_ifs <;> omega
  · rw [ite_eq_right h0]
    split_ifs <;> omega

/-- If every index of `σ` is at most `I`, the coefficient of a term is at most
`(I+2)⁴ d^{rc} m^{rs} / d^{lowerings}` in absolute value, with `rc`, `rs` the numbers of removed
circles and squares. -/
theorem abs_termCoeff_le (σ : BipartiteShape) {I : ℕ}
    (hI : ∀ u w, σ.index u w ≤ I) (π : Pattern σ) (b : Fin 4 → Bool) :
    |termCoeff σ d m π b| ≤
      ((I + 2 : ℕ) : ℝ) ^ 4 * (d : ℝ) ^ removedCircles σ π b * (m : ℝ) ^ removedSquares σ π b /
        (d : ℝ) ^ lowerings b := by
  have hRHS : 0 ≤ ((I + 2 : ℕ) : ℝ) ^ 4 * (d : ℝ) ^ removedCircles σ π b *
      (m : ℝ) ^ removedSquares σ π b / (d : ℝ) ^ lowerings b := by positivity
  unfold termCoeff
  split_ifs with hlr
  · rw [abs_zero]
    exact hRHS
  · obtain ⟨h0, h1⟩ := decorated_boundary_eq_dec σ π
    have h01 : (decorated σ π).dec 0 ≠ (decorated σ π).dec 1 := by
      rw [← h0, ← h1]
      exact hlr
    have hrow := decorated_index_le σ hI π (decorated σ π).sq
    have hcount : ∀ w, (decorated σ π).shape.index (decorated σ π).sq w +
        (Finset.univ.filter fun t => (decorated σ π).dec t = w).card ≤ (I + 2) + 1 := by
      intro w
      have hc := card_filter_eq_le_three (decorated σ π).dec h01 w
      have hr := hrow w
      omega
    have hlin : |linCoeff d 4 ((decorated σ π).shape.index (decorated σ π).sq)
        (decorated σ π).dec b| ≤ (((I + 2 : ℕ) : ℝ) / d) ^ lowerings b :=
      abs_linCoeff_le d (I + 2) 4 _ _ b hcount
    have hpf : (termRaw σ π b).pruneFactor d m ≤
        m ^ removedSquares σ π b * d ^ removedCircles σ π b :=
      pruneFactor_le (termRaw σ π b) d m
    have hpf' : ((termRaw σ π b).pruneFactor d m : ℝ) ≤
        (m : ℝ) ^ removedSquares σ π b * (d : ℝ) ^ removedCircles σ π b := by
      exact_mod_cast hpf
    have hL : lowerings b ≤ 4 := by
      unfold lowerings
      exact le_of_le_of_eq (Finset.card_filter_le _ _) (by simp)
    have hI1 : (1 : ℝ) ≤ ((I + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ I + 2)
    rw [abs_mul, Nat.abs_cast]
    calc |linCoeff d 4 ((decorated σ π).shape.index (decorated σ π).sq) (decorated σ π).dec b| *
          ((termRaw σ π b).pruneFactor d m : ℝ)
        ≤ (((I + 2 : ℕ) : ℝ) / d) ^ lowerings b *
          ((m : ℝ) ^ removedSquares σ π b * (d : ℝ) ^ removedCircles σ π b) :=
          mul_le_mul hlin hpf' (Nat.cast_nonneg _) (by positivity)
      _ = ((I + 2 : ℕ) : ℝ) ^ lowerings b * (d : ℝ) ^ removedCircles σ π b *
          (m : ℝ) ^ removedSquares σ π b / (d : ℝ) ^ lowerings b := by
          rw [div_pow]
          ring
      _ ≤ ((I + 2 : ℕ) : ℝ) ^ 4 * (d : ℝ) ^ removedCircles σ π b *
          (m : ℝ) ^ removedSquares σ π b / (d : ℝ) ^ lowerings b := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_pow_right₀ hI1 hL

/-! ## GW data of the terms -/

/-- Every term shape has at most three more vertices than `σ`. -/
theorem termShape_size_le (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool) :
    (termShape σ π b).squares + (termShape σ π b).circles ≤ σ.squares + σ.circles + 3 := by
  have h1 : (termShape σ π b).squares ≤ (decorated σ π).shape.squares :=
    le_of_le_of_eq (Finset.card_le_univ (termRaw σ π b).keptSquares) (Fintype.card_fin _)
  have h2 : (termShape σ π b).circles ≤ (decorated σ π).shape.circles :=
    le_of_le_of_eq (Finset.card_le_univ (termRaw σ π b).keptCircles) (Fintype.card_fin _)
  have h3 := decorated_squares σ π
  have h4 := decorated_circles σ π
  have h5 : freshSquares π ≤ 1 := by unfold freshSquares; split_ifs <;> omega
  have h6 : freshCircles π ≤ 2 := by unfold freshCircles; split_ifs <;> omega
  omega

theorem termShape_squares (σ : BipartiteShape) (π : Pattern σ) (b : Fin 4 → Bool) :
    (termShape σ π b).squares + removedSquares σ π b =
      σ.squares + (if π.1 = none then 1 else 0) := by
  have h1 : (termShape σ π b).squares = (termRaw σ π b).keptSquares.card := rfl
  have h2 : (termRaw σ π b).keptSquares.card ≤ (termRaw σ π b).squares :=
    le_of_le_of_eq (Finset.card_le_univ _) (Fintype.card_fin _)
  have h3 : (termRaw σ π b).squares = (decorated σ π).shape.squares := rfl
  have h4 : (decorated σ π).shape.squares = σ.squares + (if π.1 = none then 1 else 0) :=
    decorated_squares σ π
  unfold removedSquares
  omega

private theorem termRow_le (σ : BipartiteShape) {I : ℕ} (hI : ∀ u w, σ.index u w ≤ I)
    (π : Pattern σ) (b : Fin 4 → Bool) (w : Fin (decorated σ π).shape.circles) :
    termRow σ π b w ≤ I + 4 := by
  have h1 := linIndex_le_add_card 4 ((decorated σ π).shape.index (decorated σ π).sq)
    (decorated σ π).dec b w
  have h2 := decorated_index_le σ hI π (decorated σ π).sq w
  have h3 : (Finset.univ.filter fun t => (decorated σ π).dec t = w).card ≤ 4 :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin 4)
  show linIndex 4 ((decorated σ π).shape.index (decorated σ π).sq) (decorated σ π).dec b w ≤ I + 4
  omega

theorem termShape_index_le (σ : BipartiteShape) {I : ℕ} (hI : ∀ u w, σ.index u w ≤ I)
    (π : Pattern σ) (b : Fin 4 → Bool) : ∀ u w, (termShape σ π b).index u w ≤ I + 4 := by
  have hraw : ∀ (u : Fin (decorated σ π).shape.squares) (w : Fin (decorated σ π).shape.circles),
      (termRaw σ π b).index u w ≤ I + 4 := by
    intro u w
    by_cases hu : u = (decorated σ π).sq
    · rw [termRaw_index_of_eq σ π b hu w]
      exact termRow_le σ hI π b w
    · rw [termRaw_index_of_ne σ π b u w hu]
      exact (decorated_index_le σ hI π u w).trans (Nat.le_add_right I 4)
  -- the pruned shape keeps a subset of the entries
  exact fun u w => hraw _ _

/-- Decorating keeps a bound on the active degrees. -/
private theorem decorated_activeDegree_le (σ : BipartiteShape) {Δ : ℕ}
    (hΔ : ∀ x, GeometricWord.activeDegree σ x ≤ Δ) (π : Pattern σ) :
    ∀ x, GeometricWord.activeDegree (decorated σ π).shape x ≤ Δ :=
  decorated_shape_induction (fun ρ => ∀ x, GeometricWord.activeDegree ρ x ≤ Δ)
    (fun ρ h => activeDegree_addSquare_le ρ h)
    (fun ρ h => activeDegree_addCircle_le ρ h)
    (fun ρ L R h => activeDegree_withBoundary_le ρ L R h) σ hΔ π

theorem termShape_activeDegree_le (σ : BipartiteShape) {Δ : ℕ}
    (hΔ : ∀ x, GeometricWord.activeDegree σ x ≤ Δ) (π : Pattern σ) (b : Fin 4 → Bool) :
    ∀ x, GeometricWord.activeDegree (termShape σ π b) x ≤ Δ + 4 := by
  have hraw : ∀ x, GeometricWord.activeDegree (termRaw σ π b) x ≤ Δ + 4 := fun x =>
    (activeDegree_setRow_le (decorated σ π).shape (decorated σ π).sq (termRow σ π b)
      (Finset.univ.image (decorated σ π).dec)
      (fun w hw => linIndex_of_forall_ne 4 _ _ b w fun t ht =>
        hw (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)) x).trans
      (Nat.add_le_add (decorated_activeDegree_le σ hΔ π x)
        (Finset.card_image_le.trans_eq (Finset.card_fin 4)))
  exact activeDegree_prune_le (termRaw σ π b) hraw

private theorem hermiteFactorialWeight_decorated (σ : BipartiteShape) (π : Pattern σ) :
    GeometricWord.hermiteFactorialWeight (decorated σ π).shape =
      GeometricWord.hermiteFactorialWeight σ :=
  decorated_shape_induction
    (fun ρ => GeometricWord.hermiteFactorialWeight ρ = GeometricWord.hermiteFactorialWeight σ)
    (fun ρ h => (hermiteFactorialWeight_addSquare ρ).trans h)
    (fun ρ h => (hermiteFactorialWeight_addCircle ρ).trans h) (fun _ _ _ h => h) σ rfl π

/-- Changing one row at `≤ 4` circles, to entries with factorial `≤ B`, multiplies the Hermite
factorial weight by at most `B ^ 4`. -/
private theorem hermiteFactorialWeight_setRow_le (ρ : BipartiteShape) (u : Fin ρ.squares)
    (r : Fin ρ.circles → ℕ) (S : Finset (Fin ρ.circles)) (hS : S.card ≤ 4)
    (hr : ∀ w, w ∉ S → r w = ρ.index u w) (B : ℕ) (hB1 : 1 ≤ B)
    (hB : ∀ w ∈ S, (r w).factorial ≤ B) :
    GeometricWord.hermiteFactorialWeight (ρ.setRow u r) ≤
      GeometricWord.hermiteFactorialWeight ρ * B ^ 4 := by
  have hrow : (∏ w, (r w).factorial) ≤ B ^ 4 * ∏ w, (ρ.index u w).factorial := by
    rw [← Finset.prod_mul_prod_compl S (fun w => (r w).factorial),
      ← Finset.prod_mul_prod_compl S (fun w => (ρ.index u w).factorial)]
    have h1 : (∏ w ∈ S, (r w).factorial) ≤ B ^ 4 :=
      (Finset.prod_le_pow_card S _ B hB).trans (Nat.pow_le_pow_right hB1 hS)
    have h2 : (∏ w ∈ Sᶜ, (r w).factorial) = ∏ w ∈ Sᶜ, (ρ.index u w).factorial :=
      Finset.prod_congr rfl (fun w hw => by rw [hr w (Finset.mem_compl.mp hw)])
    have h3 : 0 < ∏ w ∈ S, (ρ.index u w).factorial :=
      Finset.prod_pos (fun w _ => Nat.factorial_pos _)
    rw [h2]
    calc (∏ w ∈ S, (r w).factorial) * ∏ w ∈ Sᶜ, (ρ.index u w).factorial
        ≤ B ^ 4 * ∏ w ∈ Sᶜ, (ρ.index u w).factorial := Nat.mul_le_mul_right _ h1
      _ ≤ B ^ 4 * ((∏ w ∈ S, (ρ.index u w).factorial) *
          ∏ w ∈ Sᶜ, (ρ.index u w).factorial) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h3)
  have hpos : 0 < ∏ w, (ρ.index u w).factorial :=
    Finset.prod_pos (fun w _ => Nat.factorial_pos _)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  rw [hermiteFactorialWeight_setRow_mul]
  calc GeometricWord.hermiteFactorialWeight ρ * ∏ w, (r w).factorial
      ≤ GeometricWord.hermiteFactorialWeight ρ * (B ^ 4 * ∏ w, (ρ.index u w).factorial) :=
        Nat.mul_le_mul_left _ hrow
    _ = GeometricWord.hermiteFactorialWeight ρ * B ^ 4 * ∏ w, (ρ.index u w).factorial := by ring

theorem termShape_hermiteFactorialWeight_le (σ : BipartiteShape) {I : ℕ}
    (hI : ∀ u w, σ.index u w ≤ I) (π : Pattern σ) (b : Fin 4 → Bool) :
    GeometricWord.hermiteFactorialWeight (termShape σ π b) ≤
      GeometricWord.hermiteFactorialWeight σ * ((I + 4).factorial) ^ 4 := by
  have hraw : GeometricWord.hermiteFactorialWeight (termRaw σ π b) ≤
      GeometricWord.hermiteFactorialWeight (decorated σ π).shape * ((I + 4).factorial) ^ 4 :=
    hermiteFactorialWeight_setRow_le (decorated σ π).shape (decorated σ π).sq (termRow σ π b)
      (Finset.univ.image (decorated σ π).dec) (Finset.card_image_le.trans_eq (Finset.card_fin 4))
      (fun w hw => linIndex_of_forall_ne 4 _ _ b w fun t ht =>
        hw (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)) ((I + 4).factorial)
      (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
      (fun w _ => Nat.factorial_le (termRow_le σ hI π b w))
  have hprune : GeometricWord.hermiteFactorialWeight (termShape σ π b) =
      GeometricWord.hermiteFactorialWeight (termRaw σ π b) :=
    hermiteFactorialWeight_prune (termRaw σ π b)
  rw [hprune, ← hermiteFactorialWeight_decorated σ π]
  exact hraw

end PatternExpansion

end EllipsoidFitting.Graph
