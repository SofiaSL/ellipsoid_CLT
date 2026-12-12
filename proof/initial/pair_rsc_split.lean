import proof.lift.pattern_wrap
import proof.horizontal_source
import proof.vertical.long_single_created_family_mass
import graph.seed.first_wrap_contractions
import graph.vertical.initial.mp_defect
import graph.vertical.mp_collision_recurrence

/-!
# The repeated-sample collision as the old-lift part of `P M_τ`

For a framed shape `τ`, the repeated-sample collision `repeatedSampleCollision τ v` is the part of
`P M_τ = A L M_τ` whose lift sample is one of the sample labels of `M_τ`: it is the off-diagonal
part of the decorated matrices of the patterns with an old lift square
(`repeatedSampleCollision_eq_oldLiftPatterns`), hence the sum of the pattern terms of
`offdiagLiftConstraint_eq_terms` with an old lift square, `oldLiftTerms`
(`repeatedSampleCollision_eq_sum_oldLiftTerms`).

For a horizontal source `τ` (a proper chain of at least two trees) no square meets both boundary
circles, each boundary circle meets exactly one square (with index one), and every row has degree
four. The old-lift terms then split as follows (`repeatedSampleCollision_eq_lead_add_rest`).

* The **leading terms** `rscLeadTerms`: lift square `t`, both outputs fresh, the boundary circle of
  one side lowered at a square `t` it meets and the other one raised (`mixedChoice`). They are
  first order, `effTwice ≤ 2e(τ) − 1` (`effTwice_rscLeadPattern_le`), and there are at most two of
  them (`card_rscLeadRoot_le`). Their shapes `rscLeadShape` are the rooted shapes `λ_L τ`, `λ_R τ`.
* The **remaining terms** `rscRestTerms` are second order: `effTwice ≤ 2e(τ) − 2` whenever valid
  (`effTwice_le_of_mem_rscRestTerms`).

By `effTwice = 2e(σ) + freshWeight − 4 + rc + 2rs` (`effTwice_eq`), this rests on three facts about
a horizontal source: no term removes both boundary circles, no old-lift term with both outputs old
removes a square, and a valid term with both outputs fresh that removes a circle is leading.
-/

open Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.InitialSourceDerivative

open BipartiteShape PatternExpansion HorizontalSpaceSupport SeedFirstWrapContractions

variable {d m : ℕ}

/-! ## The old-lift terms and their leading part -/

/-- The old-lift terms of `P M_σ`: the pattern terms whose lift sample is an old square. -/
noncomputable def oldLiftTerms (σ : BipartiteShape) : Finset (Pattern σ × (Fin 4 → Bool)) :=
  Finset.univ.filter fun j => j.1.1 ≠ none

/-- The choices of a leading old-lift term: both outputs raised, the boundary circle of side
`true` (left) or `false` (right) lowered, and the other boundary circle raised. -/
def mixedChoice : Bool → Fin 4 → Bool
  | true => ![true, true, false, true]
  | false => ![true, true, true, false]

/-- The boundary circle lowered by `mixedChoice`: the left one for `true`, the right one for
`false`. -/
def mixedBoundary (σ : BipartiteShape) : Bool → Fin σ.circles
  | true => σ.left
  | false => σ.right

/-- The roots of the leading old-lift terms of `σ`: a side and a square meeting the boundary
circle of that side. -/
abbrev RscLeadRoot (σ : BipartiteShape) :=
  {p : Bool × Fin σ.squares // σ.index p.2 (mixedBoundary σ p.1) ≠ 0}

/-- The leading old-lift term of a root `p`: lift sample `p.2`, both outputs fresh, and the
choices `mixedChoice p.1`. -/
def rscLeadPattern (σ : BipartiteShape) (p : RscLeadRoot σ) : Pattern σ × (Fin 4 → Bool) :=
  ((some p.val.2, none, none), mixedChoice p.val.1)

/-- The leading old-lift terms of `σ`. -/
noncomputable def rscLeadTerms (σ : BipartiteShape) : Finset (Pattern σ × (Fin 4 → Bool)) :=
  Finset.univ.image (rscLeadPattern σ)

/-- The remaining old-lift terms of `σ`. -/
noncomputable def rscRestTerms (σ : BipartiteShape) : Finset (Pattern σ × (Fin 4 → Bool)) :=
  oldLiftTerms σ \ rscLeadTerms σ

/-- The shape `λ` of the leading old-lift term of a root `p`. -/
noncomputable def rscLeadShape (σ : BipartiteShape) (p : RscLeadRoot σ) : BipartiteShape :=
  termShape σ (rscLeadPattern σ p).1 (rscLeadPattern σ p).2

/-- Distinct roots give distinct leading terms. -/
theorem rscLeadPattern_injective (σ : BipartiteShape) :
    Function.Injective (rscLeadPattern σ) := by
  intro p q h
  have h1 : p.val.2 = q.val.2 := by
    have := congrArg (fun x => x.1.1) h
    simpa [rscLeadPattern] using this
  have h2 : p.val.1 = q.val.1 := by
    have := congrArg (fun x => x.2 2) h
    revert this
    cases hp : p.val.1 <;> cases hq : q.val.1 <;> simp [rscLeadPattern, mixedChoice, hp, hq]
  exact Subtype.ext (Prod.ext h2 h1)

/-- The leading terms are old-lift terms. -/
theorem rscLeadTerms_subset_oldLiftTerms (σ : BipartiteShape) :
    rscLeadTerms σ ⊆ oldLiftTerms σ := by
  intro j hj
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [rscLeadPattern]⟩

/-- A leading term is valid: its only lowering hits a boundary circle that meets the lift
square. -/
theorem termValid_rscLeadPattern (σ : BipartiteShape) (p : RscLeadRoot σ) :
    TermValid σ (rscLeadPattern σ p).1 (rscLeadPattern σ p).2 := by
  obtain ⟨⟨c, t⟩, hp⟩ := p
  have hne : ∀ w : Fin σ.circles, w.succ.succ ≠ (1 : Fin (σ.circles + 1 + 1)) := fun w h => by
    have := congrArg Fin.val h
    simp at this
  cases c <;> simp only [mixedBoundary] at hp <;>
    simp [TermValid, rscLeadPattern, mixedChoice, decorated, withBoundary, addCircle, LinValid,
      Fin.tail, Function.update_apply, hne]
  · split_ifs <;> first | omega | exact Nat.pos_of_ne_zero hp
  · exact Nat.pos_of_ne_zero hp

/-- The two outputs of a leading term are distinct fresh circles, so its shape is off-diagonal. -/
theorem rscLeadShape_left_ne_right (σ : BipartiteShape) (p : RscLeadRoot σ) :
    (rscLeadShape σ p).left ≠ (rscLeadShape σ p).right := by
  apply termShape_left_ne_right
  change (0 : Fin (σ.circles + 1 + 1)) ≠ 1
  exact Fin.zero_ne_one

/-! ## The repeated-sample collision -/

/-- **The repeated-sample collision is the old-lift part of the pattern expansion** (exact, any
framed shape `τ`): it is the off-diagonal part of the sum of the decorated matrices
`patternMatrix τ (some t, x, y) v` over the old lift squares `t` and all outputs `x`, `y`. -/
theorem repeatedSampleCollision_eq_oldLiftPatterns (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    repeatedSampleCollision τ v = SeedAlgebra.seedOffDiag (∑ t : Fin τ.toShape.squares,
      ∑ x : Option (Fin τ.toShape.circles), ∑ y : Option (Fin τ.toShape.circles),
        patternMatrix τ.toShape (some t, x, y) v) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [repeatedSampleCollision, SeedAlgebra.seedOffDiag]
  rw [VerticalRepeatedRowSplit.repeatedSampleCollision_apply_of_ne τ v i j hij]
  simp only [SeedAlgebra.seedOffDiag, ite_eq_right hij, Matrix.sum_apply]
  simp only [Fintype.sum_option, Finset.sum_add_distrib]
  simp only [patternMatrix_snn, patternMatrix_ssn, patternMatrix_sns, patternMatrix_sss]
  have hL : ∑ s : Fin τ.squares ↪ Fin m, ∑ c : Fin (τ.interior + 2) ↪ Fin d,
      ∑ b : Fin τ.squares, WrapProductBridge.interaction τ v (s b) s c i j =
      ∑ b : Fin τ.squares, ∑ s : Fin τ.squares ↪ Fin m,
        (T1 i j τ.toShape.left τ.toShape.right (v (s b)) (fun c => τ.toShape.labelingWeight v s c) +
         T3 i j τ.toShape.left τ.toShape.right (v (s b)) (fun c => τ.toShape.labelingWeight v s c) +
         T2 i j τ.toShape.left τ.toShape.right (v (s b)) (fun c => τ.toShape.labelingWeight v s c) +
         T4 i j τ.toShape.left τ.toShape.right (v (s b)) (fun c => τ.toShape.labelingWeight v s c)) := by
    calc _ = ∑ s : Fin τ.squares ↪ Fin m, ∑ b : Fin τ.squares, ∑ c : Fin (τ.interior + 2) ↪ Fin d,
          WrapProductBridge.interaction τ v (s b) s c i j :=
        Finset.sum_congr rfl (fun s _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun s _ => ?_))
        have h := sum_circle_stage i j hij τ.toShape.left τ.toShape.right (v (s b))
          (fun c => τ.toShape.labelingWeight v s c)
        refine Eq.trans h ?_
        ring
  rw [hL]
  simp only [Finset.sum_add_distrib]
  exact add_assoc _ _ _

/-- **The repeated-sample collision is the sum of the old-lift terms of `P M_τ`** (exact, any
framed shape `τ`): it is `Σ_{π.1 old} Σ_b termCoeff π b • M(termShape π b)`. -/
theorem repeatedSampleCollision_eq_sum_oldLiftTerms (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    repeatedSampleCollision τ v = ∑ j ∈ oldLiftTerms τ.toShape,
      termCoeff τ.toShape d m j.1 j.2 • (termShape τ.toShape j.1 j.2).matrix v := by
  rw [repeatedSampleCollision_eq_oldLiftPatterns]
  have hsum : ∀ {ι : Type} [Fintype ι] (X : ι → Mat d),
      SeedAlgebra.seedOffDiag (∑ i, X i) = ∑ i, SeedAlgebra.seedOffDiag (X i) := by
    intro ι _ X
    ext i j
    simp only [SeedAlgebra.seedOffDiag, Matrix.sum_apply]
    split_ifs <;> simp
  simp only [hsum, patternMatrix_eq_terms]
  unfold oldLiftTerms
  conv_rhs => rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_option]
  simp

/-- **Leading and remaining old-lift terms** (exact, any framed shape `τ`). -/
theorem repeatedSampleCollision_eq_lead_add_rest (τ : FramedShape) (v : Fin m → Fin d → ℝ) :
    repeatedSampleCollision τ v =
      (∑ p : RscLeadRoot τ.toShape, termCoeff τ.toShape d m (rscLeadPattern _ p).1
        (rscLeadPattern _ p).2 • (rscLeadShape τ.toShape p).matrix v) +
      ∑ j ∈ rscRestTerms τ.toShape,
        termCoeff τ.toShape d m j.1 j.2 • (termShape τ.toShape j.1 j.2).matrix v := by
  rw [repeatedSampleCollision_eq_sum_oldLiftTerms, add_comm,
    ← Finset.sum_sdiff (rscLeadTerms_subset_oldLiftTerms τ.toShape)]
  congr 1
  unfold rscLeadTerms
  rw [Finset.sum_image (fun p _ q _ h => rscLeadPattern_injective _ h)]
  rfl

/-! ## Orders of the old-lift terms of a horizontal source -/

/-- Boundary geometry of a horizontal source: no square meets both boundary circles, and each
boundary circle has column sum one. -/
private theorem boundary_geometry {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    (∀ t : Fin τ.toShape.squares,
      τ.toShape.index t τ.toShape.left = 0 ∨ τ.toShape.index t τ.toShape.right = 0) ∧
    (∑ s, τ.toShape.index s τ.toShape.left = 1) ∧ (∑ s, τ.toShape.index s τ.toShape.right = 1) := by
  refine ⟨fun t => InitialWrapHermite.ChildTransport.row_endpoint_nonincidence hτ t.val,
    ?_, ?_⟩
  · have h := hτ.column_sum τ.toShape.left
    rwa [ite_eq_left (show (τ.toShape.left : ℕ) < 2 by show 0 < 2; omega)] at h
  · have h := hτ.column_sum τ.toShape.right
    rwa [ite_eq_left (show (τ.toShape.right : ℕ) < 2 by show 1 < 2; omega)] at h

/-- If every square but `t` misses the boundary circle `c` of a horizontal source (whose column
sums are one), then `t` meets `c` with index one. -/
private theorem index_eq_one_of_forall_ne {σ : BipartiteShape} {c : Fin σ.circles}
    (hc : ∑ s, σ.index s c = 1) (t : Fin σ.squares) (h : ∀ u, u ≠ t → σ.index u c = 0) :
    σ.index t c = 1 := by
  rw [Finset.sum_eq_single t (fun u _ hu => h u hu) (fun h' => absurd (Finset.mem_univ t) h')]
    at hc
  exact hc

/-- For a horizontal source no term removes both boundary circles: then each of them would meet
only the lift square, which would meet both. -/
private theorem removedCircles_le_one {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (π : Pattern τ.toShape) (b : Fin 4 → Bool) : removedCircles τ.toShape π b ≤ 1 := by
  by_contra hlt
  have h2 : removedCircles τ.toShape π b = 2 := by
    have := removedCircles_le_two τ.toShape hτ.admissible π b
    omega
  rw [removedCircles_eq_two_iff _ hτ.admissible] at h2
  obtain ⟨-, ⟨hc2, -, -⟩, ⟨hc3, -, -⟩⟩ := h2
  obtain ⟨hnon, hcl, hcr⟩ := boundary_geometry hτ
  rcases π with ⟨_ | t, x, y⟩
  · exact hlt (by rw [removedCircles_eq_zero _ hτ.admissible _ _ rfl]; omega)
  rcases x with _ | x <;> rcases y with _ | y <;>
  · have e2 : ∀ u, u ≠ t → τ.toShape.index u τ.toShape.left = 0 := fun u hu =>
      by
      exact (termRaw_index_of_ne _ _ _ _ _ hu).symm.trans (hc2 u)
    have e3 : ∀ u, u ≠ t → τ.toShape.index u τ.toShape.right = 0 := fun u hu =>
      by
      exact (termRaw_index_of_ne _ _ _ _ _ hu).symm.trans (hc3 u)
    have h2 := index_eq_one_of_forall_ne hcl t e2
    have h3 := index_eq_one_of_forall_ne hcr t e3
    rcases hnon t with h | h <;> omega

/-- For a horizontal source an old-lift term with both outputs old removes no square: emptying
the lift row would lower both boundary circles at one square. -/
private theorem removedSquares_eq_zero_of_old_outputs {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (t : Fin τ.toShape.squares) (x y : Fin τ.toShape.circles)
    (b : Fin 4 → Bool) (hv : TermValid τ.toShape (some t, some x, some y) b) :
    removedSquares τ.toShape (some t, some x, some y) b = 0 := by
  by_contra hne
  have h1 := removedSquares_le_one τ.toShape hτ.admissible (some t, some x, some y) b
  have h1' : removedSquares τ.toShape (some t, some x, some y) b = 1 := by omega
  rw [removedSquares_eq_one_iff _ hτ.admissible] at h1'
  obtain ⟨hnon, hcl, hcr⟩ := boundary_geometry hτ
  have hsum := sum_linIndex ((decorated τ.toShape (some t, some x, some y)).shape.index
    (decorated τ.toShape (some t, some x, some y)).sq)
    (decorated τ.toShape (some t, some x, some y)).dec b hv
  have hrow4 := hτ.row_sum t
  have hcard : (Finset.univ.filter fun k => b k = true).card +
      (Finset.univ.filter fun k => b k = false).card = 4 := by
    simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun k => b k = true)
  have hzero : ∑ w, termRow τ.toShape (some t, some x, some y) b w = 0 :=
    Finset.sum_eq_zero (fun w _ => h1' w)
  have hz : (∑ w, linIndex 4 ((decorated τ.toShape (some t, some x, some y)).shape.index
      (decorated τ.toShape (some t, some x, some y)).sq)
      (decorated τ.toShape (some t, some x, some y)).dec b w) = 0 := hzero
  have hr : (∑ w, (decorated τ.toShape (some t, some x, some y)).shape.index
      (decorated τ.toShape (some t, some x, some y)).sq w) = 4 := hrow4
  rw [hz, hr] at hsum
  have hf : (Finset.univ.filter fun k => b k = false).card = 4 := by
    push_cast at hsum
    omega
  have hall : ∀ k, b k = false := by
    have hu : (Finset.univ.filter fun k => b k = false) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hf)
    intro k
    have := hu ▸ Finset.mem_univ k
    simpa using this
  have eL := termRow_eq_add_of_valid τ.toShape (some t, some x, some y) b hv τ.toShape.left
  have eR := termRow_eq_add_of_valid τ.toShape (some t, some x, some y) b hv τ.toShape.right
  rw [h1' τ.toShape.left] at eL
  rw [h1' τ.toShape.right] at eR
  simp only [decorated, withBoundary, hall, choiceSign] at eL eR
  have hl : (τ.toShape.left : ℕ) = 0 := rfl
  have hr1 : (τ.toShape.right : ℕ) = 1 := rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hl, hr1, Bool.false_eq_true,
    ite_false] at eL eR
  rcases hnon t with h | h <;> split_ifs at eL eR <;> omega

/-- For a horizontal source a valid term `(t, fresh, fresh)` that removes a circle is a leading
old-lift term: it lowers exactly one boundary circle, at a square that circle meets. -/
private theorem mem_rscLeadTerms_of_removedCircles_pos {τ : FramedShape}
    (hτ : ProperHorizontalShape τ) (t : Fin τ.toShape.squares) (b : Fin 4 → Bool)
    (hv : TermValid τ.toShape (some t, none, none) b)
    (hpos : 0 < removedCircles τ.toShape (some t, none, none) b) :
    ((some t, none, none), b) ∈ rscLeadTerms τ.toShape := by
  obtain ⟨hnon, hcl, hcr⟩ := boundary_geometry hτ
  have hkey : (decorated τ.toShape (some t, none, none)).dec 2 ∉
      (termRaw τ.toShape (some t, none, none) b).keptCircles ∨
      (decorated τ.toShape (some t, none, none)).dec 3 ∉
      (termRaw τ.toShape (some t, none, none) b).keptCircles := by
    by_contra h
    push Not at h
    have hall : (termRaw τ.toShape (some t, none, none) b).keptCircles = Finset.univ := by
      refine Finset.eq_univ_of_forall (fun w => ?_)
      by_cases h2 : w = (decorated τ.toShape (some t, none, none)).dec 2
      · exact h2 ▸ h.1
      by_cases h3 : w = (decorated τ.toShape (some t, none, none)).dec 3
      · exact h3 ▸ h.2
      exact mem_keptCircles_termRaw_of_ne _ hτ.admissible _ _ w h2 h3
    unfold removedCircles at hpos
    rw [hall, Finset.card_univ, Fintype.card_fin] at hpos
    omega
  have hl : (τ.toShape.left : ℕ) = 0 := rfl
  have hr1 : (τ.toShape.right : ℕ) = 1 := rfl
  have hiL : (decorated τ.toShape (some t, none, none)).shape.index
      (decorated τ.toShape (some t, none, none)).sq
      ((decorated τ.toShape (some t, none, none)).dec 2) = τ.toShape.index t τ.toShape.left := rfl
  have hiR : (decorated τ.toShape (some t, none, none)).shape.index
      (decorated τ.toShape (some t, none, none)).sq
      ((decorated τ.toShape (some t, none, none)).dec 3) = τ.toShape.index t τ.toShape.right := rfl
  have hi0 : (decorated τ.toShape (some t, none, none)).shape.index
      (decorated τ.toShape (some t, none, none)).sq
      ((decorated τ.toShape (some t, none, none)).dec 0) = 0 := rfl
  have hi1 : (decorated τ.toShape (some t, none, none)).shape.index
      (decorated τ.toShape (some t, none, none)).sq
      ((decorated τ.toShape (some t, none, none)).dec 1) = 0 := rfl
  have e0 := termRow_eq_add_of_valid τ.toShape (some t, none, none) b hv
    ((decorated τ.toShape (some t, none, none)).dec 0)
  have e1 := termRow_eq_add_of_valid τ.toShape (some t, none, none) b hv
    ((decorated τ.toShape (some t, none, none)).dec 1)
  have e2 := termRow_eq_add_of_valid τ.toShape (some t, none, none) b hv
    ((decorated τ.toShape (some t, none, none)).dec 2)
  have e3 := termRow_eq_add_of_valid τ.toShape (some t, none, none) b hv
    ((decorated τ.toShape (some t, none, none)).dec 3)
  rw [hi0] at e0
  rw [hi1] at e1
  rw [hiL] at e2
  rw [hiR] at e3
  simp only [decorated, withBoundary, addCircle, choiceSign, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Fin.val_succ, Fin.val_zero, Fin.val_one, hl, hr1] at e0 e1 e2 e3
  norm_num at e0 e1 e2 e3
  rcases hkey with hA | hB
  · obtain ⟨h0, -, -⟩ := (BipartiteShape.notMem_keptCircles_iff _ _).mp hA
    have hz : termRow τ.toShape (some t, none, none) b τ.toShape.left.succ.succ = 0 :=
      (termRaw_index_of_eq τ.toShape (some t, none, none) b rfl _).symm.trans (h0 _)
    rw [hz] at e2
    have hbs : b 0 = true ∧ b 1 = true ∧ b 2 = false ∧ b 3 = true ∧
        τ.toShape.index t τ.toShape.left = 1 := by
      rcases hnon t with h | h <;>
      cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;>
        simp [h0, h1, h2, h3] at e0 e1 e2 e3 ⊢ <;> omega
    obtain ⟨hb0, hb1, hb2, hb3, hidx⟩ := hbs
    refine Finset.mem_image.mpr ⟨⟨(true, t), by simp [mixedBoundary, hidx]⟩,
      Finset.mem_univ _, ?_⟩
    have hb : b = mixedChoice true := by
      funext i
      fin_cases i <;> simp [mixedChoice, hb0, hb1, hb2, hb3]
    subst hb
    rfl
  · obtain ⟨h0, -, -⟩ := (BipartiteShape.notMem_keptCircles_iff _ _).mp hB
    have hz : termRow τ.toShape (some t, none, none) b τ.toShape.right.succ.succ = 0 :=
      (termRaw_index_of_eq τ.toShape (some t, none, none) b rfl _).symm.trans (h0 _)
    rw [hz] at e3
    have hbs : b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = false ∧
        τ.toShape.index t τ.toShape.right = 1 := by
      rcases hnon t with h | h <;>
      cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;>
        simp [h0, h1, h2, h3] at e0 e1 e2 e3 ⊢ <;> omega
    obtain ⟨hb0, hb1, hb2, hb3, hidx⟩ := hbs
    refine Finset.mem_image.mpr ⟨⟨(false, t), by simp [mixedBoundary, hidx]⟩,
      Finset.mem_univ _, ?_⟩
    have hb : b = mixedChoice false := by
      funext i
      fin_cases i <;> simp [mixedChoice, hb0, hb1, hb2, hb3]
    subst hb
    rfl

/-- **The leading old-lift terms are first order** for a horizontal source:
`effTwice ≤ 2e(τ) − 1`. -/
theorem effTwice_rscLeadPattern_le {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (p : RscLeadRoot τ.toShape) :
    effTwice τ.toShape (rscLeadPattern _ p).1 (rscLeadPattern _ p).2 ≤
      GeometricWord.twiceExponent τ.toShape - 1 := by
  have hv := termValid_rscLeadPattern τ.toShape p
  rw [effTwice_eq _ _ _ hv]
  have hrs := removedSquares_eq_zero τ.toShape hτ.admissible _ _ hv (Or.inl rfl)
  have hrc := removedCircles_le_one hτ (rscLeadPattern _ p).1 (rscLeadPattern _ p).2
  have hf : freshWeight (σ := τ.toShape) (rscLeadPattern _ p).1 = 2 := rfl
  omega

/-- Valid old-lift terms keep every sample row of a horizontal source. -/
theorem removedSquares_eq_zero_of_old_lift {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (t : Fin τ.toShape.squares) (x y : Option (Fin τ.toShape.circles)) (b : Fin 4 → Bool)
    (hv : TermValid τ.toShape (some t, x, y) b) :
    removedSquares τ.toShape (some t, x, y) b = 0 := by
  cases x with
  | none => exact removedSquares_eq_zero _ hτ.admissible _ b hv (Or.inl rfl)
  | some x =>
    cases y with
    | none => exact removedSquares_eq_zero _ hτ.admissible _ b hv (Or.inr rfl)
    | some y => exact removedSquares_eq_zero_of_old_outputs hτ t x y b hv

/-- **The remaining old-lift terms are second order** for a horizontal source: every valid
remaining term has `effTwice ≤ 2e(τ) − 2`. -/
theorem effTwice_le_of_mem_rscRestTerms {τ : FramedShape} (hτ : ProperHorizontalShape τ)
    (j : Pattern τ.toShape × (Fin 4 → Bool)) (hj : j ∈ rscRestTerms τ.toShape)
    (hv : TermValid τ.toShape j.1 j.2) :
    effTwice τ.toShape j.1 j.2 ≤ GeometricWord.twiceExponent τ.toShape - 2 := by
  rw [effTwice_eq _ _ _ hv]
  have hold : j.1.1 ≠ none := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
  have hnl : j ∉ rscLeadTerms τ.toShape := (Finset.mem_sdiff.mp hj).2
  have hrc1 := removedCircles_le_one hτ j.1 j.2
  obtain ⟨⟨a, x, y⟩, b⟩ := j
  obtain ⟨t, rfl⟩ := Option.ne_none_iff_exists'.mp hold
  dsimp only at hrc1 hnl hv ⊢
  rcases x with _ | x <;> rcases y with _ | y
  · have hrs := removedSquares_eq_zero τ.toShape hτ.admissible _ b hv (Or.inl rfl)
    have hrc : removedCircles τ.toShape (some t, none, none) b = 0 := by
      by_contra hne
      exact hnl (mem_rscLeadTerms_of_removedCircles_pos hτ t b hv (Nat.pos_of_ne_zero hne))
    have hf : freshWeight (σ := τ.toShape) (some t, none, none) = 2 := rfl
    omega
  · have hrs := removedSquares_eq_zero τ.toShape hτ.admissible _ b hv (Or.inl rfl)
    have hf : freshWeight (σ := τ.toShape) (some t, none, some y) = 1 := rfl
    omega
  · have hrs := removedSquares_eq_zero τ.toShape hτ.admissible _ b hv (Or.inr rfl)
    have hf : freshWeight (σ := τ.toShape) (some t, some x, none) = 1 := rfl
    omega
  · have hrs := removedSquares_eq_zero_of_old_outputs hτ t x y b hv
    have hf : freshWeight (σ := τ.toShape) (some t, some x, some y) = 0 := rfl
    omega

/-- A horizontal source has at most two leading old-lift terms: each boundary circle meets
exactly one square. -/
theorem card_rscLeadRoot_le {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    Fintype.card (RscLeadRoot τ.toShape) ≤ 2 := by
  obtain ⟨-, hcl, hcr⟩ := boundary_geometry hτ
  calc Fintype.card (RscLeadRoot τ.toShape) ≤ Fintype.card Bool := by
        refine Fintype.card_le_of_injective (fun p => p.val.1) ?_
        intro p q h
        obtain ⟨⟨a, t⟩, hp⟩ := p
        obtain ⟨⟨a', t'⟩, hq⟩ := q
        simp only at h
        subst h
        refine Subtype.ext (Prod.ext rfl ?_)
        by_contra hne
        simp only at hne hp hq
        have key : ∀ c : Fin τ.toShape.circles, ∑ s, τ.toShape.index s c = 1 →
            τ.toShape.index t c ≠ 0 → τ.toShape.index t' c ≠ 0 → t ≠ t' → False := by
          intro c hc h1 h2 h3
          have := Finset.add_le_sum (f := fun s => τ.toShape.index s c)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ t) (Finset.mem_univ t') h3
          omega
        cases a
        · exact key _ hcr hp hq hne
        · exact key _ hcl hp hq hne
    _ = 2 := Fintype.card_bool

end EllipsoidFitting.Graph.InitialSourceDerivative
