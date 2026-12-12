import roadmap.critical_first_copy_orientation
import graph.first.reuse

/-!
# A block whose coordinates recur only in one other block is that block reversed

Let block `i` of a nonzero encoded trace overlap have every positive coordinate recurring only
in block `j`, and let one boundary circle of `i` be identified with the opposite boundary
circle of `j`. Then the class identity is an isomorphism from the transpose of `i` onto `j`.
Every vertex of `i` lies in `j`, Hermite orthogonality forces equal indices, and degree four
at every row together with one boundary in the image makes the embedding onto
(`BoundaryReuse.rowClosed_surjective_of_boundary_image`).

Consequently, in every nonzero signed collision term at the first level, neither block of a
copy has all its positive coordinates recurring inside the copy (`survivor_block_exports`):
an uncentered copy would backtrack, and a centered copy would be Wick-isolated. This is the
local half of the copy pairing behind the balanced-word lemma.

The file has three parts:

- the reversal itself (`confined_block_reversed`);
- `Transport`: a reversal of the two trace blocks of a copy is a backtracking in the copy's
  native source and tail coordinates, for either orientation
  (`headRelationBacktracks_of_reversal`);
- `Survivors`: the survivor statement (`survivor_block_exports`);
- `Circular order`: a periodic sequence of naturals cannot have every term strictly between its
  neighbours (`periodic_not_all_between`), the combinatorial step in the copy-pairing argument.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof

private theorem column_sum (t : DerivationTree) (c : Fin (Cactus.encode t).toShape.circles) :
    (∑ s : Fin (Cactus.encode t).toShape.squares, (Cactus.encode t).toShape.index s c) =
      if c.val < 2 then 1 else 2 := by
  have hc : c.val < (Cactus.encode t).interior + 2 := c.isLt
  have hcol := Cactus.encode_regularColumns t c.val
  simp [FramedShape.column, FramedShape.value, hc] at hcol
  simp [FramedShape.toShape]
  convert hcol using 1; congr!

private theorem boundary_cases {t : DerivationTree} (c : Fin (Cactus.encode t).toShape.circles)
    (hc : c.val < 2) :
    c = (Cactus.encode t).toShape.left ∨ c = (Cactus.encode t).toShape.right := by
  have hv : c.val = 0 ∨ c.val = 1 := by omega
  exact hv.imp (fun hv => Fin.ext hv) (fun hv => Fin.ext hv)

private theorem left_ne_right (t : DerivationTree) :
    (Cactus.encode t).toShape.left ≠ (Cactus.encode t).toShape.right := by
  intro h
  have hv := congrArg Fin.val h
  change 0 = 1 at hv
  omega

/-- If all incidences of one block embed in the partner's corresponding
coordinates with at least their original multiplicities, a common opposite
boundary forces reversal. All other blocks may have overlaps. -/
theorem block_reversed_of_incidence_embedding {k : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape)) (i j : Fin k)
    (hmatch : ∀ b c, 0 < (Cactus.encode (ts i)).toShape.index b c →
      ∃ b' c', (Cactus.encode (ts i)).toShape.index b c ≤ (Cactus.encode (ts j)).toShape.index b' c' ∧
        Quotient.mk p.square ⟨j,b'⟩ = Quotient.mk p.square ⟨i,b⟩ ∧
        Quotient.mk p.circle ⟨j,c'⟩ = Quotient.mk p.circle ⟨i,c⟩)
    (hglue : p.circle.r ⟨i, (Cactus.encode (ts i)).toShape.right⟩
        ⟨j, (Cactus.encode (ts j)).toShape.left⟩ ∨
      p.circle.r ⟨i, (Cactus.encode (ts i)).toShape.left⟩
        ⟨j, (Cactus.encode (ts j)).toShape.right⟩) :
    ∃ e : BipartiteShape.Iso (Cactus.encode (ts i)).toShape.transpose
        (Cactus.encode (ts j)).toShape,
      (∀ b, p.square.r ⟨i, b⟩ ⟨j, e.square b⟩) ∧ ∀ c, p.circle.r ⟨i, c⟩ ⟨j, e.circle c⟩ := by
  classical
  set A := (Cactus.encode (ts i)).toShape
  set B := (Cactus.encode (ts j)).toShape
  have hs (b : Fin A.squares) :
      ∃ b', Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩ := by
    obtain ⟨c, hc⟩ := Cactus.encode_square_not_isolated (ts i) b
    obtain ⟨b', c', _, hb', _⟩ := hmatch b c (Nat.pos_of_ne_zero hc)
    exact ⟨b', hb'⟩
  have hc (c : Fin A.circles) :
      ∃ c', Quotient.mk p.circle ⟨j, c'⟩ = Quotient.mk p.circle ⟨i, c⟩ := by
    obtain ⟨b, hb⟩ := Cactus.encode_circle_not_isolated (ts i) c
    obtain ⟨b', c', _, _, hc'⟩ := hmatch b c (Nat.pos_of_ne_zero hb)
    exact ⟨c', hc'⟩
  let s : Fin A.squares ↪ Fin B.squares :=
    ⟨fun b => (hs b).choose, by
      intro a b hab
      apply p.square_injective i a b
      apply Quotient.exact
      exact ((hs a).choose_spec.symm.trans
        (congrArg (fun v => Quotient.mk p.square ⟨j, v⟩) hab)).trans (hs b).choose_spec⟩
  let c : Fin A.circles ↪ Fin B.circles :=
    ⟨fun a => (hc a).choose, by
      intro a b hab
      apply p.circle_injective i a b
      apply Quotient.exact
      exact ((hc a).choose_spec.symm.trans
        (congrArg (fun v => Quotient.mk p.circle ⟨j, v⟩) hab)).trans (hc b).choose_spec⟩
  have hsq (b) : Quotient.mk p.square ⟨j, s b⟩ = Quotient.mk p.square ⟨i, b⟩ :=
    (hs b).choose_spec
  have hci (a) : Quotient.mk p.circle ⟨j, c a⟩ = Quotient.mk p.circle ⟨i, a⟩ :=
    (hc a).choose_spec
  have hle (b a) : A.index b a ≤ B.index (s b) (c a) := by
    by_cases ha : A.index b a = 0
    · simp only [ha, Nat.zero_le]
    · obtain ⟨b',c',h,hs',hc'⟩ := hmatch b a (Nat.pos_of_ne_zero ha)
      have hb : b' = s b := p.square_injective j _ _ (Quotient.exact (hs'.trans (hsq b).symm))
      have hc : c' = c a := p.circle_injective j _ _ (Quotient.exact (hc'.trans (hci a).symm))
      exact hb ▸ hc ▸ h
  have hrowA (b) : (∑ a, A.index b a) = 4 := Cactus.encode_row_sum (ts i) b
  have hrowB (b) : (∑ a, B.index b a) = 4 := Cactus.encode_row_sum (ts j) b
  have hsum (b) : (∑ a, B.index (s b) (c a)) = ∑ a, B.index (s b) a := by
    have hlow := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hle b a)
    have hupp := embedding_sum_le c (fun a => B.index (s b) a)
    have := hrowA b
    have := hrowB (s b)
    omega
  have hedge (b a) : B.index (s b) (c a) = A.index b a := by
    have heq : (∑ a, A.index b a) = ∑ a, B.index (s b) (c a) := by
      rw [hsum, hrowA, hrowB]
    exact ((Finset.sum_eq_sum_iff_of_le (fun a (_ : a ∈ Finset.univ) => hle b a)).mp
      heq a (Finset.mem_univ _)).symm
  let e : BipartiteShape.Embedding A B := { square := s, circle := c, edge := hedge }
  have hrow : e.RowSurjective := by
    intro b a ha
    exact embedding_sum_saturated c (fun a => B.index (s b) a) (hsum b) a ha
  have himage (x : Fin A.circles) (y : Fin B.circles)
      (hxy : p.circle.r ⟨i, x⟩ ⟨j, y⟩) : c x = y :=
    p.circle_injective j _ _ (Quotient.exact ((hci x).trans (Quotient.sound hxy)))
  have hbd : ∃ c0, (c c0).val < 2 := by
    rcases hglue with hg | hg
    · exact ⟨A.right, by rw [himage _ _ hg]; change (0 : ℕ) < 2; decide⟩
    · exact ⟨A.left, by rw [himage _ _ hg]; change (1 : ℕ) < 2; decide⟩
  obtain ⟨c0, hc0⟩ := hbd
  obtain ⟨hsurj, hcsurj⟩ :=
    BoundaryReuse.rowClosed_surjective_of_boundary_image (t := ts i) (u := ts j) e hrow c0 hc0
  -- column sums are preserved, so boundary circles go to boundary circles
  have hcol (x : Fin A.circles) : (c x).val < 2 → x.val < 2 := by
    intro hx
    have hh : (∑ a, B.index (s a) (c x)) = ∑ b, B.index b (c x) :=
      Function.Bijective.sum_comp ⟨s.injective, hsurj⟩ (fun b => B.index b (c x))
    simp_rw [hedge] at hh
    rw [column_sum, column_sum, ite_eq_left hx] at hh
    split_ifs at hh with hh' <;> omega
  let sq : Fin A.squares ≃ Fin B.squares := Equiv.ofBijective s ⟨s.injective, hsurj⟩
  let ci : Fin A.circles ≃ Fin B.circles := Equiv.ofBijective c ⟨c.injective, hcsurj⟩
  have hother (x y : Fin A.circles) (u v : Fin B.circles) (hxy : x ≠ y) (huv : u ≠ v)
      (hxv : x.val < 2) (hyv : y.val < 2) (hu : u.val < 2) (hv : v.val < 2) (hcx : c x = u) :
      c y = v := by
    obtain ⟨z, hz⟩ := hcsurj v
    have hzb := hcol z (by rw [hz]; exact hv)
    have hzx : z ≠ x := by rintro rfl; exact huv (hcx.symm.trans hz)
    have hzy : z = y := by
      rcases boundary_cases z hzb with h1 | h1 <;>
        rcases boundary_cases x hxv with h2 | h2 <;>
        rcases boundary_cases y hyv with h3 | h3 <;>
        first
        | exact h1.trans h3.symm
        | exact (hzx (h1.trans h2.symm)).elim
        | exact (hxy (h2.trans h3.symm)).elim
    rw [← hzy, hz]
  have hAlr := left_ne_right (ts i)
  have hBlr := left_ne_right (ts j)
  have hlv (t : DerivationTree) : (Cactus.encode t).toShape.left.val < 2 := by
    change (0 : ℕ) < 2; decide
  have hrv (t : DerivationTree) : (Cactus.encode t).toShape.right.val < 2 := by
    change (1 : ℕ) < 2; decide
  have hlr : c A.right = B.left ∧ c A.left = B.right := by
    rcases hglue with hg | hg
    · have h1 := himage _ _ hg
      exact ⟨h1, hother _ _ _ _ (Ne.symm hAlr) hBlr (hrv _) (hlv _) (hlv _) (hrv _) h1⟩
    · have h1 := himage _ _ hg
      exact ⟨hother _ _ _ _ hAlr (Ne.symm hBlr) (hlv _) (hrv _) (hrv _) (hlv _) h1, h1⟩
  refine ⟨{ square := sq, circle := ci, left := hlr.1, right := hlr.2, edge := hedge }, ?_, ?_⟩
  · intro b
    exact Quotient.exact (hsq b).symm
  · intro x
    exact Quotient.exact (hci x).symm

/-- A block whose positive coordinates recur only in block `j`, glued to `j` at opposite
boundaries, is the transpose of `j` under the class identity. -/
theorem confined_block_reversed {k : ℕ} (ts : Fin k → DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun t => (Cactus.encode (ts t)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i ≠ j)
    (hconf : ∀ b c t a e, 0 < (Cactus.encode (ts i)).toShape.index b c →
      0 < (Cactus.encode (ts t)).toShape.index a e →
      Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ →
      Quotient.mk p.circle ⟨t, e⟩ = Quotient.mk p.circle ⟨i, c⟩ → t = i ∨ t = j)
    (hglue : p.circle.r ⟨i, (Cactus.encode (ts i)).toShape.right⟩
        ⟨j, (Cactus.encode (ts j)).toShape.left⟩ ∨
      p.circle.r ⟨i, (Cactus.encode (ts i)).toShape.left⟩
        ⟨j, (Cactus.encode (ts j)).toShape.right⟩) :
    ∃ e : BipartiteShape.Iso (Cactus.encode (ts i)).toShape.transpose
        (Cactus.encode (ts j)).toShape,
      (∀ b, p.square.r ⟨i, b⟩ ⟨j, e.square b⟩) ∧ ∀ c, p.circle.r ⟨i, c⟩ ⟨j, e.circle c⟩ := by
  apply block_reversed_of_incidence_embedding ts p i j _ hglue
  intro b c hbc
  obtain ⟨t,hti,b',c',hp,hs,hc⟩ := active_coordinate_repeats d p
    (fun t => Cactus.encode_index_le_two (ts t)) h i b c hbc
  rcases hconf b c t b' c' hbc hp hs hc with rfl | rfl
  · exact (hti rfl).elim
  · exact ⟨b',c',(twoBlock_positive_coordinate_index_eq d p
      (fun t => Cactus.encode_index_le_two (ts t)) h i _ hij b c b' c' hs hc
      (fun t a e ht ha he => hconf b c t a e hbc ht ha he)).le,hs,hc⟩

/-! ## Transport to the native copy sector -/

section Transport
open CorePhysical ActualMixedCollision HorizontalJoin

private def isoTranspose {τ σ : BipartiteShape} (e : BipartiteShape.Iso τ σ) :
    BipartiteShape.Iso τ.transpose σ.transpose :=
  ⟨e.square, e.circle, e.right, e.left, e.edge⟩

/-- A reversal of the two trace blocks of a copy, by the class identity, is a backtracking of
the copy in its native source and tail coordinates, whichever way the copy is oriented. -/
theorem headRelationBacktracks_of_reversal {c : ℕ} (ts : Fin (c*(0+2)) → DerivationTree)
    (σ : Fin c → FramedShape) (τ : Fin c → Fin (0+1) → FramedShape) (flip : Fin c → Bool)
    (e : ∀ i j, BipartiteShape.Iso (orientedShapes (headOriginalShapes (σ i) (τ i)) (flip i) j)
      (blockShapes ts i j))
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin c)
    (E : BipartiteShape.Iso (blockShapes ts i 0).transpose (blockShapes ts i 1))
    (hs : ∀ a, p.square.r ⟨finProdFinEquiv (i, 0), a⟩ ⟨finProdFinEquiv (i, 1), E.square a⟩)
    (hc : ∀ x, p.circle.r ⟨finProdFinEquiv (i, 0), x⟩ ⟨finProdFinEquiv (i, 1), E.circle x⟩) :
    headRelationBacktracks (σ i) (τ i)
      (fun a b => p.square.r (squareMap ts σ τ flip e i a) (squareMap ts σ τ flip e i b))
      (fun a b => p.circle.r (ActualMixedCollision.circleMap ts σ τ flip e i a)
        (ActualMixedCollision.circleMap ts σ τ flip e i b)) := by
  unfold headRelationBacktracks squareMap ActualMixedCollision.circleMap
  have key : ∀ (b : Bool) (R : ∀ j, BipartiteShape.Iso
      (orientedShapes (headOriginalShapes (σ i) (τ i)) b j) (blockShapes ts i j)),
      ∃ e' : BipartiteShape.Iso (σ i).toShape.transpose ((τ i) 0).toShape,
        (∀ a, p.square.r
          ⟨finProdFinEquiv (i, (orientedSquareEquiv (headOriginalShapes (σ i) (τ i)) b ⟨0, a⟩).1),
            (R _).square (orientedSquareEquiv (headOriginalShapes (σ i) (τ i)) b ⟨0, a⟩).2⟩
          ⟨finProdFinEquiv (i, (orientedSquareEquiv (headOriginalShapes (σ i) (τ i)) b ⟨1, e'.square a⟩).1),
            (R _).square (orientedSquareEquiv (headOriginalShapes (σ i) (τ i)) b ⟨1, e'.square a⟩).2⟩) ∧
        (∀ x, p.circle.r
          ⟨finProdFinEquiv (i, (orientedCircleEquiv (headOriginalShapes (σ i) (τ i)) b ⟨0, x⟩).1),
            (R _).circle (orientedCircleEquiv (headOriginalShapes (σ i) (τ i)) b ⟨0, x⟩).2⟩
          ⟨finProdFinEquiv (i, (orientedCircleEquiv (headOriginalShapes (σ i) (τ i)) b ⟨1, e'.circle x⟩).1),
            (R _).circle (orientedCircleEquiv (headOriginalShapes (σ i) (τ i)) b ⟨1, e'.circle x⟩).2⟩) := by
    intro b R
    cases b
    · refine ⟨(isoTranspose (R 0)).trans (E.trans (R 1).symm), ?_, ?_⟩
      · intro a
        have h := hs ((R 0).square a)
        change p.square.r ⟨finProdFinEquiv (i, 0), (R 0).square a⟩
          ⟨finProdFinEquiv (i, 1), (R 1).square ((R 1).square.symm (E.square ((R 0).square a)))⟩
        simpa only [Equiv.apply_symm_apply] using h
      · intro x
        have h := hc ((R 0).circle x)
        change p.circle.r ⟨finProdFinEquiv (i, 0), (R 0).circle x⟩
          ⟨finProdFinEquiv (i, 1), (R 1).circle ((R 1).circle.symm (E.circle ((R 0).circle x)))⟩
        simpa only [Equiv.apply_symm_apply] using h
    · refine ⟨(R 1).trans (E.symm.trans (isoTranspose (R 0)).symm), ?_, ?_⟩
      · intro a
        have h := p.square.symm (hs (E.square.symm ((R 1).square a)))
        change p.square.r ⟨finProdFinEquiv (i, 1), (R 1).square a⟩
          ⟨finProdFinEquiv (i, 0), (R 0).square ((R 0).square.symm
            (E.square.symm ((R 1).square a)))⟩
        exact (congrArg (fun y => p.square.r ⟨finProdFinEquiv (i, 1), (R 1).square a⟩
          ⟨finProdFinEquiv (i, 0), y⟩) ((R 0).square.apply_symm_apply _)).mpr
          ((congrArg (fun y => p.square.r ⟨finProdFinEquiv (i, 1), y⟩
            ⟨finProdFinEquiv (i, 0), E.square.symm ((R 1).square a)⟩)
            (E.square.apply_symm_apply ((R 1).square a))).mp h)
      · intro x
        have h := p.circle.symm (hc (E.circle.symm ((R 1).circle x)))
        change p.circle.r ⟨finProdFinEquiv (i, 1), (R 1).circle x⟩
          ⟨finProdFinEquiv (i, 0), (R 0).circle ((R 0).circle.symm
            (E.circle.symm ((R 1).circle x)))⟩
        exact (congrArg (fun y => p.circle.r ⟨finProdFinEquiv (i, 1), (R 1).circle x⟩
          ⟨finProdFinEquiv (i, 0), y⟩) ((R 0).circle.apply_symm_apply _)).mpr
          ((congrArg (fun y => p.circle.r ⟨finProdFinEquiv (i, 1), y⟩
            ⟨finProdFinEquiv (i, 0), E.circle.symm ((R 1).circle x)⟩)
            (E.circle.apply_symm_apply ((R 1).circle x))).mp h)
  exact key (flip i) (e i)

end Transport

/-! ## Survivors -/

section Survivors
open CorePhysical ActualMixedCollision HorizontalJoin

private theorem fpe_val {q : ℕ} (i : Fin (2*q)) (j : Fin (0+2)) :
    (finProdFinEquiv (i, j)).val = j.val + (0+2) * i.val := rfl

private theorem copy_next {q : ℕ} (i : Fin (2*q)) :
    nextIndex (finProdFinEquiv (i, (0 : Fin (0+2)))) = finProdFinEquiv (i, 1) := by
  apply Fin.ext
  change (0 + (0+2) * i.val + 1) % (2*q*(0+2)) = 1 + (0+2) * i.val
  have := i.isLt
  rw [Nat.mod_eq_of_lt (by nlinarith)]
  omega

private theorem copy_of_block {q : ℕ} (i : Fin (2*q)) (t : Fin (2*q*(0+2)))
    (ht : (finProdFinEquiv.symm t).1 = i) :
    t = finProdFinEquiv (i, 0) ∨ t = finProdFinEquiv (i, 1) := by
  obtain ⟨⟨i', j⟩, rfl⟩ := finProdFinEquiv.surjective t
  rw [Equiv.symm_apply_apply] at ht
  subst ht
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem copy_blocks_ne {q : ℕ} (i : Fin (2*q)) :
    finProdFinEquiv (i, (1 : Fin (0+2))) ≠ finProdFinEquiv (i, 0) := by
  intro h
  have := congrArg Fin.val h
  change 1 + (0+2) * i.val = 0 + (0+2) * i.val at this
  omega

private theorem headPairGroup_two (j : Fin (0+2)) : headPairGroup j = none := by
  fin_cases j <;> rfl

/-- Neither block of a copy in a nonzero signed collision term at the first level has all
its positive coordinates recurring inside the copy. -/
theorem survivor_block_exports {q d m : ℕ} (hd : 0 < d) {f : DerivationTree →₀ ℝ}
    (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(0+2)))
    (hterm : signedCollisionTerm d m C X ≠ 0) (i : Fin (2*q)) (u v : Fin (0+2)) (huv : u ≠ v) :
    ∃ b c t a e, 0 < (Shapes X.trees (finProdFinEquiv (i, u))).index b c ∧
      0 < (Shapes X.trees t).index a e ∧
      Quotient.mk X.pattern.square ⟨t, a⟩ =
        Quotient.mk X.pattern.square ⟨finProdFinEquiv (i, u), b⟩ ∧
      Quotient.mk X.pattern.circle ⟨t, e⟩ =
        Quotient.mk X.pattern.circle ⟨finProdFinEquiv (i, u), c⟩ ∧
      t ≠ finProdFinEquiv (i, u) ∧ t ≠ finProdFinEquiv (i, v) := by
  classical
  dsimp only [signedCollisionTerm] at hterm
  split_ifs at hterm with hsector
  case neg => exact (hterm rfl).elim
  obtain ⟨hsec, hdisj⟩ := hsector
  set ts := X.trees
  set p := X.pattern
  have hp : overlapMoment d p ≠ 0 := overlapMoment_ne_zero_of_witness ts hd p X.witness
  by_contra hn
  have hconf : ∀ b c t a e, 0 < (Shapes ts (finProdFinEquiv (i, u))).index b c →
      0 < (Shapes ts t).index a e →
      Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨finProdFinEquiv (i, u), b⟩ →
      Quotient.mk p.circle ⟨t, e⟩ = Quotient.mk p.circle ⟨finProdFinEquiv (i, u), c⟩ →
      t = finProdFinEquiv (i, u) ∨ t = finProdFinEquiv (i, v) := by
    intro b c t a e h1 h2 h3 h4
    by_contra ht
    simp only [not_or] at ht
    exact hn ⟨b, c, t, a, e, h1, h2, h3, h4, ht.1, ht.2⟩
  have hglue0 : p.circle.r ⟨finProdFinEquiv (i, 0), (Shapes ts (finProdFinEquiv (i, 0))).right⟩
      ⟨finProdFinEquiv (i, 1), (Shapes ts (finProdFinEquiv (i, 1))).left⟩ := by
    have h0 := p.trace_boundary (finProdFinEquiv (i, 0))
    rwa [copy_next] at h0
  -- the reversal, normalized to run from the lower block to the upper block
  have hrev : ∃ E : BipartiteShape.Iso (Shapes ts (finProdFinEquiv (i, 0))).transpose
      (Shapes ts (finProdFinEquiv (i, 1))),
      (∀ a, p.square.r ⟨finProdFinEquiv (i, 0), a⟩ ⟨finProdFinEquiv (i, 1), E.square a⟩) ∧
      (∀ x, p.circle.r ⟨finProdFinEquiv (i, 0), x⟩ ⟨finProdFinEquiv (i, 1), E.circle x⟩) := by
    fin_cases u <;> fin_cases v
    · exact (huv rfl).elim
    · exact confined_block_reversed ts d p hp _ _ (copy_blocks_ne i).symm hconf (Or.inl hglue0)
    · obtain ⟨E, hs, hc⟩ := confined_block_reversed ts d p hp _ _ (copy_blocks_ne i) hconf
        (Or.inr (p.circle.symm hglue0))
      refine ⟨(isoTranspose E).symm, fun a => ?_, fun x => ?_⟩
      · have h := p.square.symm (hs (E.square.symm a))
        exact (congrArg (fun y => p.square.r ⟨finProdFinEquiv (i, 0), y⟩
          ⟨finProdFinEquiv (i, 1), E.square.symm a⟩) (E.square.apply_symm_apply a)).mp h
      · have h := p.circle.symm (hc (E.circle.symm x))
        exact (congrArg (fun y => p.circle.r ⟨finProdFinEquiv (i, 0), y⟩
          ⟨finProdFinEquiv (i, 1), E.circle.symm x⟩) (E.circle.apply_symm_apply x)).mp h
    · exact (huv rfl).elim
  obtain ⟨E, hs, hc⟩ := hrev
  by_cases hC : C i
  · -- a centered copy would be Wick-isolated
    have hconfu : ∀ b c t a e, 0 < (Shapes ts (finProdFinEquiv (i, u))).index b c →
        0 < (Shapes ts t).index a e →
        Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨finProdFinEquiv (i, u), b⟩ →
        Quotient.mk p.circle ⟨t, e⟩ = Quotient.mk p.circle ⟨finProdFinEquiv (i, u), c⟩ →
        (finProdFinEquiv.symm t).1 = i := by
      intro b c t a e h1 h2 h3 h4
      rcases hconf b c t a e h1 h2 h3 h4 with rfl | rfl <;> simp
    have hup : (∀ b c t a e, 0 < (Shapes ts (finProdFinEquiv (i, 0))).index b c →
        0 < (Shapes ts t).index a e →
        Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨finProdFinEquiv (i, 0), b⟩ →
        Quotient.mk p.circle ⟨t, e⟩ = Quotient.mk p.circle ⟨finProdFinEquiv (i, 0), c⟩ →
        (finProdFinEquiv.symm t).1 = i) ↔
      (∀ b c t a e, 0 < (Shapes ts (finProdFinEquiv (i, 1))).index b c →
        0 < (Shapes ts t).index a e →
        Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨finProdFinEquiv (i, 1), b⟩ →
        Quotient.mk p.circle ⟨t, e⟩ = Quotient.mk p.circle ⟨finProdFinEquiv (i, 1), c⟩ →
        (finProdFinEquiv.symm t).1 = i) := by
      constructor
      · intro h0 b c t a e h1 h2 h3 h4
        apply h0 (E.square.symm b) (E.circle.symm c) t a e _ h2
        · rw [h3]; apply Quotient.sound
          have := hs (E.square.symm b); rw [E.square.apply_symm_apply] at this
          exact p.square.symm this
        · rw [h4]; apply Quotient.sound
          have := hc (E.circle.symm c); rw [E.circle.apply_symm_apply] at this
          exact p.circle.symm this
        · have := E.edge (E.square.symm b) (E.circle.symm c)
          rw [E.square.apply_symm_apply, E.circle.apply_symm_apply] at this
          change _ = (Shapes ts (finProdFinEquiv (i, 0))).index _ _ at this
          omega
      · intro h1' b c t a e h1 h2 h3 h4
        apply h1' (E.square b) (E.circle c) t a e _ h2
        · rw [h3]; exact Quotient.sound (hs b)
        · rw [h4]; exact Quotient.sound (hc c)
        · have := E.edge b c
          change _ = (Shapes ts (finProdFinEquiv (i, 0))).index _ _ at this
          omega
    have hlo : ∀ b c t a e, 0 < (Shapes ts (finProdFinEquiv (i, 0))).index b c →
        0 < (Shapes ts t).index a e →
        Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨finProdFinEquiv (i, 0), b⟩ →
        Quotient.mk p.circle ⟨t, e⟩ = Quotient.mk p.circle ⟨finProdFinEquiv (i, 0), c⟩ →
        (finProdFinEquiv.symm t).1 = i := by
      fin_cases u
      · exact hconfu
      · exact hup.mpr hconfu
    have hall : ∀ s (b : Fin (Shapes ts s).squares) (c : Fin (Shapes ts s).circles) t
        (a : Fin (Shapes ts t).squares) (e : Fin (Shapes ts t).circles),
        (finProdFinEquiv.symm s).1 = i → 0 < (Shapes ts s).index b c →
        0 < (Shapes ts t).index a e →
        Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨s, b⟩ →
        Quotient.mk p.circle ⟨t, e⟩ = Quotient.mk p.circle ⟨s, c⟩ →
        (finProdFinEquiv.symm t).1 = i := by
      intro s b c t a e hs' h1 h2 h3 h4
      rcases copy_of_block i s hs' with rfl | rfl
      · exact hlo b c t a e h1 h2 h3 h4
      · exact hup.mp hlo b c t a e h1 h2 h3 h4
    have hiso : (i, (none : Option (Fin 0))) ∈ wickIsolatedCopies
        (uniformBlockGroup (fun i => orientedGroup headPairGroup (alternatingFlip q i)))
        X.witness := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro a ha
      have hgrp (k : Fin (2*q*(0+2))) :
          uniformBlockGroup (fun i => orientedGroup headPairGroup (alternatingFlip q i)) k =
            ((finProdFinEquiv.symm k).1, none) := by
        simp only [uniformBlockGroup, orientedGroup]
        split_ifs <;> rw [headPairGroup_two]
      rw [hgrp] at ha ⊢
      have hai : (finProdFinEquiv.symm a.1.1).1 = i := congrArg Prod.fst ha
      have := hall a.1.1 a.1.2.1 a.1.2.2 (X.witness.mate a).1.1 (X.witness.mate a).1.2.1
        (X.witness.mate a).1.2.2 hai a.2.pos (X.witness.mate a).2.pos
        (X.witness.mate_square_class a) (X.witness.mate_circle_class a)
      exact Prod.ext this rfl
    have hmark : (i, (none : Option (Fin 0))) ∈ uniformBlockMarks
        (fun i => if C i then ({none} : Finset (Option (Fin 0))) else ∅) := by
      simp [uniformBlockMarks, hC]
    exact Finset.disjoint_left.mp hdisj hmark hiso
  · have hloc := (hsec i).2
    simp only [hC, Bool.false_eq_true, ite_false] at hloc
    exact hloc.2 (headRelationBacktracks_of_reversal ts _ _ (alternatingFlip q)
      (recoveredFactorIso ts (alternatingFlip q)) p i E hs hc)

end Survivors

/-! ## Circular order -/

section CircularOrder

private theorem betweenness_mono (g : ℕ → ℕ)
    (hb : ∀ k, (g k < g (k+1) ∧ g (k+1) < g (k+2)) ∨ (g (k+2) < g (k+1) ∧ g (k+1) < g k))
    (h0 : g 0 < g 1) : ∀ k, g k < g (k+1) := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    rcases hb k with h | h
    · exact h.2
    · omega

private theorem strictMono_chain (g : ℕ → ℕ) (h : ∀ k, g k < g (k+1)) :
    ∀ k, 0 < k → g 0 < g k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · exact h 0
    · exact (ih hk').trans (h k)

/-- A periodic sequence of naturals cannot have every term strictly between its two
neighbours: going around one period it would be strictly monotone. This is the circular-order
lemma behind the choice of two junctions shared by a single three-arc split. -/
theorem periodic_not_all_between (g : ℕ → ℕ) (m : ℕ) (hm : 0 < m) (hper : ∀ k, g (k + m) = g k)
    (hb : ∀ k, (g k < g (k+1) ∧ g (k+1) < g (k+2)) ∨ (g (k+2) < g (k+1) ∧ g (k+1) < g k)) :
    False := by
  have hne : g 0 ≠ g 1 := by
    have h := hb 0
    simp only [Nat.zero_add] at h
    rcases h with h | h <;> omega
  rcases Nat.lt_or_gt_of_ne hne with h01 | h10
  · have hmono := betweenness_mono g hb h01
    have := strictMono_chain g hmono m hm
    rw [show m = 0 + m by omega, hper 0] at this
    omega
  · -- reverse the order by reflecting the values below a bound
    have hmono : ∀ k, g (k+1) < g k := by
      intro k
      induction k with
      | zero => exact h10
      | succ k ih =>
        rcases hb k with h | h
        · omega
        · exact h.1
    have hchain : ∀ k, 0 < k → g k < g 0 := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk'
        · exact hmono 0
        · exact (hmono k).trans (ih hk')
    have := hchain m hm
    rw [show m = 0 + m by omega, hper 0] at this
    omega

end CircularOrder

end EllipsoidFitting.Roadmap.ShortCollision
