import roadmap.critical_remainder_first_centering

/-!
# Orientation of the copies in a minimum-deficit survivor at the first collision level

In every surviving sector at collision level one, the two trees of a copy share a vertex
other than their glue circle: a backtracking copy shares all of its rows, and a nonfresh copy
shares a row or a circle pair different from the glue pair. A vertex shared with the later
block prevents the earlier block from being a last step, and a vertex shared with the earlier
block prevents the later block from being a first step. At the minimum deficit each copy has
exactly one middle block, so every copy is either an opener, a first step followed by a middle
step, or a closer, a middle step followed by a last step.

At the minimum deficit the trace-boundary baseline is saturated, so every block carries exactly
its forced middle weight (`saturated_block_weight`): an interior first step has only its
incoming boundary circle as a middle vertex, an interior last step only its outgoing one, and a
middle step has weight two and is never the first or last block. Consequently every positive
incidence recurs in exactly one other block (`saturated_coordinate_exactly_two`): at the middle
one of three active blocks both endpoints would be middle, a weight of three.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof CorePhysical
  ActualMixedCollision HorizontalJoin HorizontalChainMoments

open private localRow mapRow mapRow_block from graph.polynomial.horizontal.chain
open private circleMap_block from graph.polynomial.horizontal.chain

section Abstract
variable {k : ℕ} {τ : Fin k → BipartiteShape}

private theorem square_not_last (p : TraceOverlapPattern τ) {lo hi : Fin k} (hlt : lo < hi)
    (u v : SquareOccurrence τ) (hu : u.1 = lo) (hv : v.1 = hi) (h : p.square.r u v) :
    ¬LastBlockStep p lo := by
  rintro ⟨hL, -⟩
  obtain ⟨i, a⟩ := u
  change i = lo at hu
  subst hu
  have hl := hL a
  have hle := le_lastAppearance p.square Sigma.fst v
  rw [← Quotient.sound h] at hle
  change lastAppearance p.square Sigma.fst (Quotient.mk p.square ⟨i, a⟩) = i at hl
  rw [hl, hv] at hle
  exact absurd hlt (not_lt.mpr hle)

private theorem square_not_first (p : TraceOverlapPattern τ) {lo hi : Fin k} (hlt : lo < hi)
    (u v : SquareOccurrence τ) (hu : u.1 = lo) (hv : v.1 = hi) (h : p.square.r u v) :
    ¬FirstBlockStep p hi := by
  rintro ⟨hF, -⟩
  obtain ⟨j, b⟩ := v
  change j = hi at hv
  subst hv
  have hf := hF b
  have hle := firstAppearance_le p.square Sigma.fst u
  rw [Quotient.sound h] at hle
  change firstAppearance p.square Sigma.fst (Quotient.mk p.square ⟨j, b⟩) = j at hf
  rw [hf, hu] at hle
  exact absurd hlt (not_lt.mpr hle)

private theorem circle_not_last (p : TraceOverlapPattern τ) {lo hi : Fin k} (hlt : lo < hi)
    (u v : CircleOccurrence τ) (hu : u.1 = lo) (hu' : u.2 ≠ (τ u.1).right) (hv : v.1 = hi)
    (h : p.circle.r u v) : ¬LastBlockStep p lo := by
  rintro ⟨-, hL⟩
  obtain ⟨i, a⟩ := u
  change i = lo at hu
  subst hu
  have hl := hL a hu'
  have hle := le_lastAppearance p.circle Sigma.fst v
  rw [← Quotient.sound h] at hle
  change lastAppearance p.circle Sigma.fst (Quotient.mk p.circle ⟨i, a⟩) = i at hl
  rw [hl, hv] at hle
  exact absurd hlt (not_lt.mpr hle)

private theorem circle_not_first (p : TraceOverlapPattern τ) {lo hi : Fin k} (hlt : lo < hi)
    (u v : CircleOccurrence τ) (hu : u.1 = lo) (hv : v.1 = hi) (hv' : v.2 ≠ (τ v.1).left)
    (h : p.circle.r u v) : ¬FirstBlockStep p hi := by
  rintro ⟨-, hF⟩
  obtain ⟨j, b⟩ := v
  change j = hi at hv
  subst hv
  have hf := hF b hv'
  have hle := firstAppearance_le p.circle Sigma.fst u
  rw [Quotient.sound h] at hle
  change firstAppearance p.circle Sigma.fst (Quotient.mk p.circle ⟨j, b⟩) = j at hf
  rw [hf, hu] at hle
  exact absurd hlt (not_lt.mpr hle)

/-- A row shared by two blocks, in either order. -/
theorem cross_square_steps (p : TraceOverlapPattern τ) {lo hi : Fin k} (hlt : lo < hi)
    (u v : SquareOccurrence τ) (huv : (u.1 = lo ∧ v.1 = hi) ∨ (u.1 = hi ∧ v.1 = lo))
    (h : p.square.r u v) : ¬LastBlockStep p lo ∧ ¬FirstBlockStep p hi := by
  rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨square_not_last p hlt u v hu hv h, square_not_first p hlt u v hu hv h⟩
  · have h' := p.square.symm h
    exact ⟨square_not_last p hlt v u hv hu h', square_not_first p hlt v u hv hu h'⟩

private theorem ne_snd_of_ne {i : Fin k} (a b : Fin (τ i).circles)
    (h : (⟨i, a⟩ : CircleOccurrence τ) ≠ ⟨i, b⟩) (c : Fin (τ i).circles) : a ≠ c ∨ b ≠ c := by
  by_contra hh
  simp only [not_or, not_not] at hh
  exact h (by rw [hh.1, hh.2])

/-- Two distinct related circle pairs between the same two blocks. One of the two occurrences
in each block differs from its boundary circle facing the other block. -/
private theorem cross_circle_steps_of_order (p : TraceOverlapPattern τ) {lo hi : Fin k}
    (hlt : lo < hi) (x x' y y' : CircleOccurrence τ) (hx : x.1 = lo) (hx' : x'.1 = lo)
    (hy : y.1 = hi) (hy' : y'.1 = hi) (hxx : x ≠ x') (hyy : y ≠ y')
    (h : p.circle.r x y) (h' : p.circle.r x' y') :
    ¬LastBlockStep p lo ∧ ¬FirstBlockStep p hi := by
  constructor
  · obtain ⟨i, a⟩ := x
    obtain ⟨i', a'⟩ := x'
    change i = lo at hx
    change i' = lo at hx'
    subst hx'
    subst hx
    rcases ne_snd_of_ne a a' hxx (τ i).right with ha | ha
    · exact circle_not_last p hlt ⟨i, a⟩ y rfl ha hy h
    · exact circle_not_last p hlt ⟨i, a'⟩ y' rfl ha hy' h'
  · obtain ⟨j, b⟩ := y
    obtain ⟨j', b'⟩ := y'
    change j = hi at hy
    change j' = hi at hy'
    subst hy'
    subst hy
    rcases ne_snd_of_ne b b' hyy (τ j).left with hb | hb
    · exact circle_not_first p hlt x ⟨j, b⟩ hx rfl hb h
    · exact circle_not_first p hlt x' ⟨j, b'⟩ hx' rfl hb h'

theorem cross_circle_steps (p : TraceOverlapPattern τ) {lo hi : Fin k} (hlt : lo < hi)
    (x x' y y' : CircleOccurrence τ) (hxy : (x.1 = lo ∧ x'.1 = lo ∧ y.1 = hi ∧ y'.1 = hi) ∨
      (x.1 = hi ∧ x'.1 = hi ∧ y.1 = lo ∧ y'.1 = lo)) (hxx : x ≠ x') (hyy : y ≠ y')
    (h : p.circle.r x y) (h' : p.circle.r x' y') :
    ¬LastBlockStep p lo ∧ ¬FirstBlockStep p hi := by
  rcases hxy with ⟨hx, hx', hy, hy'⟩ | ⟨hx, hx', hy, hy'⟩
  · exact cross_circle_steps_of_order p hlt x x' y y' hx hx' hy hy' hxx hyy h h'
  · exact cross_circle_steps_of_order p hlt y y' x x' hy hy' hx hx' hyy hxx
      (p.circle.symm h) (p.circle.symm h')

end Abstract

private theorem circle_same_block {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    (u v : CircleOccurrence τ) (hb : u.1 = v.1) (h : p.circle.r u v) : u = v := by
  obtain ⟨i, a⟩ := u
  obtain ⟨j, b⟩ := v
  change i = j at hb
  subst hb
  exact congrArg (Sigma.mk i) (p.circle_injective i a b h)

/-- The two native blocks of a level-one copy occupy its two trace blocks, in either order. -/
private theorem native_blocks {q : ℕ} (flip : Fin (2*q) → Bool) (i : Fin (2*q)) (a b : Fin (0+2))
    (ha : a = 0) (hb : b = 1) :
    let lo : Fin (2*q*(0+2)) := finProdFinEquiv (i, (0 : Fin (0+2)))
    let hi : Fin (2*q*(0+2)) := finProdFinEquiv (i, (1 : Fin (0+2)))
    (finProdFinEquiv (i, if flip i then a.rev else a) = lo ∧
      finProdFinEquiv (i, if flip i then b.rev else b) = hi) ∨
    (finProdFinEquiv (i, if flip i then a.rev else a) = hi ∧
      finProdFinEquiv (i, if flip i then b.rev else b) = lo) := by
  subst ha hb
  cases flip i
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- In every recovered level-one sector the earlier block of a copy is not a last step and the
later block is not a first step. -/
theorem first_copy_cross_steps {q : ℕ} {ts : Fin (2*q*(0+2)) → DerivationTree}
    {centered flip : Fin (2*q) → Bool} {p : TraceOverlapPattern (Shapes ts)}
    (h : recoveredPatternSector ts centered flip p) (i : Fin (2*q)) :
    ¬LastBlockStep p (finProdFinEquiv (i, (0 : Fin (0+2)))) ∧
      ¬FirstBlockStep p (finProdFinEquiv (i, (1 : Fin (0+2)))) := by
  have hlt : finProdFinEquiv (i, (0 : Fin (0+2))) < finProdFinEquiv (i, (1 : Fin (0+2))) := by
    change 0 + 2 * i.val < 1 + 2 * i.val
    omega
  have hsec := h i
  have hglue := hsec.1.2
  have hrows (a : localRow ts flip i) (b : localRow ts flip i) (ha : a.1 = 0) (hb : b.1 = 1)
      (hab : p.square.r (mapRow ts flip i a) (mapRow ts flip i b)) :
      ¬LastBlockStep p (finProdFinEquiv (i, (0 : Fin (0+2)))) ∧
        ¬FirstBlockStep p (finProdFinEquiv (i, (1 : Fin (0+2)))) := by
    apply cross_square_steps p hlt _ _ _ hab
    rw [mapRow_block, mapRow_block]
    exact native_blocks flip i a.1 b.1 ha hb
  by_cases hc : centered i
  · have hback := hsec.2
    simp only [hc, ite_true] at hback
    obtain ⟨e, he, _⟩ := hback
    have hpos : 0 < (horizontalSourceShape ts flip i).toShape.squares := by
      simp only [FramedShape.toShape_squares, Cactus.encode_squares]
      exact DerivationTree.cost_pos _
    let a : Fin (horizontalSourceShape ts flip i).toShape.squares := ⟨0, hpos⟩
    exact hrows ⟨0, a⟩ ⟨1, e.square a⟩ rfl rfl (he a)
  · have hnon := hsec.2
    simp only [hc, Bool.false_eq_true, ite_false] at hnon
    rcases hnon.1 with ⟨j, a, b, hab⟩ | ⟨j, a, b, hab, hne⟩
    · have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
      subst hj
      exact hrows ⟨0, a⟩ ⟨(0 : Fin (0+1)).succ, b⟩ rfl rfl hab
    · have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
      subst hj
      simp only [ne_eq, not_true_eq_false, false_or] at hne
      let E := horizontalCopyCircleEquiv ts flip
      let x := E ⟨i, ⟨0, a⟩⟩
      let y := E ⟨i, ⟨(0 : Fin (0+1)).succ, b⟩⟩
      let x0 := E ⟨i, ⟨0, (horizontalSourceShape ts flip i).toShape.right⟩⟩
      let y0 := E ⟨i, ⟨(0 : Fin (0+1)).succ, (horizontalTailShapes ts flip i 0).toShape.left⟩⟩
      have hxy : p.circle.r x y := hab
      have hxy0 : p.circle.r x0 y0 := hglue
      have hbx : x.1 = x0.1 := (circleMap_block ts flip i ⟨0, a⟩).trans
        (circleMap_block ts flip i ⟨0, (horizontalSourceShape ts flip i).toShape.right⟩).symm
      have hby : y.1 = y0.1 := (circleMap_block ts flip i ⟨(0 : Fin (0+1)).succ, b⟩).trans
        (circleMap_block ts flip i
          ⟨(0 : Fin (0+1)).succ, (horizontalTailShapes ts flip i 0).toShape.left⟩).symm
      have hinj {u v : HorizontalCopyCircle ts flip i} (huv : E ⟨i, u⟩ = E ⟨i, v⟩) : u = v :=
        eq_of_heq (Sigma.mk.inj (E.injective huv)).2
      have hxx : x ≠ x0 := by
        intro hx
        have hyy : y = y0 := circle_same_block p y y0 hby
          (p.circle.trans (p.circle.symm (hx ▸ hxy)) hxy0)
        have hu := hinj hx
        have hv := hinj hyy
        rcases hne with ha | hb
        · exact ha (eq_of_heq (Sigma.mk.inj hu).2)
        · exact hb (eq_of_heq (Sigma.mk.inj hv).2)
      have hyy : y ≠ y0 := by
        intro hy
        have hxx' : x = x0 := circle_same_block p x x0 hbx
          (p.circle.trans hxy (p.circle.symm (hy ▸ hxy0)))
        exact hxx hxx'
      apply cross_circle_steps p hlt x x0 y y0 _ hxx hyy hxy hxy0
      have hnb := native_blocks flip i 0 1 rfl rfl
      have hxb : x.1 = finProdFinEquiv (i, if flip i then (0 : Fin (0+2)).rev else 0) :=
        circleMap_block ts flip i _
      have hyb : y.1 = finProdFinEquiv (i, if flip i then (1 : Fin (0+2)).rev else 1) :=
        circleMap_block ts flip i _
      rcases hnb with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact Or.inl ⟨hxb.trans h0, hbx ▸ hxb.trans h0, hyb.trans h1, hby ▸ hyb.trans h1⟩
      · exact Or.inr ⟨hxb.trans h0, hbx ▸ hxb.trans h0, hyb.trans h1, hby ▸ hyb.trans h1⟩

/-- Every copy of a minimum-deficit survivor at the first collision level is an opener,
a first step followed by a middle step, or a closer, a middle step followed by a last step. -/
theorem first_minimum_copy_orientation {q d m : ℕ} (hd : 0 < d) {f : DerivationTree →₀ ℝ}
    (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(0+2)))
    (hterm : signedCollisionTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = (q : ℤ))
    (i : Fin (2*q)) :
    (FirstBlockStep X.pattern (finProdFinEquiv (i, (0 : Fin (0+2)))) ∧
        MiddleBlockStep X.pattern (finProdFinEquiv (i, (1 : Fin (0+2))))) ∨
      (MiddleBlockStep X.pattern (finProdFinEquiv (i, (0 : Fin (0+2)))) ∧
        LastBlockStep X.pattern (finProdFinEquiv (i, (1 : Fin (0+2))))) := by
  obtain ⟨_, _, huniq, _⟩ := minimum_survivor_geometry hd C X hterm hz
  have hsector : recoveredPatternSector X.trees C (alternatingFlip q) X.pattern := by
    dsimp only [signedCollisionTerm] at hterm
    split_ifs at hterm with hs
    · exact hs.1
    · exact (hterm rfl).elim
  obtain ⟨hnl, hnf⟩ := first_copy_cross_steps hsector i
  let lo : Fin (2*q*(0+2)) := finProdFinEquiv (i, (0 : Fin (0+2)))
  let hi : Fin (2*q*(0+2)) := finProdFinEquiv (i, (1 : Fin (0+2)))
  have hlo : referenceRectangularCopy q 0 lo = i := by
    simp [lo, referenceRectangularCopy]
  have hhi : referenceRectangularCopy q 0 hi = i := by
    simp [hi, referenceRectangularCopy]
  have hne : lo ≠ hi := by
    intro he
    have := congrArg Fin.val he
    change 0 + 2 * i.val = 1 + 2 * i.val at this
    omega
  obtain ⟨t, ⟨ht, hmid⟩, hu⟩ := huniq i
  have hcopy : t = lo ∨ t = hi := by
    obtain ⟨⟨i', j⟩, rfl⟩ := finProdFinEquiv.surjective t
    have hi' : i' = i := by simpa [referenceRectangularCopy] using ht
    subst hi'
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hcopy with rfl | rfl
  · right
    refine ⟨hmid, ?_⟩
    have hnm : ¬MiddleBlockStep X.pattern hi := fun h => hne (hu hi ⟨hhi, h⟩).symm
    rcases blockStep_trichotomy X.pattern hi with hF | hL | hM
    · exact (hnf hF).elim
    · exact hL
    · exact (hnm hM).elim
  · left
    refine ⟨?_, hmid⟩
    have hnm : ¬MiddleBlockStep X.pattern lo := fun h => hne (hu lo ⟨hlo, h⟩)
    rcases blockStep_trichotomy X.pattern lo with hF | hL | hM
    · exact hF
    · exact (hnl hL).elim
    · exact (hnm hM).elim


/-! ## Saturated block weights

At equality in the trace-boundary baseline every block carries exactly its forced middle weight.
An interior first step has only its incoming boundary circle as a middle vertex, an interior
last step only its outgoing boundary circle, and a middle step has weight exactly two and is
neither the first nor the last block. -/

open private F_incoming_middle R_outgoing_middle from graph.dimension_deficit

private theorem boundary_index_sum {k : ℕ} (hk : 0 < k) :
    (∑ i : Fin k, (if i.val = 0 then 1 else 0 : ℕ)) = 1 ∧
      (∑ i : Fin k, (if i.val + 1 = k then 1 else 0 : ℕ)) = 1 := by
  classical
  simp only [Finset.sum_boole, Nat.cast_id]
  constructor
  · have he : (Finset.univ.filter fun i : Fin k => i.val = 0) = {⟨0, hk⟩} := by
      ext i; simp [Fin.ext_iff]
    rw [he, Finset.card_singleton]
  · have he : (Finset.univ.filter fun i : Fin k => i.val + 1 = k) = {⟨k - 1, by omega⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    rw [he, Finset.card_singleton]

/-- The local contribution to the trace boundary budget, before summing over blocks. -/
theorem block_baseline_le_weight {k d : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun j => (Cactus.encode (ts j)).toShape)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) :
    1 + (if MiddleBlockStep p i then 1 else 0) ≤
      2 * (middleSquares p i).card + (middleCircles p i).card + (if i.val = 0 then 1 else 0) +
        (if i.val + 1 = k then 1 else 0) := by
  classical
  by_cases hS : MiddleBlockStep p i
  · have hsep := encoded_S_step_weighted_middle_separator ts d p h i hS
    simp only [hS, ite_true]
    omega
  · simp only [hS, ite_false, add_zero]
    by_cases hzero : i.val = 0
    · simp only [hzero, ite_true]; omega
    · by_cases hlast : i.val + 1 = k
      · simp only [hlast, ite_true]; omega
      · have hi : 0 < i.val := by omega
        have hi' : i.val + 1 < k := by have := i.isLt; omega
        simp only [hzero, hlast, ite_false, add_zero]
        rcases blockStep_trichotomy p i with hF | hR | hM
        · have hm := F_incoming_middle ts d p h i hi hF
          have hc : 0 < (middleCircles p i).card := Finset.card_pos.mpr
            ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
          omega
        · have hm := R_outgoing_middle ts d p h i hi' hR
          have hc : 0 < (middleCircles p i).card := Finset.card_pos.mpr
            ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
          omega
        · exact (hS hM).elim

/-- Exact weighted middle count of every block when the baseline is saturated. -/
theorem saturated_block_weight {k d : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (fun j => (Cactus.encode (ts j)).toShape)) (h : overlapMoment d p ≠ 0)
    (hk : 0 < k) (hsat : k + middleStepCount p = weightedMiddleTotal p + 2) (i : Fin k) :
    2 * (middleSquares p i).card + (middleCircles p i).card + (if i.val = 0 then 1 else 0) +
      (if i.val + 1 = k then 1 else 0) = 1 + (if MiddleBlockStep p i then 1 else 0) := by
  classical
  let L : Fin k → ℕ := fun i => 2 * (middleSquares p i).card + (middleCircles p i).card +
    (if i.val = 0 then 1 else 0) + (if i.val + 1 = k then 1 else 0)
  let U : Fin k → ℕ := fun i => 1 + (if MiddleBlockStep p i then 1 else 0)
  have hpoint (i : Fin k) : U i ≤ L i := block_baseline_le_weight ts p h i
  have hU : (∑ i, U i) = k + middleStepCount p := by
    simp only [U, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id, middleStepCount]
  have hL : (∑ i, L i) = weightedMiddleTotal p + 2 := by
    obtain ⟨h0, h1⟩ := boundary_index_sum hk
    simp only [L, Finset.sum_add_distrib, h0, h1, weightedMiddleTotal]
  have heq := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ Finset.univ) => hpoint i)).mp
    (hU.trans (hsat.trans hL.symm)) i (Finset.mem_univ _)
  exact heq.symm

/-- The saturation holds for every minimum-deficit survivor at the first collision level. -/
theorem first_minimum_saturated {q d m : ℕ} (hd : 0 < d) {f : DerivationTree →₀ ℝ}
    (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(0+2)))
    (hterm : signedCollisionTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = (q : ℤ)) :
    2*q*(0+2) + middleStepCount X.pattern = weightedMiddleTotal X.pattern + 2 := by
  have hs := (minimum_survivor_geometry hd C X hterm hz).2.1
  have hp := overlapMoment_ne_zero_of_witness X.trees hd X.pattern X.witness
  have hw := weightedMiddleTotal_eq_deficit X.trees d X.pattern hp
  rw [hz] at hw
  push_cast at hw
  omega

private theorem middle_of_three {ι : Type*} [Fintype ι] {k : ℕ} {r : Setoid ι} {block : ι → Fin k} {a a1 a3 : ι}
    (h1 : r.r a1 a) (h3 : r.r a a3) (h12 : block a1 < block a) (h23 : block a < block a3) :
    firstAppearance r block (Quotient.mk r a) < block a ∧
      block a < lastAppearance r block (Quotient.mk r a) := by
  constructor
  · have hf := firstAppearance_le r block a1
    rw [Quotient.sound h1] at hf
    exact lt_of_le_of_lt hf h12
  · have hl := le_lastAppearance r block a3
    rw [← Quotient.sound h3] at hl
    exact lt_of_lt_of_le h23 hl

section Saturated
variable {k d : ℕ} (ts : Fin k → DerivationTree)
  (p : TraceOverlapPattern (fun j => (Cactus.encode (ts j)).toShape)) (h : overlapMoment d p ≠ 0)
  (hk : 0 < k) (hsat : k + middleStepCount p = weightedMiddleTotal p + 2)
include h hk hsat

/-- An interior first step has its incoming boundary circle as its only middle vertex. -/
theorem saturated_first_step {i : Fin k} (hi : 0 < i.val) (hi' : i.val + 1 < k)
    (hF : FirstBlockStep p i) :
    middleSquares p i = ∅ ∧ middleCircles p i = {(Cactus.encode (ts i)).toShape.left} := by
  have hw := saturated_block_weight ts p h hk hsat i
  have hM : ¬MiddleBlockStep p i := fun hM => hM.1 hF
  simp only [hM, ite_false, show i.val ≠ 0 by omega, show i.val + 1 ≠ k by omega] at hw
  have hm := F_incoming_middle ts d p h i hi hF
  have hmem : (Cactus.encode (ts i)).toShape.left ∈ middleCircles p i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
  have hc : (middleCircles p i).card = 1 := by
    have := Finset.card_pos.mpr ⟨_, hmem⟩; omega
  refine ⟨Finset.card_eq_zero.mp (by omega), ?_⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
  rw [ha] at hmem ⊢
  rw [Finset.mem_singleton.mp hmem]

/-- An interior last step has its outgoing boundary circle as its only middle vertex. -/
theorem saturated_last_step {i : Fin k} (hi : 0 < i.val) (hi' : i.val + 1 < k)
    (hL : LastBlockStep p i) :
    middleSquares p i = ∅ ∧ middleCircles p i = {(Cactus.encode (ts i)).toShape.right} := by
  have hw := saturated_block_weight ts p h hk hsat i
  have hM : ¬MiddleBlockStep p i := fun hM => hM.2 hL
  simp only [hM, ite_false, show i.val ≠ 0 by omega, show i.val + 1 ≠ k by omega] at hw
  have hm := R_outgoing_middle ts d p h i hi' hL
  have hmem : (Cactus.encode (ts i)).toShape.right ∈ middleCircles p i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
  have hc : (middleCircles p i).card = 1 := by
    have := Finset.card_pos.mpr ⟨_, hmem⟩; omega
  refine ⟨Finset.card_eq_zero.mp (by omega), ?_⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
  rw [ha] at hmem ⊢
  rw [Finset.mem_singleton.mp hmem]

/-- A middle step has weight exactly two and is neither the first nor the last block. -/
theorem saturated_middle_step {i : Fin k} (hM : MiddleBlockStep p i) :
    2 * (middleSquares p i).card + (middleCircles p i).card = 2 ∧ 0 < i.val ∧ i.val + 1 < k := by
  have hw := saturated_block_weight ts p h hk hsat i
  have hsep := encoded_S_step_weighted_middle_separator ts d p h i hM
  simp only [hM, ite_true] at hw
  have hlt := i.isLt
  by_cases h0 : i.val = 0 <;> by_cases h1 : i.val + 1 = k <;> simp only [h0, h1, ite_true, ite_false] at hw <;>
    omega

omit h hk hsat in
/-- A block strictly between two other appearances of the same positive coordinate
pays for a middle row and a middle column. -/
theorem active_three_block_weight (s : Quotient p.square) (c : Quotient p.circle)
    {j1 j2 j3 : Fin k} (h12 : j1 < j2) (h23 : j2 < j3) (ha1 : ActiveCoordinateAt p s c j1)
    (ha2 : ActiveCoordinateAt p s c j2) (ha3 : ActiveCoordinateAt p s c j3) :
    3 ≤ 2 * (middleSquares p j2).card + (middleCircles p j2).card := by
  obtain ⟨b1, e1, -, hs1, hc1⟩ := ha1
  obtain ⟨b, e, -, hs, hc⟩ := ha2
  obtain ⟨b3, e3, -, hs3, hc3⟩ := ha3
  have hsq : BlockMiddleSquare p j2 b :=
    middle_of_three (block := Sigma.fst) (Quotient.exact (hs1.trans hs.symm))
      (Quotient.exact (hs.trans hs3.symm)) h12 h23
  have hci : BlockMiddleCircle p j2 e :=
    middle_of_three (block := Sigma.fst) (Quotient.exact (hc1.trans hc.symm))
      (Quotient.exact (hc.trans hc3.symm)) h12 h23
  have hs' : 0 < (middleSquares p j2).card :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsq⟩⟩
  have hc' : 0 < (middleCircles p j2).card :=
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩⟩
  omega

/-- An overlap coordinate is active in at most two blocks: at the middle one of three active
blocks both its row and its column would be middle, a weight of three. -/
theorem saturated_coordinate_not_three (s : Quotient p.square) (c : Quotient p.circle)
    {j1 j2 j3 : Fin k} (h12 : j1 < j2) (h23 : j2 < j3) (ha1 : ActiveCoordinateAt p s c j1)
    (ha2 : ActiveCoordinateAt p s c j2) (ha3 : ActiveCoordinateAt p s c j3) : False := by
  have hthree := active_three_block_weight ts p s c h12 h23 ha1 ha2 ha3
  have hw := saturated_block_weight ts p h hk hsat j2
  split_ifs at hw <;> omega

/-- Three distinct active blocks are impossible, in any order. -/
theorem saturated_coordinate_not_three' (s : Quotient p.square) (c : Quotient p.circle)
    {j1 j2 j3 : Fin k} (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3)
    (ha1 : ActiveCoordinateAt p s c j1) (ha2 : ActiveCoordinateAt p s c j2)
    (ha3 : ActiveCoordinateAt p s c j3) : False := by
  have key : ∀ {a b c' : Fin k}, a < b → b < c' → ActiveCoordinateAt p s c a →
      ActiveCoordinateAt p s c b → ActiveCoordinateAt p s c c' → False :=
    fun hab hbc h1 h2 h3 => saturated_coordinate_not_three ts p h hk hsat s c hab hbc h1 h2 h3
  have v12 : j1.val ≠ j2.val := fun h => h12 (Fin.ext h)
  have v13 : j1.val ≠ j3.val := fun h => h13 (Fin.ext h)
  have v23 : j2.val ≠ j3.val := fun h => h23 (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne v12 with h12 | h12 <;> rcases Nat.lt_or_gt_of_ne v13 with h13 | h13 <;>
    rcases Nat.lt_or_gt_of_ne v23 with h23 | h23
  all_goals first
    | exact key (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) ha1 ha2 ha3
    | exact key (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) ha1 ha3 ha2
    | exact key (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) ha2 ha1 ha3
    | exact key (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) ha2 ha3 ha1
    | exact key (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) ha3 ha1 ha2
    | exact key (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) ha3 ha2 ha1

/-- Every positive incidence of a saturated encoded overlap recurs in exactly one other block.
Paper: exactly-twice lemma for minimum-deficit survivors. -/
theorem saturated_coordinate_exactly_two (i : Fin k)
    (b : Fin (Cactus.encode (ts i)).toShape.squares)
    (e : Fin (Cactus.encode (ts i)).toShape.circles)
    (hpos : 0 < (Cactus.encode (ts i)).toShape.index b e) :
    ∃! j, j ≠ i ∧ ActiveCoordinateAt p (Quotient.mk p.square ⟨i, b⟩)
      (Quotient.mk p.circle ⟨i, e⟩) j := by
  obtain ⟨j, hji, hj⟩ := active_coordinate_repeats d p
    (fun t => Cactus.encode_index_le_two (ts t)) h i b e hpos
  refine ⟨j, ⟨hji, hj⟩, ?_⟩
  rintro j' ⟨hj'i, hj'⟩
  by_contra hne
  exact saturated_coordinate_not_three' ts p h hk hsat _ _ hne hj'i hji hj' hj
    ⟨b, e, hpos, rfl, rfl⟩

end Saturated

end EllipsoidFitting.Roadmap.ShortCollision
