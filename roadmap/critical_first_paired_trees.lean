import roadmap.critical_first_copy_peeling

/-! # Row assignments between the two trees of a paired copy

When one row-disjoint minimum copy sends its slots to another, partition
each source tree's rows by which destination tree they use. A nonconstant
partition cuts exactly two columns. Both source trees cannot have nonconstant
partitions, since the two cut classes would then include the source trace seam
and that seam is a boundary in each tree. For reciprocal pairs the two cut
columns meet at a single row. The number of possible full row assignments
is at most four plus twenty-four times the two trees' total cost. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape CactusSeparatorProof
open private copy_eq_iff seam_mem from roadmap.critical_first_copy_columns
open private circlePort_two_terms_le_sum from graph.critical.repeated_circle_completion

private abbrev Pos := Fin (2*4*(0+2))
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev trees := fun i => (w i).val
private abbrev T := Shapes (trees w)
private abbrev Row (k : Pos) := Fin (T w k).squares
private abbrev Col (k : Pos) := Fin (T w k).circles
private abbrev slots := FourierSlotOccurrence (T w)
private abbrev slot (k : Pos) (s : Row w k) (c : Col w k) (l : Fin ((T w k).index s c)) :
    slots w := ⟨⟨k,s,c⟩,l⟩

variable (p : TraceOverlapPattern (T w)) (W : OverlapWickWitness p)

section Confined
/-! ## Addresses in a confined copy -/
private abbrev key (k : Pos) (c : Col w k) := Quotient.mk p.circle ⟨k,c⟩

private theorem key_injective (k : Pos) : Function.Injective (key w p k) :=
  fun _ _ h => p.circle_injective k _ _ (Quotient.exact h)

/-- The two quotient columns used by both trees of a row-disjoint minimum copy. -/
noncomputable def firstCopyJunctions (v : Fin 8) : Finset (Quotient p.circle) :=
  (Finset.univ.image (key w p (copyFirstTree v))) ∩ (Finset.univ.image (key w p (copySecondTree v)))

private theorem junction_mem (v : Fin 8) (x : Quotient p.circle) :
    x ∈ firstCopyJunctions w p v ↔ (∃ a, key w p (copyFirstTree v) a = x) ∧
      ∃ a, key w p (copySecondTree v) a = x := by simp [firstCopyJunctions]

private theorem junctions_le_two (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (v : Fin 8) (dv : FirstCopyDisjointRows p v) :
    (firstCopyJunctions w p v).card ≤ 2 := by
  obtain ⟨z,_,hz⟩ := first_minimum_disjoint_copy_columns w p hp v dv
  let seam := firstCopySeam (trees w) v
  have sub : firstCopyJunctions w p v ⊆ {key w p _ seam.1,key w p _ z.1} := by
    intro x hx
    obtain ⟨⟨a,ha⟩,b,hb⟩ := (junction_mem w p v x).mp hx
    have h : (a,b) ∈ firstCopyColumnPairs p v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.exact (ha.trans hb.symm)⟩
    rw [hz] at h
    rcases Finset.mem_insert.mp h with h | h
    · exact Finset.mem_insert.mpr (.inl (ha.symm.trans (congrArg (fun z => key w p _ z) (congrArg Prod.fst h))))
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr
        (ha.symm.trans (congrArg (fun z => key w p _ z) (congrArg Prod.fst (Finset.mem_singleton.mp h))))))

  exact (Finset.card_le_card sub).trans (Finset.card_le_two)

private noncomputable def rowMateTree (k : Pos) (s : Row w k) : Pos :=
  let c := Cactus.encode_square_not_isolated (w k).val s
  (W.mate (slot w k s c.choose ⟨0,Nat.pos_of_ne_zero c.choose_spec⟩)).1.1

/-- Bit identifying the first destination tree of each source row. -/
noncomputable def firstPairedTreeMask (v : Fin 8) (k : Pos) (s : Row w k) : Bool :=
  decide (rowMateTree w p W k s = copyFirstTree v)

private theorem rowMate_eq_on (v : Fin 8) (dv : FirstCopyDisjointRows p v) (k : Pos)
    (send : ∀ s c n, copyOf (W.mate (slot w k s c n)).1.1=v)
    (s : Row w k) (c : Col w k) (l : Fin ((T w k).index s c)) :
    rowMateTree w p W k s = (W.mate (slot w k s c l)).1.1 := by
  let h := Cactus.encode_square_not_isolated (w k).val s
  let a := slot w k s h.choose ⟨0,Nat.pos_of_ne_zero h.choose_spec⟩
  let b := slot w k s c l
  exact dv (slotSquare (trees w) (W.mate a)) (slotSquare (trees w) (W.mate b))
    (Quotient.exact ((W.mate_square_class a).trans (W.mate_square_class b).symm)) (send _ _ _) (send _ _ _)

private noncomputable abbrev Cut (v : Fin 8) (k : Pos) :=
  firstRowCut (w k).val (firstPairedTreeMask w p W v k)
private noncomputable abbrev cutClasses (v : Fin 8) (k : Pos) :=
  (Cut w p W v k).image (key w p k)

private theorem cutClasses_sub (v : Fin 8) (dv : FirstCopyDisjointRows p v) (k : Pos) (hsend : ∀ s c l, copyOf (W.mate (slot w k s c l)).1.1 = v) :
    cutClasses w p W v k ⊆ firstCopyJunctions w p v := by
  intro x hx
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨s,t,hs,ht,hne⟩ := (Finset.mem_filter.mp hc).2
  let a := slot w k s c ⟨0,hs⟩
  let b := slot w k t c ⟨0,ht⟩
  have hn : (W.mate a).1.1 ≠ (W.mate b).1.1 := by
    intro h
    apply hne
    change decide (rowMateTree w p W k s = _) = decide (rowMateTree w p W k t = _)
    rw [rowMate_eq_on w p W v dv k hsend s c ⟨0,hs⟩,rowMate_eq_on w p W v dv k hsend t c ⟨0,ht⟩]
    rw [show (W.mate (slot w k s c ⟨0,hs⟩)).1.1 = _ from h]
  have present (z : slots w) (i : Pos) (hi : z.1.1 = i) :
      ∃ u, key w p i u = key w p z.1.1 z.1.2.2 := by subst i; exact ⟨_,rfl⟩
  have hit (z : slots w) (hz : key w p z.1.1 z.1.2.2 = key w p k c) (i : Pos)
      (hi : (W.mate z).1.1 = i) : ∃ u, key w p i u = key w p k c := by
    obtain ⟨u,hu⟩ := present (W.mate z) i hi
    exact ⟨u,hu.trans ((W.mate_circle_class z).trans hz)⟩
  apply (junction_mem w p v _).mpr
  rcases (copy_eq_iff _ v).mp (hsend s c ⟨0,hs⟩) with ha | ha <;>
    rcases (copy_eq_iff _ v).mp (hsend t c ⟨0,ht⟩) with hb | hb
  · exact (hn (ha.trans hb.symm)).elim
  · exact ⟨hit a rfl _ ha,hit b rfl _ hb⟩
  · exact ⟨hit b rfl _ hb,hit a rfl _ ha⟩
  · exact (hn (ha.trans hb.symm)).elim

private theorem two_le_cut (t : DerivationTree) (B : Fin (Cactus.encode t).squares → Bool)
    (hb : ∃ s u, B s ≠ B u) : 2 ≤ (firstRowCut t B).card := by
  obtain ⟨s,u,h⟩ := hb
  obtain ⟨c,hc⟩ := Cactus.encode_square_not_isolated t s
  obtain ⟨d,hd⟩ := Cactus.encode_square_not_isolated t u
  let T := (Cactus.encode t).toShape
  let color (i : Fin T.squares) (_ : Fin T.circles) := B i
  have sep := cactus_two_color_separator t color ⟨s,c,u,d,Nat.pos_of_ne_zero hc,Nat.pos_of_ne_zero hd,h⟩
  have hr (i : Fin T.squares) : ¬ SquareMixed T color i := fun ⟨_,_,_,_,hn⟩ => hn rfl
  change 2 ≤ 2*(Finset.univ.filter (SquareMixed T color)).card+(Finset.univ.filter (CircleMixed T color)).card at sep
  rw [show (Finset.univ.filter (SquareMixed T color)).card = 0 by simp [hr],mul_zero,zero_add] at sep
  exact sep

private theorem cut_eq_junctions (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (v : Fin 8) (dv : FirstCopyDisjointRows p v) (k : Pos) (hsend : ∀ s c l, copyOf (W.mate (slot w k s c l)).1.1 = v)
    (hb : ∃ s u, firstPairedTreeMask w p W v k s ≠ firstPairedTreeMask w p W v k u) :
    cutClasses w p W v k = firstCopyJunctions w p v := by
  apply Finset.eq_of_subset_of_card_le (cutClasses_sub w p W v dv k hsend)
  rw [Finset.card_image_of_injective _ (key_injective w p k)]
  exact (junctions_le_two w p hp v dv).trans (two_le_cut _ _ hb)

private theorem boundary_not_cut (t : DerivationTree) (B : Fin (Cactus.encode t).squares → Bool) :
    (Cactus.encode t).toShape.right ∉ firstRowCut t B := by
  intro h
  obtain ⟨s,u,hs,hu,hd⟩ := (Finset.mem_filter.mp h).2
  let T := (Cactus.encode t).toShape
  have hsu : s ≠ u := fun e => hd (congrArg B e)
  have hlow := circlePort_two_terms_le_sum (fun s => T.index s T.right) s u hsu
  have hsum := encoded_circle_column_sum (fun _ : Fin 1 => t) 0 T.right
  change (∑ s, T.index s T.right) = if T.right = T.left ∨ T.right = T.right then 1 else 2 at hsum
  simp only [or_true,ite_true] at hsum
  change 0 < T.index s T.right at hs
  change 0 < T.index u T.right at hu
  omega

/-- A row-disjoint minimum copy confined to one destination cannot split both
its trees between the two destination trees. -/
theorem first_paired_at_most_one_split_on (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e v : Fin 8) (de : FirstCopyDisjointRows p e) (dv : FirstCopyDisjointRows p v) (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v) :
    ¬ ((∃ s u, firstPairedTreeMask w p W v (copyFirstTree e) s ≠ firstPairedTreeMask w p W v (copyFirstTree e) u) ∧
       (∃ s u, firstPairedTreeMask w p W v (copySecondTree e) s ≠ firstPairedTreeMask w p W v (copySecondTree e) u)) := by
  rintro ⟨h₁,h₂⟩
  let j := copyFirstTree e
  let k := copySecondTree e
  let S := firstCopyJunctions w p v
  have hj : cutClasses w p W v j = S := cut_eq_junctions w p W hp v dv j
    (fun s c l => send _ ((copy_eq_iff _ _).2 (.inl rfl))) h₁
  have hk : cutClasses w p W v k = S := cut_eq_junctions w p W hp v dv k
    (fun s c l => send _ ((copy_eq_iff _ _).2 (.inr rfl))) h₂
  have sub : S ⊆ firstCopyJunctions w p e := by
    intro x hx
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp (hj.symm ▸ hx : x ∈ cutClasses w p W v j)
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp (hk.symm ▸ hx : x ∈ cutClasses w p W v k)
    exact (junction_mem w p e x).mpr ⟨⟨a,ha⟩,b,hb⟩
  have he : S = firstCopyJunctions w p e := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [←hj,Finset.card_image_of_injective _ (key_injective w p j)]
    exact (junctions_le_two w p hp e de).trans (two_le_cut _ _ h₁)
  let c := (T w j).right
  have his : key w p j c ∈ firstCopyJunctions w p e := (junction_mem w p e _).mpr
    ⟨⟨c,rfl⟩,_,(Quotient.sound (Finset.mem_filter.mp (seam_mem p e)).2).symm⟩
  rw [←he,←hj] at his
  obtain ⟨d,hd,heq⟩ := Finset.mem_image.mp his
  exact boundary_not_cut _ _ ((key_injective w p j heq) ▸ hd)

theorem first_paired_at_most_one_split (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1)
    (e v : Fin 8) (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v) :
    ¬ ((∃ s u, firstPairedTreeMask w p W v (copyFirstTree e) s ≠ firstPairedTreeMask w p W v (copyFirstTree e) u) ∧
       (∃ s u, firstPairedTreeMask w p W v (copySecondTree e) s ≠ firstPairedTreeMask w p W v (copySecondTree e) u)) :=
  first_paired_at_most_one_split_on w p W hp e v (firstCopyDisjointRows_of_all hrow e) (firstCopyDisjointRows_of_all hrow v) send


private noncomputable def constantMasks (t : DerivationTree) :=
  (Finset.univ : Finset Bool).image (fun b (_ : Fin (Cactus.encode t).squares) => b)

private noncomputable def splitMasks (t : DerivationTree) :=
  Finset.univ.filter (fun B : Fin (Cactus.encode t).squares → Bool => (firstRowCut t B).card = 2)

/-- Candidate assignments of both source trees' rows to two destination trees,
defined using only the source word. -/
noncomputable def firstPairedTreeMasks (e : Fin 8) :=
  let t := (w (copyFirstTree e)).val
  let u := (w (copySecondTree e)).val
  (constantMasks t ×ˢ constantMasks u) ∪ (splitMasks t ×ˢ constantMasks u) ∪ (constantMasks t ×ˢ splitMasks u)

/-- The number of possible row assignments of a confined copy is quadratic
in its two tree sizes, uniformly in branching and in the destination. -/
theorem first_paired_tree_masks_card (e : Fin 8) :
    (firstPairedTreeMasks w e).card ≤ 4+4*((T w (copyFirstTree e)).circles.choose 2 +
      (T w (copySecondTree e)).circles.choose 2) := by
  let t := (w (copyFirstTree e)).val
  let u := (w (copySecondTree e)).val
  have c (a : DerivationTree) : (constantMasks a).card ≤ 2 :=
    Finset.card_image_le.trans (by decide)
  have s (a : DerivationTree) : (splitMasks a).card ≤ 2*(Cactus.encode a).toShape.circles.choose 2 :=
    first_partial_row_masks_card a
  have U := Finset.card_union_le (constantMasks t ×ˢ constantMasks u) (splitMasks t ×ˢ constantMasks u)
  have V := Finset.card_union_le ((constantMasks t ×ˢ constantMasks u) ∪ (splitMasks t ×ˢ constantMasks u))
    (constantMasks t ×ˢ splitMasks u)
  rw [Finset.card_product,Finset.card_product] at U
  rw [Finset.card_product] at V
  have cc := Nat.mul_le_mul (c t) (c u)
  have sc := Nat.mul_le_mul (s t) (c u)
  have cs := Nat.mul_le_mul (c t) (s u)
  change _ ≤ 4+4*((Cactus.encode t).toShape.circles.choose 2+(Cactus.encode u).toShape.circles.choose 2)
  unfold firstPairedTreeMasks
  change (((constantMasks t ×ˢ constantMasks u) ∪ (splitMasks t ×ˢ constantMasks u)) ∪
    (constantMasks t ×ˢ splitMasks u)).card ≤ _
  omega

/-- The source-only mask family contains the full row assignment of every
confined row-disjoint minimum copy. Together the two masks determine the
destination tree of every one of its Wick slots. -/
theorem first_paired_tree_masks_cover_on (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e v : Fin 8) (de : FirstCopyDisjointRows p e) (dv : FirstCopyDisjointRows p v) (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v) :
    (firstPairedTreeMask w p W v (copyFirstTree e),firstPairedTreeMask w p W v (copySecondTree e)) ∈
        firstPairedTreeMasks w e ∧
    ∀ (k : Pos), copyOf k = e → ∀ s c l, (W.mate (slot w k s c l)).1.1 =
      if firstPairedTreeMask w p W v k s then copyFirstTree v else copySecondTree v := by
  let B (k : Pos) := firstPairedTreeMask w p W v k
  let varies (k : Pos) := ∃ s u, B k s ≠ B k u
  have flat (k : Pos) (h : ¬varies k) : B k ∈ constantMasks (w k).val := by
    let r := firstCutRoot (w k).val
    exact Finset.mem_image.mpr ⟨B k r,Finset.mem_univ _,funext fun s => by
      exact by_contra fun he => h ⟨r,s,he⟩⟩
  have cut (k : Pos) (hk : copyOf k = e) (h : varies k) : B k ∈ splitMasks (w k).val := by
    have hu := Finset.card_le_card (cutClasses_sub w p W v dv k (fun _ _ _ => send _ hk))
    rw [Finset.card_image_of_injective _ (key_injective w p k)] at hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_antisymm (hu.trans (junctions_le_two w p hp v dv))
      (two_le_cut _ _ h)⟩
  constructor
  · let j := copyFirstTree e
    let k := copySecondTree e
    by_cases hj : varies j
    · have hk : ¬varies k := fun h => first_paired_at_most_one_split_on w p W hp e v de dv send ⟨hj,h⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨cut j ((copy_eq_iff j e).mpr (.inl rfl)) hj,flat k hk⟩))
    · by_cases hk : varies k
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨flat j hj,cut k ((copy_eq_iff k e).mpr (.inr rfl)) hk⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨flat j hj,flat k hk⟩))
  · intro k hk s c l
    let a := slot w k s c l
    have ha := (copy_eq_iff _ v).mp (send a hk)
    have bit := rowMate_eq_on w p W v dv k (fun _ _ _ => send _ hk) s c l
    change (W.mate a).1.1 = if decide (rowMateTree w p W k s = copyFirstTree v) then _ else _
    by_cases h : rowMateTree w p W k s = copyFirstTree v
    · simpa [h] using bit.symm.trans h
    · simpa [h] using ha.resolve_left (fun he => h (bit.trans he))

theorem first_paired_tree_masks_cover (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1)
    (e v : Fin 8) (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v) :
    (firstPairedTreeMask w p W v (copyFirstTree e),firstPairedTreeMask w p W v (copySecondTree e)) ∈
        firstPairedTreeMasks w e ∧
    ∀ (k : Pos), copyOf k = e → ∀ s c l, (W.mate (slot w k s c l)).1.1 =
      if firstPairedTreeMask w p W v k s then copyFirstTree v else copySecondTree v :=
  first_paired_tree_masks_cover_on w p W hp e v (firstCopyDisjointRows_of_all hrow e) (firstCopyDisjointRows_of_all hrow v) send


end Confined

section Reciprocal
/-! ## Addresses at a single root in a reciprocal pair -/

open private treeColumnSlots_card columnSlots blockCols colkey from roadmap.critical_first_copy_columns

private noncomputable abbrev treeFiber (k : Pos) (c : Col w k) :=
  firstTreeColumnSlots w p k {key w p k c}

private theorem treeFiber_card (k : Pos) (c : Col w k) :
    (treeFiber w p k c).card = if c = (T w k).left ∨ c = (T w k).right then 1 else 2 := by
  have h : blockCols w p k {key w p k c} = {c} := by
    ext d
    simp only [blockCols,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact (key_injective w p k).eq_iff
  rw [treeFiber,treeColumnSlots_card,columnSlots,h,Finset.sum_singleton,columnSlot_card]

/-- A whole tree attached inside one other tree can meet the rest of that
tree only at its two degree-one boundaries. -/
private theorem crossing_in_whole_tree_is_boundary (j k : Pos) (c : Col w k)
    (full : ∀ a : slots w, a.1.1 = j → (W.mate a).1.1 = k)
    (a b : slots w) (ha : (W.mate a).1.1 = j) (hb : (W.mate b).1.1 ≠ j)
    (hA : key w p a.1.1 a.1.2.2 = key w p k c) (hB : b ∈ treeFiber w p k c) :
    (W.mate a).1.2.2 = (T w (W.mate a).1.1).left ∨ (W.mate a).1.2.2 = (T w (W.mate a).1.1).right := by
  let D := treeFiber w p (W.mate a).1.1 (W.mate a).1.2.2
  let F := treeFiber w p k c
  have sub : D.image W.mate ⊆ F.erase b := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hzj,hzc⟩ := (Finset.mem_filter.mp hz).2
    have hblock := hzj.trans ha
    have hne : W.mate z ≠ b := by
      intro he
      have hz' : z = W.mate b := (W.mate_involutive z).symm.trans (congrArg W.mate he)
      exact hb (hz' ▸ hblock)
    refine Finset.mem_erase.mpr ⟨hne,Finset.mem_filter.mpr ⟨Finset.mem_univ _,full z hblock,?_⟩⟩
    apply Finset.mem_singleton.mpr
    exact (W.mate_circle_class z).trans ((Finset.mem_singleton.mp hzc).trans ((W.mate_circle_class a).trans hA))
  have hsmall := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ W.mate.injective,Finset.card_erase_of_mem hB] at hsmall
  have h₁ := treeFiber_card w p (W.mate a).1.1 (W.mate a).1.2.2
  have h₂ := treeFiber_card w p k c
  change D.card = _ at h₁
  change F.card = _ at h₂
  by_contra hn
  rw [ite_eq_right hn] at h₁
  change D.card ≤ F.card-1 at hsmall
  rw [h₁,h₂] at hsmall
  split at hsmall <;> omega

private theorem split_neighbors (v : Fin 8) (dv : FirstCopyDisjointRows p v) (k j : Pos) (hj : copyOf j = v)
    (hsend : ∀ s c l, copyOf (W.mate (slot w k s c l)).1.1 = v)
    {c : Col w k} (hc : c ∈ Cut w p W v k) :
    ∃ (s u : Row w k) (l : Fin ((T w k).index s c)) (r : Fin ((T w k).index u c)),
      (W.mate (slot w k s c l)).1.1 = j ∧ (W.mate (slot w k u c r)).1.1 ≠ j := by
  obtain ⟨s,u,hs,hu,hn⟩ := (Finset.mem_filter.mp hc).2
  let l : Fin ((T w k).index s c) := ⟨0,hs⟩
  let r : Fin ((T w k).index u c) := ⟨0,hu⟩
  let m := (W.mate (slot w k s c l)).1.1
  let n := (W.mate (slot w k u c r)).1.1
  have hmn : m ≠ n := by
    intro he
    apply hn
    change decide (rowMateTree w p W k s = _) = decide (rowMateTree w p W k u = _)
    rw [rowMate_eq_on w p W v dv k hsend s c l,rowMate_eq_on w p W v dv k hsend u c r,show (W.mate (slot w k s c l)).1.1 = _ from he]
  have hit : m = j ∨ n = j := by
    rcases (copy_eq_iff m v).mp (hsend _ _ l) with hm | hm <;>
      rcases (copy_eq_iff n v).mp (hsend _ _ r) with hN | hN <;>
      rcases (copy_eq_iff j v).mp hj with hJ | hJ <;> first
      | exact Or.inl (hm.trans hJ.symm)
      | exact Or.inr (hN.trans hJ.symm)
      | exact (hmn (hm.trans hN.symm)).elim
  rcases hit with h | h
  · exact ⟨s,u,l,r,h,fun he => hmn (h.trans he.symm)⟩
  · exact ⟨u,s,r,l,h,fun he => hmn (he.trans h.symm)⟩

private theorem split_has_full_neighbor (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e v : Fin 8) (de : FirstCopyDisjointRows p e) (dv : FirstCopyDisjointRows p v) (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v)
    (back : ∀ a : slots w, copyOf a.1.1 = v → copyOf (W.mate a).1.1 = e)
    (k : Pos) (hk : copyOf k = e) (hb : ∃ s u, firstPairedTreeMask w p W v k s ≠ firstPairedTreeMask w p W v k u) :
    ∃ j : Pos, copyOf j = v ∧ ∀ a : slots w, a.1.1 = j → (W.mate a).1.1 = k := by
  let B := firstPairedTreeMask w p W e
  have flat : ∃ j, copyOf j = v ∧ ∀ s u, B j s = B j u := by
    have hn := first_paired_at_most_one_split_on w p W hp v e dv de back
    by_cases h : ∃ s u, B (copyFirstTree v) s ≠ B (copyFirstTree v) u
    · exact ⟨_,(copy_eq_iff _ _).mpr (.inr rfl),fun s u => by_contra fun h' => hn ⟨h,s,u,h'⟩⟩
    · exact ⟨_,(copy_eq_iff _ _).mpr (.inl rfl),fun s u => by_contra fun h' => h ⟨s,u,h'⟩⟩
  obtain ⟨j,hj,hflat⟩ := flat
  have H := (first_paired_tree_masks_cover_on w p W hp v e dv de back).2 j hj
  let r := firstCutRoot (w j).val
  let dest := if B j r then copyFirstTree e else copySecondTree e
  have same (a : slots w) (ha : a.1.1 = j) : (W.mate a).1.1 = dest := by
    rcases a with ⟨⟨i,s,c⟩,l⟩
    change i = j at ha
    subst i
    exact (H s c l).trans (congrArg (fun b : Bool => if b then _ else _) (hflat s r))
  have hpos : 2 ≤ (Cut w p W v k).card := two_le_cut _ _ hb
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) hpos)
  obtain ⟨s,u,l,_,hslot,_⟩ := split_neighbors w p W v dv k j hj (fun _ _ _ => send _ hk) hc
  have hdest := same _ hslot
  rw [W.mate_involutive] at hdest
  exact ⟨j,hj,fun a ha => (same a ha).trans hdest.symm⟩

/-- When a reciprocal pair splits a source tree, its two cut columns are
incident to the same source row. This row pairs with the root of a whole
destination tree. -/
theorem first_paired_split_cut_at_row_on (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e v : Fin 8) (de : FirstCopyDisjointRows p e) (dv : FirstCopyDisjointRows p v) (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v)
    (back : ∀ a : slots w, copyOf a.1.1 = v → copyOf (W.mate a).1.1 = e)
    (k : Pos) (hk : copyOf k = e) (hb : ∃ s u, firstPairedTreeMask w p W v k s ≠ firstPairedTreeMask w p W v k u) :
    ∃ r : Row w k, ∀ c ∈ Cut w p W v k, 0 < (T w k).index r c := by
  obtain ⟨j,hj,full⟩ := split_has_full_neighbor w p W hp e v de dv send back k hk hb
  let root := encodedRootRow (trees w) j
  let R := Quotient.mk p.square ⟨j,root⟩
  obtain ⟨d,hd⟩ := Cactus.encode_square_not_isolated (w j).val root
  let a₀ := slot w j root d ⟨0,Nat.pos_of_ne_zero hd⟩
  have hroot : ∃ r : Row w k, Quotient.mk p.square ⟨k,r⟩ = R := by
    have hm := full a₀ rfl
    have hs := W.mate_square_class a₀
    rcases eqn : W.mate a₀ with ⟨⟨i,r,c⟩,l⟩
    rw [eqn] at hm hs
    change i = k at hm
    subst i
    exact ⟨r,hs⟩
  obtain ⟨r,hr⟩ := hroot
  refine ⟨r,fun c hc => ?_⟩
  obtain ⟨s,t,l,l',hA,hB⟩ := split_neighbors w p W v dv k j hj (fun _ _ _ => send _ hk) hc
  let a := slot w k s c l
  let b := slot w k t c l'
  have hbound := crossing_in_whole_tree_is_boundary w p W j k c full a b hA hB rfl
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,Finset.mem_singleton.mpr rfl⟩)
  have hS := (W.mate_square_class a).symm
  rcases hm : W.mate a with ⟨⟨i,s',c'⟩,l₁⟩
  change (W.mate a).1.1 = j at hA
  rw [hm] at hbound hA hS
  change i = j at hA
  subst i
  have hpos := Nat.zero_lt_of_lt l₁.isLt
  have hindex := encoded_boundary_circle_index (trees w) j c' hbound s'
  have he : s' = root := by by_contra hn; rw [hindex,ite_eq_right hn] at hpos; omega
  subst s'
  have hs : s = r := p.square_injective k _ _ (Quotient.exact (hS.trans hr.symm))
  exact hs ▸ Nat.zero_lt_of_lt l.isLt

theorem first_paired_split_cut_at_row (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1)
    (e v : Fin 8) (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v)
    (back : ∀ a : slots w, copyOf a.1.1 = v → copyOf (W.mate a).1.1 = e)
    (k : Pos) (hk : copyOf k = e) (hb : ∃ s u, firstPairedTreeMask w p W v k s ≠ firstPairedTreeMask w p W v k u) :
    ∃ r : Row w k, ∀ c ∈ Cut w p W v k, 0 < (T w k).index r c :=
  first_paired_split_cut_at_row_on w p W hp e v (firstCopyDisjointRows_of_all hrow e) (firstCopyDisjointRows_of_all hrow v) send back k hk hb



private noncomputable def rootedMasks (t : DerivationTree) :=
  (splitMasks t).filter (fun B => ∃ r, ∀ c ∈ firstRowCut t B, 0 < (Cactus.encode t).toShape.index r c)

private theorem rootedMasks_card (t : DerivationTree) : (rootedMasks t).card ≤ 12*t.cost := by
  let S := (Cactus.encode t).toShape
  let P (r : Fin S.squares) := Finset.univ.filter (fun c : Fin S.circles => 0 < S.index r c)
  have four (r : Fin S.squares) : (P r).card ≤ 4 := by
    have hsum := Cactus.encode_row_sum t r
    calc _ = ∑ c : Fin S.circles, if 0 < S.index r c then 1 else 0 := Finset.card_filter _ _
         _ ≤ ∑ c, S.index r c := Finset.sum_le_sum (fun c _ => by split <;> omega)
         _ = 4 := hsum
  let U := Finset.univ.biUnion (fun r : Fin S.squares => (P r).powersetCard 2)
  have hu : U.card ≤ 6*t.cost := by
    calc U.card ≤ ∑ r, ((P r).powersetCard 2).card := Finset.card_biUnion_le
         _ ≤ ∑ _r : Fin S.squares, 6 := Finset.sum_le_sum (fun r _ => by
           rw [Finset.card_powersetCard]; exact Nat.choose_le_choose 2 (four r))
         _ = 6*t.cost := by
           rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm]
           exact congrArg (6*·) (Cactus.encode_squares t)
  let code := fun B : Fin S.squares → Bool => (B (firstCutRoot t),firstRowCut t B)
  have sub : (rootedMasks t).image code ⊆ Finset.univ ×ˢ U := by
    intro z hz
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hcount,r,hr⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,
      Finset.mem_powersetCard.mpr ⟨fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr c hc⟩,
        (Finset.mem_filter.mp hcount).2⟩⟩⟩
  have bound := Finset.card_le_card sub
  have hinj : Function.Injective code := first_row_cut_injective t
  have H : (rootedMasks t).card ≤ (Finset.univ ×ˢ U : Finset (Bool × _)).card :=
    (Finset.card_image_of_injective (rootedMasks t) hinj).ge.trans bound
  rw [Finset.card_product,Finset.card_univ,Fintype.card_bool] at H
  omega

/-- Candidate assignments of the rows of two source trees to a partner copy. -/
noncomputable def firstCopyMasksFor (t u : DerivationTree) :=
  (constantMasks t ×ˢ constantMasks u) ∪ (rootedMasks t ×ˢ constantMasks u) ∪ (constantMasks t ×ˢ rootedMasks u)

/-- At most one source tree splits, with a root row and two incident columns
specifying its cut. -/
theorem first_copy_masks_for_card (t u : DerivationTree) :
    (firstCopyMasksFor t u).card ≤ 4+24*(t.cost+u.cost) := by
  have c (a : DerivationTree) : (constantMasks a).card ≤ 2 :=
    Finset.card_image_le.trans (by decide)
  have U := Finset.card_union_le (constantMasks t ×ˢ constantMasks u) (rootedMasks t ×ˢ constantMasks u)
  have V := Finset.card_union_le ((constantMasks t ×ˢ constantMasks u) ∪ (rootedMasks t ×ˢ constantMasks u))
    (constantMasks t ×ˢ rootedMasks u)
  rw [Finset.card_product,Finset.card_product] at U
  rw [Finset.card_product] at V
  have cc := Nat.mul_le_mul (c t) (c u)
  have sc := Nat.mul_le_mul (rootedMasks_card t) (c u)
  have cs := Nat.mul_le_mul (c t) (rootedMasks_card u)
  change (((constantMasks t ×ˢ constantMasks u) ∪ (rootedMasks t ×ˢ constantMasks u)) ∪
    (constantMasks t ×ˢ rootedMasks u)).card ≤ 4+24*(t.cost+u.cost)
  omega

/-- The candidate assignments for a given copy of the actual sixteen-tree word. -/
noncomputable abbrev firstMutualTreeMasks (e : Fin 8) :=
  firstCopyMasksFor (w (copyFirstTree e)).val (w (copySecondTree e)).val

/-- The cardinal bound on the two trees of an actual copy. -/
theorem first_mutual_tree_masks_card (e : Fin 8) :
    (firstMutualTreeMasks w e).card ≤ 4+24*((w (copyFirstTree e)).val.cost+(w (copySecondTree e)).val.cost) :=
  first_copy_masks_for_card _ _

/-- The linear-size family covers the full assignment of both trees' rows
to destination trees for each reciprocal pair in a row-disjoint minimum. -/
theorem first_mutual_tree_masks_cover_on (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e v : Fin 8) (de : FirstCopyDisjointRows p e) (dv : FirstCopyDisjointRows p v) (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v)
    (back : ∀ a : slots w, copyOf a.1.1 = v → copyOf (W.mate a).1.1 = e) :
    (firstPairedTreeMask w p W v (copyFirstTree e),firstPairedTreeMask w p W v (copySecondTree e)) ∈
        firstMutualTreeMasks w e := by
  let B := firstPairedTreeMask w p W v
  have extra (k : Pos) (hk : copyOf k = e) (hs : B k ∈ splitMasks (w k).val) : B k ∈ rootedMasks (w k).val := by
    have hc : (Cut w p W v k).card = 2 := (Finset.mem_filter.mp hs).2
    obtain ⟨c,hc'⟩ := Finset.card_pos.mp (show 0 < (Cut w p W v k).card by omega)
    obtain ⟨r,s,_,_,hne⟩ := (Finset.mem_filter.mp hc').2
    exact Finset.mem_filter.mpr ⟨hs,first_paired_split_cut_at_row_on w p W hp e v de dv send back k hk ⟨r,s,hne⟩⟩
  have h := (first_paired_tree_masks_cover_on w p W hp e v de dv send).1
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨extra _ ((copy_eq_iff _ _).mpr (.inl rfl)) (Finset.mem_product.mp h).1,(Finset.mem_product.mp h).2⟩))
  · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨(Finset.mem_product.mp h).1,
      extra _ ((copy_eq_iff _ _).mpr (.inr rfl)) (Finset.mem_product.mp h).2⟩)

theorem first_mutual_tree_masks_cover (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1)
    (e v : Fin 8) (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v)
    (back : ∀ a : slots w, copyOf a.1.1 = v → copyOf (W.mate a).1.1 = e) :
    (firstPairedTreeMask w p W v (copyFirstTree e),firstPairedTreeMask w p W v (copySecondTree e)) ∈
        firstMutualTreeMasks w e :=
  first_mutual_tree_masks_cover_on w p W hp e v (firstCopyDisjointRows_of_all hrow e) (firstCopyDisjointRows_of_all hrow v) send back



/-- Every row-disjoint minimum has two distinct ear copies on which the
linear families of masks recover every slot's destination tree in both
directions of its reciprocal pair. -/
theorem first_minimum_two_linear_assignments (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1) :
    ∃ i j : Fin 8, i ≠ j ∧ ∀ e ∈ ({i,j} : Finset (Fin 8)), ∃ v : Fin 8, v ≠ e ∧
      ∀ (u t : Fin 8), (u = e ∧ t = v) ∨ (u = v ∧ t = e) →
        (firstPairedTreeMask w p W t (copyFirstTree u),firstPairedTreeMask w p W t (copySecondTree u)) ∈
          firstMutualTreeMasks w u ∧
        ∀ (k : Pos), copyOf k = u → ∀ s c l, (W.mate (slot w k s c l)).1.1 =
          if firstPairedTreeMask w p W t k s then copyFirstTree t else copySecondTree t := by
  obtain ⟨i,j,hij,part⟩ := first_minimum_two_mutual_partners w p W hp hrow
  refine ⟨i,j,hij,fun e he => ?_⟩
  obtain ⟨v,hv,send,back,_⟩ := part e he
  refine ⟨v,hv,fun u t h => ?_⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨first_mutual_tree_masks_cover w p W hp hrow _ _ send back,(first_paired_tree_masks_cover w p W hp hrow _ _ send).2⟩
  · exact ⟨first_mutual_tree_masks_cover w p W hp hrow _ _ back send,(first_paired_tree_masks_cover w p W hp hrow _ _ back).2⟩


end Reciprocal
end EllipsoidFitting.Roadmap.ShortCollision

