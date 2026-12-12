import roadmap.critical_first_regular_ears

/-! # The two column identifications inside a row-disjoint copy

The one-copy arc identity counts the classes shared between the two trees of
each copy, including classes that have external Wick mates. If the row
sets of its two trees are disjoint, every slot pairs outside the copy. Exactly two column
identifications remain inside it: the trace seam and one additional pair.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape
open private one_arc from roadmap.critical_first_regular_ears

private abbrev Pos := Fin (2*4*(0+2))

def copyFirstTree (e : Fin 8) : Pos := finProdFinEquiv (e,(0:Fin 2))
def copySecondTree (e : Fin 8) : Pos := finProdFinEquiv (e,(1:Fin 2))

private theorem copy_trees_ne (e : Fin 8) : copyFirstTree e ≠ copySecondTree e := by
  intro h
  have := congrArg Prod.snd (finProdFinEquiv.injective h)
  exact (by decide : (0:Fin 2) ≠ 1) this

private theorem copy_eq_iff (k : Pos) (e : Fin 8) :
    copyOf k = e ↔ k = copyFirstTree e ∨ k = copySecondTree e := by
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  simp only [copyOf,Equiv.symm_apply_apply,copyFirstTree,copySecondTree,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  fin_cases j <;> simp

private noncomputable def crossPairs {n : Pos → ℕ} (r : Setoid (Σ k, Fin (n k))) (e : Fin 8) :=
  Finset.univ.filter fun a : Fin (n (copyFirstTree e)) × Fin (n (copySecondTree e)) =>
    r.r ⟨copyFirstTree e,a.1⟩ ⟨copySecondTree e,a.2⟩

/-- Pairs of columns in the two trees of copy e identified by the global overlap. -/
noncomputable def firstCopyColumnPairs {ts : Pos → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (e : Fin 8) := crossPairs p.circle e

/-- Pairs of rows in the two trees of copy e identified by the global overlap. -/
noncomputable def firstCopyRowPairs {ts : Pos → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (e : Fin 8) := crossPairs p.square e

private theorem count_pair_meet {n : Pos → ℕ} (r : Setoid (Σ k, Fin (n k))) [Fintype (Quotient r)]
    (inj : ∀ i s t, r.r ⟨i,s⟩ ⟨i,t⟩ → s=t) (e : Fin 8) :
    (Finset.univ.filter (fun x : Quotient r => ∃ a : Σ k, Fin (n k), Quotient.mk r a = x ∧ copyOf a.1 ∈ ({e} : Finset _))).card +
      (crossPairs r e).card = n (copyFirstTree e) + n (copySecondTree e) := by
  let J := copyFirstTree e
  let K := copySecondTree e
  let V (i : Pos) (s : Fin (n i)) := Quotient.mk r ⟨i,s⟩
  let B (i : Pos) := Finset.univ.image (V i)
  have hV (i : Pos) : Function.Injective (V i) := fun x y h => inj i x y (Quotient.exact h)
  have hB (i : Pos) : (B i).card = n i := by simp [B,Finset.card_image_of_injective _ (hV i)]
  have hmeet : (Finset.univ.filter (fun x : Quotient r => ∃ a : Σ k, Fin (n k), Quotient.mk r a = x ∧ copyOf a.1 ∈ ({e} : Finset _))) =
      B J ∪ B K := by
    ext x
    simp only [B,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,Finset.mem_union,Finset.mem_image]
    constructor
    · rintro ⟨⟨k,s⟩,hs,hk⟩
      rcases (copy_eq_iff k e).mp hk with rfl | rfl
      · exact Or.inl ⟨s,hs⟩
      · exact Or.inr ⟨s,hs⟩
    · rintro (⟨s,rfl⟩ | ⟨s,rfl⟩)
      · exact ⟨⟨J,s⟩,rfl,(copy_eq_iff J e).mpr (Or.inl rfl)⟩
      · exact ⟨⟨K,s⟩,rfl,(copy_eq_iff K e).mpr (Or.inr rfl)⟩
  let key := fun q : Fin (n J) × Fin (n K) => V J q.1
  have hinter : (crossPairs r e).image key = B J ∩ B K := by
    ext x
    simp only [B,crossPairs,Finset.mem_image,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨s,t⟩,h,rfl⟩
      exact ⟨⟨s,rfl⟩,⟨t,(Quotient.sound h).symm⟩⟩
    · rintro ⟨⟨s,hs⟩,⟨t,ht⟩⟩
      exact ⟨⟨s,t⟩,Quotient.exact (hs.trans ht.symm),hs⟩
  have hkey : Set.InjOn key (↑(crossPairs r e)) := by
    rintro ⟨a,b⟩ hab ⟨u,v⟩ huv he
    have h₁ := hV J he
    have hr := (Finset.mem_filter.mp hab).2
    have hs := (Finset.mem_filter.mp huv).2
    dsimp only [J] at h₁
    subst u
    exact Prod.ext rfl (inj K _ _ (r.trans (r.symm hr) hs))
  rw [hmeet,←Finset.card_image_of_injOn hkey,hinter,Finset.card_union_add_card_inter,hB,hB]

/-- The two internal intersections of a copy balance its entirely internal
classes. The surplus over two identifications is determined exactly. -/
theorem first_minimum_copy_intersections {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
    (p : TraceOverlapPattern (Shapes (fun k => (w k).val))) (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e : Fin 8) :
    2*(firstCopyRowPairs p e).card + (firstCopyColumnPairs p e).card =
      2+2*insideSquares p {e}+insideCircles p {e} := by
  let ts := fun k => (w k).val
  have h := native_minimum_arc_identity w p hp e 1 (by decide) (by decide)
  rw [one_arc] at h
  have blocks : Finset.univ.filter (fun k : Pos => copyOf k ∈ ({e}:Finset _)) = {copyFirstTree e,copySecondTree e} := by
    ext k
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] using copy_eq_iff k e
  rw [blocks,Finset.sum_pair (copy_trees_ne e)] at h
  have hr := count_pair_meet p.square p.square_injective e
  have hc := count_pair_meet p.circle p.circle_injective e
  change meetSquares p {e} + (firstCopyRowPairs p e).card =
    (Cactus.encode (ts (copyFirstTree e))).toShape.squares+(Cactus.encode (ts (copySecondTree e))).toShape.squares at hr
  change meetCircles p {e} + (firstCopyColumnPairs p e).card =
    (Cactus.encode (ts (copyFirstTree e))).toShape.circles+(Cactus.encode (ts (copySecondTree e))).toShape.circles at hc
  have hrow := hr.trans (congrArg₂ (·+·) (Cactus.encode_squares _) (Cactus.encode_squares _))
  have hcol := hc.trans (congrArg₂ (·+·) (Cactus.encode_circles _) (Cactus.encode_circles _))
  dsimp only [ts] at hrow hcol
  omega

private theorem external_inside {ts : Pos → DerivationTree} (p : TraceOverlapPattern (Shapes ts))
    (W : OverlapWickWitness p) (e : Fin 8)
    (hex : ∀ a : FourierSlotOccurrence (Shapes ts), copyOf a.1.1 = e → copyOf (W.mate a).1.1 ≠ e) :
    insideSquares p {e} = 0 ∧ insideCircles p {e} = 0 := by
  constructor
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨⟨k,s⟩,rfl⟩ := Quotient.exists_rep x
    have inside := (Finset.mem_filter.mp hx).2
    obtain ⟨c,hc⟩ := Cactus.encode_square_not_isolated (ts k) s
    let a : FourierSlotOccurrence (Shapes ts) := ⟨⟨k,s,c⟩,⟨0,Nat.pos_of_ne_zero hc⟩⟩
    exact hex a (Finset.mem_singleton.mp (inside _ rfl))
      (Finset.mem_singleton.mp (inside _ (W.mate_square_class a)))
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨⟨k,c⟩,rfl⟩ := Quotient.exists_rep x
    have inside := (Finset.mem_filter.mp hx).2
    obtain ⟨s,hs⟩ := Cactus.encode_circle_not_isolated (ts k) c
    let a : FourierSlotOccurrence (Shapes ts) := ⟨⟨k,s,c⟩,⟨0,Nat.pos_of_ne_zero hs⟩⟩
    exact hex a (Finset.mem_singleton.mp (inside _ rfl))
      (Finset.mem_singleton.mp (inside _ (W.mate_circle_class a)))

private theorem next_first (e : Fin 8) : nextIndex (copyFirstTree e) = copySecondTree e := by
  fin_cases e <;> decide

/-- The forced trace identification inside a copy. -/
def firstCopySeam (ts : Pos → DerivationTree) (e : Fin 8) :
    Fin (Shapes ts (copyFirstTree e)).circles × Fin (Shapes ts (copySecondTree e)).circles :=
  ((Shapes ts (copyFirstTree e)).right,(Shapes ts (copySecondTree e)).left)

private theorem seam_mem {ts : Pos → DerivationTree} (p : TraceOverlapPattern (Shapes ts)) (e : Fin 8) :
    firstCopySeam ts e ∈ firstCopyColumnPairs p e := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  have h := p.trace_boundary (copyFirstTree e)
  rw [show (⟨nextIndex (copyFirstTree e), (Shapes ts (nextIndex (copyFirstTree e))).left⟩ : CircleOccurrence (Shapes ts)) =
    ⟨copySecondTree e,(Shapes ts (copySecondTree e)).left⟩ from congrArg (fun i => (⟨i,(Shapes ts i).left⟩ : CircleOccurrence (Shapes ts))) (next_first e)] at h
  exact h

/-- If no Wick mate stays in the copy, its only column identifications are
the known trace seam and one other pair of original columns. The internal
row relation has no cross-tree pairs. -/
theorem first_minimum_external_copy_columns {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
    (p : TraceOverlapPattern (Shapes (fun k => (w k).val))) (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (W : OverlapWickWitness p) (e : Fin 8)
    (hex : ∀ a : FourierSlotOccurrence (Shapes (fun k => (w k).val)), copyOf a.1.1 = e → copyOf (W.mate a).1.1 ≠ e) :
    firstCopyRowPairs p e = ∅ ∧
      ∃ a, a ≠ firstCopySeam (fun k => (w k).val) e ∧
        firstCopyColumnPairs p e = {firstCopySeam (fun k => (w k).val) e,a} := by
  have h := first_minimum_copy_intersections w p hp e
  obtain ⟨hS,hC⟩ := external_inside p W e hex
  have hseam := seam_mem p e
  have hpos := Finset.card_pos.mpr ⟨_,hseam⟩
  have hs : (firstCopyRowPairs p e).card = 0 := by omega
  have hc : (firstCopyColumnPairs p e).card = 2 := by omega
  have her := Finset.card_erase_of_mem hseam
  rw [hc] at her
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp her
  have hmem : a ∈ (firstCopyColumnPairs p e).erase _ := ha ▸ Finset.mem_singleton_self a
  refine ⟨Finset.card_eq_zero.mp hs,a,(Finset.mem_erase.mp hmem).1,?_⟩
  rw [←ha,Finset.insert_erase hseam]

/-- Each row-disjoint copy of a minimum diagram is determined internally
by its two trees and one extra column address in each tree. -/
theorem first_minimum_disjoint_copy_columns {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
    (p : TraceOverlapPattern (Shapes (fun k => (w k).val))) (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e : Fin 8)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = e → copyOf b.1 = e → a.1 = b.1) :
    ∃ a, a ≠ firstCopySeam (fun k => (w k).val) e ∧
      firstCopyColumnPairs p e = {firstCopySeam (fun k => (w k).val) e,a} := by
  obtain ⟨_,_,_,⟨W⟩⟩ := (Finset.mem_filter.mp hp).2
  refine (first_minimum_external_copy_columns w p hp W e ?_).2
  intro a ha hm
  exact W.mate_block_ne a (hrow _ _ (Quotient.exact (W.mate_square_class a)) hm ha)

/-- On a fixed word, one circle address per tree accounts for every possible
system of all eight within-copy column restrictions in the row-disjoint sector. -/
theorem first_minimum_copy_restrictions_card {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
    (F : Finset (TraceOverlapPattern (Shapes (fun k => (w k).val))))
    (hF : ∀ p ∈ F, p ∈ minimumNativePatterns (q:=4) (n:=0) _ ∧
      ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1) :
    (F.image fun p => fun e => firstCopyColumnPairs p e).card ≤
      ∏ k, (2*(w k).val.cost+1) := by
  let ts := fun k => (w k).val
  let Addr := (e : Fin 8) → Fin (Shapes ts (copyFirstTree e)).circles × Fin (Shapes ts (copySecondTree e)).circles
  let code := fun (A : Addr) (e : Fin 8) =>
    ({firstCopySeam ts e,A e} : Finset _)
  have hsub : (F.image fun p => fun e => firstCopyColumnPairs p e) ⊆ Finset.univ.image code := by
    intro b hb
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hb
    have pairs (e : Fin 8) := first_minimum_disjoint_copy_columns w p (hF p hp).1 e
      (fun a b hab ha hb => (hF p hp).2 a b hab (ha.trans hb.symm))
    exact Finset.mem_image.mpr ⟨fun e => (pairs e).choose,Finset.mem_univ _,funext fun e => (pairs e).choose_spec.2.symm⟩
  have hn : Fintype.card Addr = ∏ k, (2*(w k).val.cost+1) := by
    rw [Fintype.card_pi,←Equiv.prod_comp finProdFinEquiv (fun k : Pos => 2*(w k).val.cost+1),Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro e _
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fin.prod_univ_two]
    exact congrArg₂ (·*·) (Cactus.encode_circles _) (Cactus.encode_circles _)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_univ.trans hn).le)

section Interface
open private copySlots copySlots_card mate_image_subset remainder_eq_sdiff from roadmap.critical_first_regular_ears

variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev trees := fun i => (w i).val
private abbrev slots := FourierSlotOccurrence (Shapes (trees w))
variable (p : TraceOverlapPattern (Shapes (trees w)))

private abbrev colkey (k : Pos) (c : Fin (Shapes (trees w) k).circles) :=
  Quotient.mk p.circle ⟨k,c⟩

private noncomputable def blockCols (k : Pos) (S : Finset (Quotient p.circle)) :=
  Finset.univ.filter (fun c => colkey w p k c ∈ S)
private noncomputable def classesAt (k : Pos) (S : Finset (Quotient p.circle)) :=
  (blockCols w p k S).image (colkey w p k)
private noncomputable def columnSlots (k : Pos) (S : Finset (Quotient p.circle)) : ℕ :=
  ∑ c ∈ blockCols w p k S, Nat.card (ColumnSlot (trees w) ⟨k,c⟩)

private theorem colkey_inj (k : Pos) : Function.Injective (colkey w p k) :=
  fun _ _ h => p.circle_injective k _ _ (Quotient.exact h)

private theorem columnSlots_le (k : Pos) (S : Finset (Quotient p.circle))
    (c : Fin (Shapes (trees w) k).circles) (hc : c = (Shapes (trees w) k).left ∨ c = (Shapes (trees w) k).right) :
    columnSlots w p k S + (if colkey w p k c ∈ S then 1 else 0) ≤ 2*(classesAt w p k S).card := by
  let A := blockCols w p k S
  have h1 : (∑ z ∈ A, if c=z then 1 else 0 : ℕ) = (if colkey w p k c ∈ S then 1 else 0) := by
    rw [Finset.sum_ite_eq]
    simp only [A,blockCols,Finset.mem_filter,Finset.mem_univ,true_and]
  have h2 : 2*(classesAt w p k S).card = ∑ _z ∈ A, 2 := by
    rw [classesAt,Finset.card_image_of_injective _ (colkey_inj w p k),Finset.sum_const,smul_eq_mul]
    exact Nat.mul_comm ..
  rw [←h1,h2]
  change (∑ z ∈ A, _) + _ ≤ _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  rw [columnSlot_card]
  by_cases he : c=z
  · subst z
    rw [ite_eq_left hc,ite_eq_left rfl]
  · simp only [he,ite_false,add_zero]
    split <;> decide

/-- Original slots in a specified tree on a specified set of column classes. -/
noncomputable def firstTreeColumnSlots (k : Pos) (S : Finset (Quotient p.circle)) : Finset (slots w) :=
  Finset.univ.filter (fun a => a.1.1 = k ∧ Quotient.mk p.circle (slotCircle (trees w) a) ∈ S)

private theorem treeColumnSlots_card (k : Pos) (S : Finset (Quotient p.circle)) :
    (firstTreeColumnSlots w p k S).card = columnSlots w p k S := by
  simp only [firstTreeColumnSlots,Finset.card_filter,Fintype.sum_sigma,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_comm,columnSlots,blockCols,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    change (∑ s : Fin (Shapes (trees w) k).squares, ∑ _l : Fin ((Shapes (trees w) k).index s c),
      if k = k ∧ colkey w p k c ∈ S then 1 else 0) = _
    by_cases hc : colkey w p k c ∈ S
    · simp [hc,ColumnSlot]
      congr 2
    · simp [hc]
  · intro j _ hj
    simp [hj]
  · simp

/-- A tree supplies at most two slots per selected column. A prescribed
boundary belonging to the selection uses only one. -/
theorem first_tree_boundary_slot_bound (k : Pos) (S : Finset (Quotient p.circle)) :
    (firstTreeColumnSlots w p k S).card + (if colkey w p k (Shapes (trees w) k).left ∈ S then 1 else 0) ≤ 2*S.card := by
  rw [treeColumnSlots_card]
  apply (columnSlots_le w p k S _ (Or.inl rfl)).trans
  apply Nat.mul_le_mul_left _ (Finset.card_le_card ?_)
  intro z hz
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
  exact (Finset.mem_filter.mp hc).2

/-- Slots in a single copy on a specified set of quotient columns. -/
noncomputable def firstCopyColumnSlots (e : Fin 8) (S : Finset (Quotient p.circle)) : Finset (slots w) :=
  (copySlots w e).filter (fun a => Quotient.mk p.circle (slotCircle (trees w) a) ∈ S)

/-- All quotient columns represented in one copy. -/
noncomputable def firstCopyColumns (e : Fin 8) : Finset (Quotient p.circle) :=
  Finset.univ.filter (fun x => ∃ a : CircleOccurrence (Shapes (trees w)), Quotient.mk p.circle a = x ∧ copyOf a.1 ∈ ({e}:Finset _))

private theorem copyColumnSlots_sum (e : Fin 8) (S : Finset (Quotient p.circle)) :
    (firstCopyColumnSlots w p e S).card = columnSlots w p (copyFirstTree e) S + columnSlots w p (copySecondTree e) S := by
  have splitBlock : (Finset.univ.filter fun k : Pos => copyOf k = e) = {copyFirstTree e, copySecondTree e} := by
    ext k
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] using copy_eq_iff k e
  rw [←Finset.sum_pair (f:=fun k => columnSlots w p k S) (copy_trees_ne e),←splitBlock,Finset.sum_filter]
  simp only [firstCopyColumnSlots,copySlots,Finset.filter_filter,Finset.card_filter,Fintype.sum_sigma,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  by_cases hk : copyOf k = e
  · simp only [hk,true_and,ite_true,columnSlots,blockCols,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : colkey w p k c ∈ S
    · simp only [hc,ite_true]
      change (∑ b : Fin (Shapes (trees w) k).squares,
        ∑ _l : Fin ((Shapes (trees w) k).index b c), if colkey w p k c ∈ S then 1 else 0) = _
      simp [hc,ColumnSlot]
      congr 2
    · simp [slotCircle,colkey] at hc ⊢
      simp [hc]
  · simp [hk]

private theorem mem_classesAt {k : Pos} {S : Finset (Quotient p.circle)} {x : Quotient p.circle} :
    x ∈ classesAt w p k S ↔ x ∈ S ∧ ∃ c, colkey w p k c = x := by
  simp only [classesAt,blockCols,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨c,hs,he⟩
    exact ⟨he ▸ hs,c,he⟩
  · rintro ⟨hs,c,he⟩
    exact ⟨c,he ▸ hs,he⟩

/-- A row-disjoint copy has at most two slots of surplus over twice the
number of prescribed quotient columns, for every subset of columns. -/
theorem first_minimum_copy_column_slot_bound (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e : Fin 8) (hrow : ∀ a b, p.square.r a b → copyOf a.1 = e → copyOf b.1 = e → a.1 = b.1)
    (S : Finset (Quotient p.circle)) :
    (firstCopyColumnSlots w p e S).card ≤ 2*S.card+2 := by
  let j := copyFirstTree e
  let k := copySecondTree e
  let A := classesAt w p j S
  let B := classesAt w p k S
  let seam := firstCopySeam (trees w) e
  let s := colkey w p j seam.1
  have hseam : colkey w p k seam.2 = s := (Quotient.sound (Finset.mem_filter.mp (seam_mem p e)).2).symm
  obtain ⟨a,_,ha⟩ := first_minimum_disjoint_copy_columns w p hp e hrow
  let z := colkey w p j a.1
  have hsub : A∩B ⊆ (if s ∈ S then {s,z} else {z}) := by
    intro u hu
    obtain ⟨hU,c,hc⟩ := (mem_classesAt w p).mp (Finset.mem_inter.mp hu).1
    obtain ⟨_,d,hd⟩ := (mem_classesAt w p).mp (Finset.mem_inter.mp hu).2
    have hmem : (c,d) ∈ firstCopyColumnPairs p e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.exact (hc.trans hd.symm)⟩
    rw [ha] at hmem
    rcases Finset.mem_insert.mp hmem with he | he
    · have hs : u = s := hc.symm.trans (congrArg (colkey w p j) (congrArg Prod.fst he))
      rw [ite_eq_left (hs ▸ hU),hs]
      exact Finset.mem_insert_self ..
    · have hz : u = z := hc.symm.trans (congrArg (colkey w p j) (congrArg Prod.fst (Finset.mem_singleton.mp he)))
      split_ifs <;> simp [hz]
  have hi : (A∩B).card ≤ 1+(if s ∈ S then 1 else 0) := by
    apply (Finset.card_le_card hsub).trans
    split_ifs
    · exact (Finset.card_insert_le s {z}).trans_eq (by simp)
    · simp
  have hu : (A∪B).card ≤ S.card := by
    apply Finset.card_le_card
    intro u hu
    rcases Finset.mem_union.mp hu with hl | hr
    · exact ((mem_classesAt w p).mp hl).1
    · exact ((mem_classesAt w p).mp hr).1
  have hA := columnSlots_le w p j S seam.1 (Or.inr rfl)
  have hB := columnSlots_le w p k S seam.2 (Or.inl rfl)
  change columnSlots w p j S + (if s ∈ S then 1 else 0) ≤ 2*A.card at hA
  rw [hseam] at hB
  change columnSlots w p k S + (if s ∈ S then 1 else 0) ≤ 2*B.card at hB
  rw [copyColumnSlots_sum]
  change columnSlots w p j S + columnSlots w p k S ≤ _
  have hab := Finset.card_union_add_card_inter A B
  omega

private theorem key_mem_copy (a : slots w) :
    Quotient.mk p.circle (slotCircle (trees w) a) ∈ firstCopyColumns w p (copyOf a.1.1) :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,slotCircle (trees w) a,rfl,Finset.mem_singleton_self _⟩

private theorem copy_two_slots_per_class (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (W : OverlapWickWitness p) (e : Fin 8)
    (hex : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 ≠ e) :
    (copySlots w e).card = 2*(firstCopyColumns w p e).card := by
  have h := native_minimum_arc_identity w p hp e 1 (by decide) (by decide)
  rw [one_arc,Finset.sum_filter] at h
  simp only [Finset.mem_singleton] at h
  have hi := external_inside p W e hex
  have hs := (first_minimum_external_copy_columns w p hp W e hex).1
  have hr := count_pair_meet p.square p.square_injective e
  change meetSquares p {e} + (firstCopyRowPairs p e).card = _ at hr
  rw [hs,Finset.card_empty,add_zero] at hr
  have cost := hr.trans (congrArg₂ (·+·) (Cactus.encode_squares _) (Cactus.encode_squares _))
  have he : firstCopyCost (trees w) e = ((w (copyFirstTree e)).val.cost + (w (copySecondTree e)).val.cost) := by
    have blocks : Finset.univ.filter (fun k : Pos => copyOf k = e) = {copyFirstTree e,copySecondTree e} := by
      ext k
      simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] using copy_eq_iff k e
    rw [firstCopyCost,←Finset.sum_filter,blocks,Finset.sum_pair (copy_trees_ne e)]
  rw [copySlots_card]
  change 4*firstCopyCost (trees w) e = 2*meetCircles p {e}
  change 2*meetSquares p {e}+2*insideSquares p {e}+meetCircles p {e}+insideCircles p {e}+1 =
    4*firstCopyCost (trees w) e+1 at h
  rw [←he] at cost
  omega

/-- Unmatched Wick slots in the target on column classes already represented
in the source. These slots join the extracted image to the remaining rows. -/
noncomputable def firstCopyInterface (W : OverlapWickWitness p) (e v : Fin 8) : Finset (slots w) :=
  (firstCopyColumnSlots w p v (firstCopyColumns w p e)).filter (fun a => copyOf (W.mate a).1.1 ≠ e)

/-- When a whole copy sends its Wick slots into a row-disjoint external
copy, only two unpaired target slots can touch any source column, even if
the two copies have very different costs. -/
theorem first_minimum_copy_interface_le_two (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (W : OverlapWickWitness p) (e v : Fin 8) (hev : v ≠ e)
    (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = v → copyOf b.1 = v → a.1 = b.1) :
    (firstCopyInterface w p W e v).card ≤ 2 := by
  let C := firstCopyColumns w p e
  let A := copySlots w e
  let B := firstCopyColumnSlots w p v C
  have inc : A.image W.mate ⊆ B := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    have hze := (Finset.mem_filter.mp hz).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,send z hze⟩,?_⟩
    rw [show Quotient.mk p.circle (slotCircle (trees w) (W.mate z)) = _ from W.mate_circle_class z]
    change Quotient.mk p.circle (slotCircle (trees w) z) ∈ firstCopyColumns w p e
    exact hze ▸ key_mem_copy w p z
  have eqv : firstCopyInterface w p W e v = B \ A.image W.mate := by
    ext z
    simp only [firstCopyInterface,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_image]
    apply and_congr_right
    intro _
    apply not_congr
    constructor
    · intro hz
      exact ⟨W.mate z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩,W.mate_involutive z⟩
    · rintro ⟨s,hs,rfl⟩
      rw [W.mate_involutive]
      exact (Finset.mem_filter.mp hs).2
  rw [eqv,Finset.card_sdiff_of_subset inc,Finset.card_image_of_injective _ W.mate.injective]
  have hB : B.card ≤ 2*C.card+2 := first_minimum_copy_column_slot_bound w p hp v hrow C
  have hA : A.card = 2*C.card := copy_two_slots_per_class w p hp W e fun a ha=> (send a ha).trans_ne hev
  omega

end Interface
end EllipsoidFitting.Roadmap.ShortCollision
