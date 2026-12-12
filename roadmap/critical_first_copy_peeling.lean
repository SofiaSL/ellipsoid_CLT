import roadmap.critical_first_copy_columns
import roadmap.critical_first_row_partners

/-! # How a confined source copy meets the two trees of its partner

A target tree whose slots are partly paired to the source has at least two
mixed columns. Each needs a distinct unmatched slot on the source columns.
A confined source consequently meets both partner trees, one completely.
In any remaining partial tree its row subset is determined by two cut
columns and one color bit. On a single-branch ear both partner trees return
to the source. Such a pair can meet the remaining copies at only one column. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ProfileEscape CactusSeparatorProof
open private copy_eq_iff copy_trees_ne key_mem_copy copy_two_slots_per_class from roadmap.critical_first_copy_columns

open private circlePort_three_terms_le_sum from graph.critical.repeated_circle_completion
open private mem_copySupport two_blocks_exhaust copySlots from roadmap.critical_first_regular_ears

private abbrev Pos := Fin (2*4*(0+2))
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev shapes := Shapes (fun k => (w k).val)
private abbrev slots := FourierSlotOccurrence (shapes w)
private abbrev atSlot (k : Pos) (s : Fin (shapes w k).squares) (c : Fin (shapes w k).circles)
    (l : Fin ((shapes w k).index s c)) : slots w := ⟨⟨k,s,c⟩,l⟩

variable (p : TraceOverlapPattern (shapes w)) (W : OverlapWickWitness p)

/-- Some target slots of the specified tree pair into the source and others
pair outside it. -/
def firstTreePartlyPaired (e : Fin 8) (k : Pos) : Prop :=
  (∃ s c l, copyOf (W.mate (atSlot w k s c l)).1.1 = e) ∧
  (∃ s c l, copyOf (W.mate (atSlot w k s c l)).1.1 ≠ e)

private theorem row_copy_mate {v : Fin 8} (hrow : ∀ a b, p.square.r a b → copyOf a.1 = v → copyOf b.1 = v → a.1 = b.1)
    {k : Pos} (hk : copyOf k = v) (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (s : Fin (shapes w k).squares) (c c' : Fin (shapes w k).circles)
    (l : Fin ((shapes w k).index s c)) (l' : Fin ((shapes w k).index s c')) :
    copyOf (W.mate (atSlot w k s c l)).1.1 = copyOf (W.mate (atSlot w k s c' l')).1.1 := by
  have hout (z : slots w) (hz : copyOf z.1.1 = v) : copyOf (W.mate z).1.1 ≠ copyOf z.1.1 :=
    fun h => W.mate_block_ne z (hrow _ _ (Quotient.exact (W.mate_square_class z)) (h.trans hz) hz)
  exact first_external_mate_step w p hp W ⟨rfl,Or.inl rfl⟩ (hout _ hk) (hout _ hk)

/-- The color of a target row records whether its Fourier slots pair into the
source. Row-disjointness implies that the seed slot gives the same answer as
every other slot of the row. -/
noncomputable def firstPartnerRowBit (e : Fin 8) (k : Pos) (s : Fin (shapes w k).squares) : Bool :=
  let h := Cactus.encode_square_not_isolated (w k).val s
  decide (copyOf (W.mate (atSlot w k s h.choose ⟨0,Nat.pos_of_ne_zero h.choose_spec⟩)).1.1 = e)

/-- Intrinsic columns of an encoded tree incident to both row colors. -/
noncomputable def firstRowCut (t : DerivationTree) (color : Fin (Cactus.encode t).squares → Bool) :=
  Finset.univ.filter (CircleMixed (Cactus.encode t).toShape (fun s _ => color s))

/-- Every intrinsic cut column requires a different leftover slot on the source columns. -/
theorem first_partner_row_cut_le_interface {v : Fin 8} (hrow : ∀ a b, p.square.r a b → copyOf a.1 = v → copyOf b.1 = v → a.1 = b.1)
    {k : Pos} (hk : copyOf k = v) (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e : Fin 8) : (firstRowCut (w k).val (firstPartnerRowBit w p W e k)).card ≤
      ((firstCopyInterface w p W e v).filter fun a => a.1.1 = k).card := by
  let T := shapes w k
  have seed (s : Fin T.squares) := Cactus.encode_square_not_isolated (w k).val s
  let dest (s : Fin T.squares) := copyOf (W.mate (atSlot w k s (seed s).choose ⟨0,Nat.pos_of_ne_zero (seed s).choose_spec⟩)).1.1
  let color (s : Fin T.squares) (_c : Fin T.circles) := decide (dest s = e)
  have hd (s : Fin T.squares) (c : Fin T.circles) (l : Fin (T.index s c)) :
      copyOf (W.mate (atSlot w k s c l)).1.1 = dest s := row_copy_mate w p W hrow hk hp s c _ l _
  let A := (firstCopyInterface w p W e v).filter (fun a => a.1.1 = k)
  have hit {c : Fin T.circles} {s t : Fin T.squares} (hs : 0 < T.index s c) (ht : 0 < T.index t c)
      (hs' : dest s = e) (ht' : dest t ≠ e) :
      ∃ a ∈ A, (slotCircle (fun i => (w i).val) a).2.val = c.val := by
    let a := atSlot w k s c ⟨0,hs⟩
    let b := atSlot w k t c ⟨0,ht⟩
    have ha : copyOf (W.mate a).1.1 = e := (hd _ _ _).trans hs'
    have hb : copyOf (W.mate b).1.1 ≠ e := fun he => ht' ((hd _ _ _).symm.trans he)
    have hclass := key_mem_copy w p (W.mate a)
    rw [ha,show Quotient.mk p.circle (slotCircle (fun i => (w i).val) (W.mate a)) = _ from W.mate_circle_class a] at hclass
    exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,hclass⟩,hb⟩,rfl⟩,rfl⟩
  have chooseSlot (c : Fin T.circles) (hc : c ∈ Finset.univ.filter (CircleMixed T color)) :
      ∃ a ∈ A, (slotCircle (fun i => (w i).val) a).2.val = c.val := by
    obtain ⟨s,t,hs,ht,hn⟩ := (Finset.mem_filter.mp hc).2
    by_cases h1 : dest s = e
    · exact hit hs ht h1 fun h2 => hn (by simp [color,h1,h2])
    · exact hit ht hs (by by_contra h2; exact hn (by simp [color,h1,h2])) h1
  let M := Finset.univ.filter (CircleMixed T color)
  let pick (c : M) : A := ⟨(chooseSlot c.val c.property).choose,(chooseSlot c.val c.property).choose_spec.1⟩
  have hpick : Function.Injective pick := by
    intro x y he
    apply Subtype.ext
    apply Fin.ext
    exact (chooseSlot x.val x.property).choose_spec.2.symm.trans
      ((congrArg (fun a : A => (slotCircle (fun i => (w i).val) a.val).2.val) he).trans (chooseSlot y.val y.property).choose_spec.2)
  change M.card ≤ A.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick hpick

private theorem partial_cut_two_le {v : Fin 8} (hrow : ∀ a b, p.square.r a b → copyOf a.1 = v → copyOf b.1 = v → a.1 = b.1)
    {k : Pos} (hk : copyOf k = v) (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e : Fin 8) (hpartial : firstTreePartlyPaired w p W e k) :
    2 ≤ (firstRowCut (w k).val (firstPartnerRowBit w p W e k)).card := by
  let T := shapes w k
  have seed (s : Fin T.squares) := Cactus.encode_square_not_isolated (w k).val s
  let dest (s : Fin T.squares) := copyOf (W.mate (atSlot w k s (seed s).choose ⟨0,Nat.pos_of_ne_zero (seed s).choose_spec⟩)).1.1
  let color (s : Fin T.squares) (_c : Fin T.circles) := decide (dest s = e)
  have hd (s : Fin T.squares) (c : Fin T.circles) (l : Fin (T.index s c)) :
      copyOf (W.mate (atSlot w k s c l)).1.1 = dest s := row_copy_mate w p W hrow hk hp s c _ l _
  obtain ⟨⟨s₀,c₀,l₀,h₀⟩,⟨s₁,c₁,l₁,h₁⟩⟩ := hpartial
  have h₀' : dest s₀ = e := (hd _ _ _).symm.trans h₀
  have h₁' : dest s₁ ≠ e := fun he => h₁ ((hd _ _ _).trans he)
  have hsep := cactus_two_color_separator (w k).val color ⟨s₀,c₀,s₁,c₁,Nat.zero_lt_of_lt l₀.isLt,Nat.zero_lt_of_lt l₁.isLt,
    by simp [color,h₀',h₁']⟩
  have hr (s : Fin T.squares) : ¬ SquareMixed T color s := fun ⟨_,_,_,_,hn⟩ => hn rfl
  have hr0 : (Finset.univ.filter (SquareMixed T color)).card = 0 := by simp [hr]
  change 2*(Finset.univ.filter (SquareMixed T color)).card+(Finset.univ.filter (CircleMixed T color)).card ≥ 2 at hsep
  rw [hr0,mul_zero,zero_add] at hsep
  exact hsep

private theorem partial_needs_two {v : Fin 8} (hrow : ∀ a b, p.square.r a b → copyOf a.1 = v → copyOf b.1 = v → a.1 = b.1)
    {k : Pos} (hk : copyOf k = v) (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e : Fin 8) (hpartial : firstTreePartlyPaired w p W e k) :
    2 ≤ ((firstCopyInterface w p W e v).filter fun a => a.1.1 = k).card :=
  (partial_cut_two_le w p W hrow hk hp e hpartial).trans (first_partner_row_cut_le_interface w p W hrow hk hp e)

/-- The target copy has at most one tree partly used by a confined source.
For the other tree the whole row set lies on one side of the two-slot interface. -/
theorem first_minimum_target_one_partial_tree (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e v : Fin 8) (hev : v ≠ e)
    (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = v → copyOf b.1 = v → a.1 = b.1) :
    ¬ (firstTreePartlyPaired w p W e (copyFirstTree v) ∧ firstTreePartlyPaired w p W e (copySecondTree v)) := by
  rintro ⟨h₁,h₂⟩
  let A := firstCopyInterface w p W e v
  let B := A.filter fun a => a.1.1 = copyFirstTree v
  let C := A.filter fun a => a.1.1 = copySecondTree v
  have hB : 2 ≤ B.card := partial_needs_two w p W hrow ((copy_eq_iff _ _).mpr (Or.inl rfl)) hp e h₁
  have hC : 2 ≤ C.card := partial_needs_two w p W hrow ((copy_eq_iff _ _).mpr (Or.inr rfl)) hp e h₂
  have hd : Disjoint B C := Finset.disjoint_left.mpr fun a hb hc =>
    copy_trees_ne v ((Finset.mem_filter.mp hb).2.symm.trans (Finset.mem_filter.mp hc).2)
  have hsub : B∪C ⊆ A := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at h
  have hi : A.card ≤ 2 := first_minimum_copy_interface_le_two w p hp W e v hev send hrow
  omega

private theorem sees_source (a : slots w) (e : Fin 8) (he : copyOf (W.mate a).1.1 = e) :
    Quotient.mk p.circle (slotCircle (fun i => (w i).val) a) ∈ firstCopyColumns w p e := by
  have h := key_mem_copy w p (W.mate a)
  rw [he,show Quotient.mk p.circle (slotCircle (fun i => (w i).val) (W.mate a)) = _ from W.mate_circle_class a] at h
  exact h

/-- The source cannot send its whole slot set into just one tree of a
row-disjoint partner. The average of two source slots per column saturates
a single target tree's column capacities, whereas its boundary has degree one. -/
theorem first_minimum_copy_ne_single_target (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e v : Fin 8) (hev : v ≠ e) (k : Pos) (hk : copyOf k = v)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = v → copyOf b.1 = v → a.1 = b.1) :
    ¬ (∀ a : slots w, copyOf a.1.1 = e → (W.mate a).1.1 = k) := by
  intro single
  let C := firstCopyColumns w p e
  let A := copySlots w e
  let B := firstTreeColumnSlots w p k C
  have send (a : slots w) (ha : copyOf a.1.1 = e) : copyOf (W.mate a).1.1 = v := (congrArg copyOf (single a ha)).trans hk
  have hA : A.card = 2*C.card := copy_two_slots_per_class w p hp W e fun a ha => (send a ha).trans_ne hev
  have sub : A.image W.mate ⊆ B := by
    intro a ha
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ha
    have he : copyOf s.1.1 = e := (Finset.mem_filter.mp hs).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,single s he,sees_source w p W _ e (by rw [W.mate_involutive]; exact he)⟩
  have upper := first_tree_boundary_slot_bound w p k C
  change B.card+(if Quotient.mk p.circle ⟨k,(shapes w k).left⟩ ∈ C then 1 else 0) ≤ 2*C.card at upper
  have hc : (A.image W.mate).card = A.card := Finset.card_image_of_injective _ W.mate.injective
  have heq : A.image W.mate = B := Finset.eq_of_subset_of_card_le sub (by omega)
  have hb : ∀ a ∈ B, copyOf (W.mate a).1.1 = e := by
    intro a ha
    rw [←heq] at ha
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ha
    rw [W.mate_involutive]
    exact (Finset.mem_filter.mp hs).2
  have hempty : (firstCopyInterface w p W e v).filter (fun a => a.1.1 = k) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨hI,hk'⟩ := Finset.mem_filter.mp ha
    obtain ⟨hC,hout⟩ := Finset.mem_filter.mp hI
    exact hout (hb a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk',(Finset.mem_filter.mp hC).2⟩))
  have noPart : ¬firstTreePartlyPaired w p W e k := by
    intro hh
    have h := partial_needs_two w p W hrow hk hp e hh
    rw [hempty,Finset.card_empty] at h
    omega
  have inbound : ∃ s c l, copyOf (W.mate (atSlot w k s c l)).1.1 = e := by
    let j := copyFirstTree e
    let r := encodedRootRow (fun i => (w i).val) j
    obtain ⟨c,hc⟩ := Cactus.encode_square_not_isolated (w j).val r
    let a := atSlot w j r c ⟨0,Nat.pos_of_ne_zero hc⟩
    have ha : copyOf a.1.1 = e := (copy_eq_iff j e).mpr (Or.inl rfl)
    have hpair : copyOf (W.mate (W.mate a)).1.1 = e := by rw [W.mate_involutive]; exact ha
    rcases hdef : W.mate a with ⟨⟨k',s',c'⟩,l'⟩
    have hes := single a ha
    rw [hdef] at hes
    have he : k' = k := hes
    subst k'
    rw [hdef] at hpair
    exact ⟨s',c',l',hpair⟩
  have allin (s c l) : copyOf (W.mate (atSlot w k s c l)).1.1 = e := by
    by_contra hn
    exact noPart ⟨inbound,s,c,l,hn⟩
  obtain ⟨s,hs⟩ := Cactus.encode_circle_not_isolated (w k).val (shapes w k).left
  let a := atSlot w k s (shapes w k).left ⟨0,Nat.pos_of_ne_zero hs⟩
  have hl : Quotient.mk p.circle ⟨k,(shapes w k).left⟩ ∈ C := sees_source w p W a e (allin _ _ _)
  rw [ite_eq_left hl] at upper
  have hcard := Finset.card_le_card sub
  omega

/-- A row-disjoint destination contains one complete tree matched into the
source. The other target tree also sends slots into the source, and only it
can be split across source and remainder. -/
theorem first_minimum_copy_full_target_tree (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e v : Fin 8) (hev : v ≠ e)
    (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = v → copyOf b.1 = v → a.1 = b.1) :
    (∀ k : Pos, copyOf k = v → ∃ s c l, copyOf (W.mate (atSlot w k s c l)).1.1 = e) ∧
    ∃ k : Pos, copyOf k = v ∧ ∀ s c l, copyOf (W.mate (atSlot w k s c l)).1.1 = e := by
  let j := copyFirstTree v
  let k := copySecondTree v
  have hj : copyOf j = v := (copy_eq_iff j v).mpr (Or.inl rfl)
  have hk : copyOf k = v := (copy_eq_iff k v).mpr (Or.inr rfl)
  have both (u t : Pos) (ht : copyOf t = v)
      (exhaust : ∀ a : Pos, copyOf a = v → a = u ∨ a = t) :
      ∃ s c l, copyOf (W.mate (atSlot w u s c l)).1.1 = e := by
    by_contra hn
    apply first_minimum_copy_ne_single_target w p W hp e v hev t ht hrow
    intro a ha
    rcases exhaust _ (send a ha) with he | he
    · exfalso
      have hpair : copyOf (W.mate (W.mate a)).1.1 = e := by rw [W.mate_involutive]; exact ha
      rcases hdef : W.mate a with ⟨⟨u',s,c⟩,l⟩
      rw [hdef] at he
      have he' : u' = u := he
      subst u'
      rw [hdef] at hpair
      exact hn ⟨s,c,l,hpair⟩
    · exact he
  have h₁ := both j k hk fun a ha => (copy_eq_iff a v).mp ha
  have h₂ := both k j hj fun a ha => ((copy_eq_iff a v).mp ha).symm
  constructor
  · intro u hu
    rcases (copy_eq_iff u v).mp hu with rfl | rfl
    · exact h₁
    · exact h₂
  · have h := first_minimum_target_one_partial_tree w p W hp e v hev send hrow
    by_cases whole : ∀ s c l, copyOf (W.mate (atSlot w j s c l)).1.1 = e
    · exact ⟨j,hj,whole⟩
    · push Not at whole
      refine ⟨k,hk,fun s c l => ?_⟩
      by_contra hn
      exact h ⟨⟨h₁,whole⟩,h₂,s,c,l,hn⟩

/-- In the row-disjoint case two different source copies each match into
a single partner through at most two leftover slots on their columns.
Both partner trees meet the source and one is completely paired into it. -/
theorem first_minimum_two_copy_peels (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1) :
    ∃ i j : Fin 8, i ≠ j ∧ ∀ e ∈ ({i,j} : Finset (Fin 8)), ∃ v : Fin 8, v ≠ e ∧
      (∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v) ∧
      (firstCopyInterface w p W e v).card ≤ 2 ∧
      (∀ k : Pos, copyOf k = v → ∃ s c l, copyOf (W.mate (atSlot w k s c l)).1.1 = e) ∧
      ∃ k : Pos, copyOf k = v ∧ ∀ s c l, copyOf (W.mate (atSlot w k s c l)).1.1 = e := by
  obtain ⟨i,j,hne,h⟩ := first_minimum_two_copy_partners w p W hp
  refine ⟨i,j,hne,fun e he => ?_⟩
  rcases h e he with ⟨a,b,hab,ha,hb,hn⟩ | ⟨v,hv,send⟩
  · exact False.elim (hn (hrow a b hab (ha.trans hb.symm)))
  · have hsend (a : slots w) (ha : copyOf a.1.1 = e) : copyOf (W.mate a).1.1 = v :=
      send a.1.1 ha a.1.2.1 a.1.2.2 a.2
    have hr (a b : SquareOccurrence (shapes w)) (hab : p.square.r a b) (ha : copyOf a.1 = v) (hb : copyOf b.1 = v) :
        a.1 = b.1 := hrow a b hab (ha.trans hb.symm)
    exact ⟨v,hv,hsend,first_minimum_copy_interface_le_two w p hp W e v hv hsend hr,
      first_minimum_copy_full_target_tree w p W hp e v hv hsend hr⟩

/-- The row at the left boundary supplies one reference bit for the cut code. -/
noncomputable def firstCutRoot (t : DerivationTree) : Fin (Cactus.encode t).squares :=
  (Cactus.encode_circle_not_isolated t (Cactus.encode t).toShape.left).choose

/-- A binary row coloring on a connected encoded tree is determined by
one row bit and the set of columns that see both colors. -/
theorem first_row_cut_injective (t : DerivationTree) :
    Function.Injective (fun b : Fin (Cactus.encode t).squares → Bool => (b (firstCutRoot t), firstRowCut t b)) := by
  intro b d h
  let T := (Cactus.encode t).toShape
  have root := congrArg Prod.fst h
  have cuts := congrArg Prod.snd h
  have classify (q : Fin T.squares → Bool) (c : Fin T.circles) (s u : Fin T.squares)
      (hs : 0 < T.index s c) (hu : 0 < T.index u c) (hsu : s ≠ u) :
      c ∈ firstRowCut t q ↔ q s ≠ q u := by
    have cover (a : Fin T.squares) (ha : 0 < T.index a c) : a = s ∨ a = u := by
      by_contra! hne
      have hupper : (∑ z, T.index z c) ≤ 2 := encoded_column_sum_le_two t c
      have hlow := circlePort_three_terms_le_sum (fun z => T.index z c) a s u hne.1 hne.2 hsu
      omega
    constructor
    · intro hm hh
      obtain ⟨i,j,hi,hj,hij⟩ := (Finset.mem_filter.mp hm).2
      rcases cover i hi with rfl | rfl <;> rcases cover j hj with rfl | rfl <;> exact hij (by simp_all)
    · exact fun hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,u,hs,hu,hq⟩
  have spread (c : Fin T.circles) (s u : Fin T.squares) (hs : T.index s c ≠ 0) (hu : T.index u c ≠ 0)
      (heq : b s = d s) : b u = d u := by
    by_cases he : s = u
    · exact he ▸ heq
    have hm : c ∈ firstRowCut t b ↔ c ∈ firstRowCut t d := by change firstRowCut t b = firstRowCut t d at cuts; rw [cuts]
    rw [classify b c s u (Nat.pos_of_ne_zero hs) (Nat.pos_of_ne_zero hu) he,
      classify d c s u (Nat.pos_of_ne_zero hs) (Nat.pos_of_ne_zero hu) he] at hm
    rw [heq] at hm
    cases h₁ : d s <;> cases h₂ : b u <;> cases h₃ : d u <;> simp_all
  let agree : T.Vertex → Prop := fun v => match v with
    | .inl s => b s = d s
    | .inr c => ∀ s, T.index s c ≠ 0 → b s = d s
  have step (y z : T.Vertex) (hadj : T.Adjacent y z) (ih : agree y) : agree z := by
    cases y with
    | inl a =>
      cases z with
      | inl u => exact False.elim hadj
      | inr c => exact fun u hu => spread c a u hadj hu ih
    | inr c =>
      cases z with
      | inl u => exact ih u hadj
      | inr v => exact False.elim hadj
  have reach (v : T.Vertex) : agree v := by
    induction CactusSeparatorProof.encode_connected t v with
    | refl =>
      intro s hs
      exact spread T.left (firstCutRoot t) s (Cactus.encode_circle_not_isolated t T.left).choose_spec hs root
    | tail _ he ih => exact step _ _ he ih
  funext s
  exact reach (.inl s)

/-- In a partial target tree the mask of source rows has precisely two cut columns. -/
theorem first_partner_row_cut_card_two (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e v : Fin 8) (hev : v ≠ e)
    (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = v → copyOf b.1 = v → a.1 = b.1)
    {k : Pos} (hk : copyOf k = v) (hpartial : firstTreePartlyPaired w p W e k) :
    (firstRowCut (w k).val (firstPartnerRowBit w p W e k)).card = 2 := by
  have hi := first_partner_row_cut_le_interface w p W hrow hk hp e
  have hf := Finset.card_filter_le (firstCopyInterface w p W e v) (fun a : slots w => a.1.1 = k)
  have hu := first_minimum_copy_interface_le_two w p hp W e v hev send hrow
  exact Nat.le_antisymm (hi.trans (hf.trans hu)) (partial_cut_two_le w p W hrow hk hp e hpartial)

/-- All the row masks that can occur in a partial partner tree fit in a set
of size at most twice the number of unordered pairs of its columns. -/
theorem first_partial_row_masks_card (t : DerivationTree) :
    (Finset.univ.filter (fun b : Fin (Cactus.encode t).squares → Bool => (firstRowCut t b).card = 2)).card ≤
      2 * (Cactus.encode t).toShape.circles.choose 2 := by
  let S := Finset.univ.filter (fun b : Fin (Cactus.encode t).squares → Bool => (firstRowCut t b).card = 2)
  let U := (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset (Fin (Cactus.encode t).toShape.circles)).powersetCard 2
  let encode := fun b : Fin (Cactus.encode t).squares → Bool => (b (firstCutRoot t), firstRowCut t b)
  have hs : S.image encode ⊆ U := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_filter.mp hb).2⟩⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ (first_row_cut_injective t)] at hc
  simpa only [U, Finset.card_product,Finset.card_univ,Fintype.card_bool,Finset.card_powersetCard,Fintype.card_fin] using hc

private noncomputable def slotsOutsideMask (k : Pos) (b : Fin (shapes w k).squares → Bool) : Finset (slots w) :=
  Finset.univ.filter fun a => ∃ s c l, a = atSlot w k s c l ∧ b s = false

private noncomputable def treeRemainderMasks (k : Pos) : Finset (Finset (slots w)) :=
  (Finset.univ.filter fun b => (firstRowCut (w k).val b).card = 2).image (slotsOutsideMask w k)

/-- A fixed list of possible entire remainders of the target copy. It
depends only on the two target trees, even when the source cost changes. -/
noncomputable def firstTargetRemainders (v : Fin 8) : Finset (Finset (slots w)) :=
  insert ∅ (treeRemainderMasks w (copyFirstTree v) ∪ treeRemainderMasks w (copySecondTree v))

/-- An empty remainder costs one possibility. Every nonempty remainder
is a two-cut row subset of exactly one of the two target trees. -/
theorem first_target_remainders_card (v : Fin 8) :
    (firstTargetRemainders w v).card ≤ 1 + 2 * ((shapes w (copyFirstTree v)).circles.choose 2 +
      (shapes w (copySecondTree v)).circles.choose 2) := by
  have tree (k : Pos) : (treeRemainderMasks w k).card ≤ 2 * (shapes w k).circles.choose 2 :=
    Finset.card_image_le.trans (first_partial_row_masks_card (w k).val)
  have hi := Finset.card_insert_le (∅ : Finset (slots w))
    (treeRemainderMasks w (copyFirstTree v) ∪ treeRemainderMasks w (copySecondTree v))
  have hu := Finset.card_union_le (treeRemainderMasks w (copyFirstTree v)) (treeRemainderMasks w (copySecondTree v))
  have h₁ := tree (copyFirstTree v)
  have h₂ := tree (copySecondTree v)
  unfold firstTargetRemainders
  omega

theorem first_copy_remainder_mem_target (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e v : Fin 8) (hev : v ≠ e)
    (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = v → copyOf b.1 = v → a.1 = b.1) :
    firstCopyRemainder w p W e v ∈ firstTargetRemainders w v := by
  let R := firstCopyRemainder w p W e v
  rcases R.eq_empty_or_nonempty with h | h
  · exact Finset.mem_insert.mpr (Or.inl h)
  obtain ⟨⟨⟨k,s,c⟩,l⟩,hm⟩ := h
  have hk : copyOf k = v := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
  have hno : copyOf (W.mate (atSlot w k s c l)).1.1 ≠ e := (Finset.mem_filter.mp hm).2
  obtain ⟨both,full,hfull,allin⟩ := first_minimum_copy_full_target_tree w p W hp e v hev send hrow
  have hne : k ≠ full := by rintro rfl; exact hno (allin _ _ _)
  have hpartial : firstTreePartlyPaired w p W e k := ⟨both k hk,s,c,l,hno⟩
  let b := firstPartnerRowBit w p W e k
  have hbit (z t m) : b z = decide (copyOf (W.mate (atSlot w k z t m)).1.1 = e) :=
    congrArg (fun v : Fin 8 => decide (v = e)) (row_copy_mate w p W hrow hk hp z _ t _ m)
  have hR : R = slotsOutsideMask w k b := by
    ext ⟨⟨j,z,t⟩,m⟩
    constructor
    · intro hmem
      have hj : copyOf j = v := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
      have hout : copyOf (W.mate (atSlot w j z t m)).1.1 ≠ e := (Finset.mem_filter.mp hmem).2
      rcases two_blocks_exhaust (hk.trans hfull.symm) (hk.trans hj.symm) hne with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,t,m,rfl,by simp [hbit z t m,hout]⟩
      · exact False.elim (hout (allin _ _ _))
    · intro hmem
      obtain ⟨u,d,n,he,hb⟩ := (Finset.mem_filter.mp hmem).2
      rw [he]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,
        fun ha => by simp [hbit u d n,ha] at hb⟩
  have hr : R ∈ treeRemainderMasks w k := Finset.mem_image.mpr ⟨b,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,first_partner_row_cut_card_two w p W hp e v hev send hrow hk hpartial⟩,hR.symm⟩
  apply Finset.mem_insert.mpr
  right
  rcases (copy_eq_iff k v).mp hk with rfl | rfl
  · exact Finset.mem_union_left _ hr
  · exact Finset.mem_union_right _ hr

/-- A partial partner tree must have two different branching columns which
both occur in the source. An ear has only one, forcing the whole partner to
send its slots back to the source. -/
theorem first_single_branch_partner_returns (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e v : Fin 8) (hev : v ≠ e)
    (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = v → copyOf b.1 = v → a.1 = b.1)
    (x : Quotient p.circle) (hx : ∀ y, e ∈ classCopies p.circle (fun a => copyOf a.1) y →
      2 < (classCopies p.circle (fun a => copyOf a.1) y).card → y = x) :
    ∀ a : slots w, copyOf a.1.1 = v → copyOf (W.mate a).1.1 = e := by
  rintro ⟨⟨k,s,c⟩,l⟩ hk
  obtain ⟨both,_⟩ := first_minimum_copy_full_target_tree w p W hp e v hev send hrow
  by_contra hout
  have hm : firstTreePartlyPaired w p W e k := ⟨both k hk,s,c,l,hout⟩
  let B := firstPartnerRowBit w p W e k
  let D := firstRowCut (w k).val B
  have bit (s c l) : B s = decide (copyOf (W.mate (atSlot w k s c l)).1.1 = e) :=
    congrArg (fun v : Fin 8 => decide (v = e)) (row_copy_mate w p W hrow hk hp s _ c _ l)
  have extMate (a : slots w) (ha : copyOf a.1.1 = v) : copyOf (W.mate a).1.1 ≠ copyOf a.1.1 :=
    fun h => W.mate_block_ne a (hrow _ _ (Quotient.exact (W.mate_square_class a)) (h.trans ha) ha)
  have pin (t : Fin (shapes w k).circles) (ht : t ∈ D) : Quotient.mk p.circle ⟨k,t⟩ = x := by
    obtain ⟨r,u,hr,hu,hd⟩ := (Finset.mem_filter.mp ht).2
    change B r ≠ B u at hd
    let a := atSlot w k r t ⟨0,hr⟩
    let b := atSlot w k u t ⟨0,hu⟩
    have ha := bit r t (⟨0,hr⟩ : Fin ((shapes w k).index r t))
    have hb := bit u t (⟨0,hu⟩ : Fin ((shapes w k).index u t))
    let d (z : slots w) := copyOf (W.mate z).1.1
    change B r = decide (d a = e) at ha
    change B u = decide (d b = e) at hb
    have touch (z : slots w) : d z ∈ classCopies p.circle (fun i => copyOf i.1)
        (Quotient.mk p.circle (slotCircle (fun i => (w i).val) z)) := by
      have hz := mem_copySupport p.circle Sigma.fst (slotCircle (fun i => (w i).val) (W.mate z))
      rw [show Quotient.mk p.circle (slotCircle (fun i => (w i).val) (W.mate z)) = _ from W.mate_circle_class z] at hz
      exact hz
    apply hx
    · by_cases h : d a = e
      · exact h ▸ touch a
      · have he : d b = e := by by_contra hn; exact hd (by simp [ha,hb,h,hn])
        exact he ▸ touch b
    · by_contra! hsmall
      have same : d a = d b := first_external_mate_step w p hp W ⟨rfl,Or.inr ⟨rfl,hsmall⟩⟩
        (extMate a hk) (extMate b hk)
      exact hd (by rw [ha,hb,same])
  have one : D.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
    p.circle_injective k a b (Quotient.exact ((pin a ha).trans (pin b hb).symm))
  have two : D.card = 2 := first_partner_row_cut_card_two w p W hp e v hev send hrow hk hm
  omega

private theorem copy_classes_in_partner (e v : Fin 8)
    (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v) :
    (∀ y, e ∈ classCopies p.square (fun a => copyOf a.1) y → v ∈ classCopies p.square (fun a => copyOf a.1) y) ∧
    (∀ y, e ∈ classCopies p.circle (fun a => copyOf a.1) y → v ∈ classCopies p.circle (fun a => copyOf a.1) y) := by
  constructor
  · intro y hy
    simp only [classCopies,Finset.mem_filter,Finset.mem_univ,true_and] at hy ⊢
    obtain ⟨⟨k,s⟩,h,hk⟩ := hy
    obtain ⟨c,hc⟩ := Cactus.encode_square_not_isolated (w k).val s
    let a := atSlot w k s c ⟨0,Nat.pos_of_ne_zero hc⟩
    exact ⟨_,(W.mate_square_class a).trans h,send a hk⟩
  · intro y hy
    simp only [classCopies,Finset.mem_filter,Finset.mem_univ,true_and] at hy ⊢
    obtain ⟨⟨k,c⟩,h,hk⟩ := hy
    obtain ⟨s,hs⟩ := Cactus.encode_circle_not_isolated (w k).val c
    let a := atSlot w k s c ⟨0,Nat.pos_of_ne_zero hs⟩
    exact ⟨_,(W.mate_circle_class a).trans h,send a hk⟩

private theorem copies_eq_pair {S : Finset (Fin 8)} {e v : Fin 8} (hev : v ≠ e)
    (hs : S.card ≤ 2) (he : e ∈ S) (hv : v ∈ S) : S = {e,v} := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.insert_subset he (Finset.singleton_subset_iff.mpr hv))
  simpa [Ne.symm hev] using hs

/-- After a reciprocal pair at a single-branch source is removed, at most
one quotient column meets the remaining copies, and no quotient row does. -/
theorem first_single_branch_pair_separation (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (e v : Fin 8) (hev : v ≠ e)
    (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v)
    (back : ∀ a : slots w, copyOf a.1.1 = v → copyOf (W.mate a).1.1 = e)
    (x : Quotient p.circle) (hx : ∀ y, e ∈ classCopies p.circle (fun a => copyOf a.1) y →
      2 < (classCopies p.circle (fun a => copyOf a.1) y).card → y = x) :
    (∀ y, (e ∈ classCopies p.square (fun a => copyOf a.1) y ∨ v ∈ classCopies p.square (fun a => copyOf a.1) y) →
      classCopies p.square (fun a => copyOf a.1) y = {e,v}) ∧
    (∀ y, y ≠ x → (e ∈ classCopies p.circle (fun a => copyOf a.1) y ∨ v ∈ classCopies p.circle (fun a => copyOf a.1) y) →
      classCopies p.circle (fun a => copyOf a.1) y = {e,v}) := by
  have es := copy_classes_in_partner w p W e v send
  have vs := copy_classes_in_partner w p W v e back
  constructor
  · intro y hy
    have he := hy.elim id (vs.1 y)
    exact copies_eq_pair hev ((first_minimum_copy_budget w p hp).1 y) he (es.1 y he)
  · intro y hne hy
    have he := hy.elim id (vs.2 y)
    exact copies_eq_pair hev (Nat.le_of_not_gt fun ht => hne (hx y he ht)) he (es.2 y he)

/-- Every row-disjoint minimum pattern has two distinct ear copies with
mutually paired partners of exactly the same total tree cost. The two ears
may be partners of each other. -/
theorem first_minimum_two_mutual_partners (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1) :
    ∃ i j : Fin 8, i ≠ j ∧ ∀ e ∈ ({i,j} : Finset (Fin 8)), ∃ v : Fin 8, v ≠ e ∧
      (∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v) ∧
      (∀ a : slots w, copyOf a.1.1 = v → copyOf (W.mate a).1.1 = e) ∧
      firstCopyCost (fun k => (w k).val) e = firstCopyCost (fun k => (w k).val) v := by
  obtain ⟨i,j,hne,h⟩ := first_minimum_two_marked_copy_partners w p W hp
  refine ⟨i,j,hne,fun e he => ?_⟩
  obtain ⟨x,hx,branch⟩ := h e he
  rcases branch with ⟨a,b,hab,ha,hb,hn⟩ | ⟨v,hv,send⟩
  · exact False.elim (hn (hrow a b hab (ha.trans hb.symm)))
  · have hsend (a : slots w) (ha : copyOf a.1.1 = e) : copyOf (W.mate a).1.1 = v :=
      send a.1.1 ha a.1.2.1 a.1.2.2 a.2
    have hr (a b : SquareOccurrence (shapes w)) (hab : p.square.r a b) (ha : copyOf a.1 = v) (hb : copyOf b.1 = v) :
        a.1 = b.1 := hrow a b hab (ha.trans hb.symm)
    have back := first_single_branch_partner_returns w p W hp e v hv hsend hr x hx
    exact ⟨v,hv,hsend,back,Nat.le_antisymm (first_copy_destination_cost w p W e v hsend).1
      (first_copy_destination_cost w p W v e back).1⟩

/-- The sum of leaf counts of the two derivation trees in a copy. -/
def firstCopyLeaves (ts : Pos → DerivationTree) (e : Fin 8) : ℕ :=
  ∑ k, if copyOf k = e then (ts k).leafCount else 0

private noncomputable def doubleSlots (e : Fin 8) : Finset (slots w) :=
  Finset.univ.filter fun a => copyOf a.1.1 = e ∧ (shapes w a.1.1).index a.1.2.1 a.1.2.2 = 2

private theorem copy_double_slots_card (e : Fin 8) :
    (doubleSlots w e).card = 2 * firstCopyLeaves (fun k => (w k).val) e := by
  simp only [doubleSlots,Finset.card_filter,Fintype.sum_sigma,Fintype.sum_prod_type,firstCopyLeaves,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : copyOf k = e
  · simp only [hk,true_and,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    rw [←Cactus.encode_indexTwoCount (w k).val]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : (shapes w k).index s c = 2
    · simp [h,shapes,Shapes] at *
    · simp [h,shapes,Shapes] at *
  · simp [hk]

/-- Under row disjointness an individual Wick mate preserves the Fourier
index of its original incidence. -/
theorem first_minimum_mate_index_eq (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1) (a : slots w) :
    (shapes w a.1.1).index a.1.2.1 a.1.2.2 =
      (shapes w (W.mate a).1.1).index (W.mate a).1.2.1 (W.mate a).1.2.2 := by
  let b := W.mate a
  have hsq := Quotient.exact (W.mate_square_class a).symm
  obtain ⟨c,hc,hm⟩ := first_minimum_row_transport w p hp hrow (W.mate_block_ne a).symm a.1.2.1 b.1.2.1 hsq a.1.2.2
    (Nat.zero_lt_of_lt a.2.isLt)
  have he : c = b.1.2.2 := p.circle_injective _ _ _ (p.circle.trans (p.circle.symm hc)
    (Quotient.exact (W.mate_circle_class a).symm))
  exact he ▸ hm

/-- A mutually matched copy pair has identical total leaf counts as well as
identical costs. This preserves the exponential Wick normalization. -/
theorem first_mutual_partner_leaves (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1) (e v : Fin 8)
    (send : ∀ a : slots w, copyOf a.1.1 = e → copyOf (W.mate a).1.1 = v)
    (back : ∀ a : slots w, copyOf a.1.1 = v → copyOf (W.mate a).1.1 = e) :
    firstCopyLeaves (fun k => (w k).val) e = firstCopyLeaves (fun k => (w k).val) v := by
  have sub (u t : Fin 8) (h : ∀ a : slots w, copyOf a.1.1 = u → copyOf (W.mate a).1.1 = t) :
      (doubleSlots w u).image W.mate ⊆ doubleSlots w t := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hu,hi⟩ := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h a hu,(first_minimum_mate_index_eq w p W hp hrow a).symm.trans hi⟩
  have upper := Finset.card_le_card (sub e v send)
  have lower := Finset.card_le_card (sub v e back)
  simp only [Finset.card_image_of_injective _ W.mate.injective, copy_double_slots_card] at upper lower
  omega

/-- Distinct total costs on the eight copies exclude the entire row-disjoint
minimum-pattern stratum before any summation over column relations. -/
theorem first_no_row_disjoint_minimum_of_distinct_costs
    (hd : Function.Injective (firstCopyCost (fun k => (w k).val)))
    (hrow : ∀ a b, p.square.r a b → copyOf a.1 = copyOf b.1 → a.1 = b.1) :
    p ∉ minimumNativePatterns (q:=4) (n:=0) _ := by
  intro hp
  obtain ⟨_,_,_,⟨W⟩⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨i,j,_,partners⟩ := first_minimum_two_mutual_partners w p W hp hrow
  obtain ⟨v,hv,_,_,he⟩ := partners i (Finset.mem_insert_self i {j})
  exact hv (hd he).symm

end EllipsoidFitting.Roadmap.ShortCollision
