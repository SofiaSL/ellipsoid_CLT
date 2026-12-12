import roadmap.critical_escape_neighbor_fourth
import graph.cactus_separator

/-! # Interior column pins forced by a change of Wick partner

In a tree with regular rows a change of Wick partner forces at least two
exceptional interior columns. An alternating head then has a third
exceptional column at its boundary.

The first part uses the cactus separator to locate the two interior pins.
The tail section uses the same separator to confine a head paired with its
own tail to the first original tail factor. The last two parts count head
pins and prove that every minimum pattern above fourteen incidences must
have a head with the same partner on every row.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ActualMixedCollision CorePhysical HorizontalPins CactusSeparatorProof

variable {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree} {C flip : Fin 4 → Bool}
variable {p : TraceOverlapPattern (Shapes ts)}

open private slot_groups from graph.polynomial.horizontal.chain_pairs

private noncomputable def seedSlot (k : Fin (4*(n+2))) (s : Fin (Shapes ts k).squares) :
    FourierSlotOccurrence (Shapes ts) :=
  let H := Cactus.encode_square_not_isolated (ts k) s
  ⟨⟨k,s,H.choose⟩,⟨0,Nat.pos_of_ne_zero H.choose_spec⟩⟩

/-- The mate group of an arbitrary distinguished slot of a row in the tree. -/
noncomputable def treeRowPartner (flip : Fin 4 → Bool) (W : OverlapWickWitness p)
    (k : Fin (4*(n+2))) (s : Fin (Shapes ts k).squares) : ProfileGroup :=
  chainSlotGroup flip (W.mate (seedSlot k s))

/-- Every slot in a regular row has the distinguished slot's partner group. -/
theorem treeRowPartner_eq_mate (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    (k : Fin (4*(n+2))) (s : Fin (Shapes ts k).squares) (t : Fin (Shapes ts k).circles)
    (i : Fin ((Shapes ts k).index s t))
    (hr : (nativeRowGroups flip (Quotient.mk p.square ⟨k,s⟩)).card ≤ 2) :
    treeRowPartner flip W k s = chainSlotGroup flip (W.mate ⟨⟨k,s,t⟩,i⟩) := by
  let a : FourierSlotOccurrence (Shapes ts) := ⟨⟨k,s,t⟩,i⟩
  let b := seedSlot (ts:=ts) k s
  have eqr := chainSlot_regular_groups h W a (.inl (chainRow a)) (Or.inl rfl) hr
  have hm := (slot_groups (p:=p) (flip:=flip) (W.mate b)).1
  rw [show chainRow (W.mate b) = chainRow a from W.mate_square_class b,eqr,
    Finset.mem_insert, Finset.mem_singleton] at hm
  exact hm.resolve_left (recoveredPatternSector_mate_group_ne h W b)

private theorem partner_eq_at_regular_column (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    (k : Fin (4*(n+2))) (s u : Fin (Shapes ts k).squares) (c : Fin (Shapes ts k).circles)
    (hs : 0 < (Shapes ts k).index s c) (hu : 0 < (Shapes ts k).index u c)
    (hr : ∀ r : Fin (Shapes ts k).squares, (nativeRowGroups flip (Quotient.mk p.square ⟨k,r⟩)).card ≤ 2)
    (hc : (nativeColGroups flip (Quotient.mk p.circle ⟨k,c⟩)).card ≤ 2) :
    treeRowPartner flip W k s = treeRowPartner flip W k u := by
  let a : FourierSlotOccurrence (Shapes ts) := ⟨⟨k,s,c⟩,⟨0,hs⟩⟩
  let b : FourierSlotOccurrence (Shapes ts) := ⟨⟨k,u,c⟩,⟨0,hu⟩⟩
  rw [treeRowPartner_eq_mate h W k s c ⟨0,hs⟩ (hr s),treeRowPartner_eq_mate h W k u c ⟨0,hu⟩ (hr u)]
  have eqc := chainSlot_regular_groups h W b (.inr (chainColumn b)) (Or.inr rfl) hc
  have hm := (slot_groups (p:=p) (flip:=flip) (W.mate a)).2
  rw [show chainColumn (W.mate a) = chainColumn b from W.mate_circle_class a,eqc,
    Finset.mem_insert, Finset.mem_singleton] at hm
  exact hm.resolve_left (recoveredPatternSector_mate_group_ne h W a)

/-- Exceptional columns strictly inside one tree, before quotienting its
indices to physical columns. The quotient is injective on this set. -/
noncomputable def treeInteriorPins (flip : Fin 4 → Bool) (p : TraceOverlapPattern (Shapes ts))
    (k : Fin (4*(n+2))) : Finset (Fin (Shapes ts k).circles) :=
  Finset.univ.filter fun c => c ≠ (Shapes ts k).left ∧ c ≠ (Shapes ts k).right ∧
    3 ≤ (nativeColGroups flip (Quotient.mk p.circle ⟨k,c⟩)).card

/-- A change of Wick partner inside a tree with regular rows forces two
distinct interior column pins. Both trace endpoints are excluded. -/
theorem two_interior_pins_of_treeRowPartner_ne (h : recoveredPatternSector ts C flip p)
    (W : OverlapWickWitness p) (k : Fin (4*(n+2)))
    (hr : ∀ r : Fin (Shapes ts k).squares, (nativeRowGroups flip (Quotient.mk p.square ⟨k,r⟩)).card ≤ 2)
    {s u : Fin (Shapes ts k).squares} (hne : treeRowPartner flip W k s ≠ treeRowPartner flip W k u) :
    2 ≤ (treeInteriorPins flip p k).card := by
  let T := Shapes ts k
  let color (r : Fin T.squares) (_ : Fin T.circles) := decide (treeRowPartner flip W k r = treeRowPartner flip W k s)
  have hrow (r : Fin T.squares) : ¬SquareMixed T color r := fun ⟨_,_,_,_,hm⟩ => hm rfl
  obtain ⟨a,ha⟩ := Cactus.encode_square_not_isolated (ts k) s
  obtain ⟨b,hb⟩ := Cactus.encode_square_not_isolated (ts k) u
  have hs := CactusSeparatorProof.cactus_two_color_separator (ts k) color
    ⟨s,a,u,b,Nat.pos_of_ne_zero ha,Nat.pos_of_ne_zero hb,by simp [color,Ne.symm hne]⟩
  have hz : (Finset.univ.filter (SquareMixed T color)).card = 0 := by simp [hrow]
  change 2 * (Finset.univ.filter (SquareMixed T color)).card + _ ≥ 2 at hs
  rw [hz,Nat.mul_zero,Nat.zero_add] at hs
  apply hs.trans (Finset.card_le_card _)
  intro c hc
  obtain ⟨v,w,hv,hw,hdiff⟩ := (Finset.mem_filter.mp hc).2
  change 0 < T.index v c at hv
  change 0 < T.index w c at hw
  have hroots := Cactus.encode_rootedBoundary (ts k)
  have no_boundary (hidx : ∀ r : Fin T.squares, T.index r c = if (r:ℕ)=0 then 1 else 0) : False := by
    have hv0 : (v:ℕ)=0 := by by_contra hn; simp [hidx v,hn] at hv
    have hw0 : (w:ℕ)=0 := by by_contra hn; simp [hidx w,hn] at hw
    exact hdiff (congrArg (fun x => color x c) (Fin.ext (hv0.trans hw0.symm)))
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_,?_⟩
  · rintro rfl; exact no_boundary fun r => (hroots r).1
  · rintro rfl; exact no_boundary fun r => (hroots r).2
  · by_contra! hsmall
    have he := partner_eq_at_regular_column h W k v w c hv hw hr (by omega)
    exact hdiff (by simp only [color,he])

/-- If a tree has at most one interior column pin and no exceptional row,
the same two groups make up every row, including its two boundary incidences. -/
theorem tree_rows_same_pair_of_at_most_one_interior_pin
    (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p) (k : Fin (4*(n+2)))
    (hr : ∀ r : Fin (Shapes ts k).squares, (nativeRowGroups flip (Quotient.mk p.square ⟨k,r⟩)).card ≤ 2)
    (hc : (treeInteriorPins flip p k).card ≤ 1) :
    ∃ v, v ≠ horizontalChainGroup flip k ∧ ∀ r : Fin (Shapes ts k).squares,
      nativeRowGroups flip (Quotient.mk p.square ⟨k,r⟩) = {horizontalChainGroup flip k, v} := by
  obtain ⟨s, _⟩ := Cactus.encode_circle_not_isolated (ts k) (Shapes ts k).left
  refine ⟨treeRowPartner flip W k s, recoveredPatternSector_mate_group_ne h W (seedSlot k s), ?_⟩
  intro r
  have he : treeRowPartner flip W k r = treeRowPartner flip W k s := by
    by_contra hn
    have := two_interior_pins_of_treeRowPartner_ne h W k hr hn
    omega
  exact (chainSlot_regular_groups h W (seedSlot k r) _ (Or.inl rfl) (hr r)).trans
    (congrArg (fun v => {horizontalChainGroup flip k, v}) he)

/-! ## Confinement across the first seam of a tail -/

section Tail

open HorizontalChainGeometry HorizontalChainLabelsExact FramedShape

/-- The only circle that the first tail factor shares with the rest of the
chain is its outgoing boundary. -/
theorem first_tail_circle_of_shared_placement {N : ℕ} (τ : Fin (N+1) → FramedShape)
    {j : Fin (N+1)} (hj : j ≠ 0) {a : Fin (τ 0).toShape.circles} {b : Fin (τ j).toShape.circles}
    (he : circlePlacement N τ ⟨0,a⟩ = circlePlacement N τ ⟨j,b⟩) : a = (τ 0).toShape.right := by
  cases N with
  | zero =>
    exact (hj (Fin.ext (by have := j.isLt; change j.val = 0; omega))).elim
  | succ N =>
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    have hv := congrArg Fin.val he
    change ((actualEmbedding (N+2) τ 0).circle a).val = ((actualEmbedding (N+2) τ j.succ).circle b).val at hv
    rw [actualEmbedding_zero_circle_val,actualEmbedding_succ_circle_val] at hv
    let e := (actualEmbedding (N+1) (fun i => τ i.succ) j).circle b
    change (if (a:ℕ)=0 then 0 else if (a:ℕ)=1 then 2 else (a:ℕ)+1) =
      (if (e:ℕ)=0 then 2 else if (e:ℕ)=1 then 1 else (e:ℕ) + ((τ 0).interior+1)) at hv
    have ha : (a:ℕ) < (τ 0).interior + 2 := a.isLt
    apply Fin.ext
    change (a:ℕ) = 1
    split_ifs at hv <;> omega

/-- If all incidences of each tree row land in one factor of an injectively
labeled tail chain, hitting its first factor forces the whole tree into that
factor. A change across the first seam would require two physical columns. -/
theorem tree_confined_to_first_tail_factor {A : Type*} {N : ℕ} (t : DerivationTree)
    (τ : Fin (N+1) → FramedShape) (head : Fin (Cactus.encode t).toShape.circles ↪ A)
    (tail : Fin (chain (List.ofFn τ)).toShape.circles → A)
    (htail : Function.Injective tail) (j : Fin (Cactus.encode t).toShape.squares → Fin (N+1))
    (hsupport : ∀ r c, 0 < (Cactus.encode t).toShape.index r c →
      ∃ b, head c = tail (circlePlacement N τ ⟨j r,b⟩)) (hfirst : ∃ r, j r = 0) :
    ∀ r, j r = 0 := by
  let T := (Cactus.encode t).toShape
  let color (r : Fin T.squares) (_ : Fin T.circles) := decide (j r = 0)
  intro u
  by_contra hu
  obtain ⟨s,hs⟩ := hfirst
  obtain ⟨a,ha⟩ := Cactus.encode_square_not_isolated t s
  obtain ⟨b,hb⟩ := Cactus.encode_square_not_isolated t u
  have sep := CactusSeparatorProof.cactus_two_color_separator t color
    ⟨s,a,u,b,Nat.pos_of_ne_zero ha,Nat.pos_of_ne_zero hb,by simp [color,hs,hu]⟩
  have hrow (r : Fin T.squares) : ¬SquareMixed T color r := fun ⟨_,_,_,_,hm⟩ => hm rfl
  have hz : (Finset.univ.filter (SquareMixed T color)).card = 0 := by simp [hrow]
  change 2 * (Finset.univ.filter (SquareMixed T color)).card + _ ≥ 2 at sep
  rw [hz,Nat.mul_zero,Nat.zero_add] at sep
  have glued {v w : Fin T.squares} {c : Fin T.circles} (hv : j v = 0) (hw : j w ≠ 0)
      (ha : 0 < T.index v c) (hb : 0 < T.index w c) :
      head c = tail (circlePlacement N τ ⟨0,(τ 0).toShape.right⟩) := by
    obtain ⟨a,ha⟩ := hsupport v c ha
    obtain ⟨b,hb⟩ := hsupport w c hb
    revert a
    rw [hv]
    intro a ha
    have ea := first_tail_circle_of_shared_placement τ hw (htail (ha.symm.trans hb))
    exact ea ▸ ha
  have label {c : Fin T.circles} (hc : CircleMixed T color c) :
      head c = tail (circlePlacement N τ ⟨0,(τ 0).toShape.right⟩) := by
    obtain ⟨v,w,hv,hw,hd⟩ := hc
    by_cases H : j v = 0
    · exact glued H (fun H' => hd (by simp [color,H,H'])) hv hw
    · exact glued (by by_contra H'; exact hd (by simp [color,H,H'])) H hw hv
  obtain ⟨c,hc,e,he,hce⟩ := Finset.one_lt_card.mp (by exact sep : 1 <
    (Finset.univ.filter (CircleMixed T color)).card)
  exact hce (head.injective ((label (Finset.mem_filter.mp hc).2).trans (label (Finset.mem_filter.mp he).2).symm))

open private circleMap_block from graph.polynomial.horizontal.chain

/-- The chronological position of a native tail factor. -/
def nativeTailBlock (flip : Fin 4 → Bool) (i : Fin 4) (j : Fin (n+1)) : Fin (4*(n+2)) :=
  finProdFinEquiv (i, if flip i then j.succ.rev else j.succ)

private theorem nativeTailBlock_injective (flip : Fin 4 → Bool) (i : Fin 4) :
    Function.Injective (nativeTailBlock (n:=n) flip i) := by
  intro a b hab
  have he := congrArg Prod.snd (finProdFinEquiv.injective hab)
  cases hi : flip i <;> simpa [hi] using he

private theorem tail_occurrence_placement (h : recoveredPatternSector ts C flip p)
    (i : Fin 4) (a : CircleOccurrence (Shapes ts)) (hg : horizontalChainGroup flip a.1 = (i,false)) :
    ∃ j : Fin (n+1), a.1 = nativeTailBlock flip i j ∧
      ∃ b, Quotient.mk p.circle a = horizontalTailCircleClasses h i
        (circlePlacement n (horizontalTailShapes ts flip i) ⟨j,b⟩) := by
  obtain ⟨⟨u,⟨l,b⟩⟩,rfl⟩ := (horizontalCopyCircleEquiv ts flip).surjective a
  rw [horizontalCopyCircle_group] at hg
  obtain ⟨rfl,hl⟩ := Prod.mk.inj hg
  have hl' : l ≠ 0 := by simpa using hl
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hl'
  exact ⟨j,circleMap_block ts flip u ⟨j.succ,b⟩,b,
    (horizontalTailCircleClasses_place h u ⟨j,b⟩).symm⟩

/-- If a tree's regular rows are paired with one tail, every mate of a
slot of that tree belongs to the first factor as soon as one of them does. -/
theorem tree_mates_in_first_tail_factor (h : recoveredPatternSector ts C flip p)
    (W : OverlapWickWitness p) (k : Fin (4*(n+2))) (i : Fin 4)
    (hr : ∀ r : Fin (Shapes ts k).squares, (nativeRowGroups flip (Quotient.mk p.square ⟨k,r⟩)).card ≤ 2)
    (hpair : ∀ r, treeRowPartner flip W k r = (i,false)) :
    let slot (r : Fin (Shapes ts k).squares) (c : Fin (Shapes ts k).circles)
        (z : Fin ((Shapes ts k).index r c)) : FourierSlotOccurrence (Shapes ts) := ⟨⟨k,r,c⟩,z⟩
    (∃ r c z, (W.mate (slot r c z)).1.1 = nativeTailBlock flip i 0) →
    ∀ r c z, (W.mate (slot r c z)).1.1 = nativeTailBlock flip i 0 := by
  intro slot hfirst
  let T := Shapes ts k
  let τ := horizontalTailShapes ts flip i
  let seed (r : Fin T.squares) := W.mate (seedSlot k r)
  have placed (r : Fin T.squares) := tail_occurrence_placement h i
    ⟨(seed r).1.1,(seed r).1.2.2⟩ (hpair r)
  let j (r : Fin T.squares) := (placed r).choose
  have block (r : Fin T.squares) (c : Fin T.circles) (z : Fin (T.index r c)) :
      (W.mate (slot r c z)).1.1 = nativeTailBlock flip i (j r) := by
    have hg := treeRowPartner_eq_mate h W k r c z (hr r)
    have hs : Quotient.mk p.square (slotSquare ts (seed r)) =
        Quotient.mk p.square (slotSquare ts (W.mate (slot r c z))) :=
      (W.mate_square_class (seedSlot k r)).trans (W.mate_square_class (slot r c z)).symm
    have he := recoveredPatternSector_chain_row h (slotSquare ts (seed r)) (slotSquare ts (W.mate (slot r c z))) hg hs
    exact (congrArg Sigma.fst he).symm.trans (placed r).choose_spec.1
  let head : Fin T.circles ↪ Quotient p.circle :=
    ⟨fun c => Quotient.mk p.circle ⟨k,c⟩,fun a b hab => p.circle_injective k a b (Quotient.exact hab)⟩
  have hj := tree_confined_to_first_tail_factor (ts k) τ head (horizontalTailCircleClasses h i)
    (horizontalTailCircleClasses h i).injective j (by
      intro r c hc
      let z : Fin (T.index r c) := ⟨0,hc⟩
      let a := W.mate (slot r c z)
      have hg : chainSlotGroup flip a = (i,false) :=
        (treeRowPartner_eq_mate h W k r c z (hr r)).symm.trans (hpair r)
      obtain ⟨l,hl,b,hb⟩ := tail_occurrence_placement h i ⟨a.1.1,a.1.2.2⟩ hg
      have he : l = j r := nativeTailBlock_injective flip i (hl.symm.trans (block r c z))
      subst l
      exact ⟨b,(W.mate_circle_class (slot r c z)).symm.trans hb⟩) (by
        obtain ⟨r,c,z,hz⟩ := hfirst
        exact ⟨r,nativeTailBlock_injective flip i ((block r c z).symm.trans hz)⟩)
  intro r c z
  exact (block r c z).trans (congrArg (nativeTailBlock flip i) (hj r))

/-- In a recovered copy, if every regular head row is paired with its own
tail, every Wick slot of the head lands in the first original tail factor. -/
theorem head_mates_in_first_factor_of_own_tail (h : recoveredPatternSector ts C flip p)
    (W : OverlapWickWitness p) (i : Fin 4) :
    let a := horizontalCopyCircleEquiv ts flip ⟨i,⟨0,(horizontalSourceShape ts flip i).toShape.right⟩⟩
    let k := a.1
    (∀ r : Fin (Shapes ts k).squares, (nativeRowGroups flip (Quotient.mk p.square ⟨k,r⟩)).card ≤ 2) →
    (∀ r, treeRowPartner flip W k r = (i,false)) →
    ∀ r c (z : Fin ((Shapes ts k).index r c)),
      (W.mate ⟨⟨k,r,c⟩,z⟩).1.1 = nativeTailBlock flip i 0 := by
  intro a k hr hp
  apply tree_mates_in_first_tail_factor h W k i hr hp
  obtain ⟨r,hrpos⟩ := Cactus.encode_circle_not_isolated (ts k) a.2
  let z : Fin ((Shapes ts k).index r a.2) := ⟨0,Nat.pos_of_ne_zero hrpos⟩
  let slot : FourierSlotOccurrence (Shapes ts) := ⟨⟨k,r,a.2⟩,z⟩
  let b := W.mate slot
  have hg : chainSlotGroup flip b = (i,false) :=
    (treeRowPartner_eq_mate h W k r a.2 z (hr r)).symm.trans (hp r)
  obtain ⟨l,hl,c,hc⟩ := tail_occurrence_placement h i ⟨b.1.1,b.1.2.2⟩ hg
  let τ := horizontalTailShapes ts flip i
  have glue : Quotient.mk p.circle a =
      horizontalTailCircleClasses h i (circlePlacement n τ ⟨0,(τ 0).toShape.left⟩) :=
    (Quotient.sound (h i).1.2).trans (horizontalTailCircleClasses_place h i ⟨0,(τ 0).toShape.left⟩).symm
  have eqp := (horizontalTailCircleClasses h i).injective (hc.symm.trans ((W.mate_circle_class slot).trans glue))
  have he := eqp.trans (actual_zero_left n τ)
  have hl0 := ((HorizontalJoin.actual_circle_left_iff n τ l c).mp he).1
  exact ⟨r,a.2,z,hl.trans (congrArg (nativeTailBlock flip i) hl0)⟩

end Tail
/-! ## The additional pin at a head boundary -/

section HeadPins

open private leftClass regular_partner head_boundary_partner from roadmap.critical_escape_fifth_anchors
open private traceJoin traceJoin_neighbors successor_last_copy from roadmap.critical_escape_boundary_incidence
open private row_regular_of_no_pins from roadmap.critical_escape_paired_fibers
open private group_at from graph.polynomial.horizontal.chain_factorials

/-- Position of the unique source tree of a copy in chronological order. -/
def nativeHeadBlock (flip : Fin 4 → Bool) (i : Fin 4) : Fin (4*(n+2)) :=
  finProdFinEquiv (i,if flip i then Fin.last (n+1) else 0)

private theorem head_group (flip : Fin 4 → Bool) (i : Fin 4) :
    horizontalChainGroup flip (nativeHeadBlock (n:=n) flip i) = (i,true) := by
  cases hv : flip i <;> simp [nativeHeadBlock,hv,group_at]

private theorem tree_boundary_partner (h : recoveredPatternSector ts C flip p) (W : OverlapWickWitness p)
    (k : Fin (4*(n+2)))
    (hregular : ∀ r : Fin (Shapes ts k).squares, (nativeRowGroups flip (Quotient.mk p.square ⟨k,r⟩)).card ≤ 2) :
    ∃ v, v ≠ horizontalChainGroup flip k ∧ v ∈ nativeColGroups flip (leftClass p k) ∧
      v ∈ nativeColGroups flip (traceJoin p k) := by
  let T := (Cactus.encode (ts k)).toShape
  obtain ⟨r,hl⟩ := Cactus.encode_circle_not_isolated (ts k) T.left
  have he : T.index r T.left = T.index r T.right := Cactus.encode_boundarySymmetric (ts k) r.val
  have hr' : T.index r T.right ≠ 0 := he ▸ hl
  let a : FourierSlotOccurrence (Shapes ts) := ⟨⟨k,r,T.left⟩,⟨0,Nat.pos_of_ne_zero hl⟩⟩
  let b : FourierSlotOccurrence (Shapes ts) := ⟨⟨k,r,T.right⟩,⟨0,Nat.pos_of_ne_zero hr'⟩⟩
  let s := chainRow (p:=p) a
  let u := horizontalChainGroup flip k
  let v := chainSlotGroup flip (W.mate a)
  have eqr : chainVertexGroups flip (.inl s : ChainVertex p) = {u,v} :=
    chainSlot_regular_groups h W a _ (Or.inl rfl) (hregular r)
  have hb := (slot_groups (p:=p) (flip:=flip) (W.mate b)).1
  rw [show chainRow (W.mate b) = s from W.mate_square_class b,eqr,Finset.mem_insert,Finset.mem_singleton] at hb
  have hother : chainSlotGroup flip (W.mate b)=v := hb.resolve_left (recoveredPatternSector_mate_group_ne h W b)
  have hal := (slot_groups (p:=p) (flip:=flip) (W.mate a)).2
  have hbr := (slot_groups (p:=p) (flip:=flip) (W.mate b)).2
  rw [show chainColumn (W.mate a) = chainColumn a from W.mate_circle_class a] at hal
  rw [show chainColumn (W.mate b) = chainColumn b from W.mate_circle_class b,hother] at hbr
  exact ⟨v,recoveredPatternSector_mate_group_ne h W a,hal,hbr⟩

private theorem one_head_boundary_pinned (h : recoveredPatternSector ts C (alternatingFlip 2) p)
    (W : OverlapWickWitness p) (i : Fin 4) :
    let k := nativeHeadBlock (n:=n) (alternatingFlip 2) i
    (∀ r : Fin (Shapes ts k).squares, (nativeRowGroups (alternatingFlip 2) (Quotient.mk p.square ⟨k,r⟩)).card ≤ 2) →
    3 ≤ (nativeColGroups (alternatingFlip 2) (leftClass p k)).card ∨
      3 ≤ (nativeColGroups (alternatingFlip 2) (traceJoin p k)).card := by
  intro k hregular
  let flip := alternatingFlip 2
  obtain ⟨v,hv,hl,hr'⟩ := tree_boundary_partner h W k hregular
  have hg : horizontalChainGroup flip k = (i,true) := head_group ..
  change v ≠ horizontalChainGroup flip k at hv
  rw [hg] at hv
  by_contra! hn
  have inner := tailInnerJoin_groups p flip i
  cases hi : alternatingFlip 2 i with
  | false =>
    let j := i - 1
    have step : ∀ i : Fin 4, alternatingFlip 2 i = false →
        alternatingFlip 2 (i-1) = true ∧ nextIndex (i-1) = i ∧ i ≠ i-1 := by decide
    obtain ⟨hj,hnj,hij⟩ := step i hi
    let k' := finProdFinEquiv (j,Fin.last (n+1))
    have hnk : nextIndex k' = k := by
      rw [successor_last_copy,hnj]
      simp [k,nativeHeadBlock,hi]
    have hjn : traceJoin p k' = leftClass p k := hnk ▸ Quotient.sound (p.trace_boundary k')
    have hg' : horizontalChainGroup flip k' = (j,true) := by simp [k',group_at,j,flip,hj]
    have he : tailInnerJoin p flip i = traceJoin p k := by simp [tailInnerJoin,flip,hi,k,nativeHeadBlock]
    rw [he] at inner
    have vo := regular_partner (by omega : (nativeColGroups (alternatingFlip 2) (traceJoin p k)).card ≤ 2)
      inner.1 inner.2 (by simp) hr' hv
    have adj := traceJoin_neighbors p flip k'
    rw [hnk,hg,hg',hjn] at adj
    have vj := regular_partner (by omega : (nativeColGroups (alternatingFlip 2) (leftClass p k)).card ≤ 2)
      adj.2 adj.1 (fun eq => hij (congrArg Prod.fst eq)) hl hv
    exact Bool.noConfusion (congrArg Prod.snd (vo.symm.trans vj))
  | true =>
    let j := nextIndex i
    have step : ∀ i : Fin 4, alternatingFlip 2 i = true →
        alternatingFlip 2 (nextIndex i) = false ∧ i ≠ nextIndex i := by decide
    obtain ⟨hj,hij⟩ := step i hi
    have hg' : horizontalChainGroup flip (nextIndex k) = (j,true) := by
      simp [k,nativeHeadBlock,hi,successor_last_copy,group_at,flip,j,hj]
    have he : tailInnerJoin p flip i = leftClass p k := by simp [tailInnerJoin,flip,hi,k,nativeHeadBlock]
    rw [he] at inner
    have vo := regular_partner (by omega : (nativeColGroups (alternatingFlip 2) (leftClass p k)).card ≤ 2)
      inner.1 inner.2 (by simp) hl hv
    have adj := traceJoin_neighbors p flip k
    rw [hg,hg'] at adj
    have vj := regular_partner (by omega : (nativeColGroups (alternatingFlip 2) (traceJoin p k)).card ≤ 2)
      adj.1 adj.2 (fun eq => hij (congrArg Prod.fst eq)) hr' hv
    exact Bool.noConfusion (congrArg Prod.snd (vo.symm.trans vj))

/-- Each exceptional column of a tree gives a distinct numbered physical
column pin of the tree's group. -/
private theorem tree_column_pins_le {k : Fin (4*(n+2))} (E : Finset (Fin (Shapes ts k).circles))
    (he : ∀ c ∈ E, 3 ≤ (nativeColGroups flip (Quotient.mk p.circle ⟨k,c⟩)).card) :
    E.card ≤ colCount (nativePinMembership (p:=p) flip) (horizontalChainGroup flip k) := by
  let G := nativeColGroups (p:=p) flip
  let cl (c : Fin (Shapes ts k).circles) := Quotient.mk p.circle ⟨k,c⟩
  have num (x : E) := (numberedClasses_range G (cl x.val)).mpr (he _ x.property)
  let M := nativePinMembership (p:=p) flip
  let u := horizontalChainGroup flip k
  let toPin (x : E) : M.Cols u := ⟨(num x).choose,by
    change u ∈ G (numberedClasses G (num x).choose)
    rw [(num x).choose_spec]
    obtain ⟨b,hb⟩ := Cactus.encode_circle_not_isolated (ts k) x.val
    let a : FourierSlotOccurrence (Shapes ts) := ⟨⟨k,b,x.val⟩,⟨0,Nat.pos_of_ne_zero hb⟩⟩
    exact (slot_groups (p:=p) (flip:=flip) a).2⟩
  have hinj : Function.Injective toPin := by
    intro a b hab
    have he := congrArg (numberedClasses G) (congrArg Subtype.val hab)
    apply Subtype.ext
    exact p.circle_injective k _ _ (Quotient.exact ((num a).choose_spec.symm.trans (he.trans (num b).choose_spec)))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective toPin hinj

/-- A head whose Wick partner changes pays at least three distinct column
pins: two in its interior and one at a trace endpoint. -/
theorem three_head_columns_of_partner_change (h : recoveredPatternSector ts C (alternatingFlip 2) p)
    (W : OverlapWickWitness p) (i : Fin 4) :
    let k := nativeHeadBlock (n:=n) (alternatingFlip 2) i
    (∀ r : Fin (Shapes ts k).squares, (nativeRowGroups (alternatingFlip 2) (Quotient.mk p.square ⟨k,r⟩)).card ≤ 2) →
    (∃ s u, treeRowPartner (alternatingFlip 2) W k s ≠ treeRowPartner (alternatingFlip 2) W k u) →
      3 ≤ colCount (nativePinMembership (p:=p) (alternatingFlip 2)) (i,true) := by
  intro k hregular hn
  obtain ⟨s,u,hsu⟩ := hn
  let flip := alternatingFlip 2
  let E := treeInteriorPins flip p k
  have h2 : 2 ≤ E.card := two_interior_pins_of_treeRowPartner_ne h W k
    hregular hsu
  have hz := one_head_boundary_pinned h W i hregular
  have pick : ∃ c : Fin (Shapes ts k).circles, c ∉ E ∧ 3 ≤ (nativeColGroups flip (Quotient.mk p.circle ⟨k,c⟩)).card := by
    rcases hz with hz|hz
    · exact ⟨(Shapes ts k).left,fun hc => (Finset.mem_filter.mp hc).2.1 rfl,hz⟩
    · exact ⟨(Shapes ts k).right,fun hc => (Finset.mem_filter.mp hc).2.2.1 rfl,hz⟩
  obtain ⟨c,hc,hpin⟩ := pick
  have hsize := tree_column_pins_le (p:=p) (flip:=flip) (insert c E) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|he
    · exact hpin
    · exact (Finset.mem_filter.mp he).2.2.2)
  rw [Finset.card_insert_of_notMem hc,head_group] at hsize
  exact (Nat.succ_le_succ h2).trans hsize

/-- A head with no row pins has regular physical rows throughout. -/
theorem regular_rows_of_no_head_row_pin (i : Fin 4)
    (hr : rowCount (nativePinMembership (p:=p) flip) (i,true) = 0) :
    let k := nativeHeadBlock (n:=n) flip i
    ∀ r : Fin (Shapes ts k).squares, (nativeRowGroups flip (Quotient.mk p.square ⟨k,r⟩)).card ≤ 2 := by
  intro k r
  by_contra! hbig
  let G := nativeRowGroups (p:=p) flip
  obtain ⟨b,hb⟩ := (numberedClasses_range G (Quotient.mk p.square ⟨k,r⟩)).mpr hbig
  have hm : horizontalChainGroup flip k ∈ G (Quotient.mk p.square ⟨k,r⟩) :=
    (slot_groups (p:=p) (flip:=flip) (seedSlot k r)).1
  have hg : horizontalChainGroup flip k = (i,true) := head_group ..
  rw [hg,←hb] at hm
  have hpos : 0 < rowCount (nativePinMembership (p:=p) flip) (i,true) := Fintype.card_pos_iff.mpr ⟨⟨b,hm⟩⟩
  omega

/-- If a copy's head contains a row pin and no column pin then its own
tail also contains a row pin. The two groups share a trace boundary. -/
private theorem tail_row_pin_of_head_row_only (h : recoveredPatternSector ts C flip p)
    (W : OverlapWickWitness p) (i : Fin 4) :
    let M := nativePinMembership (p:=p) flip
    0 < rowCount M (i,true) → colCount M (i,true) = 0 → 0 < rowCount M (i,false) := by
  intro M hrow hcol
  obtain ⟨hu,hv⟩ := tailInnerJoin_groups p flip i
  have share := shareNativePin_of_neighbor h W (i,true) (i,false) (by simp)
    ⟨.inr (tailInnerJoin p flip i),hu⟩ hv (hrow.trans_le (Nat.le_add_right ..))
  rcases share with ⟨b,_,h⟩|⟨b,h,_⟩
  · exact Fintype.card_pos_iff.mpr ⟨⟨b,h⟩⟩
  · have hp : 0 < colCount M (i,true) := Fintype.card_pos_iff.mpr ⟨⟨b,h⟩⟩
    omega

end HeadPins
end EllipsoidFitting.Graph.OriginalEstimatesProof

/-! ## Effective incidence counts at minimum deficit -/

namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof ActualMixedCollision CorePhysical HorizontalPins
open private group_at from graph.polynomial.horizontal.chain_factorials
open private head_savings from roadmap.critical_escape_paired_rows
open private row_regular_of_no_pins from roadmap.critical_escape_paired_fibers

/-- The four nonconstant heads save twelve incidence powers. The four
tail-neighbor savings put their minimum-deficit terms below the late threshold. -/
theorem bestTailExponent_le_fourteen_of_four_changing_heads {n : ℕ}
    {ts : Fin (4*(n+2)) → DerivationTree} {C : Fin 4 → Bool} {p : TraceOverlapPattern (Shapes ts)}
    (h : recoveredPatternSector ts C (alternatingFlip 2) p) (W : OverlapWickWitness p)
    (hz : dimensionDeficit ts p = 2)
    (hr : (tripleGroupClasses (nativeRowGroups (p:=p) (alternatingFlip 2))).card = 0)
    (hchange : ∀ i : Fin 4, let k := nativeHeadBlock (n:=n) (alternatingFlip 2) i
      ∃ s u, treeRowPartner (alternatingFlip 2) W k s ≠ treeRowPartner (alternatingFlip 2) W k u) :
    bestTailExponent p ≤ 14 := by
  let M := nativePinMembership (p:=p) (alternatingFlip 2)
  have hc (i : Fin 4) : 3 ≤ colCount M (i,true) := three_head_columns_of_partner_change h W i (fun _ => row_regular_of_no_pins hr _) (hchange i)
  have hs := head_savings M
  have hmin (i : Fin 4) : min 3 (rowCount M (i,true) + colCount M (i,true)) = 3 :=
    min_eq_left ((hc i).trans (Nat.le_add_left ..))
  simp only [hmin,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hs
  have hb := (native_inventory_bounds h W 2 hz).2.1
  change 2*(∑u,rowCount M u)+(∑u,colCount M u) ≤ 6*2+18 at hb
  rw [profileIncidences,Finset.sum_add_distrib] at hs
  apply (min_le_right ..).trans
  change profileIncidencesWithHeads 3 M - 4 ≤ 14
  omega

/-- Every row-free minimum pattern in the remaining incidence window has a
head with one fixed partner on all its rows. -/
theorem exists_fixed_head_of_high_incidence {n : ℕ}
    {ts : Fin (4*(n+2)) → DerivationTree} {C : Fin 4 → Bool} {p : TraceOverlapPattern (Shapes ts)}
    (h : recoveredPatternSector ts C (alternatingFlip 2) p) (W : OverlapWickWitness p)
    (hz : dimensionDeficit ts p = 2)
    (hr : (tripleGroupClasses (nativeRowGroups (p:=p) (alternatingFlip 2))).card = 0)
    (hb : 14 < bestTailExponent p) :
    ∃ (i : Fin 4) (v : ProfileGroup), let k := nativeHeadBlock (n:=n) (alternatingFlip 2) i
      v ≠ (i,true) ∧ ∀ s : Fin (Shapes ts k).squares,
        nativeRowGroups (alternatingFlip 2) (Quotient.mk p.square ⟨k,s⟩) = {(i,true),v} := by
  classical
  have hn := mt (bestTailExponent_le_fourteen_of_four_changing_heads h W hz hr) (not_le.mpr hb)
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  let k := nativeHeadBlock (n:=n) (alternatingFlip 2) i
  obtain ⟨s, _⟩ := Cactus.encode_circle_not_isolated (ts k) (Shapes ts k).left
  let v := treeRowPartner (alternatingFlip 2) W k s
  have hg : horizontalChainGroup (alternatingFlip 2) k = (i,true) := by
    cases H : alternatingFlip 2 i <;> simp [k,nativeHeadBlock,group_at,H]
  refine ⟨i,v,?_,?_⟩
  · rw [←hg]
    exact recoveredPatternSector_mate_group_ne h W (seedSlot k s)
  · intro r
    have he := chainSlot_regular_groups h W (seedSlot k r) _ (Or.inl rfl) (row_regular_of_no_pins hr _)
    change nativeRowGroups (alternatingFlip 2) (Quotient.mk p.square ⟨k,r⟩) =
       {horizontalChainGroup (alternatingFlip 2) k,treeRowPartner (alternatingFlip 2) W k r} at he
    have same : treeRowPartner (alternatingFlip 2) W k r = treeRowPartner (alternatingFlip 2) W k s :=
      by by_contra hne; exact hi ⟨r,s,hne⟩
    rw [hg,same] at he
    exact he

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof ActualMixedCollision CorePhysical HorizontalPins
open private head_savings from roadmap.critical_escape_paired_rows

/-- Every recovered minimum-deficit diagram above fourteen has a head with
no exceptional rows and the same distinct partner group at every row. This
also applies when some of the other groups have exceptional rows. -/
theorem exists_regular_fixed_head_of_high_incidence {n : ℕ}
    {ts : Fin (4*(n+2)) → DerivationTree} {C : Fin 4 → Bool} {p : TraceOverlapPattern (Shapes ts)}
    (h : recoveredPatternSector ts C (alternatingFlip 2) p) (W : OverlapWickWitness p)
    (hz : dimensionDeficit ts p = 2) (hb : 14 < bestTailExponent p) :
    ∃ (i : Fin 4) (v : ProfileGroup), let k := nativeHeadBlock (n:=n) (alternatingFlip 2) i
      rowCount (nativePinMembership (p:=p) (alternatingFlip 2)) (i,true) = 0 ∧ v ≠ (i,true) ∧
        ∀ s : Fin (Shapes ts k).squares,
          nativeRowGroups (alternatingFlip 2) (Quotient.mk p.square ⟨k,s⟩) = {(i,true),v} := by
  classical
  let flip := alternatingFlip 2
  let M := nativePinMembership (p:=p) flip
  let L (i : Fin 4) := min 3 (rowCount M (i,true) + colCount M (i,true))
  by_contra hn
  have cost (i : Fin 4) : 3 ≤ L i + (rowCount M (i,false) + rowCount M (i,true)) := by
    by_cases hrow : rowCount M (i,true) = 0
    · let k := nativeHeadBlock (n:=n) flip i
      have hreg := regular_rows_of_no_head_row_pin (p:=p) i hrow
      have hchange : ∃ r s, treeRowPartner flip W k r ≠ treeRowPartner flip W k s := by
        by_contra! hconst
        obtain ⟨s,_⟩ := Cactus.encode_circle_not_isolated (ts k) (Shapes ts k).left
        let v := treeRowPartner flip W k s
        have hg : horizontalChainGroup flip k = (i,true) := head_group ..
        apply hn
        refine ⟨i,v,hrow,?_,?_⟩
        · rw [←hg]
          exact recoveredPatternSector_mate_group_ne h W (seedSlot k s)
        · intro r
          have he := chainSlot_regular_groups h W (seedSlot k r) _ (Or.inl rfl) (hreg r)
          change nativeRowGroups flip (Quotient.mk p.square ⟨k,r⟩) =
            {horizontalChainGroup flip k,treeRowPartner flip W k r} at he
          rwa [hg,hconst r s] at he
      have hcol : 3 ≤ colCount M (i,true) := three_head_columns_of_partner_change h W i hreg hchange
      dsimp only [L]
      omega
    · by_cases hcol : colCount M (i,true) = 0
      · have hl := tail_row_pin_of_head_row_only h W i (Nat.pos_of_ne_zero hrow) hcol
        change 0 < rowCount M (i,false) at hl
        dsimp only [L]
        omega
      · dsimp only [L]
        omega
  have htotal := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cost i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Finset.sum_add_distrib] at htotal
  have hs := head_savings M
  change (∑ i,L i) + profileIncidencesWithHeads 3 M = profileIncidences M at hs
  rw [profileIncidences,Finset.sum_add_distrib] at hs
  have hsum : (∑ u,rowCount M u) = (∑i,rowCount M (i,false)) + ∑i,rowCount M (i,true) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,Finset.sum_add_distrib]
    omega
  have bound := (native_inventory_bounds h W 2 hz).2.1
  change 2 * (∑u,rowCount M u) + (∑u,colCount M u) ≤ 6*2+18 at bound
  have ht := (min_le_right (multiTailAnchorExponent p flip) (tailNeighborExponent p flip))
  change bestTailExponent p ≤ profileIncidencesWithHeads 3 M - 4 at ht
  omega

end EllipsoidFitting.Roadmap.ProfileEscape
