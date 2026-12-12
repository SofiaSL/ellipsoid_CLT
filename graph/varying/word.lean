import graph.core.prefix
import graph.core.global_owner_budget
import graph.core.circle
import graph.core.block_clamp

/-!
# Word

This module collects the following parts, each in its own section:

- `word_owner_test`: The mixed-code owner test is determined by a revealed tree and raw cut
- `word_row_star`: Literal slot addresses and tree-local joint row coordinates
- `word_circle_swap`: Tree-local raw circle swaps across different words
- `word_slot_pool`: One bounded raw target alphabet for all supported tree words
- `word_star_transport`: Cross-word transport of actual normalized row stars
- `word_inverse_row`: Cross-word inverse partner rows need no second star code
- `word_mixed_transport`: Actual mixed row-pair code reconstruction across varying tree words
-/

/-! ## `word_owner_test` -/

section

/-!
# The mixed-code owner test is determined by a revealed tree and raw cut

The test that consumes a ternary symbol is source-only. In particular its
agreement across varying words follows from the revealed tree and common
literal cut, and is not an extra decoder certificate.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.PrefixLocal

noncomputable def treeRawOwnerUncut (t : Quantitative.DerivationTree)
    (K : Finset (ℕ ⊕ ℕ)) (r : ℕ) : Prop :=
  if hr : r < (Cactus.encode t).toShape.squares then
    let u := SquareTree.expand t
    let heq := CorePhysical.expandedShape_eq t
    Eq.mp (congrArg (fun τ : BipartiteShape => Fin τ.squares) heq.symm) ⟨r,hr⟩ ∉
      u.cutOwnerRoots (u.cutSlots
        (Eq.mp (congrArg (fun τ : BipartiteShape => Finset τ.Vertex) heq.symm)
          (cutOfRaw (Cactus.encode t).toShape K)))
  else False

end EllipsoidFitting.Graph.OriginalEstimatesProof.PrefixLocal
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem sourceRowOwnerUncut_iff_treeRaw {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) :
    sourceRowOwnerUncut ts D b ↔
      PrefixLocal.treeRawOwnerUncut (ts b.1) (prefixRawCuts ts D b.1) b.2.val := by
  have hcut : PrefixLocal.cutOfRaw (Cactus.encode (ts b.1)).toShape (prefixRawCuts ts D b.1) =
      sourceLocalVertexCut ts D b.1 :=
    PrefixLocal.cutOfRaw_rawCut (Shapes ts b.1) (prefixBlockCut ts D b.1)
  unfold PrefixLocal.treeRawOwnerUncut
  rw [dite_eq_left b.2.isLt,hcut]
  rfl

theorem sourceRowOwnerUncut_varying_word {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) (F : Finset (Vertex us))
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (htree : ts a.1 = us b.1)
    (hcut : prefixRawCuts ts D a.1 = prefixRawCuts us F b.1) (hrow : a.2.val = b.2.val) :
    sourceRowOwnerUncut ts D a ↔ sourceRowOwnerUncut us F b := by
  rw [sourceRowOwnerUncut_iff_treeRaw,sourceRowOwnerUncut_iff_treeRaw,htree,hcut,hrow]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `word_row_star` -/

section

/-!
# Literal slot addresses and tree-local joint row coordinates

Literal addresses share one type across different input tree words. The
joint pair coordinates depend on the one containing tree and its raw row;
no unrevealed block or overlap pattern is used by those coordinates.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev RawSlot (k : ℕ) := Fin k × ℕ × ℕ × ℕ

def rawSlot {k : ℕ} {ts : Fin k → Quantitative.DerivationTree}
    (s : FourierSlotOccurrence (Shapes ts)) : RawSlot k :=
  (s.1.1,s.1.2.1.val,s.1.2.2.val,s.2.val)

theorem rawSlot_injective {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) :
    Function.Injective (rawSlot (ts := ts)) := by
  intro a b hab
  rcases a with ⟨⟨i,⟨r,c⟩⟩,n⟩
  rcases b with ⟨⟨j,⟨s,d⟩⟩,m⟩
  have hij : i = j := congrArg Prod.fst hab
  subst j
  have hrs : r.val = s.val := congrArg (fun z : RawSlot k => z.2.1) hab
  have hcd : c.val = d.val := congrArg (fun z : RawSlot k => z.2.2.1) hab
  have hnm : n.val = m.val := congrArg (fun z : RawSlot k => z.2.2.2) hab
  have hrs' : r = s := Fin.ext hrs
  have hcd' : c = d := Fin.ext hcd
  subst s
  subst d
  have hnm' : n = m := Fin.ext hnm
  subst m
  rfl

noncomputable def treePairCoordinates (t : Quantitative.DerivationTree)
    (b : Fin (Cactus.encode t).toShape.squares) :
    (Cactus.encode t).toShape.RowSlot b ≃ FourSlot.Slot :=
  FourSlot.pairCoordinates (fun s => (Cactus.encode t).toShape.ExteriorVertex b (.inr s.1))
    (by
      convert BipartiteShape.card_parentRowSlot (Cactus.encode_parentPairs t b)
        using 1)
    (by
      convert BipartiteShape.card_descendantRowSlot (Cactus.encode_parentPairs t b)
        (Cactus.encode_row_sum t b) using 1)

theorem globalPairRowCoordinates_eq_tree {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (b : SquareOccurrence (Shapes ts)) :
    globalPairRowCoordinates ts b = treePairCoordinates (ts b.1) b.2 := by
  rfl

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `word_circle_swap` -/

section

/-!
# Tree-local raw circle swaps across different words

The other slot at an internal circle uses only the containing tree. At an
outer trace circle it is the neighboring root boundary slot, independent
of that neighbor's tree. Thus a known target-block tree and a known raw
mate determine the next entering image across different input words.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev RawCircleNode (k : ℕ) := (Fin k × ℕ) ⊕ Fin k

def rawCircleNode {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) :
    CircleNode ts → RawCircleNode k
  | .inl c => .inl (c.val.1,c.val.2.val)
  | .inr i => .inr i

theorem rawCircleNode_injective {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) : Function.Injective (rawCircleNode ts) := by
  intro x y hxy
  cases x with
  | inl a =>
    cases y with
    | inr j => cases hxy
    | inl b =>
      apply congrArg Sum.inl
      apply Subtype.ext
      rcases a with ⟨⟨i,c⟩,ha⟩
      rcases b with ⟨⟨j,d⟩,hb⟩
      have hij : i = j := congrArg Prod.fst (Sum.inl.inj hxy)
      subst j
      have hcd : c = d := Fin.ext (congrArg Prod.snd (Sum.inl.inj hxy))
      subst d
      rfl
  | inr i =>
    cases y with
    | inl b => cases hxy
    | inr j => exact congrArg Sum.inr (Sum.inr.inj hxy)

noncomputable def rawSlotNode {k : ℕ} (a : RawSlot k) : RawCircleNode k :=
  if a.2.2.1 = 0 then .inr ((successorEquiv k).symm a.1)
  else if a.2.2.1 = 1 then .inr a.1 else .inl (a.1,a.2.2.1)

theorem rawCircleNode_slotNode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (a : FourierSlotOccurrence (Shapes ts)) :
    rawCircleNode ts (slotNode ts a) = rawSlotNode (rawSlot a) := by
  rcases a with ⟨⟨i,⟨b,c⟩⟩,n⟩
  have hleft : c = (Shapes ts i).left ↔ c.val = 0 := Fin.ext_iff
  have hright : c = (Shapes ts i).right ↔ c.val = 1 := Fin.ext_iff
  unfold slotNode slotCircle occurrenceNode rawSlotNode rawSlot
  by_cases hl : c = (Shapes ts i).left
  · rw [dite_eq_left hl,ite_eq_left (hleft.mp hl)]
    rfl
  · rw [dite_eq_right hl,ite_eq_right (fun hh => hl (hleft.mpr hh))]
    by_cases hr : c = (Shapes ts i).right
    · rw [dite_eq_left hr,ite_eq_left (hright.mp hr)]
      rfl
    · rw [dite_eq_right hr,ite_eq_right (fun hh => hr (hright.mpr hh))]
      rfl

/-- The same raw slot exists in another word whenever its containing tree
has already been revealed to be the same. -/
theorem rawSlot_exists_of_local_tree_eq {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (a : FourierSlotOccurrence (Shapes ts))
    (ht : ts a.1.1 = us a.1.1) :
    ∃ b : FourierSlotOccurrence (Shapes us), rawSlot a = rawSlot b := by
  rcases a with ⟨⟨i,⟨r,c⟩⟩,n⟩
  change ts i = us i at ht
  have hr : r.val < (Shapes us i).squares := by
    simpa only [Shapes,← ht] using r.isLt
  have hc : c.val < (Shapes us i).circles := by
    simpa only [Shapes,← ht] using c.isLt
  let s : Fin (Shapes us i).squares := ⟨r.val,hr⟩
  let d : Fin (Shapes us i).circles := ⟨c.val,hc⟩
  have hn : n.val < (Shapes us i).index s d := by
    have hedge := congrArg
      (fun t : Quantitative.DerivationTree => (Cactus.encode t).edge r.val c.val) ht
    exact lt_of_lt_of_eq n.isLt hedge
  exact ⟨⟨⟨i,⟨s,d⟩⟩,⟨n.val,hn⟩⟩,rfl⟩

private theorem boundarySlot_index {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (b : Fin (Shapes ts i).squares) (c : Fin (Shapes ts i).circles) (hc : c.val < 2) :
    (Shapes ts i).index b c = if b.val = 0 then 1 else 0 := by
  have hv : c.val = 0 ∨ c.val = 1 := by omega
  rcases hv with hv | hv
  · have he : c = (Shapes ts i).left := Fin.ext hv
    rw [he]
    exact (Cactus.encode_rootedBoundary (ts i) b.val).1
  · have he : c = (Shapes ts i).right := Fin.ext hv
    rw [he]
    exact (Cactus.encode_rootedBoundary (ts i) b.val).2

/-- Boundary raw slots are always root-row ordinal-zero slots, in every
encoded tree. No neighboring tree value is read to construct them. -/
private theorem rawSlot_exists_of_boundary {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree) (a : FourierSlotOccurrence (Shapes ts))
    (hc : a.1.2.2.val < 2) :
    ∃ b : FourierSlotOccurrence (Shapes us), rawSlot a = rawSlot b := by
  rcases a with ⟨⟨i,⟨r,c⟩⟩,n⟩
  change c.val < 2 at hc
  have hindex := boundarySlot_index ts i r c hc
  let q : ℕ := n.val
  have hn : q < (Shapes ts i).index r c := n.isLt
  rw [hindex] at hn
  have hr0 : r.val = 0 := by split_ifs at hn <;> omega
  have hn0 : n.val = 0 := by change q = 0; rw [ite_eq_left hr0] at hn; omega
  have hroot : 0 < (Shapes us i).squares := by
    simpa only [Shapes,FramedShape.toShape_squares,Cactus.encode_squares] using (us i).cost_pos
  let s : Fin (Shapes us i).squares := ⟨0,hroot⟩
  have hcircles : c.val < (Shapes us i).circles := by
    change c.val < (Cactus.encode (us i)).interior + 2
    omega
  let d : Fin (Shapes us i).circles := ⟨c.val,hcircles⟩
  have hsd : (Shapes us i).index s d = 1 := by
    rw [boundarySlot_index us i s d hc,ite_eq_left rfl]
  refine ⟨⟨⟨i,⟨s,d⟩⟩,⟨0,by rw [hsd]; decide⟩⟩,?_⟩
  simp only [rawSlot,s,d,hr0,hn0]

/-- The raw other slot is determined by just the input block's tree.
This includes swaps into a neighboring block whose tree is still unknown. -/
theorem raw_circleSlotSwap_eq_of_local_tree_eq {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (a : FourierSlotOccurrence (Shapes ts)) (b : FourierSlotOccurrence (Shapes us))
    (hraw : rawSlot a = rawSlot b) (ht : ts a.1.1 = us a.1.1) :
    rawSlot (circleSlotSwap ts a) = rawSlot (circleSlotSwap us b) := by
  let a' := circleSlotSwap ts a
  have hnode : slotNode ts a' = slotNode ts a := slotNode_circleSlotSwap ts a
  have hv : ∃ b' : FourierSlotOccurrence (Shapes us), rawSlot a' = rawSlot b' := by
    generalize hx : slotNode ts a = x at hnode
    cases x with
    | inl c =>
      have ha := (occurrenceNode_internal_iff ts (slotCircle ts a) c).mp hx
      have ha' := (occurrenceNode_internal_iff ts (slotCircle ts a') c).mp hnode
      have he : a'.1.1 = a.1.1 :=
        (congrArg Sigma.fst ha').trans (congrArg Sigma.fst ha).symm
      exact rawSlot_exists_of_local_tree_eq ts us a' (by simpa only [he] using ht)
    | inr i =>
      have ha' := (occurrenceNode_outgoing_iff ts (slotCircle ts a') i).mp hnode
      apply rawSlot_exists_of_boundary ts us a'
      rcases ha' with ha' | ha'
      · have hh := congrArg (fun c : CircleOccurrence (Shapes ts) => c.2.val) ha'
        change a'.1.2.2.val = 1 at hh
        omega
      · have hh := congrArg (fun c : CircleOccurrence (Shapes ts) => c.2.val) ha'
        change a'.1.2.2.val = 0 at hh
        omega
  obtain ⟨b',hb'⟩ := hv
  have hnode' : slotNode us b = slotNode us b' := by
    apply rawCircleNode_injective us
    rw [rawCircleNode_slotNode,rawCircleNode_slotNode,← hraw,← hb']
    have hh := congrArg (rawCircleNode ts) hnode
    rw [rawCircleNode_slotNode,rawCircleNode_slotNode] at hh
    exact hh.symm
  have hne : b ≠ b' := by
    intro he
    have hr : rawSlot a = rawSlot a' := hraw.trans ((congrArg rawSlot he).trans hb'.symm)
    exact circleSlotSwap_ne ts a ((rawSlot_injective ts hr).symm)
  have hs := circleSlotSwap_eq_of_node_eq_of_ne us b b' hnode' hne
  exact hb'.trans (congrArg rawSlot hs).symm

/-- Actual retained circle commutation now derives common entering images
across different words from previously known raw mates and their revealed
containing tree. No entering-id equality or target transport is assumed. -/
theorem raw_entering_mates_eq_of_previous_mates {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (hNo : NoAdjacentFR p) (hNo' : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (a : FourierSlotOccurrence (Shapes ts)) (b : FourierSlotOccurrence (Shapes us))
    (ha : slotNode ts a ∉ expandedCircleCuts ts W)
    (hb : slotNode us b ∉ expandedCircleCuts us V)
    (hprev : rawSlot (W.mate a) = rawSlot (V.mate b))
    (ht : ts (W.mate a).1.1 = us (W.mate a).1.1) :
    rawSlot (W.mate (circleSlotSwap ts a)) = rawSlot (V.mate (circleSlotSwap us b)) := by
  rw [mate_circleSlotSwap_commute_of_expanded_retained ts hNo W a ha,
    mate_circleSlotSwap_commute_of_expanded_retained us hNo' V b hb]
  exact raw_circleSlotSwap_eq_of_local_tree_eq ts us (W.mate a) (V.mate b) hprev ht

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `word_slot_pool` -/

section

/-!
# One bounded raw target alphabet for all supported tree words

Raw root target slots lie in the same finite alphabet across different
source words. Their row and circle indices are bounded by the actual
vertex budget and the Hermite ordinal is at most one. This supplies a
polynomial pool without storing the target tree separately at each root.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev BoundedRawSlot (k Dv : ℕ) := Fin k × Fin Dv × Fin Dv × Fin 2

def boundedRawSlotValue {k Dv : ℕ} (s : BoundedRawSlot k Dv) : RawSlot k :=
  (s.1,s.2.1.val,s.2.2.1.val,s.2.2.2.val)

theorem boundedRawSlotValue_injective (k Dv : ℕ) :
    Function.Injective (boundedRawSlotValue (k := k) (Dv := Dv)) := by
  rintro ⟨i,a,b,c⟩ ⟨j,d,e,f⟩ h
  have hi : i = j := congrArg Prod.fst h
  have ha : a = d := Fin.ext (congrArg (fun s : RawSlot k => s.2.1) h)
  have hb : b = e := Fin.ext (congrArg (fun s : RawSlot k => s.2.2.1) h)
  have hc : c = f := Fin.ext (congrArg (fun s : RawSlot k => s.2.2.2) h)
  subst j; subst d; subst e; subst f
  rfl

def actualBoundedRawSlot {k Dv : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    (s : FourierSlotOccurrence (Shapes ts)) : BoundedRawSlot k Dv :=
  (s.1.1,
    ⟨s.1.2.1.val,lt_of_lt_of_le s.1.2.1.isLt
      ((Nat.le_add_right _ _).trans (hsize s.1.1))⟩,
    ⟨s.1.2.2.val,lt_of_lt_of_le s.1.2.2.isLt
      ((Nat.le_add_left _ _).trans (hsize s.1.1))⟩,
    ⟨s.2.val,lt_of_lt_of_le s.2.isLt (Cactus.encode_index_le_two (ts s.1.1) _ _)⟩)

@[simp] theorem actualBoundedRawSlot_value {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    (s : FourierSlotOccurrence (Shapes ts)) :
    boundedRawSlotValue (actualBoundedRawSlot ts hsize s) = rawSlot s := rfl

/-- The uniform pool has polynomial size even while tree values vary. -/
theorem boundedRawSlot_card (k Dv : ℕ) :
    Nat.card (BoundedRawSlot k Dv) = 2*k*Dv^2 := by
  simp only [BoundedRawSlot,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin]
  ring

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `word_star_transport` -/

section

/-!
# Cross-word transport of actual normalized row stars

Equal literal entering images are interpreted using only their revealed
target tree. Fixed local pair coordinates then allow the joint star to be
compared across two genuinely different tree words.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem treePairCoordinate_eq_of_raw {t u : Quantitative.DerivationTree} (htu : t = u)
    {b : Fin (Cactus.encode t).toShape.squares}
    {c : Fin (Cactus.encode u).toShape.squares}
    (s : (Cactus.encode t).toShape.RowSlot b) (r : (Cactus.encode u).toShape.RowSlot c)
    (hrow : b.val = c.val) (hcircle : s.1.val = r.1.val) (hord : s.2.val = r.2.val) :
    treePairCoordinates t b s = treePairCoordinates u c r := by
  subst u
  have hbc : b = c := Fin.ext hrow
  subst c
  rcases s with ⟨a,n⟩
  rcases r with ⟨d,m⟩
  have had : a = d := Fin.ext hcircle
  subst d
  have hnm : n = m := Fin.ext hord
  subst m
  rfl

theorem treePairCoordinate_symm_raw {t u : Quantitative.DerivationTree} (htu : t = u)
    {b : Fin (Cactus.encode t).toShape.squares}
    {c : Fin (Cactus.encode u).toShape.squares} (hrow : b.val = c.val)
    (x : FourSlot.Slot) :
    ((treePairCoordinates t b).symm x).1.val = ((treePairCoordinates u c).symm x).1.val ∧
    ((treePairCoordinates t b).symm x).2.val = ((treePairCoordinates u c).symm x).2.val := by
  subst u
  have hbc : b = c := Fin.ext hrow
  subst c
  exact ⟨rfl,rfl⟩

/-- A shared literal target address has a shared local pair coordinate as
soon as its one containing tree has been revealed. -/
theorem originalSlotCoordinate_eq_of_raw {k : ℕ}
    {ts us : Fin k → Quantitative.DerivationTree}
    (a : FourierSlotOccurrence (Shapes ts)) (b : FourierSlotOccurrence (Shapes us))
    (htree : ts a.1.1 = us b.1.1) (hraw : rawSlot a = rawSlot b) :
    originalSlotCoordinate ts (globalPairRowCoordinates ts) a =
      originalSlotCoordinate us (globalPairRowCoordinates us) b := by
  exact treePairCoordinate_eq_of_raw htree ⟨a.1.2.2,a.2⟩ ⟨b.1.2.2,b.2⟩
    (congrArg (fun z : RawSlot k => z.2.1) hraw)
    (congrArg (fun z : RawSlot k => z.2.2.1) hraw)
    (congrArg (fun z : RawSlot k => z.2.2.2) hraw)

/-- The full actual row is reconstructed in literal addresses across
varying tree words. The star and target tree are local to this row pair. -/
theorem raw_row_mates_eq_of_square_star_eq {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (ha : RegularSquare ts p a) (hb : RegularSquare us q b)
    (htargetBlock : (squareMate ts W a).1 = (squareMate us V b).1)
    (htargetRow : (squareMate ts W a).2.val = (squareMate us V b).2.val)
    (htargetTree : ts (squareMate ts W a).1 = us (squareMate us V b).1)
    (hstar : normalizedMateStar ts (globalPairRowCoordinates ts) W a ha =
      normalizedMateStar us (globalPairRowCoordinates us) V b hb)
    (s : RowFiber ts a) (r : RowFiber us b)
    (hcoord : globalPairRowCoordinates ts a s = globalPairRowCoordinates us b r) :
    rawSlot (W.mate (rowFiberSlot ts a s)) = rawSlot (V.mate (rowFiberSlot us b r)) := by
  rw [normalizedMateStar_actual_slot ts (globalPairRowCoordinates ts) W a ha,
    normalizedMateStar_actual_slot us (globalPairRowCoordinates us) V b hb]
  rw [hstar,hcoord]
  have hh := treePairCoordinate_symm_raw htargetTree htargetRow
    (normalizedMateStar us (globalPairRowCoordinates us) V b hb (globalPairRowCoordinates us b r))
  apply Prod.ext htargetBlock
  exact Prod.ext htargetRow (Prod.ext hh.1 hh.2)

/-- Equality of actual entering raw mates, the two revealed trees, and
one rooted six-valued JOINT star code determine every raw mate in the
source row. No whole-word equality is assumed. -/
theorem raw_row_mates_eq_of_enter_and_rootedCode {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (ha : RegularSquare ts p a) (hb : RegularSquare us q b)
    (htree : ts a.1 = us b.1) (hrow : a.2.val = b.2.val)
    (s : RowFiber ts a) (r : RowFiber us b)
    (hcircle : s.1.val = r.1.val) (hord : s.2.val = r.2.val)
    (he : rawSlot (W.mate (rowFiberSlot ts a s)) = rawSlot (V.mate (rowFiberSlot us b r)))
    (htargetTree : ts (W.mate (rowFiberSlot ts a s)).1.1 =
      us (V.mate (rowFiberSlot us b r)).1.1)
    (hc : FourSlot.rootedCode (globalPairRowCoordinates ts a s)
        (normalizedMateStar ts (globalPairRowCoordinates ts) W a ha) =
      FourSlot.rootedCode (globalPairRowCoordinates us b r)
        (normalizedMateStar us (globalPairRowCoordinates us) V b hb)) :
    ∀ (s' : RowFiber ts a) (r' : RowFiber us b), s'.1.val = r'.1.val → s'.2.val = r'.2.val →
      rawSlot (W.mate (rowFiberSlot ts a s')) = rawSlot (V.mate (rowFiberSlot us b r')) := by
  have hsource := treePairCoordinate_eq_of_raw htree s r hrow hcircle hord
  have henter := originalSlotCoordinate_eq_of_raw
    (W.mate (rowFiberSlot ts a s)) (V.mate (rowFiberSlot us b r)) htargetTree he
  rw [originalSlotCoordinate_actual_mate ts (globalPairRowCoordinates ts) W a ha s,
    originalSlotCoordinate_actual_mate us (globalPairRowCoordinates us) V b hb r] at henter
  change globalPairRowCoordinates ts a s = globalPairRowCoordinates us b r at hsource
  rw [hsource] at henter hc
  have hstar := FourSlot.rootedCode_determines (globalPairRowCoordinates us b r)
    (normalizedMateStar ts (globalPairRowCoordinates ts) W a ha)
    (normalizedMateStar us (globalPairRowCoordinates us) V b hb) henter hc
  have htargetW := mate_slotSquare ts W (rowFiberSlot ts a s) ha
  have htargetV := mate_slotSquare us V (rowFiberSlot us b r) hb
  rw [slotSquare_rowFiberSlot] at htargetW htargetV
  have hblock : (squareMate ts W a).1 = (squareMate us V b).1 := by
    have hh := congrArg Prod.fst he
    change (W.mate (rowFiberSlot ts a s)).1.1 = (V.mate (rowFiberSlot us b r)).1.1 at hh
    exact (congrArg (fun z : SquareOccurrence (Shapes ts) => z.1) htargetW).symm.trans
      (hh.trans (congrArg (fun z : SquareOccurrence (Shapes us) => z.1) htargetV))
  have hrow' : (squareMate ts W a).2.val = (squareMate us V b).2.val := by
    have hh := congrArg (fun z : RawSlot k => z.2.1) he
    exact (congrArg (fun z : SquareOccurrence (Shapes ts) => z.2.val) htargetW).symm.trans
      (hh.trans (congrArg (fun z : SquareOccurrence (Shapes us) => z.2.val) htargetV))
  have htree' : ts (squareMate ts W a).1 = us (squareMate us V b).1 := by
    have hw : (W.mate (rowFiberSlot ts a s)).1.1 = (squareMate ts W a).1 :=
      congrArg (fun z : SquareOccurrence (Shapes ts) => z.1) htargetW
    have hv : (V.mate (rowFiberSlot us b r)).1.1 = (squareMate us V b).1 :=
      congrArg (fun z : SquareOccurrence (Shapes us) => z.1) htargetV
    exact (congrArg ts hw).symm.trans (htargetTree.trans (congrArg us hv))
  intro s' r' hc' hn'
  exact raw_row_mates_eq_of_square_star_eq ts us W V a b ha hb hblock hrow' htree' hstar s' r'
    (treePairCoordinate_eq_of_raw htree s' r' hrow hc' hn')

/-- The good owner case needs only the actual two-valued pair code.
The full row is still compared across different input tree words. -/
theorem raw_row_mates_eq_of_enter_and_pairCode {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (hNo : NoAdjacentFR p) (hNo' : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (ha : RegularSquare ts p a) (hb : RegularSquare us q b)
    (hclean : RowOwnerUncut ts W a) (hclean' : RowOwnerUncut us V b)
    (htree : ts a.1 = us b.1) (hrow : a.2.val = b.2.val)
    (s : RowFiber ts a) (r : RowFiber us b)
    (hcircle : s.1.val = r.1.val) (hord : s.2.val = r.2.val)
    (he : rawSlot (W.mate (rowFiberSlot ts a s)) = rawSlot (V.mate (rowFiberSlot us b r)))
    (htargetTree : ts (W.mate (rowFiberSlot ts a s)).1.1 =
      us (V.mate (rowFiberSlot us b r)).1.1)
    (hc : goodMateStarPairCode ts hNo W a ha hclean s =
      goodMateStarPairCode us hNo' V b hb hclean' r) :
    ∀ (s' : RowFiber ts a) (r' : RowFiber us b), s'.1.val = r'.1.val → s'.2.val = r'.2.val →
      rawSlot (W.mate (rowFiberSlot ts a s')) = rawSlot (V.mate (rowFiberSlot us b r')) := by
  have hsource := treePairCoordinate_eq_of_raw htree s r hrow hcircle hord
  have henter := originalSlotCoordinate_eq_of_raw
    (W.mate (rowFiberSlot ts a s)) (V.mate (rowFiberSlot us b r)) htargetTree he
  rw [originalSlotCoordinate_actual_mate ts (globalPairRowCoordinates ts) W a ha s,
    originalSlotCoordinate_actual_mate us (globalPairRowCoordinates us) V b hb r] at henter
  change globalPairRowCoordinates ts a s = globalPairRowCoordinates us b r at hsource
  unfold goodMateStarPairCode at hc
  rw [hsource] at henter hc
  have hstar := FourSlot.rootedPairCode_determines (globalPairRowCoordinates us b r)
    (normalizedMateStar ts (globalPairRowCoordinates ts) W a ha)
    (normalizedMateStar us (globalPairRowCoordinates us) V b hb)
    (normalizedMateStar_preservesPairs ts hNo W a ha hclean)
    (normalizedMateStar_preservesPairs us hNo' V b hb hclean') henter hc
  have htargetW := mate_slotSquare ts W (rowFiberSlot ts a s) ha
  have htargetV := mate_slotSquare us V (rowFiberSlot us b r) hb
  rw [slotSquare_rowFiberSlot] at htargetW htargetV
  have hblock : (squareMate ts W a).1 = (squareMate us V b).1 := by
    have hh := congrArg Prod.fst he
    change (W.mate (rowFiberSlot ts a s)).1.1 = (V.mate (rowFiberSlot us b r)).1.1 at hh
    exact (congrArg (fun z : SquareOccurrence (Shapes ts) => z.1) htargetW).symm.trans
      (hh.trans (congrArg (fun z : SquareOccurrence (Shapes us) => z.1) htargetV))
  have hrow' : (squareMate ts W a).2.val = (squareMate us V b).2.val := by
    have hh := congrArg (fun z : RawSlot k => z.2.1) he
    exact (congrArg (fun z : SquareOccurrence (Shapes ts) => z.2.val) htargetW).symm.trans
      (hh.trans (congrArg (fun z : SquareOccurrence (Shapes us) => z.2.val) htargetV))
  have htree' : ts (squareMate ts W a).1 = us (squareMate us V b).1 := by
    have hw : (W.mate (rowFiberSlot ts a s)).1.1 = (squareMate ts W a).1 :=
      congrArg (fun z : SquareOccurrence (Shapes ts) => z.1) htargetW
    have hv : (V.mate (rowFiberSlot us b r)).1.1 = (squareMate us V b).1 :=
      congrArg (fun z : SquareOccurrence (Shapes us) => z.1) htargetV
    exact (congrArg ts hw).symm.trans (htargetTree.trans (congrArg us hv))
  intro s' r' hc' hn'
  exact raw_row_mates_eq_of_square_star_eq ts us W V a b ha hb hblock hrow' htree' hstar s' r'
    (treePairCoordinate_eq_of_raw htree s' r' hrow hc' hn')

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `word_inverse_row` -/

section

/-!
# Cross-word inverse partner rows need no second star code

A complete decoded source row surjects onto its actual partner row. Equal
literal source mates and the Wick involutions therefore recover the partner
row across different input words. Its tree and row labels need not be
assumed equal in this inverse argument.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem raw_partner_mates_eq_of_source_row_mates {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (ha : RegularSquare ts p a) (hblock : a.1 = b.1) (hrow : a.2.val = b.2.val)
    (htree : ts a.1 = us b.1)
    (hsource : ∀ (s : RowFiber ts a) (r : RowFiber us b),
      s.1.val = r.1.val → s.2.val = r.2.val →
      rawSlot (W.mate (rowFiberSlot ts a s)) = rawSlot (V.mate (rowFiberSlot us b r))) :
    ∀ (s : RowFiber ts (squareMate ts W a)) (r : RowFiber us (squareMate us V b)),
      rawSlot (rowFiberSlot ts (squareMate ts W a) s) =
        rawSlot (rowFiberSlot us (squareMate us V b) r) →
      rawSlot (W.mate (rowFiberSlot ts (squareMate ts W a) s)) =
        rawSlot (V.mate (rowFiberSlot us (squareMate us V b) r)) := by
  intro s r he
  obtain ⟨s0,hs0⟩ := (mateRowEquiv ts W a ha).surjective s
  let x := globalPairRowCoordinates ts a s0
  let r0 := (globalPairRowCoordinates us b).symm x
  have hcoord : (globalPairRowCoordinates ts a).symm x = s0 :=
    (globalPairRowCoordinates ts a).symm_apply_apply s0
  have hrraw := treePairCoordinate_symm_raw htree hrow x
  change ((globalPairRowCoordinates ts a).symm x).1.val = r0.1.val ∧
    ((globalPairRowCoordinates ts a).symm x).2.val = r0.2.val at hrraw
  rw [hcoord] at hrraw
  have hraw0 : rawSlot (rowFiberSlot ts a s0) = rawSlot (rowFiberSlot us b r0) :=
    Prod.ext hblock (Prod.ext hrow (Prod.ext hrraw.1 hrraw.2))
  have hw : W.mate (rowFiberSlot ts a s0) = rowFiberSlot ts (squareMate ts W a) s := by
    rw [mateRowEquiv_actual_slot ts W a ha s0,hs0]
  have hknown := hsource s0 r0 hrraw.1 hrraw.2
  have hv : V.mate (rowFiberSlot us b r0) = rowFiberSlot us (squareMate us V b) r := by
    apply rawSlot_injective us
    exact hknown.symm.trans ((congrArg rawSlot hw).trans he)
  calc
    _ = rawSlot (rowFiberSlot ts a s0) := by rw [← hw,W.mate_involutive]
    _ = rawSlot (rowFiberSlot us b r0) := hraw0
    _ = _ := by rw [← hv,V.mate_involutive]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `word_mixed_transport` -/

section

/-!
# Actual mixed row-pair code reconstruction across varying tree words

The source-only cut determines whether the secondary symbol is consumed.
After revealing the two touched trees, the one joint binary/ternary read
recovers the full actual row mates in uniform literal addresses.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem raw_row_mates_eq_of_enter_and_mixedCode {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (hNo : NoAdjacentFR p) (hNo' : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (D : Finset (Vertex ts)) (F : Finset (Vertex us))
    (hD : mateVertexCuts ts W = D) (hF : mateVertexCuts us V = F)
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (ha : RegularSquare ts p a) (hb : RegularSquare us q b)
    (htree : ts a.1 = us b.1) (hrow : a.2.val = b.2.val)
    (s : RowFiber ts a) (r : RowFiber us b)
    (hcircle : s.1.val = r.1.val) (hord : s.2.val = r.2.val)
    (he : rawSlot (W.mate (rowFiberSlot ts a s)) = rawSlot (V.mate (rowFiberSlot us b r)))
    (htargetTree : ts (W.mate (rowFiberSlot ts a s)).1.1 =
      us (V.mate (rowFiberSlot us b r)).1.1)
    (hgood : sourceRowOwnerUncut ts D a ↔ sourceRowOwnerUncut us F b)
    (hc : mixedActualRowCode ts D hNo W hD a ha s =
      mixedActualRowCode us F hNo' V hF b hb r) :
    ∀ (s' : RowFiber ts a) (r' : RowFiber us b), s'.1.val = r'.1.val → s'.2.val = r'.2.val →
      rawSlot (W.mate (rowFiberSlot ts a s')) = rawSlot (V.mate (rowFiberSlot us b r')) := by
  by_cases hg : sourceRowOwnerUncut ts D a
  · have hg' := hgood.mp hg
    have hw : RowOwnerUncut ts W a := by
      apply (sourceRowOwnerUncut_actual ts W a).mp
      simpa only [hD] using hg
    have hv : RowOwnerUncut us V b := by
      apply (sourceRowOwnerUncut_actual us V b).mp
      simpa only [hF] using hg'
    have hpair := congrArg Prod.fst hc
    simp only [mixedActualRowCode,dite_eq_left hg,dite_eq_left hg'] at hpair
    exact raw_row_mates_eq_of_enter_and_pairCode ts us hNo hNo' W V a b ha hb hw hv
      htree hrow s r hcircle hord he htargetTree hpair
  · have hg' : ¬sourceRowOwnerUncut us F b := fun hh => hg (hgood.mpr hh)
    simp only [mixedActualRowCode,dite_eq_right hg,dite_eq_right hg'] at hc
    have hfirst := congrArg Prod.fst hc
    have hsecond := Option.some.inj (congrArg Prod.snd hc)
    have hsix := rootedSixSplit.injective (Prod.ext hfirst hsecond)
    exact raw_row_mates_eq_of_enter_and_rootedCode ts us W V a b ha hb
      htree hrow s r hcircle hord he htargetTree hsix

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
