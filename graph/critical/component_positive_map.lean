import graph.critical.circle_mate_completion
import graph.exceptional.zero
import graph.core.square
import graph.cut.partition

/-!
# Component positive map

This module collects the following parts, each in its own section:

- `R_boundary_start`: An R run starts without a new reference after an unmarked S boundary
- `S_last_components`: Last-row components in an S block with no middle circles are anchored
- `component_positive_map`: Actual positive maps on a confined regular owned component
-/

/-! ## `R_boundary_start` -/

section

/-!
# An R run starts without a new reference after an unmarked S boundary

If one outgoing circle first appears in a block and last appears in the
immediately following block, every actual Wick mate of the next incoming
boundary slot is the other slot of that physical trace node. In particular
an S/R transition needs no global mate reference unless the S outgoing circle
is an actual middle circle.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem circle_occurrence_eq_of_same_block_class {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    (a b : CircleOccurrence τ) (hb : a.1=b.1)
    (hc : Quotient.mk p.circle a=Quotient.mk p.circle b) : a=b := by
  rcases a with ⟨i,c⟩
  rcases b with ⟨j,e⟩
  change i=j at hb
  subst j
  have he : c=e := p.circle_injective i c e (Quotient.exact hc)
  subst e
  rfl

theorem adjacent_first_last_boundary_mate_eq_swap {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (i j : Fin k) (hij : j.val=i.val+1)
    (hfirst : circleFirst p ⟨i,(Shapes ts i).right⟩=i)
    (hlast : circleLast p ⟨j,(Shapes ts j).left⟩=j)
    (a : FourierSlotOccurrence (Shapes ts))
    (ha : slotCircle ts a=⟨j,(Shapes ts j).left⟩) :
    W.mate a=circleSlotSwap ts a := by
  have hn : nextIndex i=j := by
    apply Fin.ext
    change (i.val+1)%k=j.val
    rw [← hij,Nat.mod_eq_of_lt j.isLt]
  have htrace : Quotient.mk p.circle ⟨i,(Shapes ts i).right⟩=
      Quotient.mk p.circle ⟨j,(Shapes ts j).left⟩ := by
    have hh := Quotient.sound (p.trace_boundary i)
    have he := congrArg (fun x : Fin k =>
      (⟨x,(Shapes ts x).left⟩ : CircleOccurrence (Shapes ts))) hn
    exact hh.trans (congrArg (Quotient.mk p.circle) he)
  have hac : Quotient.mk p.circle (slotCircle ts a)=
      Quotient.mk p.circle ⟨i,(Shapes ts i).right⟩ := by
    rw [ha]
    exact htrace.symm
  have hmc : Quotient.mk p.circle (slotCircle ts (W.mate a))=
      Quotient.mk p.circle ⟨i,(Shapes ts i).right⟩ :=
    (W.mate_circle_class a).trans hac
  have hlow : i≤(W.mate a).1.1 := by
    have hh := firstAppearance_le p.circle Sigma.fst (slotCircle ts (W.mate a))
    change circleFirst p (slotCircle ts (W.mate a))≤(W.mate a).1.1 at hh
    have he := congrArg (firstAppearance p.circle Sigma.fst) hmc
    change circleFirst p (slotCircle ts (W.mate a))=
      circleFirst p ⟨i,(Shapes ts i).right⟩ at he
    rwa [he,hfirst] at hh
  have hhigh : (W.mate a).1.1≤ j := by
    have hh := le_lastAppearance p.circle Sigma.fst (slotCircle ts (W.mate a))
    change (W.mate a).1.1≤ circleLast p (slotCircle ts (W.mate a)) at hh
    have he := congrArg (lastAppearance p.circle Sigma.fst) (hmc.trans htrace)
    change circleLast p (slotCircle ts (W.mate a))=
      circleLast p ⟨j,(Shapes ts j).left⟩ at he
    rwa [he,hlast] at hh
  have hablock : a.1.1=j := congrArg Sigma.fst ha
  have hmj : (W.mate a).1.1≠j := by
    intro he
    exact W.mate_block_ne a (he.trans hablock.symm)
  have hmi : (W.mate a).1.1=i := by
    apply Fin.ext
    have hne : (W.mate a).1.1.val≠j.val := fun he => hmj (Fin.ext he)
    change i.val≤(W.mate a).1.1.val at hlow
    change (W.mate a).1.1.val≤ j.val at hhigh
    omega
  have hmocc : slotCircle ts (W.mate a)=⟨i,(Shapes ts i).right⟩ :=
    circle_occurrence_eq_of_same_block_class p _ _ hmi hmc
  have hanode : slotNode ts a=Sum.inr i := by
    change occurrenceNode ts (slotCircle ts a)=_
    rw [ha]
    apply (occurrenceNode_outgoing_iff ts _ i).mpr
    exact Or.inr (by rw [hn])
  have hmnode : slotNode ts (W.mate a)=Sum.inr i := by
    change occurrenceNode ts (slotCircle ts (W.mate a))=_
    rw [hmocc]
    exact (occurrenceNode_outgoing_iff ts _ i).mpr (Or.inl rfl)
  exact (circleSlotSwap_eq_of_node_eq_of_ne ts a (W.mate a)
    (hanode.trans hmnode.symm) (W.mate_ne a).symm).symm

/-- An actual nonmiddle S outgoing boundary is first, because the next R
left boundary is its strictly later last occurrence. No local covariance
estimate or saved entering-mate reference is used. -/
theorem R_start_mate_eq_swap_of_previous_not_middle {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (i j : Fin k) (hij : j.val=i.val+1) (hR : LastBlockStep p j)
    (hnotmid : ¬BlockMiddleCircle p i (Shapes ts i).right)
    (a : FourierSlotOccurrence (Shapes ts))
    (ha : slotCircle ts a=⟨j,(Shapes ts j).left⟩) :
    W.mate a=circleSlotSwap ts a := by
  have hn : nextIndex i=j := by
    apply Fin.ext
    change (i.val+1)%k=j.val
    rw [← hij,Nat.mod_eq_of_lt j.isLt]
  have htrace : Quotient.mk p.circle ⟨i,(Shapes ts i).right⟩=
      Quotient.mk p.circle ⟨j,(Shapes ts j).left⟩ := by
    have hh := Quotient.sound (p.trace_boundary i)
    have he := congrArg (fun x : Fin k =>
      (⟨x,(Shapes ts x).left⟩ : CircleOccurrence (Shapes ts))) hn
    exact hh.trans (congrArg (Quotient.mk p.circle) he)
  have hlast : circleLast p ⟨j,(Shapes ts j).left⟩=j :=
    hR.2 _ (Cactus.encode (ts j)).boundary_distinct
  have hlasti : circleLast p ⟨i,(Shapes ts i).right⟩=j := by
    have hh := congrArg (lastAppearance p.circle Sigma.fst) htrace
    exact hh.trans hlast
  have hfuture : i< circleLast p ⟨i,(Shapes ts i).right⟩ := by
    rw [hlasti]
    change i.val< j.val
    omega
  have hfirst : circleFirst p ⟨i,(Shapes ts i).right⟩=i := by
    by_contra hne
    exact hnotmid ⟨lt_of_le_of_ne (circleFirst_le_block p i _) hne,hfuture⟩
  exact adjacent_first_last_boundary_mate_eq_swap ts W i j hij hfirst hlast a ha

/-- The two actual witnesses agree at such an R start automatically, even
when their complete square and circle partitions are still different. -/
theorem R_start_mates_agree_of_previous_not_middle {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (i j : Fin k) (hij : j.val=i.val+1)
    (hRp : LastBlockStep p j) (hRq : LastBlockStep q j)
    (hpm : ¬BlockMiddleCircle p i (Shapes ts i).right)
    (hqm : ¬BlockMiddleCircle q i (Shapes ts i).right)
    (a : FourierSlotOccurrence (Shapes ts))
    (ha : slotCircle ts a=⟨j,(Shapes ts j).left⟩) : W.mate a=V.mate a := by
  rw [R_start_mate_eq_swap_of_previous_not_middle ts W i j hij hRp hpm a ha,
    R_start_mate_eq_swap_of_previous_not_middle ts V i j hij hRq hqm a ha]

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `S_last_components` -/

section

/-!
# Last-row components in an S block with no middle circles are anchored

An actual regular row is first or last. A shared nonmiddle circle cannot
join a first row to a last row. The full original cactus is connected, and
an S block with no middle circles contains a middle, hence exceptional,
square. Therefore every regular-last component has an adjacent exceptional
row. Its full mate data is already part of the exceptional-row payload.

This is local anchoring, not a global weighted decoder theorem.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

def criticalRegularRowStep {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin k)
    (a b : Fin (Shapes ts i).squares) : Prop :=
  RegularSquare ts p ⟨i,a⟩ ∧ RegularSquare ts p ⟨i,b⟩ ∧
    ∃ c, (Shapes ts i).index a c≠0 ∧ (Shapes ts i).index b c≠0

abbrev CriticalRegularRowReach {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (i : Fin k) :=
  Relation.ReflTransGen (criticalRegularRowStep ts p i)

private theorem middle_square_not_regular {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (i : Fin k) (b : Fin (Shapes ts i).squares) (hb : BlockMiddleSquare p i b) :
    ¬RegularSquare ts p ⟨i,b⟩ := by
  intro hreg
  have hm : (⟨i,b⟩ : SquareOccurrence (Shapes ts)) ∈
      middleOccurrences p.square Sigma.fst := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
  have he := middleOccurrences_subset_exceptionalOccurrences p.square Sigma.fst hm
  exact hreg (Finset.mem_filter.mp he).2

private theorem regular_square_first_or_last {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (i : Fin k) (b : Fin (Shapes ts i).squares) (hb : RegularSquare ts p ⟨i,b⟩) :
    squareFirst p ⟨i,b⟩=i ∨ squareLast p ⟨i,b⟩=i :=
  square_first_or_last_of_not_middle p i b
    (fun hm => middle_square_not_regular ts p i b hm hb)

/-- Across a nonmiddle circle, a regular neighbor of a last row is also
last. The contradiction in the first case uses actual active-edge repetition.
-/
theorem regular_last_neighbor_of_no_middle_circle {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p≠0)
    (i : Fin k) (a b : Fin (Shapes ts i).squares) (c : Fin (Shapes ts i).circles)
    (ha : squareLast p ⟨i,a⟩=i) (hb : RegularSquare ts p ⟨i,b⟩)
    (hac : (Shapes ts i).index a c≠0) (hbc : (Shapes ts i).index b c≠0)
    (hc : ¬BlockMiddleCircle p i c) : squareLast p ⟨i,b⟩=i := by
  rcases regular_square_first_or_last ts p i b hb with hf | hl
  · have hpast := last_square_forces_circle_past d p
      (fun j => Cactus.encode_index_le_two (ts j)) h i a c (Nat.pos_of_ne_zero hac) ha
    have hfuture := first_square_forces_circle_future d p
      (fun j => Cactus.encode_index_le_two (ts j)) h i b c (Nat.pos_of_ne_zero hbc) hf
    exact False.elim (hc ⟨hpast,hfuture⟩)
  · exact hl

theorem local_shape_path_symm (τ : BipartiteShape)
    {x y : τ.Vertex} (h : Relation.ReflTransGen τ.Adjacent x y) :
    Relation.ReflTransGen τ.Adjacent y x := by
  induction h with
  | refl => exact .refl
  | @tail y z hp hyz ih =>
    have hzy : τ.Adjacent z y := by cases y <;> cases z <;> exact hyz
    exact (Relation.ReflTransGen.single hzy).trans ih

/-- Every last regular component has an actual local edge to an exceptional
row. The path stays entirely in regular rows; no global reference or chosen
component seed is part of the hypotheses. -/
theorem S_last_component_touches_exceptional_of_no_middle_circles {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p≠0)
    (i : Fin k) (hS : MiddleBlockStep p i) (hC : (middleCircles p i).card=0)
    (a : Fin (Shapes ts i).squares) (ha : RegularSquare ts p ⟨i,a⟩)
    (hal : squareLast p ⟨i,a⟩=i) :
    ∃ b e : Fin (Shapes ts i).squares, ∃ c : Fin (Shapes ts i).circles,
      CriticalRegularRowReach ts p i a b ∧ RegularSquare ts p ⟨i,b⟩ ∧
      squareLast p ⟨i,b⟩=i ∧ ¬RegularSquare ts p ⟨i,e⟩ ∧
      (Shapes ts i).index b c≠0 ∧ (Shapes ts i).index e c≠0 := by
  classical
  have hnomid (c : Fin (Shapes ts i).circles) : ¬BlockMiddleCircle p i c := by
    intro hc
    have hp : 0<(middleCircles p i).card := Finset.card_pos.mpr
      ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
    omega
  have hsep := encoded_S_step_weighted_middle_separator ts d p h i hS
  have hpos : 0<(middleSquares p i).card := by omega
  obtain ⟨e,he⟩ := Finset.card_pos.mp hpos
  have heBad : ¬RegularSquare ts p ⟨i,e⟩ :=
    middle_square_not_regular ts p i e (Finset.mem_filter.mp he).2
  have hpath : Relation.ReflTransGen (Shapes ts i).Adjacent (.inl a) (.inl e) :=
    (local_shape_path_symm _ (CactusSeparatorProof.encode_connected (ts i) (.inl a))).trans
      (CactusSeparatorProof.encode_connected (ts i) (.inl e))
  by_contra hnone
  have havoid (b : Fin (Shapes ts i).squares)
      (hb : CriticalRegularRowReach ts p i a b) (hbr : RegularSquare ts p ⟨i,b⟩)
      (hbl : squareLast p ⟨i,b⟩=i) (c : Fin (Shapes ts i).circles)
      (hbc : (Shapes ts i).index b c≠0) (u : Fin (Shapes ts i).squares)
      (huc : (Shapes ts i).index u c≠0) : RegularSquare ts p ⟨i,u⟩ := by
    by_contra hu
    exact hnone ⟨b,u,c,hb,hbr,hbl,hu,hbc,huc⟩
  have hproject {v : (Shapes ts i).Vertex}
      (hp : Relation.ReflTransGen (Shapes ts i).Adjacent (.inl a) v) :
      match v with
      | .inl b => CriticalRegularRowReach ts p i a b ∧
          RegularSquare ts p ⟨i,b⟩ ∧ squareLast p ⟨i,b⟩=i
      | .inr c => ∃ b, CriticalRegularRowReach ts p i a b ∧
          RegularSquare ts p ⟨i,b⟩ ∧ squareLast p ⟨i,b⟩=i ∧
          (Shapes ts i).index b c≠0 := by
    induction hp with
    | refl => exact ⟨.refl,ha,hal⟩
    | @tail v w hp hstep ih =>
      cases v with
      | inl b =>
        cases w with
        | inl u => exact False.elim hstep
        | inr c => exact ⟨b,ih.1,ih.2.1,ih.2.2,hstep⟩
      | inr c =>
        cases w with
        | inr e => exact False.elim hstep
        | inl u =>
          obtain ⟨b,hreach,hreg,hlast,hbc⟩ := ih
          have hu := havoid b hreach hreg hlast c hbc u hstep
          have hul := regular_last_neighbor_of_no_middle_circle ts d p h i b u c
            hlast hu hbc hstep (hnomid c)
          exact ⟨hreach.tail ⟨hreg,hu,c,hbc,hstep⟩,hu,hul⟩
  exact heBad (hproject hpath).2.1

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `component_positive_map` -/

section

/-!
# Actual positive maps on a confined regular owned component

An owned component may have one target block even though other components
of its original block have other targets. The proof-only cut here removes
the complement of the chosen component. Actual Wick square mates and their
circle classes then construct a positive map on that component. No map,
decoder, or target-circle reference is assumed.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- Actual regular row targets in one block, plus incidence of the retained
circles, construct a class-preserving positive map on the chosen domain.
The common target-block condition is a geometric confinement statement,
not a reconstruction hypothesis. -/
theorem actual_cut_positive_map_of_mate_block {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (i j : Fin k)
    (D : Finset (Shapes ts i).Vertex)
    (hregular : ∀ a : Fin (Shapes ts i).squares,
      (Sum.inl a : (Shapes ts i).Vertex) ∉ D → RegularSquare ts p ⟨i,a⟩)
    (htarget : ∀ a : Fin (Shapes ts i).squares,
      (Sum.inl a : (Shapes ts i).Vertex) ∉ D → (squareMate ts W ⟨i,a⟩).1=j)
    (hcircle : ∀ c : Fin (Shapes ts i).circles,
      (Sum.inr c : (Shapes ts i).Vertex) ∉ D →
      ∃ a : Fin (Shapes ts i).squares,
        (Sum.inl a : (Shapes ts i).Vertex) ∉ D ∧ (Shapes ts i).index a c≠0) :
    ∃ e : BipartiteShape.CutPositiveMap (Shapes ts i) (Shapes ts j) D,
      (∀ a, Quotient.mk p.square ⟨j,e.square a⟩=Quotient.mk p.square ⟨i,a.val⟩) ∧
      (∀ c, Quotient.mk p.circle ⟨j,e.circle c⟩=Quotient.mk p.circle ⟨i,c.val⟩) := by
  classical
  let A := {a : Fin (Shapes ts i).squares // (Sum.inl a : (Shapes ts i).Vertex) ∉ D}
  let C := {c : Fin (Shapes ts i).circles // (Sum.inr c : (Shapes ts i).Vertex) ∉ D}
  have hexA (a : A) : ∃ b : Fin (Shapes ts j).squares,
      Quotient.mk p.square ⟨j,b⟩=Quotient.mk p.square ⟨i,a.val⟩ := by
    have hz : ∃ l : Fin k, ∃ b : Fin (Shapes ts l).squares,
        squareMate ts W ⟨i,a.val⟩=⟨l,b⟩ := ⟨_,_,rfl⟩
    obtain ⟨l,b,hb⟩ := hz
    have hl : l=j := by
      have hh := htarget a.val a.property
      rw [hb] at hh
      exact hh
    subst l
    refine ⟨b,?_⟩
    have hh := squareMate_class ts W ⟨i,a.val⟩
    rwa [hb] at hh
  have hexC (c : C) : ∃ b : Fin (Shapes ts j).circles,
      Quotient.mk p.circle ⟨j,b⟩=Quotient.mk p.circle ⟨i,c.val⟩ := by
    obtain ⟨a,ha,hac⟩ := hcircle c.val c.property
    let x := rowFiberSlot ts ⟨i,a⟩ (⟨c.val,⟨0,Nat.pos_of_ne_zero hac⟩⟩ : RowFiber ts ⟨i,a⟩)
    have hxb : (W.mate x).1.1=j :=
      (congrArg Sigma.fst (mate_slotSquare ts W x (hregular a ha))).trans (htarget a ha)
    have hz : ∃ l : Fin k, ∃ b : Fin (Shapes ts l).circles,
        slotCircle ts (W.mate x)=⟨l,b⟩ := ⟨_,_,rfl⟩
    obtain ⟨l,b,hb⟩ := hz
    have hl : l=j := by
      have hh := congrArg Sigma.fst hb
      exact hh.symm.trans hxb
    subst l
    refine ⟨b,?_⟩
    have hh := W.mate_circle_class x
    change Quotient.mk p.circle (slotCircle ts (W.mate x))=
      Quotient.mk p.circle ⟨i,c.val⟩ at hh
    rwa [hb] at hh
  let fA : A → Fin (Shapes ts j).squares := fun a => (hexA a).choose
  let fC : C → Fin (Shapes ts j).circles := fun c => (hexC c).choose
  have hfA (a : A) : Quotient.mk p.square ⟨j,fA a⟩=Quotient.mk p.square ⟨i,a.val⟩ :=
    (hexA a).choose_spec
  have hfC (c : C) : Quotient.mk p.circle ⟨j,fC c⟩=Quotient.mk p.circle ⟨i,c.val⟩ :=
    (hexC c).choose_spec
  have hinjA : Function.Injective fA := by
    intro a b hab
    apply Subtype.ext
    apply p.square_injective i
    exact Quotient.exact ((hfA a).symm.trans
      ((congrArg (fun r => Quotient.mk p.square ⟨j,r⟩) hab).trans (hfA b)))
  have hinjC : Function.Injective fC := by
    intro a b hab
    apply Subtype.ext
    apply p.circle_injective i
    exact Quotient.exact ((hfC a).symm.trans
      ((congrArg (fun r => Quotient.mk p.circle ⟨j,r⟩) hab).trans (hfC b)))
  have hpositive (a : A) (c : C) (hac : (Shapes ts i).index a.val c.val≠0) :
      (Shapes ts j).index (fA a) (fC c)≠0 := by
    let x := rowFiberSlot ts ⟨i,a.val⟩
      (⟨c.val,⟨0,Nat.pos_of_ne_zero hac⟩⟩ : RowFiber ts ⟨i,a.val⟩)
    have hxb : (W.mate x).1.1=j :=
      (congrArg Sigma.fst (mate_slotSquare ts W x (hregular a.val a.property))).trans
        (htarget a.val a.property)
    have hxs := W.mate_square_class x
    have hxc := W.mate_circle_class x
    generalize hy : W.mate x=y at hxb hxs hxc
    rcases y with ⟨⟨l,⟨b,e⟩⟩,n⟩
    change l=j at hxb
    subst l
    have hb : b=fA a := p.square_injective j b (fA a)
      (Quotient.exact (hxs.trans (hfA a).symm))
    have he : e=fC c := p.circle_injective j e (fC c)
      (Quotient.exact (hxc.trans (hfC c).symm))
    subst b
    subst e
    exact Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le n.val) n.isLt)
  exact ⟨⟨⟨fA,hinjA⟩,⟨fC,hinjC⟩,hpositive⟩,hfA,hfC⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
