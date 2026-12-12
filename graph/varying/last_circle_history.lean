import graph.varying.word
import graph.critical.R_incoming

/-!
# Last circle history

This module collects the following parts, each in its own section:

- `deleted_circle_completion`: Deleted actual circle-edge completion across genuinely different words
- `last_circle_history`: Cross-word LAST-circle completion from decoded actual rowpair history
-/

/-! ## `deleted_circle_completion` -/

section

/-!
# Deleted actual circle-edge completion across genuinely different words

The slot universes may differ. Every known nonendpoint edge is transported
in literal addresses, using only its already revealed source tree. Physical
swaps are compared by literal node addresses. Finite involution parity then
transports the missing edge's circle relation, and mutual actual edge history
forces its complete raw mate. The current source tree may remain unknown:
only its actual physicalswap raw address is needed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- Literal physical-node equality transports circle classes even when the
containing words are different; it does not inspect either source tree. -/
theorem varying_circle_class_eq_of_raw_node_eq {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (q : TraceOverlapPattern (Shapes us))
    (x y : FourierSlotOccurrence (Shapes ts))
    (u v : FourierSlotOccurrence (Shapes us))
    (hxu : rawSlot x = rawSlot u) (hyv : rawSlot y = rawSlot v)
    (hnode : slotNode ts x = slotNode ts y) :
    Quotient.mk q.circle (slotCircle us u) = Quotient.mk q.circle (slotCircle us v) := by
  have hn : slotNode us u = slotNode us v := by
    apply rawCircleNode_injective us
    rw [rawCircleNode_slotNode,rawCircleNode_slotNode,← hxu,← hyv]
    have hh := congrArg (rawCircleNode ts) hnode
    simpa only [rawCircleNode_slotNode] using hh
  have hh := congrArg (nodeClass us q) hn
  simpa only [nodeClass_slotNode] using hh

/-- Transport all but the one missing actual Wick edge of a circle class.
Known edge history supplies literal source/target addresses and only the
already revealed source tree. No future whole-word equality is required. -/
theorem raw_circle_relation_of_other_class_mates {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (a : FourierSlotOccurrence (Shapes ts)) (c : FourierSlotOccurrence (Shapes us))
    (hac : rawSlot a = rawSlot c)
    (hcurrentSwap : rawSlot (circleSlotSwap ts a) = rawSlot (circleSlotSwap us c))
    (hknown : ∀ x : FourierSlotOccurrence (Shapes ts),
      Quotient.mk p.circle (slotCircle ts x) = Quotient.mk p.circle (slotCircle ts a) →
      x ≠ a → x ≠ W.mate a →
      ∃ y : FourierSlotOccurrence (Shapes us), rawSlot x = rawSlot y ∧
        ts x.1.1 = us x.1.1 ∧ rawSlot (W.mate x) = rawSlot (V.mate y)) :
    ∃ b : FourierSlotOccurrence (Shapes us), rawSlot (W.mate a) = rawSlot b ∧
      Quotient.mk q.circle (slotCircle us b) = Quotient.mk q.circle (slotCircle us c) := by
  classical
  let b := W.mate a
  have hbclass : Quotient.mk p.circle (slotCircle ts b) =
      Quotient.mk p.circle (slotCircle ts a) := W.mate_circle_class a
  have hbvalid : ∃ z : FourierSlotOccurrence (Shapes us), rawSlot b = rawSlot z := by
    let x := circleSlotSwap ts b
    have hxc : Quotient.mk p.circle (slotCircle ts x) =
        Quotient.mk p.circle (slotCircle ts a) :=
      (circle_swap_class ts p b).trans hbclass
    by_cases hxa : x = a
    · have hba : b = circleSlotSwap ts a := by
        have hh := congrArg (circleSlotSwap ts) hxa
        simpa only [x,circleSlotSwap_involutive ts b] using hh
      exact ⟨circleSlotSwap us c,(congrArg rawSlot hba).trans hcurrentSwap⟩
    · have hxb : x ≠ b := circleSlotSwap_ne ts b
      obtain ⟨y,hxy,ht,_⟩ := hknown x hxc hxa hxb
      refine ⟨circleSlotSwap us y,?_⟩
      have hh := raw_circleSlotSwap_eq_of_local_tree_eq ts us x y hxy ht
      simpa only [x,circleSlotSwap_involutive ts b] using hh
  have hvalid (x : FourierSlotOccurrence (Shapes ts))
      (hx : Quotient.mk p.circle (slotCircle ts x) =
        Quotient.mk p.circle (slotCircle ts a)) :
      ∃ y : FourierSlotOccurrence (Shapes us), rawSlot x = rawSlot y := by
    by_cases hxa : x = a
    · exact ⟨c,(congrArg rawSlot hxa).trans hac⟩
    by_cases hxb : x = b
    · simpa only [hxb] using hbvalid
    obtain ⟨y,hxy,_,_⟩ := hknown x hx hxa hxb
    exact ⟨y,hxy⟩
  let actual (x : FourierSlotOccurrence (Shapes ts))
      (hx : Quotient.mk p.circle (slotCircle ts x) =
        Quotient.mk p.circle (slotCircle ts a)) : FourierSlotOccurrence (Shapes us) :=
    Classical.choose (hvalid x hx)
  have hactual (x : FourierSlotOccurrence (Shapes ts))
      (hx : Quotient.mk p.circle (slotCircle ts x) =
        Quotient.mk p.circle (slotCircle ts a)) : rawSlot x = rawSlot (actual x hx) :=
    Classical.choose_spec (hvalid x hx)
  let f : FourierSlotOccurrence (Shapes ts) → Option (Quotient q.circle) := fun x =>
    if hx : Quotient.mk p.circle (slotCircle ts x) = Quotient.mk p.circle (slotCircle ts a)
    then some (Quotient.mk q.circle (slotCircle us (actual x hx))) else none
  have hAr (x : FourierSlotOccurrence (Shapes ts)) :
      (Setoid.ker f).r x (circleSlotSwap ts x) := by
    change f x = f (circleSlotSwap ts x)
    by_cases hx : Quotient.mk p.circle (slotCircle ts x) =
        Quotient.mk p.circle (slotCircle ts a)
    · have hAx := (circle_swap_class ts p x).trans hx
      simp only [f,dite_eq_left hx,dite_eq_left hAx]
      apply congrArg some
      exact varying_circle_class_eq_of_raw_node_eq ts us q x (circleSlotSwap ts x)
        (actual x hx) (actual (circleSlotSwap ts x) hAx) (hactual x hx)
        (hactual _ hAx) (slotNode_circleSlotSwap ts x).symm
    · have hAx : Quotient.mk p.circle (slotCircle ts (circleSlotSwap ts x)) ≠
          Quotient.mk p.circle (slotCircle ts a) := by
        simpa only [circle_swap_class] using hx
      simp only [f,dite_eq_right hx,dite_eq_right hAx]
  have hBr (x : FourierSlotOccurrence (Shapes ts)) (hxa : x ≠ a)
      (hxb : x ≠ W.mate a) : (Setoid.ker f).r x (W.mate x) := by
    change f x = f (W.mate x)
    have hp : Quotient.mk p.circle (slotCircle ts (W.mate x)) =
        Quotient.mk p.circle (slotCircle ts x) := W.mate_circle_class x
    by_cases hx : Quotient.mk p.circle (slotCircle ts x) =
        Quotient.mk p.circle (slotCircle ts a)
    · have hBx : Quotient.mk p.circle (slotCircle ts (W.mate x)) =
          Quotient.mk p.circle (slotCircle ts a) := hp.trans hx
      obtain ⟨y,hxy,_,hmy⟩ := hknown x hx hxa hxb
      have hy : actual x hx = y := rawSlot_injective us ((hactual x hx).symm.trans hxy)
      have hBy : actual (W.mate x) hBx = V.mate y :=
        rawSlot_injective us ((hactual _ hBx).symm.trans hmy)
      dsimp only [f]
      rw [dite_eq_left hx,dite_eq_left hBx,hy,hBy]
      exact congrArg some (V.mate_circle_class y).symm
    · have hBx : Quotient.mk p.circle (slotCircle ts (W.mate x)) ≠
          Quotient.mk p.circle (slotCircle ts a) := by
        exact fun hh => hx (hp.symm.trans hh)
      dsimp only [f]
      rw [dite_eq_right hx,dite_eq_right hBx]
  have hh := two_involutions_complete_edge (circleSlotSwap ts) W.mate
    (circleSlotSwap_involutive ts) W.mate_involutive
    (circleSlotSwap_ne ts) W.mate_ne (Setoid.ker f) a hAr hBr
  have hac' : actual a rfl = c := rawSlot_injective us ((hactual a rfl).symm.trans hac)
  change f a = f b at hh
  simp only [f,dite_eq_left (Eq.refl _),dite_eq_left hbclass,Option.some.injEq] at hh
  refine ⟨actual b hbclass,hactual b hbclass,?_⟩
  rw [hac'] at hh
  exact hh.symm

/-- Mutual actual edge history completes the raw Wick edge. This is the
cross-word local counterpart of LAST-circle completion: chronological LAST
history supplies its two `hknown` inputs by inversion of decoded rowpairs.
The current source tree and unknown target tree are never premises. -/
theorem raw_mates_eq_of_other_circle_class_edges {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (a : FourierSlotOccurrence (Shapes ts)) (c : FourierSlotOccurrence (Shapes us))
    (hac : rawSlot a = rawSlot c)
    (hcurrentSwap : rawSlot (circleSlotSwap ts a) = rawSlot (circleSlotSwap us c))
    (hknownP : ∀ x : FourierSlotOccurrence (Shapes ts),
      Quotient.mk p.circle (slotCircle ts x) = Quotient.mk p.circle (slotCircle ts a) →
      x ≠ a → x ≠ W.mate a →
      ∃ y : FourierSlotOccurrence (Shapes us), rawSlot x = rawSlot y ∧
        ts x.1.1 = us x.1.1 ∧ rawSlot (W.mate x) = rawSlot (V.mate y))
    (hknownQ : ∀ y : FourierSlotOccurrence (Shapes us),
      Quotient.mk q.circle (slotCircle us y) = Quotient.mk q.circle (slotCircle us c) →
      y ≠ c → y ≠ V.mate c →
      ∃ x : FourierSlotOccurrence (Shapes ts), rawSlot y = rawSlot x ∧
        us y.1.1 = ts y.1.1 ∧ rawSlot (V.mate y) = rawSlot (W.mate x)) :
    rawSlot (W.mate a) = rawSlot (V.mate c) := by
  obtain ⟨b,hbraw,hbclass⟩ := raw_circle_relation_of_other_class_mates ts us W V a c
    hac hcurrentSwap hknownP
  by_cases hb : b = V.mate c
  · exact hbraw.trans (congrArg rawSlot hb)
  have hbc : b ≠ c := by
    intro he
    have hh := hbraw.trans ((congrArg rawSlot he).trans hac.symm)
    exact W.mate_ne a (rawSlot_injective ts hh)
  obtain ⟨x,hbx,_,hm⟩ := hknownQ b hbclass hbc hb
  have hx : x = W.mate a := (rawSlot_injective ts (hbraw.trans hbx)).symm
  subst x
  rw [W.mate_involutive] at hm
  have hmc : V.mate b = c := rawSlot_injective us (hm.trans hac)
  have hh := congrArg V.mate hmc
  rw [V.mate_involutive] at hh
  exact hbraw.trans (congrArg rawSlot hh)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `last_circle_history` -/

section

/-!
# Cross-word LAST-circle completion from decoded actual rowpair history

A decoded edge carries its common raw source/mate addresses and both
already revealed containing trees. This property is closed under Wick
inversion. Every other edge of a LAST circle is exceptional, earlier LAST,
or the inverse of such an edge (with the current other slot allowed).
Thus the differing-universe deleted-edge theorem applies to actual parser
state, without any whole-word equality or target entering-image field.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

def RawKnownMateEdge {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (x : FourierSlotOccurrence (Shapes ts)) : Prop :=
  ∃ y : FourierSlotOccurrence (Shapes us), rawSlot x = rawSlot y ∧
    ts x.1.1 = us x.1.1 ∧
    ts (W.mate x).1.1 = us (W.mate x).1.1 ∧
    rawSlot (W.mate x) = rawSlot (V.mate y)

/-- Actual known rowpairs include both row directions, even when only the
LAST source was visited by the chronological parser. -/
theorem RawKnownMateEdge.inverse {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (x : FourierSlotOccurrence (Shapes ts)) (hx : RawKnownMateEdge ts us W V x) :
    RawKnownMateEdge ts us W V (W.mate x) := by
  obtain ⟨y,hxy,hsource,htarget,hmate⟩ := hx
  refine ⟨V.mate y,hmate,htarget,?_,?_⟩
  · rw [W.mate_involutive x]
    exact hsource
  · rw [W.mate_involutive x,V.mate_involutive y]
    exact hxy

private theorem varying_history_circle_occurrence_eq {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    (x y : FourierSlotOccurrence τ) (hb : x.1.1 = y.1.1)
    (hc : Quotient.mk p.circle ⟨x.1.1,x.1.2.2⟩ =
      Quotient.mk p.circle ⟨y.1.1,y.1.2.2⟩) :
    (⟨x.1.1,x.1.2.2⟩ : CircleOccurrence τ) = ⟨y.1.1,y.1.2.2⟩ := by
  rcases x with ⟨⟨i,⟨b,c⟩⟩,n⟩
  rcases y with ⟨⟨j,⟨e,f⟩⟩,m⟩
  change i = j at hb
  subst j
  have he : c = f := p.circle_injective i c f (Quotient.exact hc)
  subst f
  rfl

/-- The actual local history supplied by a LAST-row parser accounts for
every nonendpoint edge of this original circle class. -/
theorem rawKnownMateEdge_of_last_circle_history {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (a : FourierSlotOccurrence (Shapes ts))
    (hlast : circleLast p (slotCircle ts a) = a.1.1)
    (hex : ∀ x : FourierSlotOccurrence (Shapes ts),
      ¬RegularSquare ts p (slotSquare ts x) → RawKnownMateEdge ts us W V x)
    (hprior : ∀ x : FourierSlotOccurrence (Shapes ts), x.1.1 < a.1.1 →
      RegularSquare ts p (slotSquare ts x) →
      squareLast p (slotSquare ts x) = x.1.1 → RawKnownMateEdge ts us W V x)
    (hswap : RawKnownMateEdge ts us W V (circleSlotSwap ts a))
    (x : FourierSlotOccurrence (Shapes ts))
    (hx : Quotient.mk p.circle (slotCircle ts x) = Quotient.mk p.circle (slotCircle ts a))
    (hxa : x ≠ a) (hxm : x ≠ W.mate a) : RawKnownMateEdge ts us W V x := by
  have hother (y : FourierSlotOccurrence (Shapes ts))
      (hy : slotCircle ts y = slotCircle ts a) (hya : y ≠ a) : RawKnownMateEdge ts us W V y := by
    have hn : slotNode ts a = slotNode ts y := congrArg (occurrenceNode ts) hy.symm
    have hh := circleSlotSwap_eq_of_node_eq_of_ne ts a y hn hya.symm
    simpa only [hh] using hswap
  have hclass_le (y : FourierSlotOccurrence (Shapes ts))
      (hy : Quotient.mk p.circle (slotCircle ts y) =
        Quotient.mk p.circle (slotCircle ts a)) : y.1.1 ≤ a.1.1 := by
    have hh := le_lastAppearance p.circle Sigma.fst (slotCircle ts y)
    change y.1.1 ≤ circleLast p (slotCircle ts y) at hh
    have he := congrArg (lastAppearance p.circle Sigma.fst) hy
    change circleLast p (slotCircle ts y) = circleLast p (slotCircle ts a) at he
    rwa [he,hlast] at hh
  by_cases hr : RegularSquare ts p (slotSquare ts x)
  · by_cases hl : squareLast p (slotSquare ts x) = x.1.1
    · by_cases he : x.1.1 = a.1.1
      · exact hother x (varying_history_circle_occurrence_eq p x a he hx) hxa
      · exact hprior x (lt_of_le_of_ne (hclass_le x hx) he) hr hl
    · have hmreg : RegularSquare ts p (slotSquare ts (W.mate x)) := by
        simpa only [RegularSquare,slotSquare,W.mate_square_class x] using hr
      have hmlast := regular_mate_last_of_not_last ts W x hr hl
      have hmx : Quotient.mk p.circle (slotCircle ts (W.mate x)) =
          Quotient.mk p.circle (slotCircle ts a) := (W.mate_circle_class x).trans hx
      have hmn : W.mate x ≠ a := by
        intro he
        have hh := congrArg W.mate he
        rw [W.mate_involutive x] at hh
        exact hxm hh
      have hready : RawKnownMateEdge ts us W V (W.mate x) := by
        by_cases he : (W.mate x).1.1 = a.1.1
        · exact hother _ (varying_history_circle_occurrence_eq p _ a he hmx) hmn
        · exact hprior _ (lt_of_le_of_ne (hclass_le _ hmx) he) hmreg hmlast
      have hh := RawKnownMateEdge.inverse ts us W V (W.mate x) hready
      rw [W.mate_involutive x] at hh
      exact hh
  · exact hex x hr

/-- Full cross-word LAST-circle completion with actual decoded-edge
histories on both sides. No common future tree word, source tree at this
entry, complete circle partition, or target entering-image is assumed. -/
theorem raw_last_circle_mate_forced_by_prior_last_rows {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (a : FourierSlotOccurrence (Shapes ts)) (c : FourierSlotOccurrence (Shapes us))
    (hac : rawSlot a = rawSlot c)
    (hcurrentSwap : rawSlot (circleSlotSwap ts a) = rawSlot (circleSlotSwap us c))
    (hlp : circleLast p (slotCircle ts a) = a.1.1)
    (hlq : circleLast q (slotCircle us c) = c.1.1)
    (hexP : ∀ x : FourierSlotOccurrence (Shapes ts),
      ¬RegularSquare ts p (slotSquare ts x) → RawKnownMateEdge ts us W V x)
    (hexQ : ∀ y : FourierSlotOccurrence (Shapes us),
      ¬RegularSquare us q (slotSquare us y) → RawKnownMateEdge us ts V W y)
    (hpriorP : ∀ x : FourierSlotOccurrence (Shapes ts), x.1.1 < a.1.1 →
      RegularSquare ts p (slotSquare ts x) →
      squareLast p (slotSquare ts x) = x.1.1 → RawKnownMateEdge ts us W V x)
    (hpriorQ : ∀ y : FourierSlotOccurrence (Shapes us), y.1.1 < c.1.1 →
      RegularSquare us q (slotSquare us y) →
      squareLast q (slotSquare us y) = y.1.1 → RawKnownMateEdge us ts V W y)
    (hswapP : RawKnownMateEdge ts us W V (circleSlotSwap ts a))
    (hswapQ : RawKnownMateEdge us ts V W (circleSlotSwap us c)) :
    rawSlot (W.mate a) = rawSlot (V.mate c) := by
  apply raw_mates_eq_of_other_circle_class_edges ts us W V a c hac hcurrentSwap
  · intro x hx hxa hxm
    obtain ⟨y,hxy,hs,_,hm⟩ := rawKnownMateEdge_of_last_circle_history ts us W V a hlp
      hexP hpriorP hswapP x hx hxa hxm
    exact ⟨y,hxy,hs,hm⟩
  · intro y hy hyc hym
    obtain ⟨x,hyx,hs,_,hm⟩ := rawKnownMateEdge_of_last_circle_history us ts V W c hlq
      hexQ hpriorQ hswapQ y hy hyc hym
    exact ⟨x,hyx,hs,hm⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
