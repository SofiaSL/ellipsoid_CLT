import graph.core.circle
import graph.first.source_mate_direction
import graph.block.closure
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Completing a last circle from previously decoded actual mates

The intrinsic two-slot circle swap and the actual Wick involution form
alternating cycles. Deleting one Wick edge does not disconnect its endpoints.
Consequently a LAST circle can be completed without a new reference when
all earlier non-F slots and the other slots at the current circle are known.
The latter are ordinary chronological/local exploration state conditions.

This proves a local forced step. It does not assert that every component has
such a starting slot, or a global bound on additional component references.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- A cycle made from two fixed-point-free involutions still joins the
endpoints of a deleted edge of the second involution. The relation may
identify additional points; no enumeration of the cycle is needed. -/
theorem two_involutions_complete_edge {X : Type*} [Fintype X]
    (A B : Equiv.Perm X) (hA : Function.Involutive A) (hB : Function.Involutive B)
    (hAf : ∀ x, A x ≠ x) (hBf : ∀ x, B x ≠ x)
    (r : Setoid X) (a : X)
    (hAr : ∀ x, r.r x (A x))
    (hBr : ∀ x, x ≠ a → x ≠ B a → r.r x (B x)) : r.r a (B a) := by
  classical
  by_contra hnot
  let U := {x : X // r.r a x}
  let : Fintype U := Fintype.ofFinite U
  let aU : U := ⟨a,r.refl a⟩
  have hmapsA (x : U) : r.r a (A x.val) := r.trans x.property (hAr x.val)
  let FA : U → U := fun x => ⟨A x.val,hmapsA x⟩
  have hFA : Function.Involutive FA := fun x => Subtype.ext (hA x.val)
  let PA : Equiv.Perm U := ⟨FA,FA,hFA,hFA⟩
  have hPAfree (x : U) : PA x ≠ x := by
    intro hx
    exact hAf x.val (congrArg Subtype.val hx)
  have hmapsB (x : U) (hx : x.val ≠ a) : r.r a (B x.val) := by
    have hxb : x.val ≠ B a := fun he => hnot (he ▸ x.property)
    exact r.trans x.property (hBr x.val hx hxb)
  let FB : U → U := fun x => if hx : x.val=a then x else ⟨B x.val,hmapsB x hx⟩
  have hFBval (x : U) : (FB x).val=if x.val=a then x.val else B x.val := by
    dsimp only [FB]
    split_ifs <;> rfl
  have hFB : Function.Involutive FB := by
    intro x
    by_cases hx : x.val=a
    · apply Subtype.ext
      simp only [hFBval,hx,ite_true]
    · have hBxa : B x.val ≠ a := by
        intro he
        have hxB : x.val=B a := by
          have hh := congrArg B he
          rw [hB x.val] at hh
          exact hh
        exact hnot (hxB ▸ x.property)
      apply Subtype.ext
      simp only [hFBval,hx,ite_false,hBxa]
      exact hB x.val
  let PB : Equiv.Perm U := ⟨FB,FB,hFB,hFB⟩
  have hPBfixed (x : U) : PB x=x ↔ x=aU := by
    constructor
    · intro hh
      by_cases hx : x.val=a
      · exact Subtype.ext hx
      · have hh' := congrArg Subtype.val hh
        change (FB x).val=x.val at hh'
        rw [hFBval,ite_eq_right hx] at hh'
        exact False.elim (hBf x.val hh')
    · intro hh
      subst x
      change FB aU=aU
      apply Subtype.ext
      rw [hFBval]
      simp only [aU,ite_true]
  have hPApow : PA^(2^1)=1 := by
    norm_num only [pow_one,pow_two]
    apply Equiv.ext
    intro x
    change FA (FA x)=x
    exact hFA x
  have hPBpow : PB^(2^1)=1 := by
    norm_num only [pow_one,pow_two]
    apply Equiv.ext
    intro x
    change FB (FB x)=x
    exact hFB x
  have hPAsupport : PA.supportᶜ=∅ := by
    ext x
    simp [Equiv.Perm.mem_support,hPAfree x]
  have hPBsupport : PB.supportᶜ={aU} := by
    ext x
    simpa only [Finset.mem_compl,Equiv.Perm.mem_support,not_not,
      Finset.mem_singleton] using hPBfixed x
  have hmodA := Equiv.Perm.card_compl_support_modEq (p:=2) (n:=1) hPApow
  have hmodB := Equiv.Perm.card_compl_support_modEq (p:=2) (n:=1) hPBpow
  rw [hPAsupport,Finset.card_empty] at hmodA
  rw [hPBsupport,Finset.card_singleton] at hmodB
  have hh : Nat.ModEq 2 0 1 := hmodA.trans hmodB.symm
  norm_num [Nat.ModEq] at hh

theorem circle_swap_class {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (x : FourierSlotOccurrence (Shapes ts)) :
    Quotient.mk p.circle (slotCircle ts (circleSlotSwap ts x)) =
      Quotient.mk p.circle (slotCircle ts x) := by
  have hh := congrArg (nodeClass ts p) (slotNode_circleSlotSwap ts x)
  simpa only [nodeClass_slotNode] using hh

theorem same_circle_of_block_class {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (x y : FourierSlotOccurrence τ)
    (hb : x.1.1=y.1.1)
    (hc : Quotient.mk p.circle ⟨x.1.1,x.1.2.2⟩ =
      Quotient.mk p.circle ⟨y.1.1,y.1.2.2⟩) :
    (⟨x.1.1,x.1.2.2⟩ : CircleOccurrence τ)=⟨y.1.1,y.1.2.2⟩ := by
  rcases x with ⟨⟨i,⟨b,c⟩⟩,n⟩
  rcases y with ⟨⟨j,⟨e,f⟩⟩,m⟩
  change i=j at hb
  subst j
  have hcf : c=f := p.circle_injective i c f (Quotient.exact hc)
  subst f
  rfl

/-- The deleted Wick edge has a circle-class path using only intrinsic
physical swaps and the other actual Wick edges in its original class.
Thus agreement on those edges transports the edge's circle relation across
patterns even when the complete circle partitions are not yet known. -/
theorem circle_relation_of_other_class_mates {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (a : FourierSlotOccurrence (Shapes ts))
    (hknown : ∀ x : FourierSlotOccurrence (Shapes ts),
      Quotient.mk p.circle (slotCircle ts x)=Quotient.mk p.circle (slotCircle ts a) →
      x≠a → x≠W.mate a → W.mate x=V.mate x) :
    Quotient.mk q.circle (slotCircle ts (W.mate a))=
      Quotient.mk q.circle (slotCircle ts a) := by
  classical
  let f : FourierSlotOccurrence (Shapes ts) → Option (Quotient q.circle) := fun x =>
    if Quotient.mk p.circle (slotCircle ts x)=Quotient.mk p.circle (slotCircle ts a)
    then some (Quotient.mk q.circle (slotCircle ts x)) else none
  have hAr (x : FourierSlotOccurrence (Shapes ts)) :
      (Setoid.ker f).r x (circleSlotSwap ts x) := by
    change f x=f (circleSlotSwap ts x)
    simp only [f,circle_swap_class ts p x,circle_swap_class ts q x]
  have hBr (x : FourierSlotOccurrence (Shapes ts)) (hxa : x≠a)
      (hxm : x≠W.mate a) : (Setoid.ker f).r x (W.mate x) := by
    change f x=f (W.mate x)
    have hp := W.mate_circle_class x
    change Quotient.mk p.circle (slotCircle ts (W.mate x))=
      Quotient.mk p.circle (slotCircle ts x) at hp
    by_cases hx : Quotient.mk p.circle (slotCircle ts x)=
        Quotient.mk p.circle (slotCircle ts a)
    · have hm := hknown x hx hxa hxm
      have hq := V.mate_circle_class x
      change Quotient.mk q.circle (slotCircle ts (V.mate x))=
        Quotient.mk q.circle (slotCircle ts x) at hq
      rw [← hm] at hq
      simp only [f,hp,hx,ite_true,hq]
    · simp only [f,hp,hx,ite_false]
  have hh := two_involutions_complete_edge (circleSlotSwap ts) W.mate
    (circleSlotSwap_involutive ts) W.mate_involutive
    (circleSlotSwap_ne ts) W.mate_ne (Setoid.ker f) a hAr hBr
  change f a=f (W.mate a) at hh
  have hp := W.mate_circle_class a
  change Quotient.mk p.circle (slotCircle ts (W.mate a))=
    Quotient.mk p.circle (slotCircle ts a) at hp
  simpa only [f,hp,eq_self_iff_true,ite_true,Option.some.injEq] using hh.symm

/-- At an actual LAST circle, chronological agreement on earlier non-F
blocks and local agreement at the other current-circle slots force this
mate. In particular the target block is not an additional stored reference.
No complete circle-partition agreement is assumed. -/
theorem last_circle_mate_forced_by_prior_nonfirst {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (a : FourierSlotOccurrence (Shapes ts))
    (hFp : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hlp : circleLast p (slotCircle ts a)=a.1.1)
    (hlq : circleLast q (slotCircle ts a)=a.1.1)
    (hprior : ∀ x : FourierSlotOccurrence (Shapes ts),
      x.1.1< a.1.1 → ¬FirstBlockStep p x.1.1 → W.mate x=V.mate x)
    (hother : ∀ x : FourierSlotOccurrence (Shapes ts),
      slotCircle ts x=slotCircle ts a → x≠a → W.mate x=V.mate x) :
    W.mate a=V.mate a := by
  have hknown (x : FourierSlotOccurrence (Shapes ts))
      (hx : Quotient.mk p.circle (slotCircle ts x)=
        Quotient.mk p.circle (slotCircle ts a))
      (hxa : x≠a) (hxm : x≠W.mate a) : W.mate x=V.mate x := by
    have hxl : x.1.1≤ a.1.1 := by
      have hh := le_lastAppearance p.circle Sigma.fst (slotCircle ts x)
      change x.1.1≤ circleLast p (slotCircle ts x) at hh
      have he := congrArg (lastAppearance p.circle Sigma.fst) hx
      change circleLast p (slotCircle ts x)=circleLast p (slotCircle ts a) at he
      rwa [he,hlp] at hh
    by_cases hxe : x.1.1=a.1.1
    · exact hother x (same_circle_of_block_class p x a hxe hx) hxa
    · have hxt : x.1.1< a.1.1 := lt_of_le_of_ne hxl hxe
      by_cases hFx : FirstBlockStep p x.1.1
      · have hmF := first_source_mate_not_first W x hFx
        have hmx : Quotient.mk p.circle (slotCircle ts (W.mate x))=
            Quotient.mk p.circle (slotCircle ts a) := (W.mate_circle_class x).trans hx
        have hml : (W.mate x).1.1≤ a.1.1 := by
          have hh := le_lastAppearance p.circle Sigma.fst (slotCircle ts (W.mate x))
          change (W.mate x).1.1≤ circleLast p (slotCircle ts (W.mate x)) at hh
          have he := congrArg (lastAppearance p.circle Sigma.fst) hmx
          change circleLast p (slotCircle ts (W.mate x))=circleLast p (slotCircle ts a) at he
          rwa [he,hlp] at hh
        have hmn : W.mate x≠a := by
          intro he
          have hh := congrArg W.mate he
          rw [W.mate_involutive x] at hh
          exact hxm hh
        have hmeq : W.mate (W.mate x)=V.mate (W.mate x) := by
          by_cases hme : (W.mate x).1.1=a.1.1
          · exact hother _ (same_circle_of_block_class p _ a hme hmx) hmn
          · exact hprior _ (lt_of_le_of_ne hml hme) hmF
        have hh := congrArg V.mate hmeq
        rw [W.mate_involutive x,V.mate_involutive (W.mate x)] at hh
        exact hh.symm
      · exact hprior x hxt hFx
  have hrel := circle_relation_of_other_class_mates ts W V a hknown
  let b := W.mate a
  have hbl : b.1.1< a.1.1 := by
    have hh := le_lastAppearance p.circle Sigma.fst (slotCircle ts b)
    change b.1.1≤ circleLast p (slotCircle ts b) at hh
    have he := congrArg (lastAppearance p.circle Sigma.fst) (W.mate_circle_class a)
    change circleLast p (slotCircle ts b)=circleLast p (slotCircle ts a) at he
    rw [he,hlp] at hh
    exact lt_of_le_of_ne hh (W.mate_block_ne a)
  have hVb : V.mate b=a := by
    by_cases hbF : FirstBlockStep p b.1.1
    · have hmF := first_source_mate_not_first V b ((hFp b.1.1).mp hbF)
      have hmx : Quotient.mk q.circle (slotCircle ts (V.mate b))=
          Quotient.mk q.circle (slotCircle ts a) := (V.mate_circle_class b).trans hrel
      have hml : (V.mate b).1.1≤ a.1.1 := by
        have hh := le_lastAppearance q.circle Sigma.fst (slotCircle ts (V.mate b))
        change (V.mate b).1.1≤ circleLast q (slotCircle ts (V.mate b)) at hh
        have he := congrArg (lastAppearance q.circle Sigma.fst) hmx
        change circleLast q (slotCircle ts (V.mate b))=circleLast q (slotCircle ts a) at he
        rwa [he,hlq] at hh
      by_cases hma : V.mate b=a
      · exact hma
      · have hmeq : W.mate (V.mate b)=V.mate (V.mate b) := by
          by_cases hme : (V.mate b).1.1=a.1.1
          · exact hother _ (same_circle_of_block_class q _ a hme hmx) hma
          · exact hprior _ (lt_of_le_of_ne hml hme)
              (fun hF => hmF ((hFp _).mp hF))
        rw [V.mate_involutive b] at hmeq
        have hh := congrArg W.mate hmeq
        rw [W.mate_involutive (V.mate b)] at hh
        simpa only [b,W.mate_involutive a] using hh
    · have hh := hprior b hbl hbF
      simpa only [b,W.mate_involutive a] using hh.symm
  have hh := congrArg V.mate hVb
  rw [V.mate_involutive b] at hh
  exact hh

/-- The local condition is just agreement on the other physical slot.
In particular the class may have arbitrarily many RF trace nodes: the
chronological completion replaces the old two-retained-node hypothesis. -/
theorem last_circle_mate_forced_of_known_swap {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (a : FourierSlotOccurrence (Shapes ts))
    (hFp : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hlp : circleLast p (slotCircle ts a)=a.1.1)
    (hlq : circleLast q (slotCircle ts a)=a.1.1)
    (hprior : ∀ x : FourierSlotOccurrence (Shapes ts),
      x.1.1< a.1.1 → ¬FirstBlockStep p x.1.1 → W.mate x=V.mate x)
    (hswap : W.mate (circleSlotSwap ts a)=V.mate (circleSlotSwap ts a)) :
    W.mate a=V.mate a := by
  apply last_circle_mate_forced_by_prior_nonfirst ts W V a hFp hlp hlq hprior
  intro x hx hxa
  have hn : slotNode ts a=slotNode ts x := congrArg (occurrenceNode ts) hx.symm
  have he : circleSlotSwap ts a=x :=
    circleSlotSwap_eq_of_node_eq_of_ne ts a x hn hxa.symm
  simpa only [he] using hswap

/-- For an actual last row, excluding a middle circle is enough to give
the LAST-circle condition used by the reference-free step. This applies
inside a critical S block with no middle circles as well as in R blocks. -/
theorem last_circle_of_last_square_not_middle {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p≠0)
    (a : FourierSlotOccurrence (Shapes ts))
    (hs : squareLast p (slotSquare ts a)=a.1.1)
    (hc : ¬BlockMiddleCircle p a.1.1 a.1.2.2) :
    circleLast p (slotCircle ts a)=a.1.1 := by
  have hpos : 0<(Shapes ts a.1.1).index a.1.2.1 a.1.2.2 :=
    lt_of_le_of_lt (Nat.zero_le a.2.val) a.2.isLt
  have hpast := last_square_forces_circle_past d p
    (fun i => Cactus.encode_index_le_two (ts i)) h a.1.1 a.1.2.1 a.1.2.2 hpos hs
  have hlo := block_le_circleLast p a.1.1 a.1.2.2
  apply le_antisymm _ hlo
  by_contra hnot
  exact hc ⟨hpast,lt_of_not_ge hnot⟩

/-- The LAST condition needs no extra stored datum on a genuine R block:
every entering circle except the outgoing boundary is its last occurrence. -/
theorem R_circle_mate_forced_of_known_swap {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (a : FourierSlotOccurrence (Shapes ts))
    (hFp : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hRp : LastBlockStep p a.1.1) (hRq : LastBlockStep q a.1.1)
    (hc : a.1.2.2≠(Shapes ts a.1.1).right)
    (hprior : ∀ x : FourierSlotOccurrence (Shapes ts),
      x.1.1< a.1.1 → ¬FirstBlockStep p x.1.1 → W.mate x=V.mate x)
    (hswap : W.mate (circleSlotSwap ts a)=V.mate (circleSlotSwap ts a)) :
    W.mate a=V.mate a :=
  last_circle_mate_forced_of_known_swap ts W V a hFp
    (hRp.2 _ hc) (hRq.2 _ hc) hprior hswap

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
