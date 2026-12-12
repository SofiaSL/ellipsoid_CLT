import graph.critical.circle_mate_completion
import graph.core.square
import graph.critical.component_positive_map
import graph.core.global_owner_budget

/-!
# R incoming

This module collects the following parts, each in its own section:

- `last_row_completion`: LAST-circle completion with only earlier LAST rows known
- `R_row_propagation`: Whole R-block propagation from its derived incoming mate
- `R_incoming`: R-block incoming mates are derived, not stored as component seeds
-/

/-! ## `last_row_completion` -/

section

/-!
# LAST-circle completion with only earlier LAST rows known

Earlier S blocks may contain FIRST rows whose partners have not yet been
visited. Thus the chronological induction knows exceptional mates and earlier
regular LAST rows, rather than every slot in earlier non-F blocks. Inside a
circle whose last occurrence is the current block, a FIRST row's partner is
itself a LAST row no later than the current block. This supplies the missing
edges of the actual alternating circle cycle.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem regular_last_of_mate_block_lt {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (a : FourierSlotOccurrence (Shapes ts))
    (ha : RegularSquare ts p (slotSquare ts a))
    (hlt : (W.mate a).1.1< a.1.1) : squareLast p (slotSquare ts a)=a.1.1 := by
  have hm := Finset.max'_mem
    (appearanceBlocks p.square Sigma.fst (Quotient.mk p.square (slotSquare ts a)))
    (appearanceBlocks_nonempty _ _ _)
  obtain ⟨b,hb,hclass⟩ := (mem_appearanceBlocks_iff _ _ _ _).mp hm
  have hc := (W.regularSquare_class_eq_iff_occurrence_or_mate a
    (regularSquare_appearance_card_two ts W (slotSquare ts a) ha) b).mp hclass
  rcases hc with hc | hc
  · exact hb.symm.trans (congrArg Sigma.fst hc)
  · have hlo := le_lastAppearance p.square Sigma.fst (slotSquare ts a)
    have he : squareLast p (slotSquare ts a)=(W.mate a).1.1 :=
      hb.symm.trans (congrArg Sigma.fst hc)
    change a.1.1 ≤ squareLast p (slotSquare ts a) at hlo
    rw [he] at hlo
    exact False.elim (not_lt_of_ge hlo hlt)

theorem regular_mate_last_of_not_last {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (a : FourierSlotOccurrence (Shapes ts))
    (ha : RegularSquare ts p (slotSquare ts a))
    (hn : squareLast p (slotSquare ts a)≠a.1.1) :
    squareLast p (slotSquare ts (W.mate a))=(W.mate a).1.1 := by
  have hm : RegularSquare ts p (slotSquare ts (W.mate a)) := by
    simpa only [RegularSquare,slotSquare,W.mate_square_class a] using ha
  have hle : a.1.1≤(W.mate a).1.1 := by
    by_contra hnot
    exact hn (regular_last_of_mate_block_lt ts W a ha (lt_of_not_ge hnot))
  have hlt : a.1.1<(W.mate a).1.1 :=
    lt_of_le_of_ne hle (W.mate_block_ne a).symm
  apply regular_last_of_mate_block_lt ts W (W.mate a) hm
  simpa only [W.mate_involutive a] using hlt

/-- The induction needs only exceptional rows and earlier regular-LAST
rows. Shared direction bits are actual predicates on the original rows;
they do not supply a mate or a component-start reference. -/
theorem last_circle_mate_forced_by_prior_last_rows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hreg : ∀ b, RegularSquare ts p b ↔ RegularSquare ts q b)
    (hdir : ∀ b, RegularSquare ts p b →
      (squareLast p b=b.1 ↔ squareLast q b=b.1))
    (hex : ∀ x : FourierSlotOccurrence (Shapes ts),
      ¬RegularSquare ts p (slotSquare ts x) → W.mate x=V.mate x)
    (a : FourierSlotOccurrence (Shapes ts))
    (hlp : circleLast p (slotCircle ts a)=a.1.1)
    (hlq : circleLast q (slotCircle ts a)=a.1.1)
    (hprior : ∀ x : FourierSlotOccurrence (Shapes ts), x.1.1< a.1.1 →
      RegularSquare ts p (slotSquare ts x) →
      squareLast p (slotSquare ts x)=x.1.1 → W.mate x=V.mate x)
    (hswap : W.mate (circleSlotSwap ts a)=V.mate (circleSlotSwap ts a)) :
    W.mate a=V.mate a := by
  have hother (x : FourierSlotOccurrence (Shapes ts))
      (hx : slotCircle ts x=slotCircle ts a) (hxa : x≠a) : W.mate x=V.mate x := by
    have hn : slotNode ts a=slotNode ts x := congrArg (occurrenceNode ts) hx.symm
    have he := circleSlotSwap_eq_of_node_eq_of_ne ts a x hn hxa.symm
    simpa only [he] using hswap
  have hclass_le (x : FourierSlotOccurrence (Shapes ts))
      (hx : Quotient.mk p.circle (slotCircle ts x)=
        Quotient.mk p.circle (slotCircle ts a)) : x.1.1≤ a.1.1 := by
    have hh := le_lastAppearance p.circle Sigma.fst (slotCircle ts x)
    change x.1.1≤ circleLast p (slotCircle ts x) at hh
    have he := congrArg (lastAppearance p.circle Sigma.fst) hx
    change circleLast p (slotCircle ts x)=circleLast p (slotCircle ts a) at he
    rwa [he,hlp] at hh
  have hknown (x : FourierSlotOccurrence (Shapes ts))
      (hx : Quotient.mk p.circle (slotCircle ts x)=
        Quotient.mk p.circle (slotCircle ts a)) (hxa : x≠a) (hxm : x≠W.mate a) :
      W.mate x=V.mate x := by
    by_cases hr : RegularSquare ts p (slotSquare ts x)
    · by_cases hl : squareLast p (slotSquare ts x)=x.1.1
      · by_cases he : x.1.1=a.1.1
        · exact hother x (same_circle_of_block_class p x a he hx) hxa
        · exact hprior x (lt_of_le_of_ne (hclass_le x hx) he) hr hl
      · have hmreg : RegularSquare ts p (slotSquare ts (W.mate x)) := by
          simpa only [RegularSquare,slotSquare,W.mate_square_class x] using hr
        have hmlast := regular_mate_last_of_not_last ts W x hr hl
        have hmx : Quotient.mk p.circle (slotCircle ts (W.mate x))=
            Quotient.mk p.circle (slotCircle ts a) := (W.mate_circle_class x).trans hx
        have hmn : W.mate x≠a := by
          intro he
          have hh := congrArg W.mate he
          rw [W.mate_involutive x] at hh
          exact hxm hh
        have hh : W.mate (W.mate x)=V.mate (W.mate x) := by
          by_cases he : (W.mate x).1.1=a.1.1
          · exact hother _ (same_circle_of_block_class p _ a he hmx) hmn
          · exact hprior _ (lt_of_le_of_ne (hclass_le _ hmx) he) hmreg hmlast
        have hh' := congrArg V.mate hh
        rw [W.mate_involutive x,V.mate_involutive (W.mate x)] at hh'
        exact hh'.symm
    · exact hex x hr
  have hrel := circle_relation_of_other_class_mates ts W V a hknown
  by_cases har : RegularSquare ts p (slotSquare ts a)
  · let b := W.mate a
    have hbr : RegularSquare ts p (slotSquare ts b) := by
      simpa only [RegularSquare,slotSquare,b,W.mate_square_class a] using har
    have hbl : b.1.1< a.1.1 :=
      lt_of_le_of_ne (hclass_le b (W.mate_circle_class a)) (W.mate_block_ne a)
    have hVb : V.mate b=a := by
      by_cases hbLast : squareLast p (slotSquare ts b)=b.1.1
      · have hh := hprior b hbl hbr hbLast
        simpa only [b,W.mate_involutive a] using hh.symm
      · have hbql : squareLast q (slotSquare ts b)≠b.1.1 :=
          fun hh => hbLast ((hdir _ hbr).mpr hh)
        have hmql := regular_mate_last_of_not_last ts V b ((hreg _).mp hbr) hbql
        have hmr : RegularSquare ts p (slotSquare ts (V.mate b)) := by
          apply (hreg _).mpr
          simpa only [RegularSquare,slotSquare,V.mate_square_class b] using (hreg _).mp hbr
        have hml := (hdir _ hmr).mpr hmql
        have hmc : Quotient.mk q.circle (slotCircle ts (V.mate b))=
            Quotient.mk q.circle (slotCircle ts a) := (V.mate_circle_class b).trans hrel
        have hle : (V.mate b).1.1≤ a.1.1 := by
          have hh := le_lastAppearance q.circle Sigma.fst (slotCircle ts (V.mate b))
          change (V.mate b).1.1≤ circleLast q (slotCircle ts (V.mate b)) at hh
          have he := congrArg (lastAppearance q.circle Sigma.fst) hmc
          change circleLast q (slotCircle ts (V.mate b))=circleLast q (slotCircle ts a) at he
          rwa [he,hlq] at hh
        by_cases heq : V.mate b=a
        · exact heq
        · have hh : W.mate (V.mate b)=V.mate (V.mate b) := by
            by_cases he : (V.mate b).1.1=a.1.1
            · exact hother _ (same_circle_of_block_class q _ a he hmc) heq
            · exact hprior _ (lt_of_le_of_ne hle he) hmr hml
          rw [V.mate_involutive b] at hh
          have hh' := congrArg W.mate hh
          rw [W.mate_involutive (V.mate b)] at hh'
          simpa only [b,W.mate_involutive a] using hh'
    have hh := congrArg V.mate hVb
    rw [V.mate_involutive b] at hh
    exact hh
  · exact hex a har

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `R_row_propagation` -/

section

/-!
# Whole R-block propagation from its derived incoming mate

This qualitative reconstruction stores actual normalized full row stars.
Their coordinates depend only on the original encoded shapes. It makes no
sharp alphabet-count claim. A later sharp decoder must synchronize the
binary/ternary owner modes rather than count these full stars independently.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

def FullRegularStarsAgree {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q) : Prop :=
  ∀ (b : SquareOccurrence (Shapes ts)) (hp : RegularSquare ts p b)
    (hq : RegularSquare ts q b),
    normalizedMateStar ts (globalPairRowCoordinates ts) W b hp =
      normalizedMateStar ts (globalPairRowCoordinates ts) V b hq

def FullRowMatesAgree {k : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (b : SquareOccurrence (Shapes ts)) : Prop :=
  ∀ s : RowFiber ts b, W.mate (rowFiberSlot ts b s)=V.mate (rowFiberSlot ts b s)

theorem full_row_mates_of_enter_and_full_star {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hreg : ∀ b, RegularSquare ts p b ↔ RegularSquare ts q b)
    (hstar : FullRegularStarsAgree ts W V)
    (hex : ∀ x : FourierSlotOccurrence (Shapes ts),
      ¬RegularSquare ts p (slotSquare ts x) → W.mate x=V.mate x)
    (b : SquareOccurrence (Shapes ts)) (s : RowFiber ts b)
    (he : W.mate (rowFiberSlot ts b s)=V.mate (rowFiberSlot ts b s)) :
    FullRowMatesAgree ts W V b := by
  by_cases hb : RegularSquare ts p b
  · have hq := (hreg b).mp hb
    have hsq := congrArg (slotSquare ts) he
    rw [mateRowEquiv_actual_slot ts W b hb,mateRowEquiv_actual_slot ts V b hq,
      slotSquare_rowFiberSlot,slotSquare_rowFiberSlot] at hsq
    exact row_mates_eq_of_square_star_eq ts (globalPairRowCoordinates ts)
      W V b hb hq hsq (hstar b hb hq)
  · intro u
    exact hex _ (by simpa only [slotSquare_rowFiberSlot] using hb)

/-- A known neighboring row supplies the other physical slot. If this
entering circle is LAST in both patterns, its mate and full row follow.
The circle class need not have two physical nodes. -/
theorem row_mates_propagate_at_last_circle {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hreg : ∀ b, RegularSquare ts p b ↔ RegularSquare ts q b)
    (hdir : ∀ b, RegularSquare ts p b →
      (squareLast p b=b.1 ↔ squareLast q b=b.1))
    (hstar : FullRegularStarsAgree ts W V)
    (hex : ∀ x : FourierSlotOccurrence (Shapes ts),
      ¬RegularSquare ts p (slotSquare ts x) → W.mate x=V.mate x)
    (i : Fin k)
    (hprior : ∀ x : FourierSlotOccurrence (Shapes ts), x.1.1 < i →
      RegularSquare ts p (slotSquare ts x) →
      squareLast p (slotSquare ts x)=x.1.1 → W.mate x=V.mate x)
    (a b : Fin (Shapes ts i).squares) (hab : a≠b)
    (c : Fin (Shapes ts i).circles)
    (hac : (Shapes ts i).index a c≠0) (hbc : (Shapes ts i).index b c≠0)
    (hlp : circleLast p ⟨i,c⟩=i) (hlq : circleLast q ⟨i,c⟩=i)
    (ha : FullRowMatesAgree ts W V ⟨i,a⟩) : FullRowMatesAgree ts W V ⟨i,b⟩ := by
  let s : RowFiber ts ⟨i,a⟩ := ⟨c,⟨0,Nat.pos_of_ne_zero hac⟩⟩
  let r : RowFiber ts ⟨i,b⟩ := ⟨c,⟨0,Nat.pos_of_ne_zero hbc⟩⟩
  let x := rowFiberSlot ts ⟨i,b⟩ r
  let y := rowFiberSlot ts ⟨i,a⟩ s
  have hxy : x≠y := by
    intro he
    have hh := congrArg (fun z : FourierSlotOccurrence (Shapes ts) => z.1.2.1.val) he
    exact hab (Fin.ext hh.symm)
  have hswap : circleSlotSwap ts x=y :=
    circleSlotSwap_eq_of_node_eq_of_ne ts x y rfl hxy
  have he : W.mate x=V.mate x :=
    last_circle_mate_forced_by_prior_last_rows ts W V hreg hdir hex x hlp hlq
      hprior (by rw [hswap]; exact ha s)
  exact full_row_mates_of_enter_and_full_star ts W V hreg hstar hex ⟨i,b⟩ r he

private theorem right_incidence_row_zero {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (b : Fin (Shapes ts i).squares)
    (h : (Shapes ts i).index b (Shapes ts i).right≠0) : b.val=0 := by
  have hh := (Cactus.encode_rootedBoundary (ts i) b.val).2
  change (Shapes ts i).index b (Shapes ts i).right=
    if b.val=0 then 1 else 0 at hh
  by_contra hn
  rw [hh,ite_eq_right hn] at h
  exact h rfl

/-- Once the literal incoming boundary mate has been derived, the whole
actual R block follows by connected original geometry. No component-start
mate is supplied for its internal regular-row components. -/
theorem R_block_rows_mates_agree_of_incoming {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hreg : ∀ b, RegularSquare ts p b ↔ RegularSquare ts q b)
    (hdir : ∀ b, RegularSquare ts p b →
      (squareLast p b=b.1 ↔ squareLast q b=b.1))
    (hstar : FullRegularStarsAgree ts W V)
    (hex : ∀ x : FourierSlotOccurrence (Shapes ts),
      ¬RegularSquare ts p (slotSquare ts x) → W.mate x=V.mate x)
    (i : Fin k) (hRp : LastBlockStep p i) (hRq : LastBlockStep q i)
    (hprior : ∀ x : FourierSlotOccurrence (Shapes ts), x.1.1 < i →
      RegularSquare ts p (slotSquare ts x) →
      squareLast p (slotSquare ts x)=x.1.1 → W.mate x=V.mate x)
    (hin : ∀ x : FourierSlotOccurrence (Shapes ts),
      slotCircle ts x=⟨i,(Shapes ts i).left⟩ → W.mate x=V.mate x) :
    ∀ b : Fin (Shapes ts i).squares, FullRowMatesAgree ts W V ⟨i,b⟩ := by
  obtain ⟨b0,hb0⟩ := Cactus.encode_circle_not_isolated (ts i) (Shapes ts i).left
  let s0 : RowFiber ts ⟨i,b0⟩ := ⟨(Shapes ts i).left,⟨0,Nat.pos_of_ne_zero hb0⟩⟩
  have hb0agree : FullRowMatesAgree ts W V ⟨i,b0⟩ :=
    full_row_mates_of_enter_and_full_star ts W V hreg hstar hex ⟨i,b0⟩ s0 (hin _ rfl)
  have hproject {v : (Shapes ts i).Vertex}
      (hp : Relation.ReflTransGen (Shapes ts i).Adjacent (.inr (Shapes ts i).left) v) :
      match v with
      | .inl b => FullRowMatesAgree ts W V ⟨i,b⟩
      | .inr c => ∃ b, FullRowMatesAgree ts W V ⟨i,b⟩ ∧
          (Shapes ts i).index b c≠0 := by
    induction hp with
    | refl => exact ⟨b0,hb0agree,hb0⟩
    | @tail v w hp hstep ih =>
      cases v with
      | inl b =>
        cases w with
        | inl a => exact False.elim hstep
        | inr c => exact ⟨b,ih,hstep⟩
      | inr c =>
        cases w with
        | inr e => exact False.elim hstep
        | inl a =>
          obtain ⟨b,hb,hbc⟩ := ih
          by_cases hba : b=a
          · simpa only [hba] using hb
          · have hcr : c≠(Shapes ts i).right := by
              intro he
              subst c
              exact hba (Fin.ext ((right_incidence_row_zero ts i b hbc).trans
                (right_incidence_row_zero ts i a hstep).symm))
            exact row_mates_propagate_at_last_circle ts W V hreg hdir hstar hex i hprior
              b a hba c hbc hstep (hRp.2 _ hcr) (hRq.2 _ hcr) hb
  intro b
  exact hproject (CactusSeparatorProof.encode_connected (ts i) (.inl b))

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `R_incoming` -/

section

/-! # R-block incoming mates are derived, not stored as component seeds -/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem incoming_boundary_slot_unique {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (j : Fin k)
    (a b : FourierSlotOccurrence (Shapes ts))
    (ha : slotCircle ts a=⟨j,(Shapes ts j).left⟩)
    (hb : slotCircle ts b=⟨j,(Shapes ts j).left⟩) : a=b := by
  rcases a with ⟨⟨i,⟨r,c⟩⟩,n⟩
  rcases b with ⟨⟨l,⟨s,e⟩⟩,m⟩
  have hij : i=j := congrArg Sigma.fst ha
  have hlj : l=j := congrArg Sigma.fst hb
  subst i
  subst l
  have hcleft : c=(Shapes ts j).left := eq_of_heq (Sigma.mk.inj ha).2
  have heleft : e=(Shapes ts j).left := eq_of_heq (Sigma.mk.inj hb).2
  subst c
  subst e
  have hri := (Cactus.encode_rootedBoundary (ts j) r.val).1
  have hsi := (Cactus.encode_rootedBoundary (ts j) s.val).1
  change (Shapes ts j).index r (Shapes ts j).left=
    if r.val=0 then 1 else 0 at hri
  change (Shapes ts j).index s (Shapes ts j).left=
    if s.val=0 then 1 else 0 at hsi
  let nv : ℕ := n.val
  let mv : ℕ := m.val
  have hr0 : r.val=0 := by
    by_contra hn
    have hh : nv < (Shapes ts j).index r (Shapes ts j).left := n.isLt
    rw [hri,ite_eq_right hn] at hh
    omega
  have hs0 : s.val=0 := by
    by_contra hn
    have hh : mv < (Shapes ts j).index s (Shapes ts j).left := m.isLt
    rw [hsi,ite_eq_right hn] at hh
    omega
  have hrs : r=s := Fin.ext (hr0.trans hs0.symm)
  subst s
  have hn0 : n.val=0 := by
    change nv=0
    have hh : nv < (Shapes ts j).index r (Shapes ts j).left := n.isLt
    rw [hri,ite_eq_left hr0] at hh
    omega
  have hm0 : m.val=0 := by
    change mv=0
    have hh : mv < (Shapes ts j).index r (Shapes ts j).left := m.isLt
    rw [hri,ite_eq_left hr0] at hh
    omega
  have hnm : n=m := Fin.ext (hn0.trans hm0.symm)
  subst m
  rfl

/-- The physical other slot at an incoming boundary is in its literal
preceding block. Boundary degree one rules out a second current-block slot.
-/
theorem circleSlotSwap_incoming_block {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i j : Fin k)
    (hij : j.val=i.val+1) (a : FourierSlotOccurrence (Shapes ts))
    (ha : slotCircle ts a=⟨j,(Shapes ts j).left⟩) :
    (circleSlotSwap ts a).1.1=i := by
  have hn : nextIndex i=j := by
    apply Fin.ext
    change (i.val+1)%k=j.val
    rw [← hij,Nat.mod_eq_of_lt j.isLt]
  have han : slotNode ts a=Sum.inr i := by
    change occurrenceNode ts (slotCircle ts a)=_
    rw [ha]
    exact (occurrenceNode_outgoing_iff ts _ i).mpr (Or.inr (by rw [hn]))
  have hsn : slotNode ts (circleSlotSwap ts a)=Sum.inr i :=
    (slotNode_circleSlotSwap ts a).trans han
  rcases (occurrenceNode_outgoing_iff ts _ i).mp hsn with hs | hs
  · exact congrArg Sigma.fst hs
  · have he := congrArg (fun x : Fin k =>
      (⟨x,(Shapes ts x).left⟩ : CircleOccurrence (Shapes ts))) hn
    have hsame : slotCircle ts (circleSlotSwap ts a)=⟨j,(Shapes ts j).left⟩ := hs.trans he
    exact False.elim (circleSlotSwap_ne ts a
      (incoming_boundary_slot_unique ts j _ a hsame ha))

private theorem first_block_at_zero {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (j : Fin k) (hj : j.val=0) : FirstBlockStep p j := by
  constructor
  · intro b
    apply le_antisymm (firstAppearance_le p.square Sigma.fst ⟨j,b⟩)
    change j.val ≤ (squareFirst p ⟨j,b⟩).val
    omega
  · intro c _
    apply le_antisymm (firstAppearance_le p.circle Sigma.fst ⟨j,c⟩)
    change j.val ≤ (circleFirst p ⟨j,c⟩).val
    omega

/-- In a zero-middle-circle core, every incoming R mate is either the
forced S/R boundary pair or follows from the completed preceding R block.
F/R is excluded by the actual greedy-core word. No entering image is a
theorem input. -/
theorem R_incoming_mates_agree_of_prior_last {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p q : TraceOverlapPattern (Shapes ts)} (hp : overlapMoment d p≠0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (hreg : ∀ b, RegularSquare ts p b ↔ RegularSquare ts q b)
    (hdir : ∀ b, RegularSquare ts p b →
      (squareLast p b=b.1 ↔ squareLast q b=b.1))
    (hex : ∀ x : FourierSlotOccurrence (Shapes ts),
      ¬RegularSquare ts p (slotSquare ts x) → W.mate x=V.mate x)
    (hCp : ∀ i, MiddleBlockStep p i → (middleCircles p i).card=0)
    (hCq : ∀ i, MiddleBlockStep q i → (middleCircles q i).card=0)
    (j : Fin k) (hRj : LastBlockStep p j)
    (hprior : ∀ x : FourierSlotOccurrence (Shapes ts), x.1.1 < j →
      RegularSquare ts p (slotSquare ts x) →
      squareLast p (slotSquare ts x)=x.1.1 → W.mate x=V.mate x) :
    ∀ a : FourierSlotOccurrence (Shapes ts),
      slotCircle ts a=⟨j,(Shapes ts j).left⟩ → W.mate a=V.mate a := by
  have hj0 : 0< j.val := by
    by_contra hn
    have hjz : j.val=0 := by omega
    exact encoded_first_last_disjoint ts d p hp j ⟨first_block_at_zero p j hjz,hRj⟩
  let i : Fin k := ⟨j.val-1,by have := j.isLt; omega⟩
  have hij : j.val=i.val+1 := by dsimp only [i]; omega
  have hijlt : i< j := by change i.val< j.val; omega
  have hRq := (hR j).mp hRj
  intro a ha
  rcases blockStep_trichotomy p i with hFi | hRi | hSi
  · exact False.elim (hNo i j hij ⟨hFi,hRj⟩)
  · have hother : W.mate (circleSlotSwap ts a)=V.mate (circleSlotSwap ts a) := by
      have hbi := circleSlotSwap_incoming_block ts i j hij a ha
      by_cases hb : RegularSquare ts p (slotSquare ts (circleSlotSwap ts a))
      · apply hprior _ (by rw [hbi]; exact hijlt) hb
        change squareLast p ⟨(circleSlotSwap ts a).1.1,(circleSlotSwap ts a).1.2.1⟩=
          (circleSlotSwap ts a).1.1
        have hh := hRi.1
        have he : ∀ b : Fin (Shapes ts (circleSlotSwap ts a).1.1).squares,
            squareLast p ⟨(circleSlotSwap ts a).1.1,b⟩=(circleSlotSwap ts a).1.1 := by
          have hprop := congrArg (fun l : Fin k =>
            ∀ b : Fin (Shapes ts l).squares, squareLast p ⟨l,b⟩=l) hbi
          exact Eq.mpr hprop hh
        exact he _
      · exact hex _ hb
    have hblock : a.1.1=j := congrArg Sigma.fst ha
    have hlp : circleLast p (slotCircle ts a)=a.1.1 := by
      rw [ha,hblock]
      exact hRj.2 _ (Cactus.encode (ts j)).boundary_distinct
    have hlq : circleLast q (slotCircle ts a)=a.1.1 := by
      rw [ha,hblock]
      exact hRq.2 _ (Cactus.encode (ts j)).boundary_distinct
    apply last_circle_mate_forced_by_prior_last_rows ts W V hreg hdir hex a hlp hlq
    · simpa only [hblock] using hprior
    · exact hother
  · have hSq : MiddleBlockStep q i :=
      ⟨fun hf => hSi.1 ((hF i).mpr hf),fun hr => hSi.2 ((hR i).mpr hr)⟩
    have hpm : ¬BlockMiddleCircle p i (Shapes ts i).right := by
      intro hm
      have hpos : 0 < (middleCircles p i).card := Finset.card_pos.mpr
        ⟨(Shapes ts i).right,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
      rw [hCp i hSi] at hpos
      omega
    have hqm : ¬BlockMiddleCircle q i (Shapes ts i).right := by
      intro hm
      have hpos : 0 < (middleCircles q i).card := Finset.card_pos.mpr
        ⟨(Shapes ts i).right,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
      rw [hCq i hSq] at hpos
      omega
    exact R_start_mates_agree_of_previous_not_middle ts W V i j hij hRj hRq hpm hqm a ha

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
