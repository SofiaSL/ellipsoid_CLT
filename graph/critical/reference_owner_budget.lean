import graph.critical.C0_rooted
import graph.critical.boundary
import graph.varying.word
import graph.critical.reference

/-!
# Reference owner budget

This module collects the following parts, each in its own section:

- `reference_rooted_decoder`: Actual chronological reconstruction with the critical circle references
- `reference_directions`: LAST directions are constant on recovered-cut local components
- `reference_mixed_codes`: Actual binary/optional ternary rooted codes from recovered reference cuts
- `reference_owner_budget`: Ternary owner overhead for the recovered reference cut
-/

/-! ## `reference_rooted_decoder` -/

section

/-!
# Actual chronological reconstruction with the critical circle references

The canonical original-row forest depends only on the literal exceptional
square support. Middle internal entering slots are saved. Incoming root
entries use actual boundary completion. Every other forest edge uses a
nonmiddle LAST circle, so its earlier local endpoint remains LAST. Thus
neither image cuts nor target seed addresses occur in the entering data.
The raw six-valued symbol below is an exact reconstruction interface;
its sharper binary/ternary allocation is a separate counting obligation.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- Every middle internal source slot of a LAST row is one of the actual
saved references. There is no FIRST/LAST mixing assumption at that circle. -/
theorem last_internal_middle_slot_mem_reference {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (i : Fin k) (a : Fin (Shapes ts i).squares)
    (hal : squareLast p ⟨i,a⟩ = i) (s : RowFiber ts ⟨i,a⟩)
    (hm : BlockMiddleCircle p i s.1)
    (hl : s.1 ≠ (Shapes ts i).left) (hr : s.1 ≠ (Shapes ts i).right) :
    rowFiberSlot ts ⟨i,a⟩ s ∈ criticalReferenceSlots p := by
  have hS : MiddleBlockStep p i := by
    refine ⟨last_row_source_not_first ts d h ⟨i,a⟩ hal,?_⟩
    intro hR
    have hh := hR.2 s.1 hr
    exact (ne_of_lt hm.2) hh.symm
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,hS,Finset.mem_union.mpr (Or.inl ?_)⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩,hl,hr⟩

/-- The actual canonical entering mate is recovered from exactly the
exceptional mates, saved reference mates, earlier chronological LAST rows,
and lower source-forest LAST rows. No entering image is a premise. -/
theorem canonical_enter_mates_eq_of_referenceSlots {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p q : TraceOverlapPattern (Shapes ts)}
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hreg : ∀ b, RegularSquare ts p b ↔ RegularSquare ts q b)
    (hdir : ∀ b, RegularSquare ts p b →
      (squareLast p b = b.1 ↔ squareLast q b = b.1))
    (hex : ∀ x : FourierSlotOccurrence (Shapes ts),
      ¬RegularSquare ts p (slotSquare ts x) → W.mate x = V.mate x)
    (hsaved : ∀ x : FourierSlotOccurrence (Shapes ts),
      x ∈ criticalReferenceSlots p ∨ x ∈ criticalReferenceSlots q → W.mate x = V.mate x)
    (i : Fin k) (E : Finset (Fin (Shapes ts i).squares))
    (hE : ∀ a, a ∉ E ↔ RegularSquare ts p ⟨i,a⟩)
    (a : CriticalRowForest.Row (ts i) E) (hal : squareLast p ⟨i,a.val⟩ = i)
    (hprior : ∀ x : FourierSlotOccurrence (Shapes ts), x.1.1 < i →
      RegularSquare ts p (slotSquare ts x) → squareLast p (slotSquare ts x) = x.1.1 →
        W.mate x = V.mate x)
    (hlower : ∀ b : CriticalRowForest.Row (ts i) E,
      CriticalRowForest.rank (ts i) E b < CriticalRowForest.rank (ts i) E a →
      squareLast p ⟨i,b.val⟩ = i → FullRowMatesAgree ts W V ⟨i,b.val⟩) :
    W.mate (rowFiberSlot ts ⟨i,a.val⟩ (CriticalRowForest.enter (ts i) E a)) =
      V.mate (rowFiberSlot ts ⟨i,a.val⟩ (CriticalRowForest.enter (ts i) E a)) := by
  let s := CriticalRowForest.enter (ts i) E a
  have har := (hE a.val).mp a.property
  have halq := (hdir ⟨i,a.val⟩ har).mp hal
  have has : (Shapes ts i).index a.val s.1 ≠ 0 :=
    Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le s.2.val) s.2.isLt)
  by_cases hleft : s.1 = (Shapes ts i).left
  · have ha := rowForest_enter_left_forces_root ts i E a hleft
    have hs : rowFiberSlot ts ⟨i,a.val⟩ s = criticalLeftBoundarySlot ts i := by
      have hrow : a.val = encodedRootRow ts i := ha
      have hn : (Shapes ts i).index a.val s.1 = 1 := by
        simpa only [hleft,ite_eq_left hrow] using
          (encoded_boundary_circle_index ts i (Shapes ts i).left (Or.inl rfl) a.val)
      have hz : s.2.val = 0 := by
        let nv : ℕ := s.2.val
        have hh : nv < (Shapes ts i).index a.val s.1 := s.2.isLt
        change nv = 0
        omega
      apply rawSlot_injective ts
      exact Prod.ext rfl (Prod.ext (congrArg Fin.val ha)
        (Prod.ext (congrArg Fin.val hleft) hz))
    rw [hs]
    exact incoming_root_mates_eq_of_referenceSlots ts d hp hq W V hreg hdir hex hsaved
      i (ha ▸ har) (ha ▸ hal) hprior
  have hright : s.1 ≠ (Shapes ts i).right := by
    rcases CriticalRowForest.enter_cases (ts i) E a with hh | ⟨e,he,hes⟩ | ⟨b,_,hne,hbs⟩
    · exact False.elim (hleft hh)
    · exact encoded_distinct_rows_shared_circle_ne_right (ts i) a.val e s.1
        (fun hh => a.property (hh.symm ▸ he)) has hes
    · exact encoded_distinct_rows_shared_circle_ne_right (ts i) a.val b.val s.1
        (fun hh => hne (Subtype.ext hh.symm)) has hbs
  by_cases hmp : BlockMiddleCircle p i s.1
  · exact hsaved _ (Or.inl (last_internal_middle_slot_mem_reference ts d p hp i a.val
      hal s hmp hleft hright))
  by_cases hmq : BlockMiddleCircle q i s.1
  · exact hsaved _ (Or.inr (last_internal_middle_slot_mem_reference ts d q hq i a.val
      halq s hmq hleft hright))
  have hlastp := last_circle_of_last_square_not_middle ts d p hp
    (rowFiberSlot ts ⟨i,a.val⟩ s) hal hmp
  have hlastq := last_circle_of_last_square_not_middle ts d q hq
    (rowFiberSlot ts ⟨i,a.val⟩ s) halq hmq
  apply last_circle_mate_forced_by_prior_last_rows ts W V hreg hdir hex
    (rowFiberSlot ts ⟨i,a.val⟩ s) hlastp hlastq hprior
  rcases CriticalRowForest.enter_cases (ts i) E a with hh | ⟨e,he,hes⟩ | ⟨b,hrank,hne,hbs⟩
  · exact False.elim (hleft hh)
  · obtain ⟨t,ht⟩ := canonical_swap_eq_other_row_slot ts i a.val e
      (fun hh => a.property (hh.symm ▸ he)) s hes
    rw [ht]
    exact hex _ (fun hr => ((hE e).mpr hr) he)
  · have hbl := regular_last_neighbor_of_no_middle_circle ts d p hp i a.val b.val s.1
      hal ((hE b.val).mp b.property) has hbs hmp
    obtain ⟨t,ht⟩ := canonical_swap_eq_other_row_slot ts i a.val b.val
      (fun hh => hne (Subtype.ext hh.symm)) s hbs
    rw [ht]
    exact hlower b hrank hbl t

noncomputable def actualCanonicalSixRootedCodes {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (E : Finset (SquareOccurrence (Shapes ts))) : SquareOccurrence (Shapes ts) → Fin 6 :=
  fun b => if hb : RegularSquare ts p b then
    if squareLast p b = b.1 then
      FourSlot.rootedCode (globalPairRowCoordinates ts b (C0canonicalEnter ts E b))
        (normalizedMateStar ts (globalPairRowCoordinates ts) W b hb)
    else 0
  else 0

/-- General actual mate reconstruction, retaining every critical-circle
case. A raw rooted symbol is used only after its entering image has been
derived from the actual support data. No expanded mate-image cut is given. -/
theorem mates_eq_of_reference_and_canonical_six_codes {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p q : TraceOverlapPattern (Shapes ts)}
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hreg : ∀ b, RegularSquare ts p b ↔ RegularSquare ts q b)
    (hdir : ∀ b, RegularSquare ts p b →
      (squareLast p b = b.1 ↔ squareLast q b = b.1))
    (hex : ∀ x : FourierSlotOccurrence (Shapes ts),
      ¬RegularSquare ts p (slotSquare ts x) → W.mate x = V.mate x)
    (hsaved : ∀ x : FourierSlotOccurrence (Shapes ts),
      x ∈ criticalReferenceSlots p ∨ x ∈ criticalReferenceSlots q → W.mate x = V.mate x)
    (E : Finset (SquareOccurrence (Shapes ts)))
    (hE : ∀ b, b ∉ E ↔ RegularSquare ts p b)
    (hcode : actualCanonicalSixRootedCodes ts W E = actualCanonicalSixRootedCodes ts V E) :
    W.mate = V.mate := by
  have hlastRows (n : ℕ) : ∀ i : Fin k, i.val = n →
      ∀ b : Fin (Shapes ts i).squares, RegularSquare ts p ⟨i,b⟩ →
      squareLast p ⟨i,b⟩ = i → FullRowMatesAgree ts W V ⟨i,b⟩ := by
    induction n using Nat.strong_induction_on with
    | ind n ihBlock =>
      intro i hi b hb hbl
      have hprior (x : FourierSlotOccurrence (Shapes ts)) (hx : x.1.1 < i)
          (hr : RegularSquare ts p (slotSquare ts x))
          (hl : squareLast p (slotSquare ts x) = x.1.1) : W.mate x = V.mate x := by
        have hlt : x.1.1.val < n := by change x.1.1.val < i.val at hx; omega
        exact ihBlock x.1.1.val hlt x.1.1 rfl x.1.2.1 hr hl ⟨x.1.2.2,x.2⟩
      let Ei := directionExceptionalRows ts E i
      have hEi (a : Fin (Shapes ts i).squares) : a ∉ Ei ↔ RegularSquare ts p ⟨i,a⟩ := by
        simpa only [Ei,mem_directionExceptionalRows] using hE ⟨i,a⟩
      have hlocal (m : ℕ) : ∀ a : CriticalRowForest.Row (ts i) Ei,
          CriticalRowForest.rank (ts i) Ei a = m → squareLast p ⟨i,a.val⟩ = i →
          FullRowMatesAgree ts W V ⟨i,a.val⟩ := by
        induction m using Nat.strong_induction_on with
        | ind m ihLocal =>
          intro a ham hal
          have har := (hEi a.val).mp a.property
          have haq := (hreg ⟨i,a.val⟩).mp har
          have halq := (hdir ⟨i,a.val⟩ har).mp hal
          have henter := canonical_enter_mates_eq_of_referenceSlots ts d hp hq W V hreg hdir
            hex hsaved i Ei hEi a hal hprior (fun c hc hcl =>
              ihLocal (CriticalRowForest.rank (ts i) Ei c) (by omega) c rfl hcl)
          have hsym := congrFun hcode ⟨i,a.val⟩
          simp only [actualCanonicalSixRootedCodes,dite_eq_left har,dite_eq_left haq,
            ite_eq_left hal,ite_eq_left halq] at hsym
          rw [C0canonicalEnter_of_retained ts E i a] at hsym
          exact (row_pair_mates_eq_of_enter_and_rootedCode ts (globalPairRowCoordinates ts)
            W V ⟨i,a.val⟩ har haq _ henter hsym).2.1
      let a : CriticalRowForest.Row (ts i) Ei := ⟨b,(hEi b).mpr hb⟩
      exact hlocal (CriticalRowForest.rank (ts i) Ei a) a rfl hbl
  apply Equiv.ext
  intro x
  by_cases hx : RegularSquare ts p (slotSquare ts x)
  · by_cases hl : squareLast p (slotSquare ts x) = x.1.1
    · exact hlastRows x.1.1.val x.1.1 rfl x.1.2.1 hx hl ⟨x.1.2.2,x.2⟩
    · have hm : RegularSquare ts p (slotSquare ts (W.mate x)) := by
        simpa only [RegularSquare,slotSquare,W.mate_square_class x] using hx
      have hml := regular_mate_last_of_not_last ts W x hx hl
      have hh := hlastRows (W.mate x).1.1.val (W.mate x).1.1 rfl
        (W.mate x).1.2.1 hm hml ⟨(W.mate x).1.2.2,(W.mate x).2⟩
      change W.mate (W.mate x) = V.mate (W.mate x) at hh
      have hh' := congrArg V.mate hh
      rw [W.mate_involutive x,V.mate_involutive (W.mate x)] at hh'
      exact hh'.symm
  · exact hex x hx

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `reference_directions` -/

section

/-!
# LAST directions are constant on recovered-cut local components

A retained local circle joining distinct regular rows is internal. If it
were middle, its actual LAST-side original slot would be saved and its
physical source node would be cut. Otherwise the genuine repeated-edge
FIRST/LAST argument propagates LAST. This gives component direction bits
for all middle-circle sectors, without a C0 hypothesis.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem reference_shared_circle_ne_left {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (a b : Fin (Shapes ts i).squares) (c : Fin (Shapes ts i).circles)
    (hab : a ≠ b) (ha : (Shapes ts i).index a c ≠ 0)
    (hb : (Shapes ts i).index b c ≠ 0) : c ≠ (Shapes ts i).left := by
  intro hc
  have hroot (u : Fin (Shapes ts i).squares) (hu : (Shapes ts i).index u c ≠ 0) :
      u = encodedRootRow ts i := by
    have hidx := encoded_boundary_circle_index ts i c (Or.inl hc) u
    by_contra hn
    rw [ite_eq_right hn] at hidx
    exact hu hidx
  exact hab ((hroot a ha).trans (hroot b hb).symm)

/-- This local propagation uses only the recovered reference cut, rather
than the larger generic expanded circle cut. -/
theorem reference_retained_circle_last_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i : Fin k)
    (a b : Fin (Shapes ts i).squares) (c : Fin (Shapes ts i).circles)
    (ha : RegularSquare ts p ⟨i,a⟩) (hb : RegularSquare ts p ⟨i,b⟩)
    (hac : (Shapes ts i).index a c ≠ 0) (hbc : (Shapes ts i).index b c ≠ 0)
    (hc : (Sum.inr (occurrenceNode ts ⟨i,c⟩) : Vertex ts) ∉ referenceVertexCuts ts W) :
    squareLast p ⟨i,a⟩ = i ↔ squareLast p ⟨i,b⟩ = i := by
  classical
  by_cases hab : a = b
  · subst b
    exact Iff.rfl
  have hleft := reference_shared_circle_ne_left ts i a b c hab hac hbc
  have hright := encoded_distinct_rows_shared_circle_ne_right (ts i) a b c hab hac hbc
  have hstep (u v : Fin (Shapes ts i).squares)
      (hv : RegularSquare ts p ⟨i,v⟩)
      (huc : (Shapes ts i).index u c ≠ 0) (hvc : (Shapes ts i).index v c ≠ 0)
      (hul : squareLast p ⟨i,u⟩ = i) : squareLast p ⟨i,v⟩ = i := by
    apply regular_last_neighbor_of_no_middle_circle ts d p h i u v c hul hv huc hvc
    intro hm
    let s : RowFiber ts ⟨i,u⟩ := ⟨c,⟨0,Nat.pos_of_ne_zero huc⟩⟩
    have href := last_internal_middle_slot_mem_reference ts d p h i u hul s hm hleft hright
    have hnode : occurrenceNode ts ⟨i,c⟩ ∈ referenceCircleNodes ts W :=
      Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨rowFiberSlot ts ⟨i,u⟩ s,href,rfl⟩))
    exact ((circle_not_mem_referenceVertexCuts ts W _).mp hc) hnode
  exact ⟨hstep a b hb hac hbc,hstep b a ha hbc hac⟩

/-- Component bytes on the completely recovered cut determine LAST
throughout each actual retained local component, including C > 0 sectors. -/
theorem last_iff_of_reference_local_retained_path {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i : Fin k)
    (a b : Fin (Shapes ts i).squares)
    (ha : (Sum.inl a : (Shapes ts i).Vertex) ∉
      sourceLocalVertexCut ts (referenceVertexCuts ts W) i)
    (hb : (Sum.inl b : (Shapes ts i).Vertex) ∉
      sourceLocalVertexCut ts (referenceVertexCuts ts W) i)
    (hab : Relation.ReflTransGen (TraceCut.retainedStep (Shapes ts i).Adjacent
      (sourceLocalVertexCut ts (referenceVertexCuts ts W) i))
      ⟨.inl a,ha⟩ ⟨.inl b,hb⟩) :
    squareLast p ⟨i,a⟩ = i ↔ squareLast p ⟨i,b⟩ = i := by
  let D := sourceLocalVertexCut ts (referenceVertexCuts ts W) i
  have hregular (b : Fin (Shapes ts i).squares)
      (hb : (Sum.inl b : (Shapes ts i).Vertex) ∉ D) : RegularSquare ts p ⟨i,b⟩ := by
    apply (square_not_mem_referenceVertexCuts ts W _).mp
    intro hc
    apply hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
  have hcircle (c : Fin (Shapes ts i).circles)
      (hc : (Sum.inr c : (Shapes ts i).Vertex) ∉ D) :
      (Sum.inr (occurrenceNode ts ⟨i,c⟩) : Vertex ts) ∉ referenceVertexCuts ts W := by
    intro hd
    apply hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩
  have hproject {v : TraceCut.Retained D}
      (hv : Relation.ReflTransGen (TraceCut.retainedStep (Shapes ts i).Adjacent D)
        ⟨.inl a,ha⟩ v) :
      match v.val with
      | .inl b => squareLast p ⟨i,a⟩ = i ↔ squareLast p ⟨i,b⟩ = i
      | .inr c => ∃ b : Fin (Shapes ts i).squares,
          (Sum.inl b : (Shapes ts i).Vertex) ∉ D ∧
          (squareLast p ⟨i,a⟩ = i ↔ squareLast p ⟨i,b⟩ = i) ∧
          (Shapes ts i).index b c ≠ 0 := by
    induction hv with
    | refl => exact Iff.rfl
    | @tail v w hp hstep ih =>
      rcases v with ⟨v,hv⟩
      rcases w with ⟨w,hw⟩
      cases v with
      | inl b =>
        cases w with
        | inl e => exact False.elim hstep
        | inr c => exact ⟨b,hv,ih,hstep⟩
      | inr c =>
        cases w with
        | inl b =>
          obtain ⟨e,he,hreach,hec⟩ := ih
          exact hreach.trans (reference_retained_circle_last_iff ts d h W i e b c
            (hregular e he) (hregular b hw) hec hstep (hcircle c hv))
        | inr e => exact False.elim hstep
  exact hproject hab

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `reference_mixed_codes` -/

section

/-!
# Actual binary/optional ternary rooted codes from recovered reference cuts

Each regular LAST source reads a binary symbol. Precisely the owners hit
by the completely recovered reference cut also read a ternary symbol. The
branch test is synchronized by that cut before reading the row. Every local
read recovers both full actual Wick rows after its entering mate is derived.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem referenceOwnerUncut_iff_of_cut_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p q : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hcut : referenceVertexCuts ts W = referenceVertexCuts ts V)
    (b : SquareOccurrence (Shapes ts)) :
    ReferenceOwnerUncut ts W b ↔ ReferenceOwnerUncut ts V b := by
  change sourceRowOwnerUncut ts (referenceVertexCuts ts W) b ↔
    sourceRowOwnerUncut ts (referenceVertexCuts ts V) b
  rw [hcut]

noncomputable def ReferenceLastRootedCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b)
    (hl : squareLast p b = b.1)
    (enter : RowFiber ts b) : Fin 2 × Option (Fin 3) :=
  if hg : ReferenceOwnerUncut ts W b then
    ⟨FourSlot.rootedPairCode (globalPairRowCoordinates ts b enter)
      (normalizedMateStar ts (globalPairRowCoordinates ts) W b hb)
      (reference_last_normalizedMateStar_preservesPairs ts d h W b.1 b.2 hb hl hg),none⟩
  else
    let c := rootedSixSplit (FourSlot.rootedCode (globalPairRowCoordinates ts b enter)
      (normalizedMateStar ts (globalPairRowCoordinates ts) W b hb))
    ⟨c.1,some c.2⟩

@[simp] theorem ReferenceLastRootedCode_secondary_none_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b)
    (hl : squareLast p b = b.1) (enter : RowFiber ts b) :
    (ReferenceLastRootedCode ts d h W b hb hl enter).2 = none ↔
      ReferenceOwnerUncut ts W b := by
  by_cases hg : ReferenceOwnerUncut ts W b <;> simp [ReferenceLastRootedCode,hg]

/-- The source cut determines which branch is used on both inputs. Once
the canonical entering mate has been derived, this actual mixed symbol
recovers every original Hermite slot on both partner rows. -/
theorem ReferenceLastRootedCode_determines_pair {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p q : TraceOverlapPattern (Shapes ts)}
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hcut : referenceVertexCuts ts W = referenceVertexCuts ts V)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) (hb' : RegularSquare ts q b)
    (hl : squareLast p b = b.1) (hl' : squareLast q b = b.1)
    (enter : RowFiber ts b)
    (he : W.mate (rowFiberSlot ts b enter) = V.mate (rowFiberSlot ts b enter))
    (hc : ReferenceLastRootedCode ts d hp W b hb hl enter =
      ReferenceLastRootedCode ts d hq V b hb' hl' enter) :
    squareMate ts W b = squareMate ts V b ∧
      (∀ s : RowFiber ts b, W.mate (rowFiberSlot ts b s) = V.mate (rowFiberSlot ts b s)) ∧
      (∀ s : RowFiber ts (squareMate ts W b),
        W.mate (rowFiberSlot ts (squareMate ts W b) s) =
          V.mate (rowFiberSlot ts (squareMate ts W b) s)) := by
  by_cases hg : ReferenceOwnerUncut ts W b
  · have hg' := (referenceOwnerUncut_iff_of_cut_eq ts W V hcut b).mp hg
    have hpair := congrArg Prod.fst hc
    simp only [ReferenceLastRootedCode,dite_eq_left hg,dite_eq_left hg'] at hpair
    have hsq := congrArg (slotSquare ts) he
    rw [mateRowEquiv_actual_slot ts W b hb,mateRowEquiv_actual_slot ts V b hb',
      slotSquare_rowFiberSlot,slotSquare_rowFiberSlot] at hsq
    have henter := congrArg (originalSlotCoordinate ts (globalPairRowCoordinates ts)) he
    rw [originalSlotCoordinate_actual_mate ts (globalPairRowCoordinates ts) W b hb,
      originalSlotCoordinate_actual_mate ts (globalPairRowCoordinates ts) V b hb'] at henter
    have hstar := FourSlot.rootedPairCode_determines (globalPairRowCoordinates ts b enter)
      (normalizedMateStar ts (globalPairRowCoordinates ts) W b hb)
      (normalizedMateStar ts (globalPairRowCoordinates ts) V b hb')
      (reference_last_normalizedMateStar_preservesPairs ts d hp W b.1 b.2 hb hl hg)
      (reference_last_normalizedMateStar_preservesPairs ts d hq V b.1 b.2 hb' hl' hg')
      henter hpair
    have hrow := row_mates_eq_of_square_star_eq ts (globalPairRowCoordinates ts)
      W V b hb hb' hsq hstar
    exact ⟨hsq,hrow,partner_row_mates_eq_of_row_mates_eq ts W V b hb hrow⟩
  · have hg' : ¬ReferenceOwnerUncut ts V b :=
      fun h => hg ((referenceOwnerUncut_iff_of_cut_eq ts W V hcut b).mpr h)
    have hsplit := hc
    simp only [ReferenceLastRootedCode,dite_eq_right hg,dite_eq_right hg'] at hsplit
    have hfirst := congrArg Prod.fst hsplit
    have hsecond := Option.some.inj (congrArg Prod.snd hsplit)
    have hsix := rootedSixSplit.injective (Prod.ext hfirst hsecond)
    exact row_pair_mates_eq_of_enter_and_rootedCode ts (globalPairRowCoordinates ts)
      W V b hb hb' enter he hsix

/-- A total source function avoids dependent proof fields in an actual
record. Its default is used only outside the regular-LAST source support.
The source entering slot still comes from the fixed E-component forest. -/
noncomputable def actualReferenceLastRootedCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (b : SquareOccurrence (Shapes ts)) (enter : RowFiber ts b) : Fin 2 × Option (Fin 3) :=
  if hb : RegularSquare ts p b then
    if hl : squareLast p b = b.1 then
      ReferenceLastRootedCode ts d h W b hb hl enter
    else ⟨0,none⟩
  else ⟨0,none⟩

theorem actualReferenceLastRootedCode_eq_of_regular_last {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b)
    (hl : squareLast p b = b.1) (enter : RowFiber ts b) :
    actualReferenceLastRootedCode ts d h W b enter =
      ReferenceLastRootedCode ts d h W b hb hl enter := by
  simp only [actualReferenceLastRootedCode,dite_eq_left hb,dite_eq_left hl]

noncomputable def actualReferenceCanonicalRootedCodes {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (E : Finset (SquareOccurrence (Shapes ts))) :
    SquareOccurrence (Shapes ts) → Fin 2 × Option (Fin 3) :=
  fun b => actualReferenceLastRootedCode ts d h W b (C0canonicalEnter ts E b)

/-- The general actual decoder has no image-cut or entering-image premise.
It uses actual exceptional mates, saved reference mates, regular directions,
and the mixed symbols whose mode is synchronized by their recovered cut. -/
theorem mates_eq_of_reference_and_canonical_mixed_codes {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p q : TraceOverlapPattern (Shapes ts)}
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hreg : ∀ b, RegularSquare ts p b ↔ RegularSquare ts q b)
    (hdir : ∀ b, RegularSquare ts p b →
      (squareLast p b = b.1 ↔ squareLast q b = b.1))
    (hex : ∀ x : FourierSlotOccurrence (Shapes ts),
      ¬RegularSquare ts p (slotSquare ts x) → W.mate x = V.mate x)
    (hsaved : ∀ x : FourierSlotOccurrence (Shapes ts),
      x ∈ criticalReferenceSlots p ∨ x ∈ criticalReferenceSlots q → W.mate x = V.mate x)
    (hcut : referenceVertexCuts ts W = referenceVertexCuts ts V)
    (E : Finset (SquareOccurrence (Shapes ts)))
    (hE : ∀ b, b ∉ E ↔ RegularSquare ts p b)
    (hcode : actualReferenceCanonicalRootedCodes ts d hp W E =
      actualReferenceCanonicalRootedCodes ts d hq V E) : W.mate = V.mate := by
  have hlastRows (n : ℕ) : ∀ i : Fin k, i.val = n →
      ∀ b : Fin (Shapes ts i).squares, RegularSquare ts p ⟨i,b⟩ →
      squareLast p ⟨i,b⟩ = i → FullRowMatesAgree ts W V ⟨i,b⟩ := by
    induction n using Nat.strong_induction_on with
    | ind n ihBlock =>
      intro i hi b hb hbl
      have hprior (x : FourierSlotOccurrence (Shapes ts)) (hx : x.1.1 < i)
          (hr : RegularSquare ts p (slotSquare ts x))
          (hl : squareLast p (slotSquare ts x) = x.1.1) : W.mate x = V.mate x := by
        have hlt : x.1.1.val < n := by change x.1.1.val < i.val at hx; omega
        exact ihBlock x.1.1.val hlt x.1.1 rfl x.1.2.1 hr hl ⟨x.1.2.2,x.2⟩
      let Ei := directionExceptionalRows ts E i
      have hEi (a : Fin (Shapes ts i).squares) : a ∉ Ei ↔ RegularSquare ts p ⟨i,a⟩ := by
        simpa only [Ei,mem_directionExceptionalRows] using hE ⟨i,a⟩
      have hlocal (m : ℕ) : ∀ a : CriticalRowForest.Row (ts i) Ei,
          CriticalRowForest.rank (ts i) Ei a = m → squareLast p ⟨i,a.val⟩ = i →
          FullRowMatesAgree ts W V ⟨i,a.val⟩ := by
        induction m using Nat.strong_induction_on with
        | ind m ihLocal =>
          intro a ham hal
          have har := (hEi a.val).mp a.property
          have haq := (hreg ⟨i,a.val⟩).mp har
          have halq := (hdir ⟨i,a.val⟩ har).mp hal
          have henter := canonical_enter_mates_eq_of_referenceSlots ts d hp hq W V hreg hdir
            hex hsaved i Ei hEi a hal hprior (fun c hc hcl =>
              ihLocal (CriticalRowForest.rank (ts i) Ei c) (by omega) c rfl hcl)
          have hsym := congrFun hcode ⟨i,a.val⟩
          change actualReferenceLastRootedCode ts d hp W ⟨i,a.val⟩
              (C0canonicalEnter ts E ⟨i,a.val⟩) =
            actualReferenceLastRootedCode ts d hq V ⟨i,a.val⟩
              (C0canonicalEnter ts E ⟨i,a.val⟩) at hsym
          rw [C0canonicalEnter_of_retained ts E i a,
            actualReferenceLastRootedCode_eq_of_regular_last ts d hp W ⟨i,a.val⟩ har hal,
            actualReferenceLastRootedCode_eq_of_regular_last ts d hq V ⟨i,a.val⟩ haq halq] at hsym
          exact (ReferenceLastRootedCode_determines_pair ts d hp hq W V hcut
            ⟨i,a.val⟩ har haq hal halq _ henter hsym).2.1
      let a : CriticalRowForest.Row (ts i) Ei := ⟨b,(hEi b).mpr hb⟩
      exact hlocal (CriticalRowForest.rank (ts i) Ei a) a rfl hbl
  apply Equiv.ext
  intro x
  by_cases hx : RegularSquare ts p (slotSquare ts x)
  · by_cases hl : squareLast p (slotSquare ts x) = x.1.1
    · exact hlastRows x.1.1.val x.1.1 rfl x.1.2.1 hx hl ⟨x.1.2.2,x.2⟩
    · have hm : RegularSquare ts p (slotSquare ts (W.mate x)) := by
        simpa only [RegularSquare,slotSquare,W.mate_square_class x] using hx
      have hml := regular_mate_last_of_not_last ts W x hx hl
      have hh := hlastRows (W.mate x).1.1.val (W.mate x).1.1 rfl
        (W.mate x).1.2.1 hm hml ⟨(W.mate x).1.2.2,(W.mate x).2⟩
      change W.mate (W.mate x) = V.mate (W.mate x) at hh
      have hh' := congrArg V.mate hh
      rw [W.mate_involutive x,V.mate_involutive (W.mate x)] at hh'
      exact hh'.symm
  · exact hex x hx

/-- Packet-level form: the owner cut itself is derived from the saved
source support and lookup. It is not supplied as additional code data. -/
theorem mates_eq_of_reference_data_and_canonical_mixed_codes {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p q : TraceOverlapPattern (Shapes ts)}
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hreg : ∀ b, RegularSquare ts p b ↔ RegularSquare ts q b)
    (hdir : ∀ b, RegularSquare ts p b →
      (squareLast p b = b.1 ↔ squareLast q b = b.1))
    (hex : ∀ x : FourierSlotOccurrence (Shapes ts),
      ¬RegularSquare ts p (slotSquare ts x) → W.mate x = V.mate x)
    (hR : criticalReferenceSlots p = criticalReferenceSlots q)
    (hsaved : ∀ x ∈ criticalReferenceSlots p, W.mate x = V.mate x)
    (E : Finset (SquareOccurrence (Shapes ts)))
    (hE : ∀ b, b ∉ E ↔ RegularSquare ts p b)
    (hcode : actualReferenceCanonicalRootedCodes ts d hp W E =
      actualReferenceCanonicalRootedCodes ts d hq V E) : W.mate = V.mate := by
  apply mates_eq_of_reference_and_canonical_mixed_codes ts d hp hq W V hreg hdir hex
    (fun x hx => hsaved x (hx.elim id (fun hh => hR.symm ▸ hh)))
    (referenceVertexCuts_eq_of_reference_data ts W V hreg hR hsaved) E hE hcode

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `reference_owner_budget` -/

section

/-!
# Ternary owner overhead for the recovered reference cut

Exceptional squares cost four owner incidences each. The saved source and
actual mate circle images cost at most four incidences per saved slot in
total. This bounds the actual optional ternary code support, without any
trace-length or derivation-cost factor and without an image-address field.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem referenceVertexCuts_toLeft {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p) :
    (referenceVertexCuts ts W).toLeft = exceptionalSquareOccurrences p := by
  classical
  ext b
  simp only [Finset.mem_toLeft,referenceVertexCuts,Finset.mem_filter,Finset.mem_univ,true_and]
  simpa only [not_not] using not_congr (regularSquare_iff_not_exceptionalOccurrence ts p b)

theorem referenceVertexCuts_toRight {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p) :
    (referenceVertexCuts ts W).toRight = referenceCircleNodes ts W := by
  classical
  ext c
  simp only [Finset.mem_toRight,referenceVertexCuts,Finset.mem_filter,Finset.mem_univ,true_and]

/-- Every ambiguous owner is charged to an actual removed original slot. -/
theorem referenceBadOwnerRows_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p) :
    (sourceBadOwnerRows ts (referenceVertexCuts ts W)).card ≤
      4*(exceptionalSquareOccurrences p).card + 4*(criticalReferenceSlots p).card := by
  have hh := sourceBadOwnerRows_card_le_mixed ts (referenceVertexCuts ts W)
  rw [referenceVertexCuts_toLeft,referenceVertexCuts_toRight] at hh
  have hc := referenceCircleNodes_card_le ts W
  omega

/-- The secondary-symbol support is the actual code support, rather than
a supplied set of bad owners. -/
theorem actualReferenceCanonicalRootedCodes_secondary_support_subset {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (E : Finset (SquareOccurrence (Shapes ts))) :
    Finset.univ.filter (fun b =>
      (actualReferenceCanonicalRootedCodes ts d h W E b).2 ≠ none) ⊆
        sourceBadOwnerRows ts (referenceVertexCuts ts W) := by
  classical
  intro b hb
  have hb' := (Finset.mem_filter.mp hb).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  change ¬ReferenceOwnerUncut ts W b
  intro hg
  by_cases hr : RegularSquare ts p b
  · by_cases hl : squareLast p b = b.1
    · apply hb'
      change (actualReferenceLastRootedCode ts d h W b (C0canonicalEnter ts E b)).2 = none
      rw [actualReferenceLastRootedCode_eq_of_regular_last ts d h W b hr hl]
      exact (ReferenceLastRootedCode_secondary_none_iff ts d h W b hr hl _).mpr hg
    · exact hb' (by simp only [actualReferenceCanonicalRootedCodes,
        actualReferenceLastRootedCode,dite_eq_left hr,dite_eq_right hl])
  · exact hb' (by simp only [actualReferenceCanonicalRootedCodes,
      actualReferenceLastRootedCode,dite_eq_right hr])

theorem actualReferenceCanonicalRootedCodes_secondary_support_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (E : Finset (SquareOccurrence (Shapes ts))) :
    (Finset.univ.filter (fun b =>
      (actualReferenceCanonicalRootedCodes ts d h W E b).2 ≠ none)).card ≤
        4*(exceptionalSquareOccurrences p).card + 4*(criticalReferenceSlots p).card :=
  (Finset.card_le_card
    (actualReferenceCanonicalRootedCodes_secondary_support_subset ts d h W E)).trans
    (referenceBadOwnerRows_card_le ts W)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
