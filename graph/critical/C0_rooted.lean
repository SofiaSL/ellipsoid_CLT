import graph.critical.E_only
import graph.critical.exceptional_forest_actual
import graph.critical.global_direction_code
import graph.critical.R_incoming
import graph.minimal

/-!
# C0 rooted

This module collects the following parts, each in its own section:

- `C0_rooted_decoder`: Actual global C0 reconstruction with canonical rooted row codes
- `C0_rooted_minimal_reconstruction`: The actual canonical rooted packets reconstruct the minimal quotient
-/

/-! ## `C0_rooted_decoder` -/

section

/-! # Actual global C0 reconstruction with canonical rooted row codes

The source entering slot is constructed only from its original tree and the
literal exceptional row support. Actual exceptional anchors, lower forest
ranks, and chronological R incoming completion derive its mate. The local
E-only mixed rooted symbol then reconstructs its full row. No full unrooted
star function, target seed reference, or supplied exploration is assumed.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def C0canonicalEnter {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) (b : SquareOccurrence (Shapes ts)) : RowFiber ts b :=
  if hb : b ∈ E then (rowFiberNumbering ts b).symm 0 else
    CriticalRowForest.enter (ts b.1) (directionExceptionalRows ts E b.1)
      ⟨b.2,fun he => hb ((mem_directionExceptionalRows ts E b.1 b.2).mp he)⟩

theorem C0canonicalEnter_of_retained {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    (E : Finset (SquareOccurrence (Shapes ts))) (i : Fin k)
    (a : CriticalRowForest.Row (ts i) (directionExceptionalRows ts E i)) :
    C0canonicalEnter ts E ⟨i,a.val⟩ =
      CriticalRowForest.enter (ts i) (directionExceptionalRows ts E i) a := by
  have ha : (⟨i,a.val⟩ : SquareOccurrence (Shapes ts)) ∉ E :=
    fun he => a.property ((mem_directionExceptionalRows ts E i a.val).mpr he)
  simp only [C0canonicalEnter,dite_eq_right ha]

noncomputable def actualC0CanonicalRootedCodes {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts))) :
    SquareOccurrence (Shapes ts) → Fin 2 × Option (Fin 3) :=
  fun b => actualC0LastRootedCode ts d h W hC0 b (C0canonicalEnter ts E b)

theorem canonical_swap_eq_other_row_slot {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (i : Fin k)
    (a b : Fin (Shapes ts i).squares) (hab : a ≠ b)
    (s : RowFiber ts ⟨i,a⟩) (hb : (Shapes ts i).index b s.1 ≠ 0) :
    ∃ t : RowFiber ts ⟨i,b⟩,
      circleSlotSwap ts (rowFiberSlot ts ⟨i,a⟩ s) = rowFiberSlot ts ⟨i,b⟩ t := by
  let t : RowFiber ts ⟨i,b⟩ := ⟨s.1,⟨0,Nat.pos_of_ne_zero hb⟩⟩
  refine ⟨t,circleSlotSwap_eq_of_node_eq_of_ne ts _ _ rfl ?_⟩
  intro hh
  exact hab (Fin.ext (congrArg
    (fun x : FourierSlotOccurrence (Shapes ts) => x.1.2.1.val) hh))

private theorem canonical_last_circle {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hC0 : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (i : Fin k) (a : Fin (Shapes ts i).squares) (hl : squareLast p ⟨i,a⟩ = i)
    (s : RowFiber ts ⟨i,a⟩) (hc : s.1 ≠ (Shapes ts i).right) :
    circleLast p (slotCircle ts (rowFiberSlot ts ⟨i,a⟩ s)) = i := by
  have hNF := last_row_source_not_first ts d h ⟨i,a⟩ hl
  rcases (blockStep_trichotomy p i).resolve_left hNF with hR | hS
  · exact hR.2 s.1 hc
  · apply last_circle_of_last_square_not_middle ts d p h
      (rowFiberSlot ts ⟨i,a⟩ s) hl
    intro hm
    have hh : 0 < (middleCircles p i).card := Finset.card_pos.mpr
      ⟨s.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
    have hz := hC0 i hS
    omega

/-- Equal actual canonical rooted codes determine the complete actual mate
map. The exceptional mate lookup, direction bits and block tags are exactly
the semantic data recovered by the already constructed finite packets.
Every entering mate is derived; none is a hypothesis or a saved field. -/
theorem C0_mates_eq_of_canonical_rooted_codes {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p q : TraceOverlapPattern (Shapes ts)}
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (hreg : ∀ b, RegularSquare ts p b ↔ RegularSquare ts q b)
    (hdir : ∀ b, RegularSquare ts p b →
      (squareLast p b = b.1 ↔ squareLast q b = b.1))
    (hex : ∀ x : FourierSlotOccurrence (Shapes ts),
      ¬RegularSquare ts p (slotSquare ts x) → W.mate x = V.mate x)
    (hCp : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (hCq : ∀ i, MiddleBlockStep q i → (middleCircles q i).card = 0)
    (E : Finset (SquareOccurrence (Shapes ts)))
    (hE : ∀ b, b ∉ E ↔ RegularSquare ts p b)
    (hcode : actualC0CanonicalRootedCodes ts d hp W hCp E =
      actualC0CanonicalRootedCodes ts d hq V hCq E) : W.mate = V.mate := by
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
          have hNF := last_row_source_not_first ts d hp ⟨i,a.val⟩ hal
          have hNFq := last_row_source_not_first ts d hq ⟨i,a.val⟩ halq
          let s := CriticalRowForest.enter (ts i) Ei a
          have has : (Shapes ts i).index a.val s.1 ≠ 0 :=
            Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le s.2.val) s.2.isLt)
          have henter : W.mate (rowFiberSlot ts ⟨i,a.val⟩ s) =
              V.mate (rowFiberSlot ts ⟨i,a.val⟩ s) := by
            rcases last_rowForest_enter_cases ts d p hp hCp i hNF Ei hEi a hal with
              ⟨hRi,hleft,_⟩ | ⟨e,he,hes⟩ | ⟨c,hca,hne,hcs,hcl⟩
            · apply R_incoming_mates_agree_of_prior_last ts d hp hNo W V
                hF hR hreg hdir hex hCp hCq i hRi hprior
                (rowFiberSlot ts ⟨i,a.val⟩ s)
              change (⟨i,s.1⟩ : CircleOccurrence (Shapes ts)) = ⟨i,(Shapes ts i).left⟩
              exact congrArg (fun c => (⟨i,c⟩ : CircleOccurrence (Shapes ts))) hleft
            · have hne : a.val ≠ e := by
                intro hh
                subst e
                exact a.property he
              have hright := encoded_distinct_rows_shared_circle_ne_right
                (ts i) a.val e s.1 hne has hes
              obtain ⟨t,ht⟩ := canonical_swap_eq_other_row_slot ts i a.val e hne s hes
              have heNot : ¬RegularSquare ts p ⟨i,e⟩ :=
                fun hr => ((hEi e).mpr hr) he
              have hswap : W.mate (circleSlotSwap ts (rowFiberSlot ts ⟨i,a.val⟩ s)) =
                  V.mate (circleSlotSwap ts (rowFiberSlot ts ⟨i,a.val⟩ s)) := by
                rw [ht]
                exact hex (rowFiberSlot ts ⟨i,e⟩ t) heNot
              exact last_circle_mate_forced_by_prior_last_rows ts W V hreg hdir hex
                (rowFiberSlot ts ⟨i,a.val⟩ s)
                (canonical_last_circle ts d p hp hCp i a.val hal s hright)
                (canonical_last_circle ts d q hq hCq i a.val halq s hright) hprior hswap
            · have hne' : a.val ≠ c.val :=
                fun hh => hne (Subtype.ext hh.symm)
              have hright := encoded_distinct_rows_shared_circle_ne_right
                (ts i) a.val c.val s.1 hne' has hcs
              obtain ⟨t,ht⟩ := canonical_swap_eq_other_row_slot ts i a.val c.val hne' s hcs
              have hlower : CriticalRowForest.rank (ts i) Ei c < m := by omega
              have hcMates := ihLocal (CriticalRowForest.rank (ts i) Ei c) hlower c rfl hcl
              have hswap : W.mate (circleSlotSwap ts (rowFiberSlot ts ⟨i,a.val⟩ s)) =
                  V.mate (circleSlotSwap ts (rowFiberSlot ts ⟨i,a.val⟩ s)) := by
                rw [ht]
                exact hcMates t
              exact last_circle_mate_forced_by_prior_last_rows ts W V hreg hdir hex
                (rowFiberSlot ts ⟨i,a.val⟩ s)
                (canonical_last_circle ts d p hp hCp i a.val hal s hright)
                (canonical_last_circle ts d q hq hCq i a.val halq s hright) hprior hswap
          have hsym := congrFun hcode ⟨i,a.val⟩
          change actualC0LastRootedCode ts d hp W hCp ⟨i,a.val⟩
              (C0canonicalEnter ts E ⟨i,a.val⟩) =
            actualC0LastRootedCode ts d hq V hCq ⟨i,a.val⟩
              (C0canonicalEnter ts E ⟨i,a.val⟩) at hsym
          rw [C0canonicalEnter_of_retained ts E i a,
            actualC0LastRootedCode_eq_of_regular_last ts d hp W hCp ⟨i,a.val⟩ har hal,
            actualC0LastRootedCode_eq_of_regular_last ts d hq V hCq ⟨i,a.val⟩ haq halq] at hsym
          exact (C0LastRootedCode_determines_pair ts d hp hq W V hCp hCq hreg
            ⟨i,a.val⟩ har haq hNF hNFq hal halq s henter hsym).2.1
      let a : CriticalRowForest.Row (ts i) Ei := ⟨b,(hEi b).mpr hb⟩
      exact hlocal (CriticalRowForest.rank (ts i) Ei a) a rfl hbl
  apply Equiv.ext
  intro a
  by_cases ha : RegularSquare ts p (slotSquare ts a)
  · by_cases hl : squareLast p (slotSquare ts a) = a.1.1
    · exact hlastRows a.1.1.val a.1.1 rfl a.1.2.1 ha hl ⟨a.1.2.2,a.2⟩
    · have hm : RegularSquare ts p (slotSquare ts (W.mate a)) := by
        simpa only [RegularSquare,slotSquare,W.mate_square_class a] using ha
      have hml := regular_mate_last_of_not_last ts W a ha hl
      have hh := hlastRows (W.mate a).1.1.val (W.mate a).1.1 rfl
        (W.mate a).1.2.1 hm hml ⟨(W.mate a).1.2.2,(W.mate a).2⟩
      change W.mate (W.mate a) = V.mate (W.mate a) at hh
      have hh' := congrArg V.mate hh
      rw [W.mate_involutive a,V.mate_involutive (W.mate a)] at hh'
      exact hh'.symm
  · exact hex a ha

/-- All semantic lookup and direction hypotheses of the canonical decoder
are supplied by the actual finite exceptional and component packets. No
whole-pattern equality, entering image, or full-star equality is assumed. -/
theorem C0_mates_eq_of_packet_direction_and_rooted_codes {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p q : TraceOverlapPattern (Shapes ts))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (hNo : NoAdjacentFR p) {X : Finset (SquareOccurrence (Shapes ts))}
    (e : Fin M ≃ X) (hXp : middleOccurrences p.square Sigma.fst = X)
    (hXq : middleOccurrences q.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hpacket : JointRowPartition.exceptionalPacketCode ts p e hXp address W =
      JointRowPartition.exceptionalPacketCode ts q e hXq address V)
    (S : Finset (Fin k)) (E : Finset (SquareOccurrence (Shapes ts)))
    (hSp : ∀ i, i ∈ S ↔ MiddleBlockStep p i)
    (hSq : ∀ i, i ∈ S ↔ MiddleBlockStep q i)
    (hEp : exceptionalSquareOccurrences p = E)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (hCp : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (hCq : ∀ i, MiddleBlockStep q i → (middleCircles q i).card = 0)
    (hdirections : actualGlobalDirectionCode ts p S E = actualGlobalDirectionCode ts q S E)
    (hrooted : actualC0CanonicalRootedCodes ts d hp W hCp E =
      actualC0CanonicalRootedCodes ts d hq V hCq E) : W.mate = V.mate := by
  have hEq := JointRowPartition.exceptionalSquareOccurrences_eq_of_packetCode_eq
    ts p q e hXp hXq address W V hpacket
  have hreg (b : SquareOccurrence (Shapes ts)) : RegularSquare ts p b ↔ RegularSquare ts q b := by
    rw [regularSquare_iff_not_exceptionalOccurrence ts p b,
      regularSquare_iff_not_exceptionalOccurrence ts q b,hEq]
  have hdir := regular_last_directions_of_packet_and_component_codes ts d p q hp hq e hXp hXq
    address W V hpacket S E hSp hSq hEp hF hR hCp hCq hdirections
  have hex (a : FourierSlotOccurrence (Shapes ts))
      (ha : ¬RegularSquare ts p (slotSquare ts a)) : W.mate a = V.mate a := by
    apply JointRowPartition.mate_eq_on_exceptional_of_packetCode_eq
      ts p q e hXp hXq address W V hpacket a
    exact Classical.not_not.mp (by
      simpa only [regularSquare_iff_not_exceptionalOccurrence ts p (slotSquare ts a)] using ha)
  have hE (b : SquareOccurrence (Shapes ts)) : b ∉ E ↔ RegularSquare ts p b := by
    rw [←hEp]
    exact (regularSquare_iff_not_exceptionalOccurrence ts p b).symm
  exact C0_mates_eq_of_canonical_rooted_codes ts d hp hq hNo W V hF hR hreg hdir
    hex hCp hCq E hE hrooted

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `C0_rooted_minimal_reconstruction` -/

section

/-! # The actual canonical rooted packets reconstruct the minimal quotient

The marked quotient is generated by the original mate map and common literal
marks. Consequently the reference-free canonical C0 rooted decoder recovers
the complete minimal pattern and its actual coordinate-family Wick witness.
This adds no code field and asserts no cardinal or weighted moment bound.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open MinimalMarkedWick

theorem C0_minimal_patterns_eq_of_packet_direction_and_rooted_codes {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p q : TraceOverlapPattern (Shapes ts))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (hNo : NoAdjacentFR p) {X : Finset (SquareOccurrence (Shapes ts))}
    (e : Fin M ≃ X) (hXp : middleOccurrences p.square Sigma.fst = X)
    (hXq : middleOccurrences q.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hpacket : JointRowPartition.exceptionalPacketCode ts p e hXp address W =
      JointRowPartition.exceptionalPacketCode ts q e hXq address V)
    (S : Finset (Fin k)) (E : Finset (SquareOccurrence (Shapes ts)))
    (hSp : ∀ i, i ∈ S ↔ MiddleBlockStep p i)
    (hSq : ∀ i, i ∈ S ↔ MiddleBlockStep q i)
    (hEp : exceptionalSquareOccurrences p = E)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (hCp : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (hCq : ∀ i, MiddleBlockStep q i → (middleCircles q i).card = 0)
    (hdirections : actualGlobalDirectionCode ts p S E = actualGlobalDirectionCode ts q S E)
    (hrooted : actualC0CanonicalRootedCodes ts d hp W hCp E =
      actualC0CanonicalRootedCodes ts d hq V hCq E)
    {C : Type*} {copy : Fin k → C} (marks : WithinCopyCollisionMarks (Shapes ts) copy)
    (hMp : marks.Realized p) (hMq : marks.Realized q)
    (hminp : p = pattern W marks hMp) (hminq : q = pattern V marks hMq) : p = q := by
  have hm := C0_mates_eq_of_packet_direction_and_rooted_codes ts d p q hp hq hNo
    e hXp hXq address W V hpacket S E hSp hSq hEp hF hR hCp hCq hdirections hrooted
  exact hminp.trans ((pattern_eq_of_mate_eq W V marks hMp hMq hm).trans hminq.symm)

theorem C0_minimal_witnesses_eq_of_packet_direction_and_rooted_codes {k M N : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p q : TraceOverlapPattern (Shapes ts))
    (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (hNo : NoAdjacentFR p) {X : Finset (SquareOccurrence (Shapes ts))}
    (e : Fin M ≃ X) (hXp : middleOccurrences p.square Sigma.fst = X)
    (hXq : middleOccurrences q.square Sigma.fst = X)
    (address : SquareOccurrence (Shapes ts) ≃ Fin N)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hpacket : JointRowPartition.exceptionalPacketCode ts p e hXp address W =
      JointRowPartition.exceptionalPacketCode ts q e hXq address V)
    (S : Finset (Fin k)) (E : Finset (SquareOccurrence (Shapes ts)))
    (hSp : ∀ i, i ∈ S ↔ MiddleBlockStep p i)
    (hSq : ∀ i, i ∈ S ↔ MiddleBlockStep q i)
    (hEp : exceptionalSquareOccurrences p = E)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (hCp : ∀ i, MiddleBlockStep p i → (middleCircles p i).card = 0)
    (hCq : ∀ i, MiddleBlockStep q i → (middleCircles q i).card = 0)
    (hdirections : actualGlobalDirectionCode ts p S E = actualGlobalDirectionCode ts q S E)
    (hrooted : actualC0CanonicalRootedCodes ts d hp W hCp E =
      actualC0CanonicalRootedCodes ts d hq V hCq E)
    {C : Type*} {copy : Fin k → C} (marks : WithinCopyCollisionMarks (Shapes ts) copy)
    (hMp : marks.Realized p) (hMq : marks.Realized q)
    (hminp : p = pattern W marks hMp) (hminq : q = pattern V marks hMq) :
    (⟨p,W⟩ : Σ r : TraceOverlapPattern (Shapes ts), OverlapWickWitness r) = ⟨q,V⟩ := by
  have hm := C0_mates_eq_of_packet_direction_and_rooted_codes ts d p q hp hq hNo
    e hXp hXq address W V hpacket S E hSp hSq hEp hF hR hCp hCq hdirections hrooted
  have he := C0_minimal_patterns_eq_of_packet_direction_and_rooted_codes ts d p q hp hq hNo
    e hXp hXq address W V hpacket S E hSp hSq hEp hF hR hCp hCq hdirections hrooted
    marks hMp hMq hminp hminq
  subst q
  have hw : W = V := OverlapWickWitness.mate_injective hm
  cases hw
  rfl

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
