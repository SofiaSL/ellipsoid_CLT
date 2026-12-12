import graph.multi.walk.clean.hit_index
import graph.vertical.root.pair.compact.dirty_cover
import graph.finite.collision.untouched_quotient
import graph.vertical.root.pair.structural.clean_stream_equiv
import graph.multi.walk.clean.full_signed_family
import graph.vertical.root.pair.residual.state_original_domain
import graph.finite.strip

/-!
# Stream dimension

This module collects the following parts, each in its own section:

- `collision_unit_hits`: Full physical circle support of actual intrinsic clean units, and rank-controlled collision hits on ALL combined source/response units. The original trace/ghost carrier is retained. No signed factoriz
- `terminal_hits`: The exact original unit-hit mask is a function of the actual row and full physical circle terminal partitions. It is independent of the particular surviving decision words yielding those partitions.
- `unit_dimension`: Literal original class-count changes under an actual intrinsic unit. The old/fresh quotient charts retain every fixed/ghost/outer circle.
- `stream_dimension`: The genuine complete stream relation preserves the exact original class deficit. Only the local checked row/circle counts are used; no continuation-cost invariance or abstract history field is introdu
-/

/-! ## `collision_unit_hits` -/

section

/-! Full physical circle support of actual intrinsic clean units, and
rank-controlled collision hits on ALL combined source/response units.
The original trace/ghost carrier is retained. No signed factorization or
numerical independence is inferred from this finite support count. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B]

section CircleSupport
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ) (next : B→ B)
variable (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)

theorem cleanCell_circle_support_pair (a : CleanEdge (retainedDegree σ κ) L P) (u : Fin 2) :
    quotientPhysicalSupport (circleSetoidAt σ κ L next P)
      (Quotient.mk _ (gramCircleAt σ L a.val u))=
    {gramCircleAt σ L a.val u,
      gramCircleAt σ L (cleanMate (retainedDegree σ κ) L P a).val
        ((cleanCellData (retainedDegree σ κ) L P a).1 u)} := by
  let R:=circleSetoidAt σ κ L next P
  let b:=cleanMate (retainedDegree σ κ) L P a
  let π:=(cleanCellData (retainedDegree σ κ) L P a).1
  let η:=(cleanCellData (retainedDegree σ κ) L P a).2
  let S : Finset (CircleAt σ L):={gramCircleAt σ L a.val u,gramCircleAt σ L b.val (π u)}
  have hclosed : ∀z : GlobalSlots (MultiWalkSource.degree (retainedDegree σ κ) L),
      factorCircleAt σ L z.1∈S→ factorCircleAt σ L (P.val z).1∈S := by
    intro z hz
    rcases (by simpa only [S,Finset.mem_insert,Finset.mem_singleton] using hz) with hz|hz
    · obtain ⟨t,rfl⟩:=gramCircle_slots_cover σ κ L a.val u z hz
      have hm:=cleanCellData_mates (retainedDegree σ κ) L P a u t
      rw [hm,gramSlot_circleAt]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl)
    · obtain ⟨t,rfl⟩:=gramCircle_slots_cover σ κ L b.val (π u) z hz
      have hm:=cleanCellData_mates (retainedDegree σ κ) L P a u (η.symm t)
      change P.val (gramSlot (retainedDegree σ κ) L a.val u (η.symm t))=
        gramSlot (retainedDegree σ κ) L b.val (π u) (η (η.symm t)) at hm
      rw [Equiv.apply_symm_apply] at hm
      have hi:=congrArg P.val hm
      rw [P.property.1] at hi
      rw [←hi,gramSlot_circleAt]
      exact Finset.mem_insert_self _ _
  have hpart : R≤ Setoid.ker (fun c : CircleAt σ L=>c∈S) := by
    apply Setoid.eqvGen_le
    intro x y hxy
    cases hxy with
    | mate z=>
      apply propext
      constructor
      · intro hz
        have hh:=hclosed (P.val z) hz
        rw [P.property.1] at hh
        exact hh
      · exact hclosed z
    | trace b=>
      change ((Sum.inl (Sum.inr (b,(1 : Fin 2))) : CircleAt σ L)∈S)=
        ((Sum.inl (Sum.inr (next b,(0 : Fin 2))) : CircleAt σ L)∈S)
      simp only [S,gramCircleAt,Finset.mem_insert,Finset.mem_singleton,reduceCtorEq,or_self]
  have hupper : quotientPhysicalSupport R (Quotient.mk R (gramCircleAt σ L a.val u))⊆S := by
    intro c hc
    have he:=hpart (Quotient.exact (Finset.mem_filter.mp hc).2)
    exact (Iff.of_eq he).mpr (Finset.mem_insert_self _ _)
  have hmate : Quotient.mk R (gramCircleAt σ L b.val (π u))=
      Quotient.mk R (gramCircleAt σ L a.val u) := by
    have hh : Quotient.mk R
        (factorCircleAt σ L (P.val (gramSlot (retainedDegree σ κ) L a.val u 0)).1)=
      Quotient.mk R (factorCircleAt σ L (gramSlot (retainedDegree σ κ) L a.val u 0).1) :=
      Quotient.sound (Relation.EqvGen.rel _ _
      (CircleStepAt.mate (σ:=σ) (κ:=κ) (L:=L) (next:=next) (P:=P)
        (gramSlot (retainedDegree σ κ) L a.val u 0)))
    rw [cleanCellData_mates,gramSlot_circleAt,gramSlot_circleAt] at hh
    exact hh
  apply Finset.Subset.antisymm hupper
  intro c hc
  rcases (by simpa only [S,Finset.mem_insert,Finset.mem_singleton] using hc) with rfl|rfl
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmate⟩

theorem cleanCell_circle_support_card (a : CleanEdge (retainedDegree σ κ) L P) (u : Fin 2) :
    (quotientPhysicalSupport (circleSetoidAt σ κ L next P)
      (Quotient.mk _ (gramCircleAt σ L a.val u))).card=2 := by
  rw [cleanCell_circle_support_pair]
  apply Finset.card_pair
  intro he
  have h:=congrArg (fun c : GramCircles L=>(⟨c.1,c.2.1⟩ : MultiWalkSource.Edge L)) (Sum.inr.inj he)
  exact (cleanMate_relation (retainedDegree σ κ) L P a).1 h
end CircleSupport

section UnitHits
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B) {N : ℕ}
variable (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)

noncomputable def unitCircle (z : IntrinsicUnit X) (u : Fin 2) : CircleAt σ X.length:=
  gramCircleAt σ X.length (unitCell X z).val u

theorem unitCircle_unit_injective {z w : IntrinsicUnit X} {u v : Fin 2}
    (h : unitCircle σ κ X z u=unitCircle σ κ X w v) : z=w := by
  have he:=congrArg (fun c : GramCircles X.length=>(⟨c.1,c.2.1⟩ : MultiWalkSource.Edge X.length))
    (Sum.inr.inj h)
  exact unitCell_injective X (Subtype.ext he)

theorem unitCircle_support_card (z : IntrinsicUnit X) (u : Fin 2) :
    (quotientPhysicalSupport (circleSetoidAt σ κ X.length next X.raw)
      (Quotient.mk _ (unitCircle σ κ X z u))).card=2 :=
  cleanCell_circle_support_card σ κ X.length next X.raw (unitCell X z) u

noncomputable def circleHitUnits {es : List (CircleAt σ X.length×CircleAt σ X.length)}
    (c : Code (CircleAt σ X.length) (circleSetoidAt σ κ X.length next X.raw) es) : Finset (IntrinsicUnit X):=
  Finset.univ.filter (fun z=>∃u : Fin 2,Quotient.mk (circleSetoidAt σ κ X.length next X.raw)
    (unitCircle σ κ X z u)∈support c)

private noncomputable def hitCoordinate {es : List (CircleAt σ X.length×CircleAt σ X.length)}
    (c : Code (CircleAt σ X.length) (circleSetoidAt σ κ X.length next X.raw) es)
    (z : IntrinsicUnit X) (hz : z∈circleHitUnits σ κ next X c) : Fin 2:=
  Classical.choose (Finset.mem_filter.mp hz).2

private theorem hitCoordinate_mem {es : List (CircleAt σ X.length×CircleAt σ X.length)}
    (c : Code (CircleAt σ X.length) (circleSetoidAt σ κ X.length next X.raw) es)
    (z : IntrinsicUnit X) (hz : z∈circleHitUnits σ κ next X c) :
    Quotient.mk (circleSetoidAt σ κ X.length next X.raw)
      (unitCircle σ κ X z (hitCoordinate σ κ next X c z hz))∈support c:=
  Classical.choose_spec (Finset.mem_filter.mp hz).2

theorem circleHitUnits_card_le_four_rank {es : List (CircleAt σ X.length×CircleAt σ X.length)}
    (c : Code (CircleAt σ X.length) (circleSetoidAt σ κ X.length next X.raw) es) :
    (circleHitUnits σ κ next X c).card≤4*rank c := by
  let R:=circleSetoidAt σ κ X.length next X.raw
  let T:=Finset.univ.filter (fun a : CircleAt σ X.length=>Quotient.mk R a∈support c ∧
    (quotientPhysicalSupport R (Quotient.mk R a)).card=2)
  let f : {z : IntrinsicUnit X //z∈circleHitUnits σ κ next X c}→{a : CircleAt σ X.length //a∈T}:=
    fun z=>⟨unitCircle σ κ X z.val (hitCoordinate σ κ next X c z.val z.property),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hitCoordinate_mem σ κ next X c z.val z.property,
        unitCircle_support_card σ κ next X z.val _⟩⟩
  have hf : Function.Injective f := by
    intro z w he
    apply Subtype.ext
    exact unitCircle_unit_injective σ κ X (congrArg Subtype.val he)
  have hi:=Nat.card_le_card_of_injective f hf
  have hi' : (circleHitUnits σ κ next X c).card≤ T.card := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hi
  have hn:=QuotientNormalCut.normal_rows_in_classes_card_le R (support c)
  have hc:=support_card_le c
  change T.card≤2*(support c).card at hn
  omega

noncomputable def collisionHitUnits
    {rs : List (MultiWalkSource.Row (SourceRows σ) (B⊕B) X.length×MultiWalkSource.Row (SourceRows σ) (B⊕B) X.length)}
    {cs : List (CircleAt σ X.length×CircleAt σ X.length)}
    (c : Code (MultiWalkSource.Row (SourceRows σ) (B⊕B) X.length)
      (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw) rs)
    (e : Code (CircleAt σ X.length) (circleSetoidAt σ κ X.length next X.raw) cs) :
    Finset (IntrinsicUnit X):=rowHitUnits X c∪circleHitUnits σ κ next X e

theorem collisionHitUnits_card_le_ranks
    {rs : List (MultiWalkSource.Row (SourceRows σ) (B⊕B) X.length×MultiWalkSource.Row (SourceRows σ) (B⊕B) X.length)}
    {cs : List (CircleAt σ X.length×CircleAt σ X.length)}
    (c : Code (MultiWalkSource.Row (SourceRows σ) (B⊕B) X.length)
      (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw) rs)
    (e : Code (CircleAt σ X.length) (circleSetoidAt σ κ X.length next X.raw) cs) :
    (collisionHitUnits σ κ next X c e).card≤4*rank c+4*rank e := by
  have hu:=Finset.card_union_le (rowHitUnits X c) (circleHitUnits σ κ next X e)
  have hr:=rowHitUnits_card_le_four_rank X c
  have hc:=circleHitUnits_card_le_four_rank σ κ next X e
  change (rowHitUnits X c∪circleHitUnits σ κ next X e).card≤_
  omega
end UnitHits
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `terminal_hits` -/

section

/-! The exact original unit-hit mask is a function of the actual row and
full physical circle terminal partitions. It is independent of the
particular surviving decision words yielding those partitions. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B]
variable (σ : B → FramedShape) (κ : B → Fin 3) (next : B → B) {N : ℕ}
variable (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)

noncomputable def rowTerminalHitUnits
    (t : Setoid (MultiWalkSource.Row (SourceRows σ) (B ⊕ B) X.length)) :
    Finset (IntrinsicUnit X) :=
  Finset.univ.filter (fun z => ∃ b,
    ¬ (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw).r
      (unitRow X z) b ∧ t.r (unitRow X z) b)

noncomputable def circleTerminalHitUnits (t : Setoid (CircleAt σ X.length)) :
    Finset (IntrinsicUnit X) :=
  Finset.univ.filter (fun z => ∃ u : Fin 2, ∃ b,
    ¬ (circleSetoidAt σ κ X.length next X.raw).r
      (unitCircle σ κ X z u) b ∧ t.r (unitCircle σ κ X z u) b)

noncomputable def terminalHitUnits
    (tR : Setoid (MultiWalkSource.Row (SourceRows σ) (B ⊕ B) X.length))
    (tC : Setoid (CircleAt σ X.length)) : Finset (IntrinsicUnit X) :=
  rowTerminalHitUnits σ κ X tR ∪ circleTerminalHitUnits σ κ next X tC

theorem rowHitUnits_eq_terminal
    {rs : List (MultiWalkSource.Row (SourceRows σ) (B ⊕ B) X.length ×
      MultiWalkSource.Row (SourceRows σ) (B ⊕ B) X.length)}
    (c : Code _ (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw) rs) :
    rowHitUnits X c = rowTerminalHitUnits σ κ X (terminal c) := by
  ext z
  simp only [rowHitUnits, rowTerminalHitUnits, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mk_mem_support_iff c (unitRow X z)

theorem circleHitUnits_eq_terminal
    {cs : List (CircleAt σ X.length × CircleAt σ X.length)}
    (c : Code _ (circleSetoidAt σ κ X.length next X.raw) cs) :
    circleHitUnits σ κ next X c = circleTerminalHitUnits σ κ next X (terminal c) := by
  ext z
  simp only [circleHitUnits, circleTerminalHitUnits, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact exists_congr (fun u => mk_mem_support_iff c (unitCircle σ κ X z u))

theorem collisionHitUnits_eq_terminal
    {rs : List (MultiWalkSource.Row (SourceRows σ) (B ⊕ B) X.length ×
      MultiWalkSource.Row (SourceRows σ) (B ⊕ B) X.length)}
    {cs : List (CircleAt σ X.length × CircleAt σ X.length)}
    (c : Code _ (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw) rs)
    (e : Code _ (circleSetoidAt σ κ X.length next X.raw) cs) :
    collisionHitUnits σ κ next X c e = terminalHitUnits σ κ next X (terminal c) (terminal e) := by
  unfold collisionHitUnits terminalHitUnits
  rw [rowHitUnits_eq_terminal σ κ X c, circleHitUnits_eq_terminal σ κ next X e]

theorem terminalHitUnits_card_le_ranks
    {rs : List (MultiWalkSource.Row (SourceRows σ) (B ⊕ B) X.length ×
      MultiWalkSource.Row (SourceRows σ) (B ⊕ B) X.length)}
    {cs : List (CircleAt σ X.length × CircleAt σ X.length)}
    (c : Code _ (rowSetoid (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw) rs)
    (e : Code _ (circleSetoidAt σ κ X.length next X.raw) cs) :
    (terminalHitUnits σ κ next X (terminal c) (terminal e)).card ≤ 4*rank c+4*rank e := by
  rw [← collisionHitUnits_eq_terminal σ κ next X c e]
  exact collisionHitUnits_card_le_ranks σ κ next X c e
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `unit_dimension` -/

section

/-! Literal original class-count changes under an actual intrinsic unit.
The old/fresh quotient charts retain every fixed/ghost/outer circle. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {K N : ℕ}
variable (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (next : Fin K→ Fin K)

 theorem distinctWrite_classCounts
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (hne : X.DistinctAt i) (π : Equiv.Perm (Fin 2)) :
    rowClassCountAt σ κ (distinctWrite X i hne π).length (distinctWrite X i hne π).raw=
      rowClassCountAt σ κ X.length X.raw+1 ∧
    circleClassCountAt σ κ (distinctWrite X i hne π).length next (distinctWrite X i hne π).raw=
      circleClassCountAt σ κ X.length next X.raw+2 := by
  let b:=distinctSource X i
  let c:=distinctTarget X i
  let hbc:=distinctCopies_ne X i hne
  let e:=distinctSourceEdge X i
  let f:=distinctTargetEdge X i
  let side:=distinctBaseSide X i hne
  let P:=distinctStationaryRaw X i hne
  have hrow:=Nat.card_congr (SelectedCircles.insertedRowQuotientEquiv σ κ X.length
    b c hbc e f side π P (distinctBase_crossMates X i hne))
  rw [Nat.card_sum,Nat.card_fin] at hrow
  have hcircle:=Nat.card_congr (SelectedCircles.insertedCircleQuotientEquiv σ κ X.length
    b c hbc next (StationaryTwoWalkSource.endpointIndex e (side 0))
      (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)
  rw [Nat.card_sum,Nat.card_fin] at hcircle
  have hlr : rowClassCountAt σ κ (distinctBaseLength X i) (distinctBaseRaw X i hne)=
      rowClassCountAt σ κ X.length X.raw := by
    rw [distinctBaseRaw_eq]
    exact rowClassCountAt_lengthCast σ κ (distinctBaseLength_eq X i).symm X.raw
  have hlc : circleClassCountAt σ κ (distinctBaseLength X i) next (distinctBaseRaw X i hne)=
      circleClassCountAt σ κ X.length next X.raw := by
    rw [distinctBaseRaw_eq]
    exact circleClassCountAt_lengthCast σ κ (distinctBaseLength_eq X i).symm next X.raw
  have hr : distinctWriteRaw X i hne π=
      MultiWalkSource.TwoWalk.rawPairingEquiv (retainedDegree σ κ) X.length b c hbc
        (X.length b+1) (X.length c+1)
        (StationaryTwoWalkSource.rawInsert (MultiWalkSource.TwoWalk.retainedDegree (retainedDegree σ κ) X.length b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P) := by
    unfold distinctWriteRaw MultiWalkSource.TwoWalk.rawInsert distinctBaseRaw
    rw [Equiv.symm_apply_apply]
  change rowClassCountAt σ κ (distinctWriteLength X i) (distinctWriteRaw X i hne π)=_ ∧
    circleClassCountAt σ κ (distinctWriteLength X i) next (distinctWriteRaw X i hne π)=_
  rw [hr]
  exact ⟨hrow.trans (congrArg (fun n : ℕ=>n+1) hlr),
    hcircle.trans (congrArg (fun n : ℕ=>n+2) hlc)⟩

 theorem writeOpen_classCounts
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (hs : X.source i=X.target i) (π : Equiv.Perm (Fin 2)) :
    rowClassCountAt σ κ (writeOpen X i hs π).length (writeOpen X i hs π).raw=
      rowClassCountAt σ κ X.length X.raw+1 ∧
    circleClassCountAt σ κ (writeOpen X i hs π).length next (writeOpen X i hs π).raw=
      circleClassCountAt σ κ X.length next X.raw+2 := by
  let b:=openWriterCopy X i
  let n:=X.length b
  let A : FiniteOpenDoubleGap.Boundary n:=
    cleanActiveOpenWriterBoundary (retainedDegree σ κ) (retainedAttachment σ)
      X.length X.raw X.labels i (openWriterCopyEq X i hs)
  let P : StationaryGramSource.RawPairing (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) X.length b) n:=
    cleanActiveOpenWriterRaw (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw X.labels i
  have hp : StationaryGramSource.OpenClean.CrossMates
      (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) X.length b) A P:=
    cleanActiveOpenWriter_crossing (retainedDegree σ κ) (retainedAttachment σ)
      X.length X.raw X.labels i (openWriterCopyEq X i hs)
  have hrow:=Nat.card_congr (OpenCircles.insertedRowQuotientEquiv σ κ X.length b A π P hp)
  rw [Nat.card_sum,Nat.card_fin] at hrow
  have hcircle:=Nat.card_congr (OpenCircles.insertedCircleQuotientEquiv σ κ X.length b next A.layout A.side π P)
  rw [Nat.card_sum,Nat.card_fin] at hcircle
  have hr0 : rawLengthCast (retainedDegree σ κ) (setLength_current X.length b) X.raw=
      MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) X.length b n P:=
    cleanActiveOpenWriterRaw_eq (retainedDegree σ κ) (retainedAttachment σ) X.length X.raw X.labels i
  have hlr : rowClassCountAt σ κ
      (CompressedLiftGram.SchurSourcePhysical.Stationary.setLength X.length b n)
      (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) X.length b n P)=
      rowClassCountAt σ κ X.length X.raw := by
    rw [←hr0]
    exact rowClassCountAt_lengthCast σ κ (setLength_current X.length b) X.raw
  have hlc : circleClassCountAt σ κ
      (CompressedLiftGram.SchurSourcePhysical.Stationary.setLength X.length b n) next
      (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) X.length b n P)=
      circleClassCountAt σ κ X.length next X.raw := by
    rw [←hr0]
    exact circleClassCountAt_lengthCast σ κ (setLength_current X.length b) next X.raw
  have hr : (writeOpen X i hs π).raw=
      MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) X.length b (n+2)
        (StationaryGramSource.OpenClean.cleanRawInsert
          (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) X.length b) A.layout A.side π P) := by
    change MultiWalkSource.OpenClean.rawInsert (retainedDegree σ κ) X.length b A.layout A.side π
      (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) X.length b n P)=_
    unfold MultiWalkSource.OpenClean.rawInsert
    rw [Equiv.symm_apply_apply]
  change rowClassCountAt σ κ
    (CompressedLiftGram.SchurSourcePhysical.Stationary.setLength X.length b (n+2))
      (writeOpen X i hs π).raw=_ ∧
    circleClassCountAt σ κ
      (CompressedLiftGram.SchurSourcePhysical.Stationary.setLength X.length b (n+2)) next
      (writeOpen X i hs π).raw=_
  rw [hr]
  exact ⟨hrow.trans (congrArg (fun n : ℕ=>n+1) hlr),
    hcircle.trans (congrArg (fun n : ℕ=>n+2) hlc)⟩

 theorem unitEquiv_classCounts
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    rowClassCountAt σ κ ((unitEquiv i) (π,X)).val.length ((unitEquiv i) (π,X)).val.raw=
      rowClassCountAt σ κ X.length X.raw+1 ∧
    circleClassCountAt σ κ ((unitEquiv i) (π,X)).val.length next ((unitEquiv i) (π,X)).val.raw=
      circleClassCountAt σ κ X.length next X.raw+2 := by
  by_cases h : X.DistinctAt i
  · rw [unitEquiv_apply_distinct i π X h]
    exact distinctWrite_classCounts σ κ next X i h π
  · have hs : X.source i=X.target i:=not_not.mp h
    rw [unitEquiv_apply_same i π X hs]
    exact writeOpen_classCounts σ κ next X i hs π

 theorem unitEquiv_edgeCountAt
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    edgeCountAt σ ((unitEquiv i) (π,X)).val.length=edgeCountAt σ X.length+2 := by
  unfold edgeCountAt
  simp_rw [unitEquiv_length i π X]
  simp only [Finset.sum_add_distrib]
  cases hs : X.source i <;> cases ht : X.target i <;> simp [Nat.add_assoc]

 theorem unitEquiv_classDeficitAt
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    classDeficitAt σ κ ((unitEquiv i) (π,X)).val.length next ((unitEquiv i) (π,X)).val.raw=
      classDeficitAt σ κ X.length next X.raw := by
  obtain ⟨hr,hc⟩:=unitEquiv_classCounts σ κ next X i π
  have he:=unitEquiv_edgeCountAt σ κ X i π
  unfold classDeficitAt
  rw [he,hr,hc]
  push_cast
  ring

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `stream_dimension` -/

section

/-! The genuine complete stream relation preserves the exact original
class deficit. Only the local checked row/circle counts are used; no
continuation-cost invariance or abstract history field is introduced. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport
open MultiWalkSource.RawCleanUnitState
variable {K N : ℕ}
variable (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (next : Fin K→ Fin K)

 theorem cleanStream_classDeficitAt
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N) :
    classDeficitAt σ κ X.length next X.raw=
      classDeficitAt σ κ (cleanStreamEquiv X).1.val.length next (cleanStreamEquiv X).1.val.raw :=
  (cleanStripSystem (r:=retainedDegree σ κ) (α:=retainedAttachment σ) (N:=N)).encodeEquiv_invariant
    (fun X=>classDeficitAt σ κ X.length next X.raw)
    (fun i π X=>unitEquiv_classDeficitAt σ κ next X.val i π) X

 theorem unitEquiv_originalGeneratedClassDeficit
    (hσ : ∀b,ProperHorizontalShape (σ b))
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    generatedClassDeficit (stemFamily σ (sourceProfile ((unitEquiv i) (π,X)).val.length)) κ
      (gramProfile ((unitEquiv i) (π,X)).val.length) next
      (originalProfileRaw σ κ ((unitEquiv i) (π,X)).val.length hσ ((unitEquiv i) (π,X)).val.raw)=
      generatedClassDeficit (stemFamily σ (sourceProfile X.length)) κ (gramProfile X.length) next
        (originalProfileRaw σ κ X.length hσ X.raw) := by
  rw [←classDeficitAt_eq_originalProfileRaw σ κ _ hσ _ next,
    ←classDeficitAt_eq_originalProfileRaw σ κ _ hσ _ next]
  exact unitEquiv_classDeficitAt σ κ next X i π

 theorem cleanStream_originalGeneratedClassDeficit
    (hσ : ∀b,ProperHorizontalShape (σ b))
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N) :
    generatedClassDeficit (stemFamily σ (sourceProfile X.length)) κ (gramProfile X.length) next
      (originalProfileRaw σ κ X.length hσ X.raw)=
      generatedClassDeficit (stemFamily σ (sourceProfile (cleanStreamEquiv X).1.val.length)) κ
        (gramProfile (cleanStreamEquiv X).1.val.length) next
        (originalProfileRaw σ κ (cleanStreamEquiv X).1.val.length hσ (cleanStreamEquiv X).1.val.raw) := by
  rw [←classDeficitAt_eq_originalProfileRaw σ κ _ hσ _ next,
    ←classDeficitAt_eq_originalProfileRaw σ κ _ hσ _ next]
  exact cleanStream_classDeficitAt σ κ next X

 theorem residualCleanStream_originalGeneratedClassDeficit
    (hσ : ∀b,ProperHorizontalShape (σ b))
    (X : {X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N //
      ResidualAdmissibleState σ κ next X}) :
    generatedClassDeficit (stemFamily σ (sourceProfile X.val.length)) κ (gramProfile X.val.length) next
      (originalProfileRaw σ κ X.val.length hσ X.val.raw)=
      generatedClassDeficit (stemFamily σ (sourceProfile (residualCleanStreamEquiv σ κ next X).1.val.length)) κ
        (gramProfile (residualCleanStreamEquiv σ κ next X).1.val.length) next
        (originalProfileRaw σ κ (residualCleanStreamEquiv σ κ next X).1.val.length hσ
          (residualCleanStreamEquiv σ κ next X).1.val.raw) := by
  exact cleanStream_originalGeneratedClassDeficit σ κ next hσ X.val

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
