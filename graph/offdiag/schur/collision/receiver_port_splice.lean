import graph.offdiag.schur.collision.normal_receiver_quartet
import graph.offdiag.schur.source.boundary_angular_pair
import graph.offdiag.schur.collision.fresh_head

/-!
# Receiver port splice

This module collects the following parts, each in its own section:

- `proper_receiver_obstruction`: The original proper horizontal source has NO same-copy source-row receiver for the whole terminal quartet. Its two outer boundaries lie on opposite sides of its first genuine join. This statement does
- `proper_head_cover`: Complete ORIGINAL-proper-source collision support, without a fresh sample restriction. Occupied numerical source rows may be DISTINCT generated row classes, just as equal coordinates may be distinct c
- `receiver_port_splice`: Exact deletion and reinsertion of the two actual receiver rows. The payload consists only of a four-port permutation and the colored pairing on the complementary ORIGINAL slots. This is not a chart to
-/

/-! ## `proper_receiver_obstruction` -/

section

/-! The original proper horizontal source has NO same-copy source-row
receiver for the whole terminal quartet. Its two outer boundaries lie on
opposite sides of its first genuine join. This statement does not apply
to an arbitrary wrapped or stem source. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {K d m : ℕ}

/-- A row of a horizontal chain with at least two factors cannot meet
both OUTER boundaries. No row-degree, nonempty-child or numeric premise
is needed for this literal first-join calculation. -/
theorem chain_source_row_boundary_separated (ts : List FramedShape)
    (h : 2 ≤ ts.length) (q : ℕ) :
    (FramedShape.chain ts).edge q 0=0 ∨ (FramedShape.chain ts).edge q 1=0 := by
  cases ts with
  | nil => simp only [List.length_nil] at h;omega
  | cons σ ts =>
      cases ts with
      | nil => simp only [List.length_cons,List.length_nil] at h;omega
      | cons ρ ts =>
          change (FramedShape.join σ (FramedShape.chain (ρ::ts))).edge q 0=0 ∨
            (FramedShape.join σ (FramedShape.chain (ρ::ts))).edge q 1=0
          by_cases hq : q<σ.squares
          · exact Or.inr (by simp [FramedShape.join,hq])
          · exact Or.inl (by simp [FramedShape.join,hq])

/-- An actual slot on an ORIGINAL source row has an actual positive
incidence of that row, with the SAME original S/C numerical labels. -/
theorem source_row_slot_coordinate_exists
    (τ : Fin K → FramedShape) (l : Fin K → ℕ) (Y : Data τ l d m)
    (i : Fin K → Fin d) (b : Fin K) (q : Fin (τ b).squares)
    (z : Slot τ l) (hz : slotRow τ l z=.inl ⟨b,q⟩) :
    ∃c : Fin ((τ b).interior+2),0 < (τ b).edge q c ∧
      coordinate τ l Y i z.1=(Terminal.rows (Y b) q,Terminal.circles (Y b) c) := by
  obtain ⟨u,hu⟩ := SchurSourcePhysical.sourceRawSlot_covers τ l (fun _=>0) b q
    ⟨geometrySlotEquiv τ l z,hz⟩
  have he : (geometrySlotEquiv τ l).symm
      (SchurSourcePhysical.sourceRawSlot τ l (fun _=>0) b q u)=z := by
    rw [hu,Equiv.symm_apply_apply]
  refine ⟨u.1,?_,?_⟩
  · have hh := u.2.isLt
    omega
  · rw [←he]
    rfl

/-- The outgoing terminal angular pair is the literal original boundary
pair, including the constant branch l=0. -/
theorem headSlot_boundary_eq
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (u : Fin 2) :
    headSlot τ l hshape b (1,u)=
      (geometrySlotEquiv τ l).symm (SchurSourcePhysical.sourceBoundarySlot τ l b u) := by
  change (geometrySlotEquiv τ l).symm
    (SchurSourcePhysical.rowEndpointSlot τ l hshape (.inr ⟨b,Fin.last (l b)⟩) 1 u)=_
  rw [←SchurSourcePhysical.sourceBoundarySlot_endpoint_chart τ l hshape]

theorem headSlot_boundary_coordinate
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (Y : Data τ l d m)
    (i : Fin K → Fin d) (b : Fin K) (u : Fin 2) :
    coordinate τ l Y i (headSlot τ l hshape b (1,u)).1=
      (Terminal.path (Y b) (Fin.last (l b)),
        Terminal.circles (Y b) (SchurSourcePhysical.sourceBoundaryCircle (τ b) u)) := by
  rw [headSlot_boundary_eq]
  rfl

/-- The P-derived receiver permutation and actual numerical preservation
force both original boundary incidences in its alleged source receiver.
This uses source C injectivity, with no row/path freshness assumption. -/
theorem headSourceReceiver_forces_boundary_incidence
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (X : SameRawLabels τ l P d m) (b : Fin K) (q : Fin (τ b).squares)
    (hR : HeadSourceReceiver τ l hshape P b q) (u : Fin 2) :
    0 < (τ b).edge q (SchurSourcePhysical.sourceBoundaryCircle (τ b) u) := by
  let ρ := receiverPortEquiv τ l hshape P b q hR
  have hm := receiverPortEquiv_mate τ l hshape P b q hR (1,u)
  change P.val (headSlot τ l hshape b (1,u))=sourceRowSlot τ l hshape b q (ρ (1,u)) at hm
  obtain ⟨c,hpos,hc⟩ := source_row_slot_coordinate_exists τ l X.data X.query b q
    (sourceRowSlot τ l hshape b q (ρ (1,u)))
    (sourceRowSlot_row τ l hshape b q (ρ (1,u)))
  have he := X.preserving (headSlot τ l hshape b (1,u))
  rw [hm,hc,headSlot_boundary_coordinate] at he
  have hcol : c=SchurSourcePhysical.sourceBoundaryCircle (τ b) u :=
    (Terminal.circles (X.data b)).injective (congrArg Prod.snd he)
  simpa only [hcol] using hpos

/-- Consequently the SAME-copy full source-row receiver is EMPTY for
the actual original proper horizontal source. Wrapped/stem sources are
not silently declared proper horizontal sources in this theorem. -/
theorem proper_head_source_receiver_false
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (X : SameRawLabels τ l P d m) (b : Fin K) (q : Fin (τ b).squares) :
    ¬HeadSourceReceiver τ l hshape P b q := by
  intro hR
  have hleft := headSourceReceiver_forces_boundary_incidence τ l hshape P X b q hR 0
  have hright := headSourceReceiver_forces_boundary_incidence τ l hshape P X b q hR 1
  change 0 < (τ b).edge q 0 at hleft
  change 0 < (τ b).edge q 1 at hright
  rcases ChildTransport.row_endpoint_nonincidence (hshape b) q with h|h
  · omega
  · omega

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical

end

/-! ## `proper_head_cover` -/

section

/-! Complete ORIGINAL-proper-source collision support, without a fresh
sample restriction. Occupied numerical source rows may be DISTINCT
generated row classes, just as equal coordinates may be distinct circle
classes. Those two cases remain explicit rather than becoming normal
receiver identifications. No fault charge or palette independence occurs. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {K d m : ℕ}

/-- Actual R2 source-row identification determines the entered mate and
then the full receiver by the checked four-port theorem. -/
theorem normal_identified_source_row_receiver
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (X : SameRawLabels τ l P d m) (b : Fin K) (e u : Fin 2)
    (q : Fin (τ b).squares)
    (hsurv : ¬Wick.CopyIsolated (headMark τ l) P (some b))
    (hn : headSlot τ l hshape b (e,u)∉largePairSlots
      (rawMatching τ l P) (angularMatching τ l hshape))
    (hident : Quotient.mk (rowSetoid τ l P) (.inl ⟨b,q⟩)=
      Quotient.mk (rowSetoid τ l P) (.inr ⟨b,Fin.last (l b)⟩))
    (hrow : Nat.card {r : Row τ l //Quotient.mk (rowSetoid τ l P) r=
      Quotient.mk (rowSetoid τ l P) (.inr ⟨b,Fin.last (l b)⟩)}=2) :
    HeadSourceReceiver τ l hshape P b q := by
  let R := rowSetoid τ l P
  let V := {r : Row τ l //Quotient.mk R r=Quotient.mk R (.inr ⟨b,Fin.last (l b)⟩)}
  let v0 : V := ⟨.inr ⟨b,Fin.last (l b)⟩,rfl⟩
  let v1 : V := ⟨.inl ⟨b,q⟩,hident⟩
  have hv1 : v1 ≠ v0 := by intro h;cases congrArg Subtype.val h
  have hm : Quotient.mk R (slotRow τ l (P.val (headSlot τ l hshape b (e,u))))=
      Quotient.mk R (.inr ⟨b,Fin.last (l b)⟩) := by
    have hh := Quotient.sound (rowSetoid_mate τ l P (headSlot τ l hshape b (e,u)))
    rw [headSlot_row] at hh
    exact hh
  let v2 : V := ⟨slotRow τ l (P.val (headSlot τ l hshape b (e,u))),hm⟩
  have hv2 : v2 ≠ v0 := fun h => normal_numeric_head_all_mates_ne_terminal_row
    τ l hshape P X b e u hsurv hn (e,u) (congrArg Subtype.val h)
  obtain ⟨v,hv,hu⟩ := (Nat.card_eq_two_iff' v0).mp hrow
  have hentry : slotRow τ l (P.val (headSlot τ l hshape b (e,u)))=.inl ⟨b,q⟩ :=
    congrArg Subtype.val ((hu v2 hv2).trans (hu v1 hv1).symm)
  exact normal_head_receiver_of_entered_source_row τ l hshape P X b e u q
    hsurv hn hentry hrow

/-- Hence an occupied numerical sample is never an identified source
row on this normal original-proper-source marked survivor. -/
theorem proper_normal_source_row_classes_ne
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (X : SameRawLabels τ l P d m) (b : Fin K) (e u : Fin 2)
    (q : Fin (τ b).squares)
    (hsurv : ¬Wick.CopyIsolated (headMark τ l) P (some b))
    (hn : headSlot τ l hshape b (e,u)∉largePairSlots
      (rawMatching τ l P) (angularMatching τ l hshape))
    (hrow : Nat.card {r : Row τ l //Quotient.mk (rowSetoid τ l P) r=
      Quotient.mk (rowSetoid τ l P) (.inr ⟨b,Fin.last (l b)⟩)}=2) :
    Quotient.mk (rowSetoid τ l P) (.inl ⟨b,q⟩) ≠ 
      Quotient.mk (rowSetoid τ l P) (.inr ⟨b,Fin.last (l b)⟩) := by
  intro hi
  exact proper_head_source_receiver_false τ l hshape P X b q
    (normal_identified_source_row_receiver τ l hshape P X b e u q hsurv hn hi hrow)

namespace ProperHead

noncomputable def headRowClassCard (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing τ l) (b : Fin K) : ℕ :=
  Nat.card {r : Row τ l //Quotient.mk (rowSetoid τ l P) r=
    Quotient.mk (rowSetoid τ l P) (.inr ⟨b,Fin.last (l b)⟩)}

/-- Only literal raw faults are collected: the previously computed head
PT/circle fault OR failure of the actual head-row R2 class. -/
def FullHeadFault (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) (b : Fin K) : Prop :=
  FreshHead.HeadFault τ l hshape P b ∨ headRowClassCard τ l P b ≠ 2

/-- This equality is numerical, with a separately proved INEQUALITY of
the two actual generated row classes. It does not identify those classes. -/
def DistinctSourceRowCollision (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing τ l) (b : Fin K) (X : GeneratedLabels τ l P d m) : Prop :=
  ∃q : Fin (τ b).squares,
    Quotient.mk (rowSetoid τ l P) (.inr ⟨b,Fin.last (l b)⟩) ≠ 
      Quotient.mk (rowSetoid τ l P) (.inl ⟨b,q⟩) ∧
    Terminal.path (X.data b) (Fin.last (l b))=Terminal.rows (X.data b) q

/-- The former identified C2 branch would force the forbidden complete
source-row receiver when the head row is R2. No fresh-sample premise is
needed; numerical coincidences in DISTINCT classes remain admitted. -/
theorem normal_coordinate_collision_distinct
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (X : GeneratedLabels τ l P d m) (b : Fin K) (u : Fin 2)
    (t : Fin ((τ b).interior+2))
    (hsurv : FreshHead.SurvivingHead τ l P b)
    (hn : headSlot τ l hshape b (0,u)∉largePairSlots
      (rawMatching τ l P) (angularMatching τ l hshape))
    (hcircle : FreshHead.incomingCircleClassCard τ l hshape P b u=2)
    (hrow : headRowClassCard τ l P b=2)
    (hc : FreshHead.incomingColumn τ l hshape P X b u=Terminal.circles (X.data b) t) :
    DistinctHeadSourceCollision τ l P hshape b X := by
  by_cases hi : Quotient.mk (circleSetoid τ l P) (.inl ⟨b,t⟩)=
      Quotient.mk (circleSetoid τ l P) (headCircle τ l hshape b u)
  · obtain ⟨q,hq⟩ := normal_identified_source_head_receiver τ l hshape P X.toNumeric b u t
      hsurv hn hi hcircle hrow
    exact False.elim (proper_head_source_receiver_false τ l hshape P X.toNumeric b q hq)
  · exact ⟨u,t,(fun h=>hi h.symm),hc⟩

/-- Full original collision OR, including occupied samples. All fields
belong to ONE actual numerical palette and ONE original H1 pairing.
This theorem neither bounds the raw fault set nor multiplies palette gains. -/
theorem proper_head_collision_cover
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (X : GeneratedLabels τ l P d m) (b : Fin K)
    (hsurv : FreshHead.SurvivingHead τ l P b)
    (hgate : FreshHead.LiteralCollisionGate τ l hshape P X b) :
    FullHeadFault τ l hshape P b ∨
      DistinctSourceRowCollision τ l P b X ∨ DistinctHeadSourceCollision τ l P hshape b X := by
  by_cases hf : FullHeadFault τ l hshape P b
  · exact Or.inl hf
  · have hhead : ¬FreshHead.HeadFault τ l hshape P b := fun h=>hf (Or.inl h)
    have hr : headRowClassCard τ l P b=2 := by
      by_contra h
      exact hf (Or.inr h)
    have hn (u : Fin 2) : headSlot τ l hshape b (0,u)∉largePairSlots
        (rawMatching τ l P) (angularMatching τ l hshape) :=
      fun h=>hhead ⟨u,Or.inl h⟩
    have hc (u : Fin 2) : FreshHead.incomingCircleClassCard τ l hshape P b u=2 := by
      by_contra h
      exact hhead ⟨u,Or.inr h⟩
    apply Or.inr
    unfold FreshHead.LiteralCollisionGate collisionGate at hgate
    rcases hgate with ha|hq|hright
    · obtain ⟨q,hq⟩ := ha
      have he := proper_normal_source_row_classes_ne τ l hshape P X.toNumeric b 0 0 q
        hsurv (hn 0) hr
      exact Or.inl ⟨q,Ne.symm he,hq.symm⟩
    · obtain ⟨t,ht⟩ := hq
      exact Or.inr (normal_coordinate_collision_distinct τ l hshape P X b 0 t
        hsurv (hn 0) (hc 0) hr ht.symm)
    · obtain ⟨t,ht⟩ := hright
      exact Or.inr (normal_coordinate_collision_distinct τ l hshape P X b 1 t
        hsurv (hn 1) (hc 1) hr ht.symm)

/-- The actual released87 Some-head survivor transports to this cover
with its LITERAL constant/divX branch length. No common cutoff or new
occupied-row tag is supplied in place of the original numerical labels. -/
theorem proper_terminal_family_head_cover
    (τ : Fin K → FramedShape) (p : Fin K → Polynomial ℝ)
    (y : Terminal.FamilyIndex τ p d m)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing τ (fun b=>Terminal.length (p b) (y b).1))
    (X : GeneratedLabels τ (fun b=>Terminal.length (p b) (y b).1) P d m) (b : Fin K)
    (hsurv : ¬Wick.CopyIsolated (fun z : Terminal.FamilySlot y=>Terminal.familyMark y z.1) P (some b))
    (hgate : FreshHead.LiteralCollisionGate τ (fun b=>Terminal.length (p b) (y b).1) hshape P X b) :
    FullHeadFault τ (fun b=>Terminal.length (p b) (y b).1) hshape P b ∨
      DistinctSourceRowCollision τ (fun b=>Terminal.length (p b) (y b).1) P b X ∨
      DistinctHeadSourceCollision τ (fun b=>Terminal.length (p b) (y b).1) P hshape b X := by
  apply proper_head_collision_cover τ (fun b=>Terminal.length (p b) (y b).1) hshape P X b
  · intro hi
    exact hsurv ((terminal_family_head_isolated_iff τ p y P b).mp hi)
  · exact hgate

end ProperHead
end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical

end

/-! ## `receiver_port_splice` -/

section

/-! Exact deletion and reinsertion of the two actual receiver rows.
The payload consists only of a four-port permutation and the colored
pairing on the complementary ORIGINAL slots. This is not a chart to two
free Gram paths and makes no dense-feedback or coefficient-cap claim. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {K d m : ℕ}

abbrev ReceiverRetainedSlots (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (b : Fin K) (q : Fin (τ b).squares) :=
  {z : Slot τ l //slotRow τ l z ≠ .inr ⟨b,Fin.last (l b)⟩ ∧ slotRow τ l z ≠ .inl ⟨b,q⟩}

abbrev ReceiverRetainedPairing (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (b : Fin K) (q : Fin (τ b).squares) :=
  Wick.Pairing (fun z : ReceiverRetainedSlots τ l b q => z.val.1)

private theorem receiver89_row_eq_of_factor_eq
    (τ : Fin K → FramedShape) (l : Fin K → ℕ) (z w : Slot τ l) (h : z.1=w.1) :
    slotRow τ l z=slotRow τ l w := by
  rcases z with ⟨f,u⟩
  rcases w with ⟨g,v⟩
  cases h
  rcases f with ⟨b,u|f⟩ <;> rfl

private theorem receiver89_source_head_color_ne
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K)
    (q : Fin (τ b).squares) (u v : ReceiverPort) :
    (sourceRowSlot τ l hshape b q u).1 ≠ (headSlot τ l hshape b v).1 := by
  intro h
  have hr := receiver89_row_eq_of_factor_eq τ l _ _ h
  rw [sourceRowSlot_row,headSlot_row] at hr
  cases hr

/-- The complementary domain is proved closed from the actual forward
and reverse receiver mates. It is not a reader hypothesis. -/
theorem headSourceReceiver_retained_mate
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (b : Fin K) (q : Fin (τ b).squares) (hR : HeadSourceReceiver τ l hshape P b q)
    (z : ReceiverRetainedSlots τ l b q) :
    slotRow τ l (P.val z.val) ≠ .inr ⟨b,Fin.last (l b)⟩ ∧
      slotRow τ l (P.val z.val) ≠ .inl ⟨b,q⟩ := by
  constructor
  · intro hr
    obtain ⟨u,hu⟩ := headSlot_covers τ l hshape b (P.val z.val) hr
    have hb : P.val (headSlot τ l hshape b u)=z.val := by rw [hu,P.property.1]
    exact z.property.2 ((congrArg (slotRow τ l) hb).symm.trans (hR u))
  · intro hr
    obtain ⟨v,hv⟩ := sourceRowSlot_covers τ l hshape b q (P.val z.val) hr
    have hb : P.val (sourceRowSlot τ l hshape b q v)=z.val := by rw [hv,P.property.1]
    have hh := receiverPortEquiv_reverse_mate τ l hshape P b q hR v
    exact z.property.1 ((congrArg (slotRow τ l) hb).symm.trans
      ((congrArg (slotRow τ l) hh).trans (headSlot_row τ l hshape b _)))

noncomputable def receiverRetainedPairing
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (b : Fin K) (q : Fin (τ b).squares) (hR : HeadSourceReceiver τ l hshape P b q) :
    ReceiverRetainedPairing τ l b q := by
  let e : Equiv.Perm (ReceiverRetainedSlots τ l b q) := {
    toFun := fun z => ⟨P.val z.val,headSourceReceiver_retained_mate τ l hshape P b q hR z⟩
    invFun := fun z => ⟨P.val z.val,headSourceReceiver_retained_mate τ l hshape P b q hR z⟩
    left_inv := fun z => Subtype.ext (P.property.1 z.val)
    right_inv := fun z => Subtype.ext (P.property.1 z.val) }
  exact ⟨e,(fun z => Subtype.ext (P.property.1 z.val)),fun z => P.property.2 z.val⟩

theorem receiverRetainedPairing_apply
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (b : Fin K) (q : Fin (τ b).squares) (hR : HeadSourceReceiver τ l hshape P b q)
    (z : ReceiverRetainedSlots τ l b q) :
    ((receiverRetainedPairing τ l hshape P b q hR).val z).val=P.val z.val := rfl

noncomputable def receiverPortSpliceMap
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (q : Fin (τ b).squares)
    (ρ : Equiv.Perm ReceiverPort) (R : ReceiverRetainedPairing τ l b q) (z : Slot τ l) : Slot τ l :=
  if hh : slotRow τ l z=.inr ⟨b,Fin.last (l b)⟩ then
    sourceRowSlot τ l hshape b q (ρ ((rowSlotsEquiv τ l hshape _).symm ⟨z,hh⟩))
  else if hs : slotRow τ l z=.inl ⟨b,q⟩ then
    headSlot τ l hshape b (ρ.symm ((rowSlotsEquiv τ l hshape _).symm ⟨z,hs⟩))
  else (R.val ⟨z,hh,hs⟩).val

theorem receiverPortSpliceMap_head
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (q : Fin (τ b).squares)
    (ρ : Equiv.Perm ReceiverPort) (R : ReceiverRetainedPairing τ l b q) (u : ReceiverPort) :
    receiverPortSpliceMap τ l hshape b q ρ R (headSlot τ l hshape b u)=
      sourceRowSlot τ l hshape b q (ρ u) := by
  unfold receiverPortSpliceMap
  rw [dite_eq_left (headSlot_row τ l hshape b u)]
  change sourceRowSlot τ l hshape b q
    (ρ ((rowSlotsEquiv τ l hshape _).symm (rowSlotsEquiv τ l hshape _ u)))=_
  rw [Equiv.symm_apply_apply]

theorem receiverPortSpliceMap_source
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (q : Fin (τ b).squares)
    (ρ : Equiv.Perm ReceiverPort) (R : ReceiverRetainedPairing τ l b q) (v : ReceiverPort) :
    receiverPortSpliceMap τ l hshape b q ρ R (sourceRowSlot τ l hshape b q v)=
      headSlot τ l hshape b (ρ.symm v) := by
  have hn : slotRow τ l (sourceRowSlot τ l hshape b q v) ≠ .inr ⟨b,Fin.last (l b)⟩ := by
    rw [sourceRowSlot_row]
    intro h
    cases h
  unfold receiverPortSpliceMap
  rw [dite_eq_right hn,dite_eq_left (sourceRowSlot_row τ l hshape b q v)]
  change headSlot τ l hshape b
    (ρ.symm ((rowSlotsEquiv τ l hshape _).symm (rowSlotsEquiv τ l hshape _ v)))=_
  rw [Equiv.symm_apply_apply]

theorem receiverPortSpliceMap_retained
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (q : Fin (τ b).squares)
    (ρ : Equiv.Perm ReceiverPort) (R : ReceiverRetainedPairing τ l b q)
    (z : ReceiverRetainedSlots τ l b q) :
    receiverPortSpliceMap τ l hshape b q ρ R z.val=(R.val z).val := by
  unfold receiverPortSpliceMap
  rw [dite_eq_right z.property.1,dite_eq_right z.property.2]

/-- Reinsertion is itself a legal pairing of the ORIGINAL factor colors.
Only the two named physical rows are touched. -/
noncomputable def receiverPortSplice
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (q : Fin (τ b).squares)
    (ρ : Equiv.Perm ReceiverPort) (R : ReceiverRetainedPairing τ l b q) : RawPairing τ l := by
  let f := receiverPortSpliceMap τ l hshape b q ρ R
  have hi : ∀z,f (f z)=z := by
    intro z
    by_cases hh : slotRow τ l z=.inr ⟨b,Fin.last (l b)⟩
    · obtain ⟨u,rfl⟩ := headSlot_covers τ l hshape b z hh
      change receiverPortSpliceMap τ l hshape b q ρ R
        (receiverPortSpliceMap τ l hshape b q ρ R (headSlot τ l hshape b u))=_
      rw [receiverPortSpliceMap_head,receiverPortSpliceMap_source,Equiv.symm_apply_apply]
    · by_cases hs : slotRow τ l z=.inl ⟨b,q⟩
      · obtain ⟨v,rfl⟩ := sourceRowSlot_covers τ l hshape b q z hs
        change receiverPortSpliceMap τ l hshape b q ρ R
          (receiverPortSpliceMap τ l hshape b q ρ R (sourceRowSlot τ l hshape b q v))=_
        rw [receiverPortSpliceMap_source,receiverPortSpliceMap_head,Equiv.apply_symm_apply]
      · let w : ReceiverRetainedSlots τ l b q := ⟨z,hh,hs⟩
        change receiverPortSpliceMap τ l hshape b q ρ R
          (receiverPortSpliceMap τ l hshape b q ρ R w.val)=w.val
        rw [receiverPortSpliceMap_retained,receiverPortSpliceMap_retained]
        exact congrArg Subtype.val (R.property.1 w)
  have hc : ∀z,(f z).1 ≠ z.1 := by
    intro z
    by_cases hh : slotRow τ l z=.inr ⟨b,Fin.last (l b)⟩
    · obtain ⟨u,rfl⟩ := headSlot_covers τ l hshape b z hh
      change (receiverPortSpliceMap τ l hshape b q ρ R (headSlot τ l hshape b u)).1 ≠ _
      rw [receiverPortSpliceMap_head]
      exact receiver89_source_head_color_ne τ l hshape b q (ρ u) u
    · by_cases hs : slotRow τ l z=.inl ⟨b,q⟩
      · obtain ⟨v,rfl⟩ := sourceRowSlot_covers τ l hshape b q z hs
        change (receiverPortSpliceMap τ l hshape b q ρ R (sourceRowSlot τ l hshape b q v)).1 ≠ _
        rw [receiverPortSpliceMap_source]
        exact (receiver89_source_head_color_ne τ l hshape b q v (ρ.symm v)).symm
      · let w : ReceiverRetainedSlots τ l b q := ⟨z,hh,hs⟩
        change (receiverPortSpliceMap τ l hshape b q ρ R w.val).1 ≠ w.val.1
        rw [receiverPortSpliceMap_retained]
        exact R.property.2 w
  exact ⟨⟨f,f,hi,hi⟩,hi,hc⟩

theorem receiverPortSplice_head_receiver
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (q : Fin (τ b).squares)
    (ρ : Equiv.Perm ReceiverPort) (R : ReceiverRetainedPairing τ l b q) :
    HeadSourceReceiver τ l hshape (receiverPortSplice τ l hshape b q ρ R) b q := by
  intro u
  change slotRow τ l (receiverPortSpliceMap τ l hshape b q ρ R (headSlot τ l hshape b u))=_
  rw [receiverPortSpliceMap_head,sourceRowSlot_row]

/-- The computed permutation and complementary pairing reconstruct
EVERY original mate, including all remaining cross-copy coincidences. -/
theorem receiverPortSplice_actual
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (b : Fin K) (q : Fin (τ b).squares) (hR : HeadSourceReceiver τ l hshape P b q) :
    receiverPortSplice τ l hshape b q (receiverPortEquiv τ l hshape P b q hR)
      (receiverRetainedPairing τ l hshape P b q hR)=P := by
  apply Wick.Pairing.ext
  intro z
  by_cases hh : slotRow τ l z=.inr ⟨b,Fin.last (l b)⟩
  · obtain ⟨u,rfl⟩ := headSlot_covers τ l hshape b z hh
    change receiverPortSpliceMap τ l hshape b q _ _ (headSlot τ l hshape b u)=_
    rw [receiverPortSpliceMap_head]
    exact (receiverPortEquiv_mate τ l hshape P b q hR u).symm
  · by_cases hs : slotRow τ l z=.inl ⟨b,q⟩
    · obtain ⟨v,rfl⟩ := sourceRowSlot_covers τ l hshape b q z hs
      change receiverPortSpliceMap τ l hshape b q _ _ (sourceRowSlot τ l hshape b q v)=_
      rw [receiverPortSpliceMap_source]
      exact (receiverPortEquiv_reverse_mate τ l hshape P b q hR v).symm
    · let w : ReceiverRetainedSlots τ l b q := ⟨z,hh,hs⟩
      change receiverPortSpliceMap τ l hshape b q _ _ w.val=_
      rw [receiverPortSpliceMap_retained,receiverRetainedPairing_apply]

theorem receiverPortEquiv_splice
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (q : Fin (τ b).squares)
    (ρ : Equiv.Perm ReceiverPort) (R : ReceiverRetainedPairing τ l b q) :
    receiverPortEquiv τ l hshape (receiverPortSplice τ l hshape b q ρ R) b q
      (receiverPortSplice_head_receiver τ l hshape b q ρ R)=ρ := by
  apply Equiv.ext
  intro u
  apply sourceRowSlot_injective τ l hshape b q
  have he := receiverPortEquiv_mate τ l hshape (receiverPortSplice τ l hshape b q ρ R)
    b q (receiverPortSplice_head_receiver τ l hshape b q ρ R) u
  change receiverPortSpliceMap τ l hshape b q ρ R (headSlot τ l hshape b u)=_ at he
  rw [receiverPortSpliceMap_head] at he
  exact he.symm

theorem receiverRetainedPairing_splice
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (q : Fin (τ b).squares)
    (ρ : Equiv.Perm ReceiverPort) (R : ReceiverRetainedPairing τ l b q) :
    receiverRetainedPairing τ l hshape (receiverPortSplice τ l hshape b q ρ R) b q
      (receiverPortSplice_head_receiver τ l hshape b q ρ R)=R := by
  apply Wick.Pairing.ext
  intro z
  apply Subtype.ext
  rw [receiverRetainedPairing_apply]
  exact receiverPortSpliceMap_retained τ l hshape b q ρ R z

/-- An exact two-row splice/cut equivalence, with fixed receiver address
already determined by the original raw word. No path-position tag occurs. -/
noncomputable def receiverPortSpliceEquiv
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (q : Fin (τ b).squares) :
    {P : RawPairing τ l //HeadSourceReceiver τ l hshape P b q} ≃
      Equiv.Perm ReceiverPort × ReceiverRetainedPairing τ l b q where
  toFun P := (receiverPortEquiv τ l hshape P.val b q P.property,
    receiverRetainedPairing τ l hshape P.val b q P.property)
  invFun C := ⟨receiverPortSplice τ l hshape b q C.1 C.2,
    receiverPortSplice_head_receiver τ l hshape b q C.1 C.2⟩
  left_inv P := Subtype.ext (receiverPortSplice_actual τ l hshape P.val b q P.property)
  right_inv C := Prod.ext (receiverPortEquiv_splice τ l hshape b q C.1 C.2)
    (receiverRetainedPairing_splice τ l hshape b q C.1 C.2)

/-- The SAME numerical coordinate map is preserved exactly when the
four reinserted pairs and retained original mates preserve it. No fresh
sample or coordinate labels, or inequalities between pieces, are added. -/
theorem receiverPortSplice_preserving_iff
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (q : Fin (τ b).squares)
    (ρ : Equiv.Perm ReceiverPort) (R : ReceiverRetainedPairing τ l b q)
    (Y : Data τ l d m) (i : Fin K → Fin d) :
    (∀z : Slot τ l,coordinate τ l Y i ((receiverPortSplice τ l hshape b q ρ R).val z).1=
      coordinate τ l Y i z.1)  ↔ 
    (∀u : ReceiverPort,coordinate τ l Y i (sourceRowSlot τ l hshape b q (ρ u)).1=
      coordinate τ l Y i (headSlot τ l hshape b u).1) ∧
    (∀z : ReceiverRetainedSlots τ l b q,coordinate τ l Y i (R.val z).val.1=
      coordinate τ l Y i z.val.1) := by
  constructor
  · intro h
    constructor
    · intro u
      have hh := h (headSlot τ l hshape b u)
      change coordinate τ l Y i
        (receiverPortSpliceMap τ l hshape b q ρ R (headSlot τ l hshape b u)).1=_ at hh
      rwa [receiverPortSpliceMap_head] at hh
    · intro z
      have hh := h z.val
      change coordinate τ l Y i (receiverPortSpliceMap τ l hshape b q ρ R z.val).1=_ at hh
      rwa [receiverPortSpliceMap_retained] at hh
  · rintro ⟨hhead,hret⟩ z
    by_cases hh : slotRow τ l z=.inr ⟨b,Fin.last (l b)⟩
    · obtain ⟨u,rfl⟩ := headSlot_covers τ l hshape b z hh
      change coordinate τ l Y i
        (receiverPortSpliceMap τ l hshape b q ρ R (headSlot τ l hshape b u)).1=_
      rw [receiverPortSpliceMap_head]
      exact hhead u
    · by_cases hs : slotRow τ l z=.inl ⟨b,q⟩
      · obtain ⟨v,rfl⟩ := sourceRowSlot_covers τ l hshape b q z hs
        change coordinate τ l Y i
          (receiverPortSpliceMap τ l hshape b q ρ R (sourceRowSlot τ l hshape b q v)).1=_
        rw [receiverPortSpliceMap_source]
        have he := hhead (ρ.symm v)
        rw [Equiv.apply_symm_apply] at he
        exact he.symm
      · let w : ReceiverRetainedSlots τ l b q := ⟨z,hh,hs⟩
        change coordinate τ l Y i (receiverPortSpliceMap τ l hshape b q ρ R w.val).1=_
        rw [receiverPortSpliceMap_retained]
        exact hret w

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical

end
