import graph.offdiag.schur.collision.trace_fault_geometry
import graph.offdiag.schur.collision.receiver_port_splice
import graph.offdiag.schur.mixed.singleton_circle
import graph.offdiag.schur.free.singleton_loop_mates

/-!
# Trace singleton

This module collects the following parts, each in its own section:

- `trace_singleton_source`: Singleton geometry on the ORIGINAL H1 trace colors. A singleton physical circle closes its actual two-slot fiber. Source interior return is impossible; a boundary return is retained and pays a genuine
- `trace_singleton_gram_resource`: Genuine Gram-loop exceptions and cyclic output exceptions are kept. The actual singleton-class encoder uses one LARGE-PT slot, one actual loop-circle address, or one actual cyclic-output singleton add
-/

/-! ## `trace_singleton_source` -/

section

/-! Singleton geometry on the ORIGINAL H1 trace colors. A singleton
physical circle closes its actual two-slot fiber. Source interior return
is impossible; a boundary return is retained and pays a genuine PT slot.
No global numerical pairing is transported to an H2 source. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.SingletonGeometry
open InitialWrapHermite InitialRootedWick HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {K d m : ℕ}

def CircleSingleton (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing τ l) (c : Circle τ l) : Prop :=
  ∀a : Circle τ l,(circleSetoid τ l P).r a c → a=c

theorem circleSingleton_iff_support_card_one
    (τ : Fin K → FramedShape) (l : Fin K → ℕ) (P : RawPairing τ l) (c : Circle τ l) :
    CircleSingleton τ l P c  ↔  (quotientPhysicalSupport (circleSetoid τ l P) (Quotient.mk _ c)).card=1 :=
  (quotientPhysicalSupport_card_one_iff (circleSetoid τ l P) c).symm

theorem singleton_mate_circle_eq (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing τ l) (c : Circle τ l) (hc : CircleSingleton τ l P c)
    (z : Slot τ l) (hz : slotCircle τ l z=c) : slotCircle τ l (P.val z)=c := by
  apply hc
  simpa only [hz] using circleSetoid_mate τ l P z

/-- The SAME pairing equals the actual physical-circle matching on
this two-slot fiber. Numerical equality of DISTINCT circles is irrelevant. -/
theorem singleton_mate_eq_actualQ (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (c : Circle τ l) (hc : CircleSingleton τ l P c) (z : Slot τ l) (hz : slotCircle τ l z=c) :
    P.val z=(circleMatching τ l hshape).val z := by
  have hp := singleton_mate_circle_eq τ l P c hc z hz
  have hf := circleMate_spec τ l hshape z
  rcases hf.2.2 (P.val z) (hp.trans hz.symm) with hself|hother
  · exact False.elim (P.property.2 z (congrArg Sigma.fst hself))
  · exact hother

def sourceSlot (τ : Fin K → FramedShape) (l : Fin K → ℕ) (b : Fin K)
    (q : Fin (τ b).squares) (a : VerticalRootPairGramWick.SourceRowSlots (τ b) q) : Slot τ l :=
  (geometrySlotEquiv τ l).symm (SchurSourcePhysical.sourceRawSlot τ l (fun _=>0) b q a)
def boundarySlot (τ : Fin K → FramedShape) (l : Fin K → ℕ) (b : Fin K) (u : Fin 2) : Slot τ l :=
  (geometrySlotEquiv τ l).symm (SchurSourcePhysical.sourceBoundarySlot τ l b u)

theorem sourceSlot_row (τ : Fin K → FramedShape) (l : Fin K → ℕ) (b : Fin K)
    (q : Fin (τ b).squares) (a : VerticalRootPairGramWick.SourceRowSlots (τ b) q) :
    slotRow τ l (sourceSlot τ l b q a)=.inl ⟨b,q⟩ := rfl

theorem sourceSlot_circle (τ : Fin K → FramedShape) (l : Fin K → ℕ) (b : Fin K)
    (q : Fin (τ b).squares) (a : VerticalRootPairGramWick.SourceRowSlots (τ b) q) :
    slotCircle τ l (sourceSlot τ l b q a)=.inl ⟨b,a.1⟩ := rfl

theorem sourceSlot_coordinate (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (Y : Data τ l d m) (i : Fin K → Fin d) (b : Fin K)
    (q : Fin (τ b).squares) (a : VerticalRootPairGramWick.SourceRowSlots (τ b) q) :
    coordinate τ l Y i (sourceSlot τ l b q a).1=(Terminal.rows (Y b) q,Terminal.circles (Y b) a.1) := rfl

theorem boundarySlot_eq_head (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (u : Fin 2) :
    boundarySlot τ l b u=headSlot τ l hshape b (1,u) := (headSlot_boundary_eq τ l hshape b u).symm

theorem angular_boundarySlot (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (u : Fin 2) :
    (angularMatching τ l hshape).val (boundarySlot τ l b u)=boundarySlot τ l b u.rev := by
  rw [boundarySlot_eq_head τ l hshape,angularMatching_headSlot,←boundarySlot_eq_head τ l hshape]

theorem boundarySlot_coordinate (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (Y : Data τ l d m) (i : Fin K → Fin d) (b : Fin K) (u : Fin 2) :
    coordinate τ l Y i (boundarySlot τ l b u).1=
      (Terminal.path (Y b) (Fin.last (l b)),Terminal.circles (Y b) (SchurSourcePhysical.sourceBoundaryCircle (τ b) u)) := rfl

theorem sourceCircleSlotEquiv_source (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (b : Fin K) (c : Fin ((τ b).interior+2)) (v : SourceCircleSlots (τ b) c) :
    (sourceCircleSlotEquiv τ l b c (.inl v)).val=sourceSlot τ l b v.1 ⟨c,v.2⟩ := rfl

theorem sourceCircleSlotEquiv_boundary (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (b : Fin K) (c : Fin ((τ b).interior+2))
    (u : {u : Fin 2 //SchurSourcePhysical.sourceBoundaryCircle (τ b) u=c}) :
    (sourceCircleSlotEquiv τ l b c (.inr u)).val=boundarySlot τ l b u.val := rfl

/-- An internal source-to-boundary return commuting with T would put
both original boundary columns on one proper-chain row. The actual C
embedding, not a coordinate-identification assumption, proves this. -/
theorem source_boundary_return_largePT
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) (X : SameRawLabels τ l P d m)
    (b : Fin K) (q : Fin (τ b).squares) (a : VerticalRootPairGramWick.SourceRowSlots (τ b) q)
    (u : Fin 2) (hc : a.1=SchurSourcePhysical.sourceBoundaryCircle (τ b) u)
    (hm : P.val (sourceSlot τ l b q a)=boundarySlot τ l b u) :
    sourceSlot τ l b q a∈largePairSlots (rawMatching τ l P) (angularMatching τ l hshape) := by
  by_contra hn
  have hcomm := pairMatchings_commute_of_not_mem_largePairSlots
    (rawMatching τ l P) (angularMatching τ l hshape) (X.no_common_mate hshape)
    (sourceSlot τ l b q a) hn
  change P.val ((angularMatching τ l hshape).val (sourceSlot τ l b q a))=
    (angularMatching τ l hshape).val (P.val (sourceSlot τ l b q a)) at hcomm
  rw [hm,angular_boundarySlot] at hcomm
  have hr : slotRow τ l ((angularMatching τ l hshape).val (sourceSlot τ l b q a))=.inl ⟨b,q⟩ := by
    rw [angularMatching_row,sourceSlot_row]
  obtain ⟨c,hpos,hcoord⟩ := source_row_slot_coordinate_exists τ l X.data X.query b q _ hr
  have he := X.preserving ((angularMatching τ l hshape).val (sourceSlot τ l b q a))
  rw [hcomm,boundarySlot_coordinate,hcoord] at he
  have hcol : SchurSourcePhysical.sourceBoundaryCircle (τ b) u.rev=c :=
    (Terminal.circles (X.data b)).injective (congrArg Prod.snd he)
  have hp : 0 < (τ b).edge q (SchurSourcePhysical.sourceBoundaryCircle (τ b) u) := by
    have hh := Nat.zero_lt_of_lt a.2.isLt
    simpa only [hc] using hh
  have hp' : 0 < (τ b).edge q (SchurSourcePhysical.sourceBoundaryCircle (τ b) u.rev) := by
    simpa only [hcol] using hpos
  have hboth : 0 < (τ b).edge q 0 ∧ 0 < (τ b).edge q 1 := by
    fin_cases u
    · exact ⟨hp,hp'⟩
    · exact ⟨hp',hp⟩
  rcases ChildTransport.row_endpoint_nonincidence (hshape b) q with hzero|hone <;> omega

/-- The actual complete two-slot fiber gives either the forbidden
same-source-color mate or a genuine outer boundary receiver. -/
theorem singleton_source_circle_boundary_witness
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) (X : SameRawLabels τ l P d m)
    (b : Fin K) (c : Fin ((τ b).interior+2)) (hc : CircleSingleton τ l P (.inl ⟨b,c⟩)) :
    ∃(q : Fin (τ b).squares)(a : VerticalRootPairGramWick.SourceRowSlots (τ b) q)(u : Fin 2),
      a.1=c ∧ SchurSourcePhysical.sourceBoundaryCircle (τ b) u=c ∧
      P.val (sourceSlot τ l b q a)=boundarySlot τ l b u ∧
      sourceSlot τ l b q a∈largePairSlots (rawMatching τ l P) (angularMatching τ l hshape) := by
  have hcard : 0 < Fintype.card (SourceCircleSlots (τ b) c) := by
    rw [sourceCircleSlots_card_column,horizontal_source_regularColumns (hshape b),ite_eq_left c.isLt]
    split_ifs <;> omega
  obtain ⟨⟨q,t⟩⟩ := Fintype.card_pos_iff.mp hcard
  let a : VerticalRootPairGramWick.SourceRowSlots (τ b) q := ⟨c,t⟩
  let z := sourceSlot τ l b q a
  have hp : slotCircle τ l (P.val z)=.inl ⟨b,c⟩ :=
    singleton_mate_circle_eq τ l P _ hc z rfl
  obtain ⟨v,hv0⟩ := (sourceCircleSlotEquiv τ l b c).surjective ⟨P.val z,hp⟩
  have hv : (sourceCircleSlotEquiv τ l b c v).val=P.val z :=
    congrArg (fun w : {w : Slot τ l //slotCircle τ l w=.inl ⟨b,c⟩}=>w.val) hv0
  cases v with
  | inl v =>
      rw [sourceCircleSlotEquiv_source] at hv
      have hrow := congrArg Prod.fst (X.preserving z)
      rw [←hv,sourceSlot_coordinate,sourceSlot_coordinate] at hrow
      have hq : v.1=q := (Terminal.rows (X.data b)).injective hrow
      have hf : (P.val z).1=z.1 := by
        rw [←hv]
        change (⟨b,.inr (.inl (.inl (v.1,c)))⟩ : Factor τ l)=⟨b,.inr (.inl (.inl (q,c)))⟩
        exact congrArg (fun r : Fin (τ b).squares=>(⟨b,.inr (.inl (.inl (r,c)))⟩ : Factor τ l)) hq
      exact False.elim (P.property.2 z hf)
  | inr u =>
      rw [sourceCircleSlotEquiv_boundary] at hv
      have hm : P.val (sourceSlot τ l b q a)=boundarySlot τ l b u.val := hv.symm
      exact ⟨q,a,u.val,rfl,u.property,hm,
        source_boundary_return_largePT τ l hshape P X b q a u.val u.property.symm hm⟩

theorem singleton_source_circle_has_largePT
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) (X : SameRawLabels τ l P d m)
    (b : Fin K) (c : Fin ((τ b).interior+2)) (hc : CircleSingleton τ l P (.inl ⟨b,c⟩)) :
    ∃z : Slot τ l,slotCircle τ l z=.inl ⟨b,c⟩ ∧
      z∈largePairSlots (rawMatching τ l P) (angularMatching τ l hshape) := by
  obtain ⟨q,a,u,ha,hu,hm,hl⟩ := singleton_source_circle_boundary_witness τ l hshape P X b c hc
  exact ⟨sourceSlot τ l b q a,by rw [sourceSlot_circle,ha],hl⟩

theorem source_interior_not_singleton
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) (X : SameRawLabels τ l P d m)
    (b : Fin K) (c : Fin ((τ b).interior+2)) (hc : 2  ≤  c.val) :
    ¬CircleSingleton τ l P (.inl ⟨b,c⟩) := by
  intro h
  obtain ⟨q,a,u,ha,hu,hm,hl⟩ := singleton_source_circle_boundary_witness τ l hshape P X b c h
  have he := congrArg Fin.val hu
  change u.val=c.val at he
  have hh := u.isLt
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.SingletonGeometry

end

/-! ## `trace_singleton_gram_resource` -/

section

/-! Genuine Gram-loop exceptions and cyclic output exceptions are kept.
The actual singleton-class encoder uses one LARGE-PT slot, one actual
loop-circle address, or one actual cyclic-output singleton address. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.SingletonGeometry
open InitialWrapHermite InitialRootedWick HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {K d m : ℕ}

noncomputable local instance singletonGeometryQuotientFintype {A : Type*} [Finite A] (r : Setoid A) :
    Fintype (Quotient r) := Fintype.ofFinite _

def gramSlot (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (b : Fin K) (e : Fin (l b)) (u r : Fin 2) : Slot τ l :=
  (geometrySlotEquiv τ l).symm (SchurSourcePhysical.gramCircleSlot τ l (fun _=>0) b e u r)

theorem gramSlot_circle (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (b : Fin K) (e : Fin (l b)) (u r : Fin 2) :
    slotCircle τ l (gramSlot τ l b e u r)=.inr (.inl ⟨b,(e,u)⟩) := by
  apply (geometry_gram_circle_iff τ l _ ⟨b,(e,u)⟩).mpr
  rw [gramSlot,Equiv.apply_symm_apply]
  exact SchurSourcePhysical.gramCircleSlot_circle τ l (fun _=>0) b e u r

theorem gramSlot_covers (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (b : Fin K) (e : Fin (l b)) (u : Fin 2) (z : Slot τ l)
    (hz : slotCircle τ l z=.inr (.inl ⟨b,(e,u)⟩)) : ∃r,gramSlot τ l b e u r=z := by
  have hc := (geometry_gram_circle_iff τ l z ⟨b,(e,u)⟩).mp hz
  obtain ⟨r,hr⟩ := SchurSourcePhysical.gramCircleSlot_covers τ l (fun _=>0) b e u
    (geometrySlotEquiv τ l z) hc
  exact ⟨r,(congrArg (geometrySlotEquiv τ l).symm hr).trans ((geometrySlotEquiv τ l).symm_apply_apply z)⟩

theorem angular_gramSlot_flip (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : Fin K) (e : Fin (l b)) (u r : Fin 2) :
    (angularMatching τ l hshape).val (gramSlot τ l b e u r)=gramSlot τ l b e u.rev r := by
  apply (geometrySlotEquiv τ l).injective
  change (geometrySlotEquiv τ l) ((geometrySlotEquiv τ l).symm
    ((SchurSourcePhysical.sourceAngularMatching τ l hshape).val
      (geometrySlotEquiv τ l (gramSlot τ l b e u r))))=_
  rw [Equiv.apply_symm_apply]
  simp only [gramSlot,Equiv.apply_symm_apply]
  exact SchurSourcePhysical.sourceAngularMatching_gram_flip τ l hshape b e u r

/-- BOTH original Gram columns and BOTH original sample endpoints are
included. This is the actual original-color one-edge loop, not a label
coincidence asserted to be a loop. -/
def GramInternalLoop (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing τ l) (b : Fin K) (e : Fin (l b)) : Prop :=
  ∀u r : Fin 2,P.val (gramSlot τ l b e u r)=gramSlot τ l b e u r.rev

theorem singleton_gram_left_mate (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (P : RawPairing τ l) (b : Fin K) (e : Fin (l b)) (u : Fin 2)
    (hc : CircleSingleton τ l P (.inr (.inl ⟨b,(e,u)⟩))) :
    P.val (gramSlot τ l b e u 0)=gramSlot τ l b e u 1 := by
  have hp := singleton_mate_circle_eq τ l P _ hc (gramSlot τ l b e u 0) (gramSlot_circle τ l b e u 0)
  obtain ⟨r,hr⟩ := gramSlot_covers τ l b e u (P.val (gramSlot τ l b e u 0)) hp
  fin_cases r
  · exact False.elim (P.property.2 _ (congrArg Sigma.fst hr.symm))
  · exact hr.symm

/-- Commutation at ONE real entered port forces the other Gram column;
involution then supplies both reverse mates. No NoLeading premise occurs. -/
theorem normal_singleton_gram_forces_loop
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l)
    (hPT : ∀z,P.val z ≠ (angularMatching τ l hshape).val z)
    (b : Fin K) (e : Fin (l b)) (u : Fin 2)
    (hc : CircleSingleton τ l P (.inr (.inl ⟨b,(e,u)⟩)))
    (hn : gramSlot τ l b e u 0∉largePairSlots (rawMatching τ l P) (angularMatching τ l hshape)) :
    GramInternalLoop τ l P b e := by
  have hbase := singleton_gram_left_mate τ l P b e u hc
  have hcomm := pairMatchings_commute_of_not_mem_largePairSlots
    (rawMatching τ l P) (angularMatching τ l hshape) hPT (gramSlot τ l b e u 0) hn
  change P.val ((angularMatching τ l hshape).val (gramSlot τ l b e u 0))=
    (angularMatching τ l hshape).val (P.val (gramSlot τ l b e u 0)) at hcomm
  rw [angular_gramSlot_flip,hbase,angular_gramSlot_flip] at hcomm
  have hleft (v : Fin 2) : P.val (gramSlot τ l b e v 0)=gramSlot τ l b e v 1 := by
    fin_cases u <;> fin_cases v <;> first | exact hbase | exact hcomm
  intro v r
  fin_cases r
  · exact hleft v
  · have hh := congrArg P.val (hleft v)
    rw [P.property.1] at hh
    exact hh.symm

theorem singleton_gram_loop_or_largePT
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) (X : SameRawLabels τ l P d m)
    (b : Fin K) (e : Fin (l b)) (u : Fin 2)
    (hc : CircleSingleton τ l P (.inr (.inl ⟨b,(e,u)⟩))) :
    GramInternalLoop τ l P b e ∨
      gramSlot τ l b e u 0∈largePairSlots (rawMatching τ l P) (angularMatching τ l hshape) := by
  by_cases hn : gramSlot τ l b e u 0∈largePairSlots (rawMatching τ l P) (angularMatching τ l hshape)
  · exact Or.inr hn
  · exact Or.inl (normal_singleton_gram_forces_loop τ l hshape P (X.no_common_mate hshape) b e u hc hn)

abbrev LoopSingletonCircles (τ : Fin K → FramedShape) (l : Fin K → ℕ) (P : RawPairing τ l) :=
  {a : VerticalRootPairGramWick.GramCircles l //
    CircleSingleton τ l P (.inr (.inl a)) ∧ GramInternalLoop τ l P a.1 a.2.1}
abbrev OutputSingletonCircles (τ : Fin K → FramedShape) (l : Fin K → ℕ) (P : RawPairing τ l) :=
  {b : Fin K //CircleSingleton τ l P (.inr (.inr b))}

/-- These are the ACTUAL remaining exception sets. Output circles use
cyclic H1 factors from adjacent copies, so scalar-H2 exclusion is invalid. -/
theorem singletonClasses_card_le_largePT_add_actual_exceptions
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) (X : SameRawLabels τ l P d m) :
    (quotientSingletonClasses (circleSetoid τ l P)).card  ≤ 
      (largePairSlots (rawMatching τ l P) (angularMatching τ l hshape)).card+
        Nat.card (LoopSingletonCircles τ l P)+Nat.card (OutputSingletonCircles τ l P) := by
  let r := circleSetoid τ l P
  let L := largePairSlots (rawMatching τ l P) (angularMatching τ l hshape)
  let Q := {q : Quotient r //q∈quotientSingletonClasses r}
  let Z := L ⊕ (LoopSingletonCircles τ l P ⊕ OutputSingletonCircles τ l P)
  let anchor : Z → Quotient r := Sum.elim
    (fun z=>Quotient.mk r (slotCircle τ l z.val))
    (Sum.elim (fun a=>Quotient.mk r (.inr (.inl a.val)))
      (fun b=>Quotient.mk r (.inr (.inr b.val))))
  have ha (q : Q) : ∃z : Z,anchor z=q.val := by
    have hs : (quotientPhysicalSupport r q.val).card=1 := (Finset.mem_filter.mp q.property).2
    have hc : CircleSingleton τ l P q.val.out := by
      apply (circleSingleton_iff_support_card_one τ l P q.val.out).mpr
      rw [Quotient.out_eq]
      exact hs
    cases he : q.val.out with
    | inl c =>
        have hc' : CircleSingleton τ l P (.inl c) := by simpa only [he] using hc
        obtain ⟨z,hz,hl⟩ := singleton_source_circle_has_largePT τ l hshape P X c.1 c.2 hc'
        refine ⟨.inl ⟨z,hl⟩,?_⟩
        change Quotient.mk r (slotCircle τ l z)=q.val
        rw [hz,←he,Quotient.out_eq]
    | inr c => cases c with
      | inl a =>
          have hc' : CircleSingleton τ l P (.inr (.inl a)) := by simpa only [he] using hc
          rcases singleton_gram_loop_or_largePT τ l hshape P X a.1 a.2.1 a.2.2 hc' with hloop|hl
          · refine ⟨.inr (.inl ⟨a,hc',hloop⟩),?_⟩
            change Quotient.mk r (.inr (.inl a))=q.val
            rw [←he,Quotient.out_eq]
          · refine ⟨.inl ⟨gramSlot τ l a.1 a.2.1 a.2.2 0,hl⟩,?_⟩
            change Quotient.mk r (slotCircle τ l (gramSlot τ l a.1 a.2.1 a.2.2 0))=q.val
            rw [gramSlot_circle,←he,Quotient.out_eq]
      | inr b =>
          have hc' : CircleSingleton τ l P (.inr (.inr b)) := by simpa only [he] using hc
          refine ⟨.inr (.inr ⟨b,hc'⟩),?_⟩
          change Quotient.mk r (.inr (.inr b))=q.val
          rw [←he,Quotient.out_eq]
  let enc : Q → Z := fun q=>Classical.choose (ha q)
  have hi : Function.Injective enc := by
    intro q t he
    apply Subtype.ext
    exact (Classical.choose_spec (ha q)).symm.trans
      ((congrArg anchor he).trans (Classical.choose_spec (ha t)))
  have hh := Nat.card_le_card_of_injective enc hi
  have hQ : Nat.card Q=(quotientSingletonClasses r).card := by
    simp only [Q,Nat.card_eq_fintype_card,Fintype.card_coe]
  have hZ : Nat.card Z=L.card+Nat.card (LoopSingletonCircles τ l P)+Nat.card (OutputSingletonCircles τ l P) := by
    rw [Nat.card_sum,Nat.card_sum]
    simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
    omega
  rw [hQ,hZ] at hh
  exact hh

theorem outputSingletonCircles_card_le (τ : Fin K → FramedShape) (l : Fin K → ℕ) (P : RawPairing τ l) :
    Nat.card (OutputSingletonCircles τ l P)  ≤  K := by
  have hi : Function.Injective (fun b : OutputSingletonCircles τ l P=>b.val) :=
    fun _ _ h=>Subtype.ext h
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ hi

/-- A convenient corollary still keeps the TRUE loop-circle set, and
pays at most one actual address for each cyclic output circle. -/
theorem singletonClasses_card_le_largePT_add_loop_circles_add_outputs
    (τ : Fin K → FramedShape) (l : Fin K → ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l) (X : SameRawLabels τ l P d m) :
    (quotientSingletonClasses (circleSetoid τ l P)).card  ≤ 
      (largePairSlots (rawMatching τ l P) (angularMatching τ l hshape)).card+
        Nat.card (LoopSingletonCircles τ l P)+K := by
  exact (singletonClasses_card_le_largePT_add_actual_exceptions τ l hshape P X).trans
    (Nat.add_le_add_left (outputSingletonCircles_card_le τ l P) _)

end EllipsoidFitting.Graph.CompressedLiftGram.CompensatedHeadPath.CollisionHead.Terminal.TracePhysical.SingletonGeometry

end
