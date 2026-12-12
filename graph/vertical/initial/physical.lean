import graph.vertical.initial.full.trace
import graph.vertical.initial.exceptional_circle_support
import graph.vertical.initial.minimal.rooted_quotient

/-!
# Physical

This module collects the following parts, each in its own section:

- `circle_mates`: Actual mates on two-slot physical circle fibers
- `circle_continuation`: Global two-slot continuation from normality and a genuine cross mate
- `circle_quotient`: The exact marked physical-circle quotient
- `circle_reconstruction`: A known mate reconstructs a normal two-slot physical circle
-/

/-! ## `circle_mates` -/

section

/-! # Actual mates on two-slot physical circle fibers

A singleton physical circle class forces its two slots to pair. On two
physical circles, a known cross edge forces the other cross edge. These
statements use the original full-root mate, including all original factor
colors, and do not assume a target address for the second slot.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

noncomputable def physicalCircleBoolCoordinates {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (c : TraceCircleIndex τ) :
    PhysicalCircleSlots τ c≃Bool :=
  Fintype.equivOfCardEq (by rw [physicalCircleSlots_card τ hshape c];decide)

noncomputable def physicalCircleBoolFiberEquiv {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (c : TraceCircleIndex τ) :
    Bool≃{z : FullSlots τ // slotCircle τ z=c} :=
  (physicalCircleBoolCoordinates τ hshape c).symm.trans (physicalCircleFiberEquiv τ c)

noncomputable def circleBoolSlot {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (c : TraceCircleIndex τ) (u : Bool) :
    FullSlots τ := (physicalCircleBoolFiberEquiv τ hshape c u).val

@[simp] theorem circleBoolSlot_circle {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (c : TraceCircleIndex τ) (u : Bool) :
    slotCircle τ (circleBoolSlot τ hshape c u)=c :=
  (physicalCircleBoolFiberEquiv τ hshape c u).property

theorem circleBoolSlot_injective {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (c : TraceCircleIndex τ) :
    Function.Injective (circleBoolSlot τ hshape c) := by
  intro u v huv
  exact (physicalCircleBoolFiberEquiv τ hshape c).injective (Subtype.ext huv)

theorem exists_circleBoolSlot_of_slotCircle {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (c : TraceCircleIndex τ)
    (z : FullSlots τ) (hz : slotCircle τ z=c) :
    ∃ u,circleBoolSlot τ hshape c u=z := by
  obtain ⟨u,hu⟩ := (physicalCircleBoolFiberEquiv τ hshape c).surjective ⟨z,hz⟩
  exact ⟨u,congrArg Subtype.val hu⟩

theorem mate_preserves_physicalCircleClass {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0)) (z : FullSlots τ) :
    circleClass p (slotCircle τ (W.val.val z))=circleClass p (slotCircle τ z) := by
  rw [circleClass_slotCircle,circleClass_slotCircle]
  exact congrArg Prod.snd (W.property z)

private theorem bool_eq_not_of_ne {u v : Bool} (h : u≠v) : u=(!v) := by
  cases u <;> cases v <;> simp_all

/-- The entire physical circle class is one genuine two-slot fiber, so
its original fixed-point-free involution has no free mate choice. -/
theorem singleton_physical_circle_forces_mate {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (c : TraceCircleIndex τ)
    (hclass : ∀ d,circleClass p d=circleClass p c → d=c) (u : Bool) :
    W.val.val (circleBoolSlot τ hshape c u)=circleBoolSlot τ hshape c (!u) := by
  have hc := mate_preserves_physicalCircleClass p W (circleBoolSlot τ hshape c u)
  rw [circleBoolSlot_circle] at hc
  have hm := hclass _ hc
  obtain ⟨v,hv⟩ := exists_circleBoolSlot_of_slotCircle τ hshape c _ hm
  have hne : v≠u := by
    intro h
    have hfixed : W.val.val (circleBoolSlot τ hshape c u)=circleBoolSlot τ hshape c u := by
      rw [←hv,h]
    exact W.val.property.2 _ (congrArg Sigma.fst hfixed)
  rw [←hv,bool_eq_not_of_ne hne]

/-- Two physical circles, one known cross mate: the second mate is forced
by the actual involution, not by equal quotient labels alone. -/
theorem two_physical_circles_force_other_mate {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (a b : TraceCircleIndex τ)
    (hab : a≠b)
    (hclass : ∀ c,circleClass p c=circleClass p a → c=a ∨ c=b)
    (u v : Bool)
    (hknown : W.val.val (circleBoolSlot τ hshape a u)=circleBoolSlot τ hshape b v) :
    W.val.val (circleBoolSlot τ hshape a (!u))=circleBoolSlot τ hshape b (!v) := by
  have hc := mate_preserves_physicalCircleClass p W (circleBoolSlot τ hshape a (!u))
  rw [circleBoolSlot_circle] at hc
  rcases hclass _ hc with ha | hb
  · obtain ⟨t,ht⟩ := exists_circleBoolSlot_of_slotCircle τ hshape a _ ha
    have htu : t≠u := by
      intro h
      have hh : W.val.val (circleBoolSlot τ hshape a (!u))=circleBoolSlot τ hshape a u := by
        rw [←ht,h]
      have hi := congrArg W.val.val hh
      rw [W.val.property.1,hknown] at hi
      have hc' := congrArg (slotCircle τ) hi
      simp only [circleBoolSlot_circle] at hc'
      exact hab hc'
    have hf : W.val.val (circleBoolSlot τ hshape a (!u))=circleBoolSlot τ hshape a (!u) := by
      rw [←ht,bool_eq_not_of_ne htu]
    exact False.elim (W.val.property.2 _ (congrArg Sigma.fst hf))
  · obtain ⟨t,ht⟩ := exists_circleBoolSlot_of_slotCircle τ hshape b _ hb
    have htv : t≠v := by
      intro h
      have hh : W.val.val (circleBoolSlot τ hshape a (!u))=
          W.val.val (circleBoolSlot τ hshape a u) := by rw [hknown,←ht,h]
      have hu := circleBoolSlot_injective τ hshape a (W.val.val.injective hh)
      cases u <;> cases hu
    rw [←ht,bool_eq_not_of_ne htv]

/-- Equality of a preceding cross mate propagates to the other actual
slot over the same physical circle across two different rooted patterns. -/
theorem two_physical_circles_continue_across_patterns {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (a b : TraceCircleIndex τ) (hab : a≠b)
    (hp : ∀ c,circleClass p c=circleClass p a → c=a ∨ c=b)
    (hq : ∀ c,circleClass q c=circleClass q a → c=a ∨ c=b)
    (u v : Bool)
    (hW : W.val.val (circleBoolSlot τ hshape a u)=circleBoolSlot τ hshape b v)
    (hV : V.val.val (circleBoolSlot τ hshape a u)=circleBoolSlot τ hshape b v) :
    W.val.val (circleBoolSlot τ hshape a (!u))=V.val.val (circleBoolSlot τ hshape a (!u)) := by
  rw [two_physical_circles_force_other_mate p W hshape a b hab hp u v hW,
    two_physical_circles_force_other_mate q V hshape a b hab hq u v hV]

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `circle_continuation` -/

section

/-! # Global two-slot continuation from normality and a genuine cross mate

The second physical circle is recovered from the known original mate. The
normal-circle cardinality bound supplies its complete class support. No
additional target-circle or slot address is a stored hypothesis.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

theorem regular_physicalClassSupport_card_le_two {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hK : 1 < K) (C : Quotient p.circle) (hreg : RegularCircleClass p C) :
    (PhysicalClassSupport p C).card≤2 := by
  by_cases htrace : ∃ b : Fin K,circleClass p (Sum.inr b)=C
  · obtain ⟨b,hb⟩ := htrace
    subst C
    rw [trace_class_support_eq_singleton_of_regular p hK b hreg]
    simp
  · exact source_only_regular_class_card_le_two p C hreg (by
      intro b hb
      exact htrace ⟨b,hb⟩)

/-- Cardinal normality and one actual second member identify the complete
physical support, with no separate class decoder premise. -/
theorem two_physical_circle_class_of_card {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (a b : TraceCircleIndex τ) (hab : a≠b)
    (hn : (PhysicalClassSupport p (circleClass p a)).card≤2)
    (hb : circleClass p b=circleClass p a) :
    ∀ c,circleClass p c=circleClass p a → c=a ∨ c=b := by
  have ha' : a∈PhysicalClassSupport p (circleClass p a) :=
    (mem_PhysicalClassSupport p _ a).mpr rfl
  have hb' : b∈PhysicalClassSupport p (circleClass p a) :=
    (mem_PhysicalClassSupport p _ b).mpr hb
  have hsub : ({a,b} : Finset (TraceCircleIndex τ))⊆PhysicalClassSupport p (circleClass p a) := by
    intro c hc
    rcases Finset.mem_insert.mp hc with hc | hc
    · exact hc ▸ ha'
    · exact (Finset.mem_singleton.mp hc) ▸ hb'
  have heq : ({a,b} : Finset (TraceCircleIndex τ))=PhysicalClassSupport p (circleClass p a) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab];exact hn)
  intro c hc
  have hm := (mem_PhysicalClassSupport p _ c).mpr hc
  rw [←heq] at hm
  exact Finset.mem_insert.mp hm |>.elim Or.inl (fun h => Or.inr (Finset.mem_singleton.mp h))

/-- A shared cross entering mate determines the other original physical
circle mate. Its target physical circle and Boolean slot are recovered. -/
theorem normal_physical_circle_continue_across_patterns {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (a : TraceCircleIndex τ)
    (hp : (PhysicalClassSupport p (circleClass p a)).card≤2)
    (hq : (PhysicalClassSupport q (circleClass q a)).card≤2) (u : Bool)
    (hcross : slotCircle τ (W.val.val (circleBoolSlot τ hshape a u))≠a)
    (hseed : W.val.val (circleBoolSlot τ hshape a u)=V.val.val (circleBoolSlot τ hshape a u)) :
    W.val.val (circleBoolSlot τ hshape a (!u))=V.val.val (circleBoolSlot τ hshape a (!u)) := by
  let b := slotCircle τ (W.val.val (circleBoolSlot τ hshape a u))
  have hab : a≠b := Ne.symm hcross
  obtain ⟨v,hv⟩ := exists_circleBoolSlot_of_slotCircle τ hshape b
    (W.val.val (circleBoolSlot τ hshape a u)) rfl
  have hw : W.val.val (circleBoolSlot τ hshape a u)=circleBoolSlot τ hshape b v := hv.symm
  have hV : V.val.val (circleBoolSlot τ hshape a u)=circleBoolSlot τ hshape b v :=
    hseed.symm.trans hw
  have hpclass : circleClass p b=circleClass p a := by
    have hh := mate_preserves_physicalCircleClass p W (circleBoolSlot τ hshape a u)
    simpa only [circleBoolSlot_circle] using hh
  have hqclass : circleClass q b=circleClass q a := by
    have hh := mate_preserves_physicalCircleClass q V (circleBoolSlot τ hshape a u)
    rw [hV,circleBoolSlot_circle,circleBoolSlot_circle] at hh
    exact hh
  exact two_physical_circles_continue_across_patterns p q W V hshape a b hab
    (two_physical_circle_class_of_card p a b hab hp hpclass)
    (two_physical_circle_class_of_card q a b hab hq hqclass) u v hw hV

/-- The actual chronological regularity predicate supplies the required
normality bounds in both patterns. -/
theorem regular_physical_circle_continue_across_patterns {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hK : 1 < K) (a : TraceCircleIndex τ)
    (hp : RegularCircleClass p (circleClass p a))
    (hq : RegularCircleClass q (circleClass q a)) (u : Bool)
    (hcross : slotCircle τ (W.val.val (circleBoolSlot τ hshape a u))≠a)
    (hseed : W.val.val (circleBoolSlot τ hshape a u)=V.val.val (circleBoolSlot τ hshape a u)) :
    W.val.val (circleBoolSlot τ hshape a (!u))=V.val.val (circleBoolSlot τ hshape a (!u)) :=
  normal_physical_circle_continue_across_patterns p q W V hshape a
    (regular_physicalClassSupport_card_le_two p hK _ hp)
    (regular_physicalClassSupport_card_le_two q hK _ hq) u hcross hseed

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `circle_quotient` -/

section

/-! # The exact marked physical-circle quotient

Trace glues are folded into the fixed physical circle nodes. Actual mate
edges and every stored circle mark remain as explicit generators. The
resulting finite physical adjacency quotient is exactly the original
trace/mate/mark quotient, for arbitrary active Hermite sectors.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival OriginalEstimatesProof RootSkeleton

/-- Physical Wick adjacency retains literal marks; only trace glues have
already been folded into the physical node alphabet. -/
inductive PhysicalCircleStep {K : ℕ} {τ : Fin K → FramedShape} {k : Fin K → Fin 5}
    (P : RawPairing τ k) (M : CollisionMarks τ) :
    TraceCircleIndex τ → TraceCircleIndex τ → Prop
  | mate (x : GlobalSlots (copyDegree τ k)) : PhysicalCircleStep P M
      (physicalCircle τ (factorCircle τ (P.val x).1))
      (physicalCircle τ (factorCircle τ x.1))
  | mark {a b : CircleOccurrence τ} (h : (a,b)∈M.circle) : PhysicalCircleStep P M
      (physicalCircle τ a) (physicalCircle τ b)

def physicalCircleSetoid {K : ℕ} {τ : Fin K → FramedShape} {k : Fin K → Fin 5}
    (P : RawPairing τ k) (M : CollisionMarks τ) : Setoid (TraceCircleIndex τ) :=
  Relation.EqvGen.setoid (PhysicalCircleStep P M)

/-- The fixed physical representative is related to its occurrence using
TRACE glues alone. No mark is discarded by this statement. -/
theorem circleSetoid_representative {K : ℕ} {τ : Fin K → FramedShape}
    {k : Fin K → Fin 5} (P : RawPairing τ k) (M : CollisionMarks τ)
    (a : CircleOccurrence τ) :
    (circleSetoid P M).r (canonicalCircleWitness τ (physicalCircle τ a)) a := by
  rcases a with ⟨b,a⟩
  cases a with
  | inl e => exact (circleSetoid P M).refl _
  | inr u =>
    fin_cases u
    · have hn : nextIndex ((traceSuccessor K).symm b)=b :=
        (traceSuccessor K).apply_symm_apply b
      have ht : (circleSetoid P M).r
          (outerCircle τ ((traceSuccessor K).symm b) 1)
          (outerCircle τ (nextIndex ((traceSuccessor K).symm b)) 0) :=
        Relation.EqvGen.rel _ _ (CircleStep.trace _)
      change (circleSetoid P M).r
        (outerCircle τ ((traceSuccessor K).symm b) 1) (outerCircle τ b 0)
      simpa only [hn] using ht
    · exact (circleSetoid P M).refl _

theorem circleSetoid_le_comap_physical {K : ℕ} {τ : Fin K → FramedShape}
    {k : Fin K → Fin 5} (P : RawPairing τ k) (M : CollisionMarks τ) :
    circleSetoid P M ≤ Setoid.comap (physicalCircle τ) (physicalCircleSetoid P M) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | trace b =>
    change (physicalCircleSetoid P M).r (physicalCircle τ (outerCircle τ b 1))
      (physicalCircle τ (outerCircle τ (nextIndex b) 0))
    rw [physicalCircle_outer_right,physicalCircle_outer_left_next]
  | mate x => exact Relation.EqvGen.rel _ _ (PhysicalCircleStep.mate x)
  | mark hm => exact Relation.EqvGen.rel _ _ (PhysicalCircleStep.mark hm)

theorem physicalCircleSetoid_le_comap_representative
    {K : ℕ} {τ : Fin K → FramedShape} {k : Fin K → Fin 5}
    (P : RawPairing τ k) (M : CollisionMarks τ) :
    physicalCircleSetoid P M ≤
      Setoid.comap (canonicalCircleWitness τ) (circleSetoid P M) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x =>
    exact (circleSetoid P M).trans
      (circleSetoid_representative P M (factorCircle τ (P.val x).1))
      ((circleSetoid P M).trans (Relation.EqvGen.rel _ _ (CircleStep.mate x))
        ((circleSetoid P M).symm (circleSetoid_representative P M (factorCircle τ x.1))))
  | mark hm =>
    exact (circleSetoid P M).trans (circleSetoid_representative P M _)
      ((circleSetoid P M).trans (Relation.EqvGen.rel _ _ (CircleStep.mark hm))
        ((circleSetoid P M).symm (circleSetoid_representative P M _)))

/-- Exact equality of connectivity relations after folding trace pairs.
Both sides include ALL actual stored circle marks. -/
theorem circleSetoid_physicalCircle_iff {K : ℕ} {τ : Fin K → FramedShape}
    {k : Fin K → Fin 5} (P : RawPairing τ k) (M : CollisionMarks τ)
    (a b : CircleOccurrence τ) :
    (circleSetoid P M).r a b ↔
      (physicalCircleSetoid P M).r (physicalCircle τ a) (physicalCircle τ b) := by
  constructor
  · intro h
    exact circleSetoid_le_comap_physical P M h
  · intro h
    exact (circleSetoid P M).trans
      ((circleSetoid P M).symm (circleSetoid_representative P M a))
      ((circleSetoid P M).trans (physicalCircleSetoid_le_comap_representative P M h)
        (circleSetoid_representative P M b))

/-- The original trace/mate/mark classes are exactly the marked physical
Wick adjacency classes, rather than merely a surjective coarsening. -/
noncomputable def circleQuotientEquivPhysical {K : ℕ} {τ : Fin K → FramedShape}
    {k : Fin K → Fin 5} (P : RawPairing τ k) (M : CollisionMarks τ) :
    Quotient (circleSetoid P M) ≃ Quotient (physicalCircleSetoid P M) where
  toFun := Quotient.map (physicalCircle τ)
    (fun a b h => (circleSetoid_physicalCircle_iff P M a b).mp h)
  invFun := Quotient.map (canonicalCircleWitness τ)
    (fun _ _ h => physicalCircleSetoid_le_comap_representative P M h)
  left_inv a := Quotient.inductionOn a
    (fun a => Quotient.sound (circleSetoid_representative P M a))
  right_inv c := Quotient.inductionOn c (fun c => by
    change Quotient.mk (physicalCircleSetoid P M)
      (physicalCircle τ (canonicalCircleWitness τ c))=
        Quotient.mk (physicalCircleSetoid P M) c
    rw [physicalCircle_canonicalCircleWitness])

@[simp] theorem circleQuotientEquivPhysical_mk {K : ℕ} {τ : Fin K → FramedShape}
    {k : Fin K → Fin 5} (P : RawPairing τ k) (M : CollisionMarks τ)
    (a : CircleOccurrence τ) :
    circleQuotientEquivPhysical P M (Quotient.mk (circleSetoid P M) a)=
      Quotient.mk (physicalCircleSetoid P M) (physicalCircle τ a) := rfl

theorem circleQuotient_natCard_eq_physical {K : ℕ} {τ : Fin K → FramedShape}
    {k : Fin K → Fin 5} (P : RawPairing τ k) (M : CollisionMarks τ) :
    Nat.card (Quotient (circleSetoid P M))=
      Nat.card (Quotient (physicalCircleSetoid P M)) :=
  Nat.card_congr (circleQuotientEquivPhysical P M)

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `circle_reconstruction` -/

section

/-! # A known mate reconstructs a normal two-slot physical circle

The known edge may stay inside its physical circle. In that case its other
edge is forced by the original involution. Otherwise the two-circle
continuation theorem applies. No cross-edge hypothesis is needed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

theorem normal_physical_circle_other_mate_eq {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (a : TraceCircleIndex τ)
    (hp : (PhysicalClassSupport p (circleClass p a)).card≤2)
    (hq : (PhysicalClassSupport q (circleClass q a)).card≤2) (u : Bool)
    (hseed : W.val.val (circleBoolSlot τ hshape a u)=
      V.val.val (circleBoolSlot τ hshape a u)) :
    W.val.val (circleBoolSlot τ hshape a (!u))=
      V.val.val (circleBoolSlot τ hshape a (!u)) := by
  by_cases hc : slotCircle τ (W.val.val (circleBoolSlot τ hshape a u))≠a
  · exact normal_physical_circle_continue_across_patterns p q W V hshape a
      hp hq u hc hseed
  · have hc' : slotCircle τ (W.val.val (circleBoolSlot τ hshape a u))=a :=
      not_ne_iff.mp hc
    obtain ⟨v,hv⟩ := exists_circleBoolSlot_of_slotCircle τ hshape a
      (W.val.val (circleBoolSlot τ hshape a u)) hc'
    have hne : v≠u := by
      intro he
      have hf : W.val.val (circleBoolSlot τ hshape a u)=
          circleBoolSlot τ hshape a u := by rw [←hv,he]
      exact W.val.property.2 _ (congrArg Sigma.fst hf)
    have hv' : v=(!u) := by cases u <;> cases v <;> simp_all
    have hw : W.val.val (circleBoolSlot τ hshape a u)=
        circleBoolSlot τ hshape a (!u) := by rw [←hv,hv']
    have hV : V.val.val (circleBoolSlot τ hshape a u)=
        circleBoolSlot τ hshape a (!u) := hseed.symm.trans hw
    calc
      W.val.val (circleBoolSlot τ hshape a (!u))=
          W.val.val (W.val.val (circleBoolSlot τ hshape a u)) :=
        congrArg W.val.val hw.symm
      _ = circleBoolSlot τ hshape a u := W.val.property.1 _
      _ = V.val.val (V.val.val (circleBoolSlot τ hshape a u)) :=
        (V.val.property.1 _).symm
      _ = V.val.val (circleBoolSlot τ hshape a (!u)) := congrArg V.val.val hV

/-- A known original slot mate determines both mates in this normal physical
fiber, even when the ambient quotient patterns are different. -/
theorem normal_physical_circle_mates_eq_of_one {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (a : TraceCircleIndex τ)
    (hp : (PhysicalClassSupport p (circleClass p a)).card≤2)
    (hq : (PhysicalClassSupport q (circleClass q a)).card≤2)
    (x : FullSlots τ) (hx : slotCircle τ x=a)
    (hseed : W.val.val x=V.val.val x) :
    ∀ y : FullSlots τ,slotCircle τ y=a → W.val.val y=V.val.val y := by
  obtain ⟨u,rfl⟩ := exists_circleBoolSlot_of_slotCircle τ hshape a x hx
  intro y hy
  obtain ⟨v,rfl⟩ := exists_circleBoolSlot_of_slotCircle τ hshape a y hy
  by_cases huv : v=u
  · simpa only [huv] using hseed
  · have hv : v=(!u) := by cases u <;> cases v <;> simp_all
    rw [hv]
    exact normal_physical_circle_other_mate_eq p q W V hshape a hp hq u hseed

theorem regular_physical_circle_mates_eq_of_one {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hK : 1< K)
    (a : TraceCircleIndex τ) (hp : RegularCircleClass p (circleClass p a))
    (hq : RegularCircleClass q (circleClass q a))
    (x : FullSlots τ) (hx : slotCircle τ x=a)
    (hseed : W.val.val x=V.val.val x) :
    ∀ y : FullSlots τ,slotCircle τ y=a → W.val.val y=V.val.val y :=
  normal_physical_circle_mates_eq_of_one p q W V hshape a
    (regular_physicalClassSupport_card_le_two p hK _ hp)
    (regular_physicalClassSupport_card_le_two q hK _ hq) x hx hseed

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
