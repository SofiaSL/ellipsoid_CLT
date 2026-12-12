import graph.vertical.initial.full.trace
import graph.vertical.initial.rooted.mate_directions

/-!
# Exceptional circle support

This module collects the following parts, each in its own section:

- `regular_circle_classes`: Regular physical circle classes of the completed trace
- `exceptional_circle_support`: Literal physical circle cuts with one J+L charge per cut
-/

/-! ## `regular_circle_classes` -/

section

/-! # Regular physical circle classes of the completed trace

Removing strict chronological middles and within-copy source/outer losses
leaves either one physical trace circle or at most two physical source
circles. The trace argument treats its two distinct copies symmetrically,
including the last-copy to zero-copy trace edge.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport OriginalEstimatesProof
open RootSkeleton

def HasMiddleClass {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.circle) : Prop :=
  ∃ b,C∈middleCircleClasses p b

def HasLocalLossClass {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.circle) : Prop :=
  ∃ (b : Fin K) (u : Fin 2) (e : Fin ((τ b).interior+2)),
    Quotient.mk p.circle (outerCircle τ b u)=C ∧
      Quotient.mk p.circle (sourceCircle τ b e)=C

def RegularCircleClass {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.circle) : Prop :=
  ¬HasMiddleClass p C ∧ ¬HasLocalLossClass p C

noncomputable def PhysicalClassSupport {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.circle) : Finset (TraceCircleIndex τ) :=
  Finset.univ.filter (fun c => circleClass p c=C)

@[simp] theorem mem_PhysicalClassSupport {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.circle) (c : TraceCircleIndex τ) :
    c∈PhysicalClassSupport p C ↔ circleClass p c=C := by
  simp only [PhysicalClassSupport,Finset.mem_filter,Finset.mem_univ,true_and]

/-- Without a strict-middle appearance, every actual class occurrence is
at one of the two genuine chronological endpoints. -/
theorem no_middle_occurrence_first_or_last {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.circle) (hn : ¬HasMiddleClass p C)
    (b : Fin K) (hb : C∈circleAt p b) :
    b=rootedCircleFirst p C ∨ b=rootedCircleLast p C := by
  have hf := circleFirst_le_of_mem p b C hb
  have hl := circle_le_last_of_mem p b C hb
  by_contra h
  have hmid : rootedCircleFirst p C< b ∧ b< rootedCircleLast p C := by omega
  exact hn ⟨b,Finset.mem_filter.mpr ⟨hb,hmid⟩⟩

theorem no_middle_occurrence_copy_of_two {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.circle) (hn : ¬HasMiddleClass p C)
    (b d : Fin K) (hbd : b≠d) (hb : C∈circleAt p b) (hd : C∈circleAt p d)
    (a : Fin K) (ha : C∈circleAt p a) : a=b ∨ a=d := by
  have h0 := no_middle_occurrence_first_or_last p C hn b hb
  have h1 := no_middle_occurrence_first_or_last p C hn d hd
  have h2 := no_middle_occurrence_first_or_last p C hn a ha
  omega

/-- The copy projection is used only on source-only class supports. -/
def physicalCircleCopy {K : ℕ} (τ : Fin K → FramedShape) : TraceCircleIndex τ → Fin K
  | Sum.inl c => c.1
  | Sum.inr b => b

theorem source_only_support_copy_injective {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.circle)
    (hnoTrace : ∀ b : Fin K,circleClass p (Sum.inr b)≠C) :
    Set.InjOn (physicalCircleCopy τ) (PhysicalClassSupport p C) := by
  intro c hc d hd hcopy
  have hcc := (mem_PhysicalClassSupport p C c).mp hc
  have hdd := (mem_PhysicalClassSupport p C d).mp hd
  cases c with
  | inl c =>
    cases d with
    | inl d =>
      rcases c with ⟨b,e⟩
      rcases d with ⟨a,f⟩
      change b=a at hcopy
      subst a
      have he : e=f := p.source_circle_injective b e f
        (Quotient.exact (hcc.trans hdd.symm))
      subst f
      rfl
    | inr b => exact False.elim (hnoTrace b hdd)
  | inr b => exact False.elim (hnoTrace b hcc)

/-- A source-only class with no middle has at most two physical nodes.
No slot-mate or moment assumption is needed for this classification. -/
theorem source_only_no_middle_class_card_le_two {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.circle) (hn : ¬HasMiddleClass p C)
    (hnoTrace : ∀ b : Fin K,circleClass p (Sum.inr b)≠C) :
    (PhysicalClassSupport p C).card≤2 := by
  have hinj := source_only_support_copy_injective p C hnoTrace
  have hsub : (PhysicalClassSupport p C).image (physicalCircleCopy τ) ⊆
      {rootedCircleFirst p C,rootedCircleLast p C} := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    have hcc := (mem_PhysicalClassSupport p C c).mp hc
    cases c with
    | inl c =>
      rcases c with ⟨a,e⟩
      have hm : C∈circleAt p a := (mem_circleAt_iff p a C).mpr
        ⟨sourceCircle τ a e,rfl,hcc⟩
      have he := no_middle_occurrence_first_or_last p C hn a hm
      simpa only [physicalCircleCopy,Finset.mem_insert,Finset.mem_singleton] using he
    | inr b => exact False.elim (hnoTrace b hcc)
  calc
    (PhysicalClassSupport p C).card=
        ((PhysicalClassSupport p C).image (physicalCircleCopy τ)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ ({rootedCircleFirst p C,rootedCircleLast p C} : Finset (Fin K)).card :=
      Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

theorem source_only_regular_class_card_le_two {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.circle) (hreg : RegularCircleClass p C)
    (hnoTrace : ∀ b : Fin K,circleClass p (Sum.inr b)≠C) :
    (PhysicalClassSupport p C).card≤2 :=
  source_only_no_middle_class_card_le_two p C hreg.1 hnoTrace

private theorem regular_nextIndex_ne_self {K : ℕ} (hK : 1 < K) (b : Fin K) :
    nextIndex b≠b := by
  intro he
  have hv := congrArg Fin.val he
  change (b.val+1)%K=b.val at hv
  by_cases hb : b.val+1 < K
  · rw [Nat.mod_eq_of_lt hb] at hv
    omega
  · have hlast : b.val+1=K := by omega
    rw [hlast,Nat.mod_self] at hv
    omega

/-- A regular trace-circle class contains exactly that one physical trace
node. No ordering between b and its cyclic successor is assumed. -/
theorem trace_class_singleton_of_regular {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hK : 1 < K) (b : Fin K)
    (hreg : RegularCircleClass p (circleClass p (Sum.inr b))) :
    ∀ c : TraceCircleIndex τ,circleClass p c=circleClass p (Sum.inr b) → c=Sum.inr b := by
  let C := circleClass p (Sum.inr b)
  have hb : C∈circleAt p b := (mem_circleAt_iff p b C).mpr ⟨outerCircle τ b 1,rfl,rfl⟩
  have hnext : Quotient.mk p.circle (outerCircle τ (nextIndex b) 0)=C :=
    (Quotient.sound (p.trace_boundary b)).symm
  have hn : C∈circleAt p (nextIndex b) := (mem_circleAt_iff p (nextIndex b) C).mpr
    ⟨outerCircle τ (nextIndex b) 0,rfl,hnext⟩
  have hne : b≠nextIndex b := (regular_nextIndex_ne_self hK b).symm
  have hcopy (a : Fin K) (ha : C∈circleAt p a) : a=b ∨ a=nextIndex b :=
    no_middle_occurrence_copy_of_two p C hreg.1 b (nextIndex b) hne hb hn a ha
  intro c hc
  cases c with
  | inl a =>
    rcases a with ⟨a,e⟩
    have he : Quotient.mk p.circle (sourceCircle τ a e)=C := hc
    have ha : C∈circleAt p a := (mem_circleAt_iff p a C).mpr ⟨sourceCircle τ a e,rfl,he⟩
    rcases hcopy a ha with hab | hab
    · subst a
      exact False.elim (hreg.2 ⟨b,1,e,rfl,he⟩)
    · subst a
      exact False.elim (hreg.2 ⟨nextIndex b,0,e,hnext,he⟩)
  | inr a =>
    have he : Quotient.mk p.circle (outerCircle τ a 1)=C := hc
    have ha : C∈circleAt p a := (mem_circleAt_iff p a C).mpr ⟨outerCircle τ a 1,rfl,he⟩
    rcases hcopy a ha with hab | hab
    · subst a
      rfl
    · subst a
      exact False.elim (p.outer_distinct (nextIndex b) (Quotient.exact (hnext.trans he.symm)))

theorem trace_class_support_eq_singleton_of_regular {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hK : 1 < K) (b : Fin K)
    (hreg : RegularCircleClass p (circleClass p (Sum.inr b))) :
    PhysicalClassSupport p (circleClass p (Sum.inr b))={Sum.inr b} := by
  ext c
  simp only [mem_PhysicalClassSupport,Finset.mem_singleton]
  exact ⟨trace_class_singleton_of_regular p hK b hreg c,fun h => h ▸ rfl⟩

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `exceptional_circle_support` -/

section

/-! # Literal physical circle cuts with one J+L charge per cut

Choose each source circle's own occurrence and each trace circle's outgoing
outer1 occurrence. First remove outgoing source-collision nodes. The
remaining copy/class representatives are injective, so their strict-middle
nodes inject into the actual middle-class tokens. Every class has at most
two remaining physical nodes. No cut-slot mate decoder is assumed here.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport OriginalEstimatesProof
open RootSkeleton

def canonicalCircleWitness {K : ℕ} (τ : Fin K → FramedShape) :
    TraceCircleIndex τ → CircleOccurrence τ
  | Sum.inl ⟨b,e⟩ => sourceCircle τ b e
  | Sum.inr b => outerCircle τ b 1

@[simp] theorem canonicalCircleWitness_copy {K : ℕ} (τ : Fin K → FramedShape)
    (c : TraceCircleIndex τ) : (canonicalCircleWitness τ c).1=physicalCircleCopy τ c := by
  cases c <;> rfl

@[simp] theorem canonicalCircleWitness_class {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (c : TraceCircleIndex τ) :
    Quotient.mk p.circle (canonicalCircleWitness τ c)=circleClass p c := by
  cases c <;> rfl

@[simp] theorem physicalCircle_canonicalCircleWitness {K : ℕ}
    (τ : Fin K → FramedShape) (c : TraceCircleIndex τ) :
    physicalCircle τ (canonicalCircleWitness τ c)=c := by
  cases c <;> rfl

theorem canonicalCircleWitness_injective {K : ℕ} (τ : Fin K → FramedShape) :
    Function.Injective (canonicalCircleWitness τ) := by
  intro c d h
  have hh := congrArg (physicalCircle τ) h
  simpa only [physicalCircle_canonicalCircleWitness] using hh

def OutgoingLossNode {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : TraceCircleIndex τ → Prop
  | Sum.inl _ => False
  | Sum.inr b => Quotient.mk p.circle (outerCircle τ b 1)∈sourceCirclesAt p b

noncomputable def outgoingLossNodes {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : Finset (TraceCircleIndex τ) := Finset.univ.filter (OutgoingLossNode p)

def CanonicalMiddleNode {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (c : TraceCircleIndex τ) : Prop :=
  ¬OutgoingLossNode p c ∧ circleClass p c∈middleCircleClasses p (physicalCircleCopy τ c)

noncomputable def canonicalMiddleNodes {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : Finset (TraceCircleIndex τ) := Finset.univ.filter (CanonicalMiddleNode p)

noncomputable def exceptionalPhysicalCircles {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : Finset (TraceCircleIndex τ) := outgoingLossNodes p ∪ canonicalMiddleNodes p

@[simp] theorem mem_outgoingLossNodes {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (c : TraceCircleIndex τ) : c∈outgoingLossNodes p ↔ OutgoingLossNode p c := by
  simp only [outgoingLossNodes,Finset.mem_filter,Finset.mem_univ,true_and]

@[simp] theorem mem_canonicalMiddleNodes {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (c : TraceCircleIndex τ) :
    c∈canonicalMiddleNodes p ↔ CanonicalMiddleNode p c := by
  simp only [canonicalMiddleNodes,Finset.mem_filter,Finset.mem_univ,true_and]

/-- After the outgoing loss deletion, a class has at most one canonical
representative in each copy, even though the full wrap is not injective. -/
theorem nonloss_copy_class_injective {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) {c d : TraceCircleIndex τ}
    (hc : ¬OutgoingLossNode p c) (hd : ¬OutgoingLossNode p d)
    (hcopy : physicalCircleCopy τ c=physicalCircleCopy τ d)
    (hclass : circleClass p c=circleClass p d) : c=d := by
  cases c with
  | inl c =>
    cases d with
    | inl d =>
      rcases c with ⟨b,e⟩
      rcases d with ⟨a,f⟩
      change b=a at hcopy
      subst a
      have he : e=f := p.source_circle_injective b e f (Quotient.exact hclass)
      subst f
      rfl
    | inr a =>
      rcases c with ⟨b,e⟩
      change b=a at hcopy
      subst a
      apply False.elim
      apply hd
      exact Finset.mem_image.mpr ⟨e,Finset.mem_univ _,hclass⟩
  | inr b =>
    cases d with
    | inl d =>
      rcases d with ⟨a,f⟩
      change b=a at hcopy
      subst a
      apply False.elim
      apply hc
      exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,hclass.symm⟩
    | inr a => exact congrArg Sum.inr hcopy

private theorem outgoingLossNodes_eq_image {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : outgoingLossNodes p=
      (Finset.univ.filter (fun b => Quotient.mk p.circle (outerCircle τ b 1)∈sourceCirclesAt p b)).image
        (fun b => (Sum.inr b : TraceCircleIndex τ)) := by
  ext c
  cases c <;> simp [outgoingLossNodes,OutgoingLossNode]

theorem outgoingLossNodes_card {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) :
    (outgoingLossNodes p).card=∑ b : Fin K,outerSourceIndicator p b 1 := by
  rw [outgoingLossNodes_eq_image,Finset.card_image_of_injective _ Sum.inr_injective]
  symm
  simpa only [outerSourceIndicator,Nat.cast_id] using
    (Finset.sum_boole (R := ℕ)
      (fun b => Quotient.mk p.circle (outerCircle τ b 1)∈sourceCirclesAt p b) Finset.univ)

theorem outgoingLossNodes_card_le_circleLoss {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : (outgoingLossNodes p).card≤∑ b : Fin K,circleLoss p b := by
  rw [outgoingLossNodes_card]
  apply Finset.sum_le_sum
  intro b _
  rw [circleLoss_eq_indicators]
  omega

abbrev MiddleCircleToken {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) :=
  Σ b : Fin K,{C : Quotient p.circle // C∈middleCircleClasses p b}

noncomputable def canonicalMiddleToken {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (c : canonicalMiddleNodes p) : MiddleCircleToken p :=
  ⟨physicalCircleCopy τ c.val,⟨circleClass p c.val,
    ((mem_canonicalMiddleNodes p c.val).mp c.property).2⟩⟩

theorem canonicalMiddleToken_injective {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : Function.Injective (canonicalMiddleToken p) := by
  intro c d h
  apply Subtype.ext
  have hc := ((mem_canonicalMiddleNodes p c.val).mp c.property).1
  have hd := ((mem_canonicalMiddleNodes p d.val).mp d.property).1
  apply nonloss_copy_class_injective p hc hd
  · exact congrArg Sigma.fst h
  · exact congrArg (fun z : MiddleCircleToken p => z.2.val) h

theorem canonicalMiddleNodes_card_le_middle {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : (canonicalMiddleNodes p).card≤∑ b : Fin K,(middleCircleClasses p b).card := by
  have h := Nat.card_le_card_of_injective (canonicalMiddleToken p) (canonicalMiddleToken_injective p)
  have ht : Nat.card (MiddleCircleToken p)=∑ b : Fin K,(middleCircleClasses p b).card := by
    rw [Nat.card_eq_fintype_card]
    simp only [MiddleCircleToken,Fintype.card_sigma,Fintype.card_coe]
  rw [ht] at h
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h

/-- Every actual physical cut is charged once, to J or to an outgoing part
of the literal within-copy loss L. Trace gluing introduces no extra cost. -/
theorem exceptionalPhysicalCircles_card_le {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : (exceptionalPhysicalCircles p).card≤
      (∑ b : Fin K,(middleCircleClasses p b).card)+(∑ b : Fin K,circleLoss p b) := by
  exact (Finset.card_union_le _ _).trans (by
    have hm := canonicalMiddleNodes_card_le_middle p
    have hl := outgoingLossNodes_card_le_circleLoss p
    omega)

theorem retained_physical_node_first_or_last {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (c : TraceCircleIndex τ) (hc : c∉exceptionalPhysicalCircles p) :
    physicalCircleCopy τ c=rootedCircleFirst p (circleClass p c) ∨
      physicalCircleCopy τ c=rootedCircleLast p (circleClass p c) := by
  have hL : ¬OutgoingLossNode p c := by
    intro h
    exact hc (Finset.mem_union_left _ ((mem_outgoingLossNodes p c).mpr h))
  have hM : circleClass p c∉middleCircleClasses p (physicalCircleCopy τ c) := by
    intro h
    exact hc (Finset.mem_union_right _ ((mem_canonicalMiddleNodes p c).mpr ⟨hL,h⟩))
  have hAt : circleClass p c∈circleAt p (physicalCircleCopy τ c) :=
    (mem_circleAt_iff p _ _).mpr
      ⟨canonicalCircleWitness τ c,canonicalCircleWitness_copy τ c,canonicalCircleWitness_class p c⟩
  have hf := circleFirst_le_of_mem p _ _ hAt
  have hl := circle_le_last_of_mem p _ _ hAt
  by_contra h
  have hmid : rootedCircleFirst p (circleClass p c)< physicalCircleCopy τ c ∧
      physicalCircleCopy τ c< rootedCircleLast p (circleClass p c) := by omega
  exact hM (Finset.mem_filter.mpr ⟨hAt,hmid⟩)

/-- Only the remaining physical nodes are bounded by two. Their actual
mates may still hit deleted nodes; no cut-slot lookup is inferred here. -/
theorem retained_physical_class_card_le_two {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.circle) :
    (PhysicalClassSupport p C \ exceptionalPhysicalCircles p).card≤2 := by
  let S := PhysicalClassSupport p C \ exceptionalPhysicalCircles p
  have hn (c : TraceCircleIndex τ) (hc : c∈S) : ¬OutgoingLossNode p c := by
    intro h
    exact (Finset.mem_sdiff.mp hc).2
      (Finset.mem_union_left _ ((mem_outgoingLossNodes p c).mpr h))
  have hinj : Set.InjOn (physicalCircleCopy τ) S := by
    intro c hc d hd he
    apply nonloss_copy_class_injective p (hn c hc) (hn d hd) he
    exact ((mem_PhysicalClassSupport p C c).mp (Finset.mem_sdiff.mp hc).1).trans
      ((mem_PhysicalClassSupport p C d).mp (Finset.mem_sdiff.mp hd).1).symm
  have hsub : S.image (physicalCircleCopy τ)⊆{rootedCircleFirst p C,rootedCircleLast p C} := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    have hclass := (mem_PhysicalClassSupport p C c).mp (Finset.mem_sdiff.mp hc).1
    have hf := retained_physical_node_first_or_last p c (Finset.mem_sdiff.mp hc).2
    simpa only [hclass,Finset.mem_insert,Finset.mem_singleton] using hf
  calc
    S.card=(S.image (physicalCircleCopy τ)).card := (Finset.card_image_of_injOn hinj).symm
    _≤({rootedCircleFirst p C,rootedCircleLast p C} : Finset (Fin K)).card := Finset.card_le_card hsub
    _≤2 := Finset.card_le_two

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
