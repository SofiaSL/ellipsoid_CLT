import graph.vertical.initial.exceptional_circle_support
import graph.vertical.initial.rooted.singleton_circle_bound
import graph.vertical.initial.forced_trace_seed
import graph.vertical.initial.global.middle_bookkeeping

/-!
# Budget ledger

This module collects the following parts, each in its own section:

- `singleton_partition`: Physical singleton classes split into copy singletons and trace seeds
- `budget_ledger`: Exact address ledger for circle continuation and initial root seeds
-/

/-! ## `singleton_partition` -/

section

/-! # Physical singleton classes split into copy singletons and trace seeds

For at least two trace copies, a source physical singleton is exactly a
class confined to one copy. A trace physical singleton supplies the
outgoing root's literal mate for free. No Wick-count estimate is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival OriginalEstimatesProof HorizontalSpaceSupport RootSkeleton

noncomputable def physicalSingletonClasses {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : Finset (Quotient p.circle) :=
  Finset.univ.filter (fun C => (PhysicalClassSupport p C).card=1)

noncomputable def traceSingletonCopies {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : Finset (Fin K) :=
  Finset.univ.filter (fun b => (PhysicalClassSupport p (circleClass p (Sum.inr b))).card=1)

@[simp] theorem mem_physicalSingletonClasses {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.circle) :
    C∈physicalSingletonClasses p ↔ (PhysicalClassSupport p C).card=1 := by
  simp only [physicalSingletonClasses,Finset.mem_filter,Finset.mem_univ,true_and]

@[simp] theorem mem_traceSingletonCopies {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) :
    b∈traceSingletonCopies p ↔
      (PhysicalClassSupport p (circleClass p (Sum.inr b))).card=1 := by
  simp only [traceSingletonCopies,Finset.mem_filter,Finset.mem_univ,true_and]

theorem physical_class_support_nonempty {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.circle) : (PhysicalClassSupport p C).Nonempty := by
  induction C using Quotient.inductionOn with
  | h x =>
    exact ⟨physicalCircle τ x,(mem_PhysicalClassSupport p _ _).mpr
      (circleClass_physicalCircle p x)⟩

theorem traceSingletonCopies_class_unique {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (hb : b∈traceSingletonCopies p) :
    ∀ c : TraceCircleIndex τ,circleClass p c=circleClass p (Sum.inr b) → c=Sum.inr b := by
  obtain ⟨d,hd⟩ := Finset.card_eq_one.mp ((mem_traceSingletonCopies p b).mp hb)
  have hbmem : (Sum.inr b : TraceCircleIndex τ)∈PhysicalClassSupport p (circleClass p (Sum.inr b)) :=
    (mem_PhysicalClassSupport p _ _).mpr rfl
  have hbd : (Sum.inr b : TraceCircleIndex τ)=d := by
    rw [hd] at hbmem
    exact Finset.mem_singleton.mp hbmem
  intro c hc
  have hcmem := (mem_PhysicalClassSupport p _ c).mpr hc
  rw [hd] at hcmem
  exact (Finset.mem_singleton.mp hcmem).trans hbd.symm

private theorem confined_class_is_copy_singleton
    {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.circle) (b : Fin K)
    (hconf : ∀ x : CircleOccurrence τ,Quotient.mk p.circle x=C → x.1=b) :
    C∈singletonCircles p := by
  have hfmem : C∈circleAt p (rootedCircleFirst p C) := by
    apply (circleAt_mem_appearanceBlocks p _ C).mpr
    exact Finset.min'_mem _ (appearanceBlocks_nonempty p.circle Sigma.fst C)
  have hlmem : C∈circleAt p (rootedCircleLast p C) := by
    apply (circleAt_mem_appearanceBlocks p _ C).mpr
    exact Finset.max'_mem _ (appearanceBlocks_nonempty p.circle Sigma.fst C)
  obtain ⟨x,hxf,hxC⟩ := (mem_circleAt_iff p _ C).mp hfmem
  obtain ⟨y,hyl,hyC⟩ := (mem_circleAt_iff p _ C).mp hlmem
  have hf : rootedCircleFirst p C=b := hxf.symm.trans (hconf x hxC)
  have hl : rootedCircleLast p C=b := hyl.symm.trans (hconf y hyC)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf.trans hl.symm⟩

/-- No outer occurrence can have the same physical node as a source node.
A physical source singleton is therefore confined to that source's copy. -/
theorem source_physical_singleton_is_copy_singleton
    {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.circle) (b : Fin K)
    (e : Fin ((τ b).interior+2))
    (hS : PhysicalClassSupport p C={Sum.inl ⟨b,e⟩}) :
    C∈singletonCircles p := by
  apply confined_class_is_copy_singleton p C b
  intro x hx
  have hp : physicalCircle τ x=Sum.inl ⟨b,e⟩ := by
    have hm : physicalCircle τ x∈PhysicalClassSupport p C :=
      (mem_PhysicalClassSupport p C _).mpr ((circleClass_physicalCircle p x).trans hx)
    rw [hS] at hm
    exact Finset.mem_singleton.mp hm
  rcases x with ⟨a,x⟩
  cases x with
  | inl f => exact congrArg Sigma.fst (Sum.inl.inj hp)
  | inr u =>
    fin_cases u
    · change (Sum.inr ((traceSuccessor K).symm a) : TraceCircleIndex τ)=Sum.inl ⟨b,e⟩ at hp
      cases hp
    · change (Sum.inr a : TraceCircleIndex τ)=Sum.inl ⟨b,e⟩ at hp
      cases hp

/-- In the other direction, trace gluing excludes every outer port from a
copy singleton; original source injectivity leaves one physical source node. -/
theorem copy_singleton_physical_support {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hK : 1< K) (C : Quotient p.circle) (hC : C∈singletonCircles p) :
    ∃ (b : Fin K) (e : Fin ((τ b).interior+2)),
      PhysicalClassSupport p C={Sum.inl ⟨b,e⟩} := by
  let b := rootedCircleFirst p C
  have hat : C∈singletonCirclesAt p b := singletonCircles_mem_at_first p C hC
  obtain ⟨e,he⟩ := singletonCirclesAt_source_representative p hK b C hat
  refine ⟨b,e,?_⟩
  ext d
  constructor
  · intro hd
    have hdc := (mem_PhysicalClassSupport p C d).mp hd
    cases d with
    | inl d =>
      rcases d with ⟨a,f⟩
      have hab : a=b := singletonCirclesAt_confined p b C hat (sourceCircle τ a f) hdc
      subst a
      have hfe : f=e := p.source_circle_injective b f e (Quotient.exact (hdc.trans he.symm))
      subst f
      exact Finset.mem_singleton.mpr rfl
    | inr a =>
      exact False.elim (confined_circle_not_outer p hK b C
        (singletonCirclesAt_confined p b C hat) a 1 hdc)
  · intro hd
    have hd' := Finset.mem_singleton.mp hd
    subst d
    exact (mem_PhysicalClassSupport p C _).mpr he

private theorem trace_singleton_image_injective
    {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) :
    Set.InjOn (fun b : Fin K => circleClass p (Sum.inr b)) (traceSingletonCopies p) := by
  intro b hb c _ he
  exact (Sum.inr.inj (traceSingletonCopies_class_unique p b hb (Sum.inr c) he.symm)).symm

theorem physicalSingletonClasses_eq {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hK : 1< K) :
    physicalSingletonClasses p=singletonCircles p ∪
      (traceSingletonCopies p).image (fun b => circleClass p (Sum.inr b)) := by
  ext C
  constructor
  · intro hC
    obtain ⟨d,hd⟩ := Finset.card_eq_one.mp ((mem_physicalSingletonClasses p C).mp hC)
    cases d with
    | inl d =>
      rcases d with ⟨b,e⟩
      exact Finset.mem_union_left _ (source_physical_singleton_is_copy_singleton p C b e hd)
    | inr b =>
      have hm : (Sum.inr b : TraceCircleIndex τ)∈PhysicalClassSupport p C := by rw [hd];simp
      have hbC := (mem_PhysicalClassSupport p C _).mp hm
      have hb : b∈traceSingletonCopies p := by
        apply (mem_traceSingletonCopies p b).mpr
        rw [hbC]
        exact (mem_physicalSingletonClasses p C).mp hC
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,hb,hbC⟩)
  · intro hC
    rcases Finset.mem_union.mp hC with hC | hC
    · obtain ⟨b,e,he⟩ := copy_singleton_physical_support p hK C hC
      apply (mem_physicalSingletonClasses p C).mpr
      rw [he]
      simp
    · obtain ⟨b,hb,hbC⟩ := Finset.mem_image.mp hC
      apply (mem_physicalSingletonClasses p C).mpr
      rw [←hbC]
      exact (mem_traceSingletonCopies p b).mp hb

theorem copy_singletons_disjoint_trace_singletons
    {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (hK : 1< K) :
    Disjoint (singletonCircles p)
      ((traceSingletonCopies p).image (fun b => circleClass p (Sum.inr b))) := by
  apply Finset.disjoint_left.mpr
  intro C hC ht
  obtain ⟨b,_,hbC⟩ := Finset.mem_image.mp ht
  have hat := singletonCircles_mem_at_first p C hC
  exact confined_circle_not_outer p hK (rootedCircleFirst p C) C
    (singletonCirclesAt_confined p _ C hat) b 1 hbC

/-- This is an EXACT partition; source singleton classes are counted by
copy singletons, and only trace singletons supply the additional term. -/
theorem physicalSingletonClasses_card {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hK : 1< K) :
    (physicalSingletonClasses p).card=
      (singletonCircles p).card+(traceSingletonCopies p).card := by
  rw [physicalSingletonClasses_eq p hK,
    Finset.card_union_of_disjoint (copy_singletons_disjoint_trace_singletons p hK),
    Finset.card_image_of_injOn (trace_singleton_image_injective p)]

/-- Each singleton trace node gives the exact outgoing original root mate.
Distinct flags refer to distinct outgoing copies. -/
theorem traceSingletonCopies_forces_outgoing_mate
    {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ)
    (W : Pairing p (fun _ => 0)) (b : Fin K) (hb : b∈traceSingletonCopies p) :
    W.val.val (traceSlot τ b false)=traceSlot τ b true :=
  trace_singleton_forces_actual_edge p W b (traceSingletonCopies_class_unique p b hb)

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `budget_ledger` -/

section

/-! # Exact address ledger for circle continuation and initial root seeds

A class with c physical circles contributes c-2 positive continuation
cells. The unused J+L budget is exactly one cell per copy without a forced
outgoing singleton-trace seed. This is finite cardinal bookkeeping, not an
assumed pairing count or a probability estimate.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival OriginalEstimatesProof HorizontalSpaceSupport RootSkeleton

noncomputable def circleContinuationCost {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : ℕ :=
  ∑ C : Quotient p.circle,((PhysicalClassSupport p C).card-2)

noncomputable def rootCrossSeedCopies {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : Finset (Fin K) :=
  Finset.univ\traceSingletonCopies p

theorem physicalClassSupport_sum_card {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) :
    (∑ C : Quotient p.circle,(PhysicalClassSupport p C).card)=
      Nat.card (TraceCircleIndex τ) := by
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (TraceCircleIndex τ))
    (Finset.univ : Finset (Quotient p.circle)) (circleClass p)
  simpa only [PhysicalClassSupport,Finset.mem_univ,Finset.filter_true,
    Finset.card_univ,Nat.card_eq_fintype_card] using h

theorem physicalCircleCount {K : ℕ} (τ : Fin K → FramedShape) :
    Nat.card (TraceCircleIndex τ)=(∑ b : Fin K,((τ b).interior+2))+K := by
  simp only [TraceCircleIndex,SourceCircleIndex,Nat.card_eq_fintype_card,
    Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]

/-- Singleton physical classes are the exact correction when two endpoint
cells are subtracted from each nonempty class. -/
theorem circleContinuationCost_identity {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) :
    circleContinuationCost p+2*Nat.card (Quotient p.circle)=
      Nat.card (TraceCircleIndex τ)+(physicalSingletonClasses p).card := by
  have hpoint (C : Quotient p.circle) :
      ((PhysicalClassSupport p C).card-2)+2=
        (PhysicalClassSupport p C).card+
          (if (PhysicalClassSupport p C).card=1 then 1 else 0) := by
    have hn : 0<(PhysicalClassSupport p C).card :=
      Finset.card_pos.mpr (physical_class_support_nonempty p C)
    by_cases h1 : (PhysicalClassSupport p C).card=1
    · simp only [h1,ite_true]
    · simp only [ite_eq_right h1]
      omega
  have hs := Finset.sum_congr rfl
    (fun C (_ : C∈(Finset.univ : Finset (Quotient p.circle))) => hpoint C)
  have hsingle :
      (∑ C : Quotient p.circle,if (PhysicalClassSupport p C).card=1 then (1 : ℕ) else 0)=
        (physicalSingletonClasses p).card := by
    simpa only [physicalSingletonClasses,Nat.cast_id] using
      Finset.sum_boole (R := ℕ) (fun C : Quotient p.circle =>
        (PhysicalClassSupport p C).card=1) Finset.univ
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  rw [physicalClassSupport_sum_card p,hsingle] at hs
  simpa only [circleContinuationCost,Nat.card_eq_fintype_card,Nat.mul_comm,Nat.cast_id] using hs

theorem circle_appearance_physical_identity {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) :
    (∑ b : Fin K,(middleCircleClasses p b).card)+(∑ b : Fin K,circleLoss p b)+
        2*Nat.card (Quotient p.circle)=
      Nat.card (TraceCircleIndex τ)+K+(singletonCircles p).card := by
  have hm := middleCircleClasses_global_identity p
  have hlocal : (∑ b : Fin K,(circleAt p b).card)+(∑ b : Fin K,circleLoss p b)=
      (∑ b : Fin K,((τ b).interior+2))+2*K := by
    calc
      _ = ∑ b : Fin K,((circleAt p b).card+circleLoss p b) :=
        Finset.sum_add_distrib.symm
      _ = ∑ b : Fin K,((τ b).interior+2+2) :=
        Finset.sum_congr rfl (fun b _ => circleAt_card_add_circleLoss p b)
      _ = _ := by rw [Finset.sum_add_distrib];simp [Nat.mul_comm]
  have hn := physicalCircleCount τ
  omega

theorem traceSingletonCopies_card_le {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : (traceSingletonCopies p).card≤ K := by
  exact (Finset.card_le_card (Finset.subset_univ (traceSingletonCopies p))).trans_eq (by simp)

/-- Exact conservative root-seed flags: outgoing singleton trace copies
already have forced actual mates and are omitted. -/
theorem rootCrossSeedCopies_card {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) :
    (rootCrossSeedCopies p).card=K-(traceSingletonCopies p).card := by
  rw [rootCrossSeedCopies,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp

/-- The same J+L cells pay BOTH positive circle continuation and the initial
root-copy cross seeds. No excess deficit hypothesis is needed. -/
theorem circle_continuation_and_root_seed_ledger {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hK : 1< K) :
    circleContinuationCost p+(K-(traceSingletonCopies p).card)=
      (∑ b : Fin K,(middleCircleClasses p b).card)+(∑ b : Fin K,circleLoss p b) := by
  have hb := circleContinuationCost_identity p
  have ha := circle_appearance_physical_identity p
  have ht := physicalSingletonClasses_card p hK
  have hcap := traceSingletonCopies_card_le p
  omega

theorem circle_continuation_and_root_seed_flags {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hK : 1< K) :
    circleContinuationCost p+(rootCrossSeedCopies p).card=
      (∑ b : Fin K,(middleCircleClasses p b).card)+(∑ b : Fin K,circleLoss p b) := by
  rw [rootCrossSeedCopies_card]
  exact circle_continuation_and_root_seed_ledger p hK

/-- Any genuinely unseeded subset avoiding the forced trace flags needs no
more cells than the explicit conservative flag family. -/
theorem root_seed_subset_card_le {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (U : Finset (Fin K))
    (hU : ∀ b∈U,b∉traceSingletonCopies p) :
    U.card≤ K-(traceSingletonCopies p).card := by
  rw [←rootCrossSeedCopies_card]
  apply Finset.card_le_card
  intro b hb
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hU b hb⟩

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
