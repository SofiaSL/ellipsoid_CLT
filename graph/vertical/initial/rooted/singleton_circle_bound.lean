import graph.vertical.initial.structural_inflation
import graph.vertical.initial.rooted.trace_count
import graph.vertical.initial.rooted.trace_directions
import graph.vertical.initial.rooted.mate_directions

/-!
# Singleton circle bound

This module collects the following parts, each in its own section:

- `old_external`: Every old source slot leaves a fresh-root copy
- `singleton_circle_bound`: Singleton rooted circle classes pay actual repeated-root debt
-/

/-! ## `old_external` -/

section

/-! # Every old source slot leaves a fresh-root copy -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival

theorem fresh_old_source_slot_external {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (b : Fin K)
    (hfresh : ¬RootIsOld p b) (e : Fin ((τ b).interior+2))
    (x : SourceCircleSlots (τ b) e) :
    (W.val.val (sourceCircleSlot τ k b e x)).1.1 ≠ b := by
  intro hcopy
  have hs := congrArg Prod.fst (W.property (sourceCircleSlot τ k b e x))
  have hc := congrArg Prod.snd (W.property (sourceCircleSlot τ k b e x))
  have hne := W.val.property.2 (sourceCircleSlot τ k b e x)
  change Quotient.mk p.square (factorRow τ (W.val.val (sourceCircleSlot τ k b e x)).1)=
    Quotient.mk p.square (Sum.inl ⟨b,x.1⟩) at hs
  change Quotient.mk p.circle (factorCircle τ (W.val.val (sourceCircleSlot τ k b e x)).1)=
    Quotient.mk p.circle (sourceCircle τ b e) at hc
  rcases hm : W.val.val (sourceCircleSlot τ k b e x) with ⟨⟨d,f⟩,r⟩
  rw [hm] at hcopy hs hc hne
  change d=b at hcopy
  subst d
  cases f with
  | inl z =>
    have hq : z.1=x.1 := p.source_square_injective b z.1 x.1 (Quotient.exact hs)
    have he : z.2=e := p.source_circle_injective b z.2 e (Quotient.exact hc)
    apply hne
    change (⟨b,Sum.inl z⟩ : CopyFactor τ)=⟨b,Sum.inl (x.1,e)⟩
    exact congrArg (fun z => (⟨b,Sum.inl z⟩ : CopyFactor τ)) (Prod.ext hq he)
  | inr u =>
    exact hfresh ⟨x.1,p.square.symm (Quotient.exact hs)⟩

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `singleton_circle_bound` -/

section

/-! # Singleton rooted circle classes pay actual repeated-root debt

For more than one chronological copy, trace gluing prevents a confined
circle class from containing any outer port. Its source-circle representative
has all old mates local. The proved local debt budget then gives at most one
singleton per repeated-root copy, and none in any fresh sector.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport OriginalEstimatesProof

private theorem rooted_nextIndex_ne_self {K : ℕ} (hK : 1 < K) (b : Fin K) :
    nextIndex b ≠ b := by
  intro he
  have hv := congrArg Fin.val he
  change (b.val+1)%K=b.val at hv
  by_cases hb : b.val+1 < K
  · rw [Nat.mod_eq_of_lt hb] at hv
    omega
  · have hlast : b.val+1=K := by omega
    rw [hlast,Nat.mod_self] at hv
    omega

private theorem rooted_previous_copy {K : ℕ} (hK : 1 < K) (b : Fin K) :
    ∃ a : Fin K,nextIndex a=b := by
  by_cases hb : b.val=0
  · refine ⟨⟨K-1,by omega⟩,?_⟩
    apply Fin.ext
    change (K-1+1)%K=b.val
    rw [show K-1+1=K by omega,Nat.mod_self,hb]
  · refine ⟨⟨b.val-1,by omega⟩,?_⟩
    apply Fin.ext
    change (b.val-1+1)%K=b.val
    rw [show b.val-1+1=b.val by omega,Nat.mod_eq_of_lt b.isLt]

/-- First=last=b forces every occurrence of the class to lie in copy b. -/
theorem singletonCirclesAt_confined {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (C : Quotient p.circle)
    (hC : C∈singletonCirclesAt p b) (x : CircleOccurrence τ)
    (hx : Quotient.mk p.circle x=C) : x.1=b := by
  have hh := (Finset.mem_filter.mp hC).2
  have hmem : C∈circleAt p x.1 := (mem_circleAt_iff p x.1 C).mpr ⟨x,rfl,hx⟩
  have hfirst := circleFirst_le_of_mem p x.1 C hmem
  have hlast := circle_le_last_of_mem p x.1 C hmem
  rw [hh.1] at hfirst
  rw [hh.2] at hlast
  exact le_antisymm hlast hfirst

/-- A class confined to a copy cannot contain either outer trace port. -/
theorem confined_circle_not_outer {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hK : 1 < K) (b : Fin K) (C : Quotient p.circle)
    (hconf : ∀ x : CircleOccurrence τ,Quotient.mk p.circle x=C → x.1=b)
    (a : Fin K) (u : Fin 2) (hu : Quotient.mk p.circle (outerCircle τ a u)=C) : False := by
  have ha : a=b := hconf (outerCircle τ a u) hu
  subst a
  fin_cases u
  · obtain ⟨a,ha⟩ := rooted_previous_copy hK b
    have htrace : Quotient.mk p.circle (outerCircle τ a 1)=
        Quotient.mk p.circle (outerCircle τ b 0) := by
      simpa only [ha] using Quotient.sound (p.trace_boundary a)
    have hab : a=b := hconf (outerCircle τ a 1) (htrace.trans hu)
    exact rooted_nextIndex_ne_self hK b (by simpa only [hab] using ha)
  · have hc : Quotient.mk p.circle (outerCircle τ (nextIndex b) 0)=C :=
      (Quotient.sound (p.trace_boundary b)).symm.trans hu
    exact rooted_nextIndex_ne_self hK b (hconf _ hc)

/-- Every singleton circle class has an actual original source-circle
representative in its sole chronological copy. -/
theorem singletonCirclesAt_source_representative {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hK : 1 < K) (b : Fin K) (C : Quotient p.circle)
    (hC : C∈singletonCirclesAt p b) :
    ∃ e : Fin ((τ b).interior+2),Quotient.mk p.circle (sourceCircle τ b e)=C := by
  obtain ⟨⟨a,u⟩,ha,hu⟩ := (mem_circleAt_iff p b C).mp (Finset.mem_filter.mp hC).1
  change a=b at ha
  subst a
  cases u with
  | inl e => exact ⟨e,hu⟩
  | inr u => exact False.elim (confined_circle_not_outer p hK b C
      (singletonCirclesAt_confined p b C hC) b u hu)

private theorem canonical_marked {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (hm : AllSectorMarked p k) :
    ∀ b,Marked (τ b) (k b) (p.canonicalLabeling.rootRow b)
      (p.canonicalLabeling.sourceRows b) (p.canonicalLabeling.sourceCircles b)
      (p.canonicalLabeling.outerLeft b) (p.canonicalLabeling.outerRight b) := by
  intro b
  apply (p.canonicalLabeling.marked_iff k b).mpr
  simpa only [Pattern.canonicalLabeling_pattern] using hm b

/-- Class confinement gives the weaker old-mate locality predicate needed
by the checked local source-circle debt argument. -/
theorem confined_source_circle_matesLocal {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (b : Fin K)
    (e : Fin ((τ b).interior+2))
    (hconf : ∀ x : CircleOccurrence τ,p.circle.r x (sourceCircle τ b e) → x.1=b) :
    CircleMatesLocal τ k p.canonicalLabeling.rootRow p.canonicalLabeling.sourceRows
      p.canonicalLabeling.sourceCircles p.canonicalLabeling.outerLeft
      p.canonicalLabeling.outerRight (p.canonicalPairing k W) b e := by
  intro x
  let l := p.canonicalLabeling
  have hc := congrArg Prod.snd ((p.canonicalPairing k W).property
    (sourceCircleSlot τ k b e x))
  have hleft := congrFun l.copyCoordinate_eq_numericCoordinate
    ((p.canonicalPairing k W).val.val (sourceCircleSlot τ k b e x)).1
  have hright := congrFun l.copyCoordinate_eq_numericCoordinate (sourceCircleSlot τ k b e x).1
  have hc' := (congrArg Prod.snd hleft).symm.trans (hc.trans (congrArg Prod.snd hright))
  change l.circle (factorCircle τ ((p.canonicalPairing k W).val.val
    (sourceCircleSlot τ k b e x)).1)=l.circle (sourceCircle τ b e) at hc'
  have hrel : l.pattern.circle.r (factorCircle τ ((p.canonicalPairing k W).val.val
      (sourceCircleSlot τ k b e x)).1) (sourceCircle τ b e) := hc'
  have hl : l.pattern=p := Pattern.canonicalLabeling_pattern p
  rw [hl] at hrel
  simpa only [factorCircle_copy] using hconf _ hrel

/-- A confined source-circle class belongs to a repeated sector. -/
theorem confined_source_circle_sector_zero {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (b : Fin K) (e : Fin ((τ b).interior+2))
    (he : ∀ x : CircleOccurrence τ,p.circle.r x (sourceCircle τ b e) → x.1=b) : k b=0 :=
  (local_source_circle_is_repeated_boundary τ k p.canonicalLabeling.rootRow
    p.canonicalLabeling.sourceRows p.canonicalLabeling.sourceCircles
    p.canonicalLabeling.outerLeft p.canonicalLabeling.outerRight (p.canonicalPairing k W)
    hshape p.canonicalLabeling.outer_distinct (canonical_marked p k hm) b e
    (confined_source_circle_matesLocal p k W b e he)).1

/-- Two confined source circles in one copy coincide, by the actual
horizontal endpoint nonincidence and original-color mate budget. -/
theorem confined_source_circles_same_copy_eq {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (b : Fin K) (e f : Fin ((τ b).interior+2))
    (he : ∀ x : CircleOccurrence τ,p.circle.r x (sourceCircle τ b e) → x.1=b)
    (hf : ∀ x : CircleOccurrence τ,p.circle.r x (sourceCircle τ b f) → x.1=b) : e=f :=
  local_source_circles_same_copy_eq τ k p.canonicalLabeling.rootRow
    p.canonicalLabeling.sourceRows p.canonicalLabeling.sourceCircles
    p.canonicalLabeling.outerLeft p.canonicalLabeling.outerRight (p.canonicalPairing k W)
    hshape p.canonicalLabeling.outer_distinct (canonical_marked p k hm) b e f
    (confined_source_circle_matesLocal p k W b e he)
    (confined_source_circle_matesLocal p k W b f hf)

private theorem singleton_source_confined {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (C : Quotient p.circle)
    (hC : C∈singletonCirclesAt p b) (e : Fin ((τ b).interior+2))
    (he : Quotient.mk p.circle (sourceCircle τ b e)=C) :
    ∀ x : CircleOccurrence τ,p.circle.r x (sourceCircle τ b e) → x.1=b := by
  intro x hx
  exact singletonCirclesAt_confined p b C hC x ((Quotient.sound hx).trans he)

/-- Each singleton class is charged to an actual repeated-root copy. -/
theorem singletonCirclesAt_sector_zero {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1 < K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (b : Fin K) (C : Quotient p.circle) (hC : C∈singletonCirclesAt p b) : k b=0 := by
  obtain ⟨e,he⟩ := singletonCirclesAt_source_representative p hK b C hC
  exact confined_source_circle_sector_zero p k W hshape hm b e
    (singleton_source_confined p b C hC e he)

/-- There is at most one singleton class at any fixed copy. -/
theorem singletonCirclesAt_subsingleton {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1 < K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (b : Fin K) {C D : Quotient p.circle}
    (hC : C∈singletonCirclesAt p b) (hD : D∈singletonCirclesAt p b) : C=D := by
  obtain ⟨e,he⟩ := singletonCirclesAt_source_representative p hK b C hC
  obtain ⟨f,hf⟩ := singletonCirclesAt_source_representative p hK b D hD
  have hef := confined_source_circles_same_copy_eq p k W hshape hm b e f
    (singleton_source_confined p b C hC e he) (singleton_source_confined p b D hD f hf)
  exact he.symm.trans ((congrArg (fun u => Quotient.mk p.circle (sourceCircle τ b u)) hef).trans hf)

/-- The exact local singleton debt is at most the repeated-sector indicator. -/
theorem singletonCirclesAt_card_le_repeatIndicator {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1 < K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) (b : Fin K) :
    (singletonCirclesAt p b).card ≤ repeatIndicator k b := by
  by_cases hk : k b=0
  · simp only [repeatIndicator,hk,ite_true]
    exact Finset.card_le_one.mpr (fun C hC D hD =>
      singletonCirclesAt_subsingleton p k W hK hshape hm b hC hD)
  · have hempty : singletonCirclesAt p b=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro C hC
      exact hk (singletonCirclesAt_sector_zero p k W hK hshape hm b C hC)
    simp only [hempty,Finset.card_empty,repeatIndicator,hk,ite_false,le_refl]

/-- A globally singleton class belongs to the local singleton set at its
unique first/last copy. -/
theorem singletonCircles_mem_at_first {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (C : Quotient p.circle) (hC : C∈singletonCircles p) :
    C∈singletonCirclesAt p (rootedCircleFirst p C) := by
  have heq := (Finset.mem_filter.mp hC).2
  obtain ⟨x,hx⟩ := Quotient.mk_surjective (s := p.circle) C
  have hmem : C∈circleAt p x.1 := (mem_circleAt_iff p x.1 C).mpr ⟨x,rfl,hx⟩
  have hfirst := circleFirst_le_of_mem p x.1 C hmem
  have hlast := circle_le_last_of_mem p x.1 C hmem
  rw [←heq] at hlast
  have hcopy : x.1=rootedCircleFirst p C := le_antisymm hlast hfirst
  apply Finset.mem_filter.mpr
  exact ⟨(mem_circleAt_iff p _ C).mpr ⟨x,hcopy,hx⟩,rfl,heq.symm⟩

/-- The total actual singleton-circle debt injects into the repeated-root
copies; no weighted dimension gap is assumed. -/
theorem singletonCircles_card_le_repeatedCopies {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (hK : 1 < K)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k) :
    (singletonCircles p).card ≤ Nat.card (RepeatedCopy k) := by
  classical
  let f : {C : Quotient p.circle // C∈singletonCircles p} → RepeatedCopy k :=
    fun C => ⟨rootedCircleFirst p C.val,singletonCirclesAt_sector_zero p k W hK hshape hm
      (rootedCircleFirst p C.val) C.val (singletonCircles_mem_at_first p C.val C.property)⟩
  have hf : Function.Injective f := by
    intro C D h
    have hb : rootedCircleFirst p C.val=rootedCircleFirst p D.val := congrArg Subtype.val h
    apply Subtype.ext
    apply singletonCirclesAt_subsingleton p k W hK hshape hm (rootedCircleFirst p C.val)
    · exact singletonCircles_mem_at_first p C.val C.property
    · rw [hb]
      exact singletonCircles_mem_at_first p D.val D.property
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective f hf

end EllipsoidFitting.Graph.InitialRootedWick

end
