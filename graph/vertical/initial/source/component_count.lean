import graph.vertical.initial.source.row_pruning
import graph.vertical.initial.structural_inflation
import graph.physical.wick_transport

/-!
# Component count

This module collects the following parts, each in its own section:

- `circle_continuation`: Source-circle continuation without another target address
- `component_decoder`: Actual one-seed reconstruction of a pruned old-source component
- `component_count`: Finite-image count for genuine pruned source-component mate data
-/

/-! ## `circle_continuation` -/

section

/-! # Source-circle continuation without another target address

Normal old row fibers transport all original slots. At a source circle
with exactly two old source occurrences, the known preceding mate forces
the target copy and target circle. A column of weight at most two then
forces the next old row and its entering mate, across two different rooted
patterns. Outer ports are allowed to coincide with these source classes.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport BipartiteShape

abbrev OldSourceCircle {K : ℕ} (τ : Fin K → FramedShape) :=
  Σ b : Fin K,Fin ((τ b).interior+2)

def oldSourceCircle {K : ℕ} (τ : Fin K → FramedShape)
    (z : OldSourceCircle τ) : CircleOccurrence τ := sourceCircle τ z.1 z.2

structure TwoSourceCircleClass {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (a b : OldSourceCircle τ) : Prop where
  distinct : a≠b
  classifies : ∀ z : OldSourceCircle τ,
    p.circle.r (oldSourceCircle τ z) (oldSourceCircle τ a) ↔ z=a ∨ z=b

noncomputable def sourceCircleClassSupport {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (a : OldSourceCircle τ) : Finset (OldSourceCircle τ) :=
  Finset.univ.filter (fun z => p.circle.r (oldSourceCircle τ z) (oldSourceCircle τ a))

/-- Normality counts only physical old source-circle occurrences, allowing
same-copy outer identifications to remain in the root skeleton. -/
noncomputable def SourceCircleNormal {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (a : OldSourceCircle τ) : Prop :=
  (sourceCircleClassSupport p a).card≤2

theorem twoSourceCircleClass_of_normal {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (a b : OldSourceCircle τ) (hn : SourceCircleNormal p a)
    (hne : a≠b) (hb : p.circle.r (oldSourceCircle τ b) (oldSourceCircle τ a)) :
    TwoSourceCircleClass p a b := by
  have ha : a∈sourceCircleClassSupport p a := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.circle.refl _⟩
  have hb' : b∈sourceCircleClassSupport p a := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
  have hsub : ({a,b} : Finset (OldSourceCircle τ))⊆sourceCircleClassSupport p a := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hz | hz
    · exact hz ▸ ha
    · exact (Finset.mem_singleton.mp hz) ▸ hb'
  have heq : ({a,b} : Finset (OldSourceCircle τ))=sourceCircleClassSupport p a :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_pair hne]
      exact hn)
  refine ⟨hne,?_⟩
  intro z
  have hm : p.circle.r (oldSourceCircle τ z) (oldSourceCircle τ a) ↔
      z∈sourceCircleClassSupport p a := by
    simp only [sourceCircleClassSupport,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [hm,←heq]
  simp only [Finset.mem_insert,Finset.mem_singleton]

/-- Old-to-old actual mates necessarily cross copies, solely by the old
source injections and original Hermite color restriction. -/
theorem source_old_mate_copy_ne {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (i j : Fin K) (a : Fin (τ i).squares) (r : Fin (τ j).squares)
    (s : VerticalRootPairGramWick.SourceRowSlots (τ i) a) (t : VerticalRootPairGramWick.SourceRowSlots (τ j) r)
    (hknown : W.val.val (sourceRowSlot τ k i a s)=sourceRowSlot τ k j r t) : i≠j := by
  intro hij
  subst j
  have hr := congrArg Prod.fst (W.property (sourceRowSlot τ k i a s))
  rw [hknown] at hr
  have hrows : r=a := p.source_square_injective i r a (Quotient.exact hr)
  apply source_slot_mate_row_ne_self p k W i a s
  rw [hknown]
  change (Sum.inl ⟨i,r⟩ : RowOccurrence τ)=Sum.inl ⟨i,a⟩
  exact congrArg (fun r => (Sum.inl ⟨i,r⟩ : RowOccurrence τ)) hrows

theorem TwoOldRowClass.copy_ne {K : ℕ} {τ : Fin K → FramedShape}
    {p : Pattern τ} {a b : OldRow τ} (h : TwoOldRowClass p a b) : a.1≠b.1 := by
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  intro hij
  change i=j at hij
  subst j
  have hba := (h.classifies (Sum.inl ⟨i,b⟩)).mpr (Or.inr rfl)
  have hrows : b=a := p.source_square_injective i b a hba
  exact h.distinct (by cases hrows;rfl)

theorem sourceRowMate_target_circle {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (a b : OldRow τ) (hrow : TwoOldRowClass p a b)
    (c d : OldSourceCircle τ) (hcircle : TwoSourceCircleClass p c d)
    (x : VerticalRootPairGramWick.SourceRowSlots (τ a.1) a.2)
    (hx : (⟨a.1,x.1⟩ : OldSourceCircle τ)=c) :
    (⟨b.1,(sourceRowMateEquiv p k W a b hrow x).1⟩ : OldSourceCircle τ)=d := by
  have hm := sourceRowMateEquiv_circle p k W a b hrow x
  change p.circle.r
    (oldSourceCircle τ ⟨b.1,(sourceRowMateEquiv p k W a b hrow x).1⟩)
    (oldSourceCircle τ ⟨a.1,x.1⟩) at hm
  rw [hx] at hm
  rcases (hcircle.classifies _).mp hm with h | h
  · exact False.elim (hrow.copy_ne ((congrArg Sigma.fst hx).trans
      (congrArg Sigma.fst h).symm))
  · exact h

theorem source_column_weight_le_two (σ : FramedShape) (hσ : ProperHorizontalShape σ)
    (e : Fin (σ.interior+2)) : (∑ q : Fin σ.squares,σ.toShape.index q e)≤2 := by
  have heq : (∑ q : Fin σ.squares,σ.toShape.index q e)=σ.column e := by
    unfold FramedShape.column
    apply Finset.sum_congr rfl
    intro q _
    simp [FramedShape.toShape,FramedShape.value,q.isLt,e.isLt]
  rw [heq,horizontal_source_regularColumns hσ e,ite_eq_left e.isLt]
  split_ifs <;> omega

/-- No target-copy, target-row, or target-slot address is supplied for the
next entering image. The actual preceding old mate and source regularity
force that image in both patterns. -/
theorem source_circle_forces_next_entering_mate {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (V : Pairing q k)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (i j : Fin K) (a a' : Fin (τ i).squares) (haa : a≠a')
    (r : Fin (τ j).squares)
    (s : VerticalRootPairGramWick.SourceRowSlots (τ i) a) (enter : VerticalRootPairGramWick.SourceRowSlots (τ i) a')
    (t : VerticalRootPairGramWick.SourceRowSlots (τ j) r) (_hs : s.1=enter.1)
    (hpCircle : TwoSourceCircleClass p ⟨i,enter.1⟩ ⟨j,t.1⟩)
    (hqCircle : TwoSourceCircleClass q ⟨i,enter.1⟩ ⟨j,t.1⟩)
    (bW bV : OldRow τ)
    (hpRow : TwoOldRowClass p ⟨i,a'⟩ bW)
    (hqRow : TwoOldRowClass q ⟨i,a'⟩ bV)
    (hknownW : W.val.val (sourceRowSlot τ k i a s)=sourceRowSlot τ k j r t)
    (hknownV : V.val.val (sourceRowSlot τ k i a s)=sourceRowSlot τ k j r t) :
    W.val.val (sourceRowSlot τ k i a' enter)=V.val.val (sourceRowSlot τ k i a' enter) := by
  have hcW := sourceRowMate_target_circle p k W ⟨i,a'⟩ bW hpRow
    ⟨i,enter.1⟩ ⟨j,t.1⟩ hpCircle enter rfl
  have hcV := sourceRowMate_target_circle q k V ⟨i,a'⟩ bV hqRow
    ⟨i,enter.1⟩ ⟨j,t.1⟩ hqCircle enter rfl
  rcases bW with ⟨jW,rW⟩
  rcases bV with ⟨jV,rV⟩
  have hjW : jW=j := congrArg Sigma.fst hcW
  have hjV : jV=j := congrArg Sigma.fst hcV
  subst jW
  subst jV
  let yW := sourceRowMateEquiv p k W ⟨i,a'⟩ ⟨j,rW⟩ hpRow enter
  let yV := sourceRowMateEquiv q k V ⟨i,a'⟩ ⟨j,rV⟩ hqRow enter
  have heW : yW.1=t.1 := eq_of_heq (Sigma.mk.inj hcW).2
  have heV : yV.1=t.1 := eq_of_heq (Sigma.mk.inj hcV).2
  have hcurrentW := congrArg Prod.fst (W.property (sourceRowSlot τ k i a s))
  have hcurrentV := congrArg Prod.fst (V.property (sourceRowSlot τ k i a s))
  rw [hknownW] at hcurrentW
  rw [hknownV] at hcurrentV
  change Quotient.mk p.square (Sum.inl ⟨j,r⟩)=Quotient.mk p.square (Sum.inl ⟨i,a⟩) at hcurrentW
  change Quotient.mk q.square (Sum.inl ⟨j,r⟩)=Quotient.mk q.square (Sum.inl ⟨i,a⟩) at hcurrentV
  have hneW : rW≠r := by
    intro hr
    have hn := (hpRow.classifies (Sum.inl ⟨j,rW⟩)).mpr (Or.inr rfl)
    have hsource : p.square.r (Sum.inl ⟨i,a⟩) (Sum.inl ⟨i,a'⟩) :=
      p.square.trans (p.square.symm (Quotient.exact hcurrentW)) (by simpa only [hr] using hn)
    exact haa (p.source_square_injective i a a' hsource)
  have hneV : rV≠r := by
    intro hr
    have hn := (hqRow.classifies (Sum.inl ⟨j,rV⟩)).mpr (Or.inr rfl)
    have hsource : q.square.r (Sum.inl ⟨i,a⟩) (Sum.inl ⟨i,a'⟩) :=
      q.square.trans (q.square.symm (Quotient.exact hcurrentV)) (by simpa only [hr] using hn)
    exact haa (q.source_square_injective i a a' hsource)
  have ht : 0 < (τ j).toShape.index r t.1 := by
    have h := t.2.isLt
    change t.2.val < (τ j).toShape.index r t.1 at h
    omega
  have hW : 0 < (τ j).toShape.index rW t.1 := by
    rw [←heW]
    have h := yW.2.isLt
    change yW.2.val < (τ j).toShape.index rW yW.1 at h
    omega
  have hV : 0 < (τ j).toShape.index rV t.1 := by
    rw [←heV]
    have h := yV.2.isLt
    change yV.2.val < (τ j).toShape.index rV yV.1 at h
    omega
  have hcol := source_column_weight_le_two (τ j) (hshape j) t.1
  have hrows : rW=rV := column_other_row_unique (τ j).toShape t.1 hcol
    r rW rV hneW hneV ht hW hV
  subst rV
  have hslots : yW=yV := rowSlot_eq_of_column_bridge (τ j).toShape t.1 hcol
    r rW (Ne.symm hneW) ht yW yV heW heV
  rw [sourceRowMateEquiv_mate p k W ⟨i,a'⟩ ⟨j,rW⟩ hpRow enter,
    sourceRowMateEquiv_mate q k V ⟨i,a'⟩ ⟨j,rW⟩ hqRow enter]
  exact congrArg (sourceRowSlot τ k j rW) hslots

/-- The practical continuation interface requires only cardinal normality
of the actual source circle. Its second source occurrence is recovered from
the already known preceding mate; it is not another stored address. -/
theorem source_circle_forces_next_entering_mate_of_normal {K : ℕ}
    {τ : Fin K → FramedShape} (p q : Pattern τ) (k : Fin K → Fin 5)
    (W : Pairing p k) (V : Pairing q k) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (i j : Fin K) (a a' : Fin (τ i).squares) (haa : a≠a')
    (r : Fin (τ j).squares) (s : VerticalRootPairGramWick.SourceRowSlots (τ i) a)
    (enter : VerticalRootPairGramWick.SourceRowSlots (τ i) a') (t : VerticalRootPairGramWick.SourceRowSlots (τ j) r)
    (hs : s.1=enter.1)
    (hnp : SourceCircleNormal p ⟨i,enter.1⟩)
    (hnq : SourceCircleNormal q ⟨i,enter.1⟩)
    (bW bV : OldRow τ) (hpRow : TwoOldRowClass p ⟨i,a'⟩ bW)
    (hqRow : TwoOldRowClass q ⟨i,a'⟩ bV)
    (hknownW : W.val.val (sourceRowSlot τ k i a s)=sourceRowSlot τ k j r t)
    (hknownV : V.val.val (sourceRowSlot τ k i a s)=sourceRowSlot τ k j r t) :
    W.val.val (sourceRowSlot τ k i a' enter)=V.val.val (sourceRowSlot τ k i a' enter) := by
  have hij := source_old_mate_copy_ne p k W i j a r s t hknownW
  have hne : (⟨i,enter.1⟩ : OldSourceCircle τ)≠⟨j,t.1⟩ := by
    intro h
    exact hij (congrArg Sigma.fst h)
  have hcW := congrArg Prod.snd (W.property (sourceRowSlot τ k i a s))
  have hcV := congrArg Prod.snd (V.property (sourceRowSlot τ k i a s))
  rw [hknownW] at hcW
  rw [hknownV] at hcV
  change Quotient.mk p.circle (sourceCircle τ j t.1)=Quotient.mk p.circle (sourceCircle τ i s.1) at hcW
  change Quotient.mk q.circle (sourceCircle τ j t.1)=Quotient.mk q.circle (sourceCircle τ i s.1) at hcV
  rw [hs] at hcW hcV
  have hrelW : p.circle.r (oldSourceCircle τ ⟨j,t.1⟩)
      (oldSourceCircle τ ⟨i,enter.1⟩) := Quotient.exact hcW
  have hrelV : q.circle.r (oldSourceCircle τ ⟨j,t.1⟩)
      (oldSourceCircle τ ⟨i,enter.1⟩) := Quotient.exact hcV
  exact source_circle_forces_next_entering_mate p q k W V hshape i j a a' haa r s enter t hs
    (twoSourceCircleClass_of_normal p _ _ hnp hne hrelW)
    (twoSourceCircleClass_of_normal q _ _ hnq hne hrelV)
    bW bV hpRow hqRow hknownW hknownV

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `component_decoder` -/

section

/-! # Actual one-seed reconstruction of a pruned old-source component

The exploration is chosen from the physical source graph and its cut,
before either rooted quotient or Wick involution is considered. Only the
root target slot is recorded. Normal source circles force every subsequent
entering target slot, and six-valued row symbols recover all remaining
original mates. No component target map is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport BipartiteShape

theorem sourceRowMateCode_determines_mates_without_partner_address
    {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (V : Pairing q k)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (a bW bV : OldRow τ) (hp : TwoOldRowClass p a bW) (hq : TwoOldRowClass q a bV)
    (enter : VerticalRootPairGramWick.SourceRowSlots (τ a.1) a.2)
    (he : W.val.val (sourceRowSlot τ k a.1 a.2 enter)=
      V.val.val (sourceRowSlot τ k a.1 a.2 enter))
    (hc : sourceRowMateCode p k W hshape a bW hp enter=
      sourceRowMateCode q k V hshape a bV hq enter) :
    ∀ x : VerticalRootPairGramWick.SourceRowSlots (τ a.1) a.2,
      W.val.val (sourceRowSlot τ k a.1 a.2 x)=V.val.val (sourceRowSlot τ k a.1 a.2 x) := by
  have hWp : factorRow τ (W.val.val (sourceRowSlot τ k a.1 a.2 enter)).1=Sum.inl bW := by
    rw [sourceRowMateEquiv_mate p k W a bW hp enter]
    rfl
  have hVq : factorRow τ (V.val.val (sourceRowSlot τ k a.1 a.2 enter)).1=Sum.inl bV := by
    rw [sourceRowMateEquiv_mate q k V a bV hq enter]
    rfl
  have hpartners : bW=bV := Sum.inl.inj
    (hWp.symm.trans ((congrArg (fun z : GlobalSlots (copyDegree τ k) => factorRow τ z.1) he).trans hVq))
  subst bV
  exact sourceRowMateCode_determines_mates p q k W V hshape a bW hp hq enter he hc

noncomputable def sourceComponentEnter {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (i : Fin K)
    (D : Finset (τ i).toShape.Vertex)
    (C : PhysicalCut.Component (τ i).toShape D) (hC : PhysicalCut.HasSquare (τ i).toShape D C) :
    ∀ a : PhysicalCut.Square (τ i).toShape D C,VerticalRootPairGramWick.SourceRowSlots (τ i) a.val :=
  PhysicalCut.sourceEnter (τ i).toShape D C hC
    (fun a => sourceRowCoordinates (τ i) (hshape i) a.val)

noncomputable def sourceComponentRank {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (i : Fin K)
    (D : Finset (τ i).toShape.Vertex)
    (C : PhysicalCut.Component (τ i).toShape D) (hC : PhysicalCut.HasSquare (τ i).toShape D C) :
    PhysicalCut.Square (τ i).toShape D C → ℕ :=
  PhysicalCut.sourceRank (τ i).toShape D C hC
    (fun a => sourceRowCoordinates (τ i) (hshape i) a.val)

/-- Neither the local symbol alphabet nor the chosen entering source
slots depends on the actual row partners. -/
noncomputable def sourceComponentCode {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (i : Fin K)
    (D : Finset (τ i).toShape.Vertex)
    (C : PhysicalCut.Component (τ i).toShape D) (hC : PhysicalCut.HasSquare (τ i).toShape D C)
    (partner : PhysicalCut.Square (τ i).toShape D C → OldRow τ)
    (hp : ∀ a,TwoOldRowClass p ⟨i,a.val⟩ (partner a)) :
    GlobalSlots (copyDegree τ k)×(PhysicalCut.Square (τ i).toShape D C → Fin 6) :=
  ⟨W.val.val (sourceRowSlot τ k i (PhysicalCut.rootSquare (τ i).toShape D C hC).val
      (sourceComponentEnter τ hshape i D C hC (PhysicalCut.rootSquare (τ i).toShape D C hC))),
    fun a => sourceRowMateCode p k W hshape ⟨i,a.val⟩ (partner a) (hp a)
      (sourceComponentEnter τ hshape i D C hC a)⟩

/-- Equality of the actual one-seed records determines all mates on the
physical source component. Source circle normality is a literal class-size
condition, not a decoder or a stored target address. -/
theorem sourceComponentCode_determines_mates {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (V : Pairing q k)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (i : Fin K)
    (D : Finset (τ i).toShape.Vertex)
    (C : PhysicalCut.Component (τ i).toShape D) (hC : PhysicalCut.HasSquare (τ i).toShape D C)
    (partnerP partnerQ : PhysicalCut.Square (τ i).toShape D C → OldRow τ)
    (hp : ∀ a,TwoOldRowClass p ⟨i,a.val⟩ (partnerP a))
    (hq : ∀ a,TwoOldRowClass q ⟨i,a.val⟩ (partnerQ a))
    (hnp : ∀ c : PhysicalCut.Circle (τ i).toShape D C,SourceCircleNormal p ⟨i,c.val⟩)
    (hnq : ∀ c : PhysicalCut.Circle (τ i).toShape D C,SourceCircleNormal q ⟨i,c.val⟩)
    (hcode : sourceComponentCode p k W hshape i D C hC partnerP hp=
      sourceComponentCode q k V hshape i D C hC partnerQ hq) :
    ∀ (a : PhysicalCut.Square (τ i).toShape D C) (x : VerticalRootPairGramWick.SourceRowSlots (τ i) a.val),
      W.val.val (sourceRowSlot τ k i a.val x)=V.val.val (sourceRowSlot τ k i a.val x) := by
  let root := PhysicalCut.rootSquare (τ i).toShape D C hC
  let enter := sourceComponentEnter τ hshape i D C hC
  let rank := sourceComponentRank τ hshape i D C hC
  have hseed : W.val.val (sourceRowSlot τ k i root.val (enter root))=
      V.val.val (sourceRowSlot τ k i root.val (enter root)) := congrArg Prod.fst hcode
  have hsymbols (a : PhysicalCut.Square (τ i).toShape D C) :
      sourceRowMateCode p k W hshape ⟨i,a.val⟩ (partnerP a) (hp a) (enter a)=
      sourceRowMateCode q k V hshape ⟨i,a.val⟩ (partnerQ a) (hq a) (enter a) :=
    congrArg (fun z : GlobalSlots (copyDegree τ k)×
      (PhysicalCut.Square (τ i).toShape D C → Fin 6) => z.2 a) hcode
  have hpred := PhysicalCut.sourcePredecessor (τ i).toShape D C hC
    (fun a => sourceRowCoordinates (τ i) (hshape i) a.val)
  intro a
  induction hn : rank a using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    apply sourceRowMateCode_determines_mates_without_partner_address p q k W V hshape
      ⟨i,a.val⟩ (partnerP a) (partnerQ a) (hp a) (hq a) (enter a) ?_ (hsymbols a)
    by_cases haroot : a=root
    · subst a
      exact hseed
    · obtain ⟨prev,hprev,c,hpc,hec⟩ := hpred a haroot
      change (enter a).1=c.val at hec
      have hprev' : rank prev< n := by change rank prev< rank a at hprev;omega
      have hprevious := ih (rank prev) hprev' prev rfl
      let sp : VerticalRootPairGramWick.SourceRowSlots (τ i) prev.val := ⟨c.val,⟨0,Nat.pos_of_ne_zero hpc⟩⟩
      let target := partnerP prev
      let t := sourceRowMateEquiv p k W ⟨i,prev.val⟩ target (hp prev) sp
      have hW : W.val.val (sourceRowSlot τ k i prev.val sp)=
          sourceRowSlot τ k target.1 target.2 t :=
        sourceRowMateEquiv_mate p k W ⟨i,prev.val⟩ target (hp prev) sp
      have hV : V.val.val (sourceRowSlot τ k i prev.val sp)=
          sourceRowSlot τ k target.1 target.2 t := (hprevious sp).symm.trans hW
      have hrows : prev.val≠a.val := by
        intro heq
        have hsub : prev=a := Subtype.ext heq
        subst prev
        omega
      exact source_circle_forces_next_entering_mate_of_normal p q k W V hshape
        i target.1 prev.val a.val hrows target.2 sp (enter a) t
        (by change c.val=(enter a).1;exact hec.symm)
        (hec.symm ▸ hnp c)
        (hec.symm ▸ hnq c)
        (partnerP a) (partnerQ a) (hp a) (hq a) hW hV

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `component_count` -/

section

/-! # Finite-image count for genuine pruned source-component mate data

Different rooted quotient patterns, partner maps, and Wick completions may
have the same local mate data. They are counted only through that actual
finite image. One component seed and one six-symbol cell per retained row
suffice; there is no pattern or partner-address multiplicity factor.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

structure SourceComponentRealization {K : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (i : Fin K) (D : Finset (τ i).toShape.Vertex)
    (C : PhysicalCut.Component (τ i).toShape D) where
  pattern : Pattern τ
  wick : Pairing pattern k
  partner : PhysicalCut.Square (τ i).toShape D C → OldRow τ
  rows : ∀ a,TwoOldRowClass pattern ⟨i,a.val⟩ (partner a)
  circles : ∀ c : PhysicalCut.Circle (τ i).toShape D C,SourceCircleNormal pattern ⟨i,c.val⟩

abbrev SourceComponentMateData {K : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (i : Fin K) (D : Finset (τ i).toShape.Vertex)
    (C : PhysicalCut.Component (τ i).toShape D) :=
  ∀ a : PhysicalCut.Square (τ i).toShape D C,
    VerticalRootPairGramWick.SourceRowSlots (τ i) a.val → GlobalSlots (copyDegree τ k)

def SourceComponentRealization.mates {K : ℕ} {τ : Fin K → FramedShape}
    {k : Fin K → Fin 5} {i : Fin K} {D : Finset (τ i).toShape.Vertex}
    {C : PhysicalCut.Component (τ i).toShape D}
    (R : SourceComponentRealization τ k i D C) : SourceComponentMateData τ k i D C :=
  fun a x => R.wick.val.val (sourceRowSlot τ k i a.val x)

/-- The literal local-data image of actual rooted pairings. -/
abbrev ActualSourceComponentMateData {K : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (i : Fin K) (D : Finset (τ i).toShape.Vertex)
    (C : PhysicalCut.Component (τ i).toShape D) :=
  {F : SourceComponentMateData τ k i D C // ∃ R : SourceComponentRealization τ k i D C,R.mates=F}

noncomputable def actualSourceComponentRealization {K : ℕ} {τ : Fin K → FramedShape}
    {k : Fin K → Fin 5} {i : Fin K} {D : Finset (τ i).toShape.Vertex}
    {C : PhysicalCut.Component (τ i).toShape D} (F : ActualSourceComponentMateData τ k i D C) :
    SourceComponentRealization τ k i D C := Classical.choose F.property

theorem actualSourceComponentRealization_mates {K : ℕ} {τ : Fin K → FramedShape}
    {k : Fin K → Fin 5} {i : Fin K} {D : Finset (τ i).toShape.Vertex}
    {C : PhysicalCut.Component (τ i).toShape D} (F : ActualSourceComponentMateData τ k i D C) :
    (actualSourceComponentRealization F).mates=F.val := Classical.choose_spec F.property

noncomputable def encodeActualSourceComponentMateData {K : ℕ} {τ : Fin K → FramedShape}
    (k : Fin K → Fin 5) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (i : Fin K) (D : Finset (τ i).toShape.Vertex)
    (C : PhysicalCut.Component (τ i).toShape D) (hC : PhysicalCut.HasSquare (τ i).toShape D C)
    (F : ActualSourceComponentMateData τ k i D C) :
    GlobalSlots (copyDegree τ k)×(PhysicalCut.Square (τ i).toShape D C → Fin 6) :=
  let R := actualSourceComponentRealization F
  sourceComponentCode R.pattern k R.wick hshape i D C hC R.partner R.rows

theorem encodeActualSourceComponentMateData_injective {K : ℕ} {τ : Fin K → FramedShape}
    (k : Fin K → Fin 5) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (i : Fin K) (D : Finset (τ i).toShape.Vertex)
    (C : PhysicalCut.Component (τ i).toShape D) (hC : PhysicalCut.HasSquare (τ i).toShape D C) :
    Function.Injective (encodeActualSourceComponentMateData k hshape i D C hC) := by
  intro F G hcode
  let R := actualSourceComponentRealization F
  let S := actualSourceComponentRealization G
  have hmates := sourceComponentCode_determines_mates R.pattern S.pattern k R.wick S.wick
    hshape i D C hC R.partner S.partner R.rows S.rows R.circles S.circles hcode
  apply Subtype.ext
  have hR : R.mates=F.val := actualSourceComponentRealization_mates F
  have hS : S.mates=G.val := actualSourceComponentRealization_mates G
  rw [←hR,←hS]
  funext a x
  exact hmates a x

/-- The only global-address factor is the actual entering seed. Every
retained old row contributes a fixed six-valued symbol. -/
theorem actualSourceComponentMateData_card_le {K : ℕ} {τ : Fin K → FramedShape}
    (k : Fin K → Fin 5) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (i : Fin K) (D : Finset (τ i).toShape.Vertex)
    (C : PhysicalCut.Component (τ i).toShape D) (hC : PhysicalCut.HasSquare (τ i).toShape D C) :
    Nat.card (ActualSourceComponentMateData τ k i D C)≤
      Nat.card (GlobalSlots (copyDegree τ k))*
        6^Nat.card (PhysicalCut.Square (τ i).toShape D C) := by
  apply (Nat.card_le_card_of_injective _
    (encodeActualSourceComponentMateData_injective k hshape i D C hC)).trans_eq
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin]

end EllipsoidFitting.Graph.InitialRootedWick

end
