import graph.vertical.initial.singleton_forced_mate
import graph.vertical.initial.source.row_pruning
import graph.vertical.initial.root.skeleton_sample
import graph.vertical.initial.local.source
import graph.vertical.initial.rooted.singleton_circle_bound
import graph.vertical.initial.rooted.trace_directions

/-!
# Internal middle

This module collects the following parts, each in its own section:

- `mixed_separator`: The fresh exceptional copy with nonconstant row directions
- `monochrome`: Monochrome fresh copies have a middle circle away from trace endpoints
- `internal_middle`: The complete fresh circle-loss-one local separator
-/

/-! ## `mixed_separator` -/

section

/-! # The fresh exceptional copy with nonconstant row directions

The actual proper wrap has two distinct mixed physical source circles.
At circle loss one at least one of those circles avoids both outer ports,
so its degree-two fiber cannot absorb an internal color-preserving mate.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport CactusSeparatorProof

theorem loss_one_middle_of_encoded_regular {K : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (hreg : ∀ b,(τ b).RegularColumns) (hwrap : ∀ b,∃ t : Quantitative.DerivationTree,(τ b).wrap=Cactus.encode t) (b : Fin K)
    (hk : k b=0 ∨ k b=4) (hL : circleLoss p b=1)
    (hdir : ∃ u v,wrappedRowDirection p b u≠wrappedRowDirection p b v)
    (hz : middleRowClasses p b=∅) : 1≤ weightedMiddle p b := by
  obtain ⟨e,g,hne,he,hg⟩ :=
    wrap_two_mixed_source_circles_of_encoded (hwrap b) (wrappedRowDirection p b) hdir
  have hlocal (f : Fin ((τ b).interior+2))
      (hf : CircleMixed (τ b).wrap.toShape (fun q _ => wrappedRowDirection p b q)
        ((τ b).wrapEmbedding.circle f))
      (hno : ¬SourceCircleHitsOuter p b f) : 1≤ weightedMiddle p b := by
    apply mixed_source_circle_middle_of_external p k W b hk f hf ?_ hz
    intro x
    apply mixed_circle_mates_external_of_regular p k W hreg b hk f ?_ hf x
    intro u hu
    exact hno ⟨u,p.circle.symm hu⟩
  rcases two_sources_one_avoids_outer_of_loss_one p b hL e g hne with h | h
  · exact hlocal e he h
  · exact hlocal g hg h

theorem loss_one_nonconstant_row_directions_middle {K : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (b : Fin K)
    (hk : k b=0 ∨ k b=4) (hL : circleLoss p b=1)
    (hdir : ∃ u v,wrappedRowDirection p b u≠wrappedRowDirection p b v)
    (hz : middleRowClasses p b=∅) : 1≤ weightedMiddle p b :=
  loss_one_middle_of_encoded_regular p k W (fun t => horizontal_source_regularColumns (hshape t))
    (fun t => by obtain ⟨v,_,hv⟩ := horizontal_source_wrap_is_proper (hshape t);exact ⟨v,hv⟩) b hk hL hdir hz

theorem fresh_loss_one_nonconstant_row_directions_middle {K : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (b : Fin K)
    (hk : k b=4) (hL : circleLoss p b=1)
    (hdir : ∃ u v,wrappedRowDirection p b u≠wrappedRowDirection p b v)
    (hz : middleRowClasses p b=∅) : 1≤ weightedMiddle p b :=
  loss_one_nonconstant_row_directions_middle p k W hshape b (Or.inr hk) hL hdir hz

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `monochrome` -/

section

/-! # Monochrome fresh copies have a middle circle away from trace endpoints

A source hit transfers the fresh old slot's external mate to the outer port.
Without a source hit the outer root itself must mate externally. Constant
row directions then supply future/past support, while the physical cyclic
trace supplies the other side. No circle-loss estimate is a premise.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport OriginalEstimatesProof

private def wrappedRootRow (σ : FramedShape) : Fin σ.wrap.squares :=
  ⟨0,by change 0 < σ.squares+1;omega⟩

private theorem wrapRowOccurrence_copy {K : ℕ} (τ : Fin K → FramedShape)
    (b : Fin K) (q : Fin (τ b).wrap.squares) : rowCopy τ (wrapRowOccurrence τ b q)=b := by
  refine Fin.cases ?_ (fun q => ?_) q <;> rfl

/-- With no middle rows, constant wrapped row directions mean that all
physical rows are first appearances, or all are last appearances. -/
theorem monochrome_wrapped_rows_first_or_last {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (hz : middleRowClasses p b=∅)
    (hconst : ∀ u v : Fin (τ b).wrap.squares,
      wrappedRowDirection p b u=wrappedRowDirection p b v) :
    (∀ q : Fin (τ b).wrap.squares,
      rowFirst p (Quotient.mk p.square (wrapRowOccurrence τ b q))=b) ∨
    (∀ q : Fin (τ b).wrap.squares,
      rowLast p (Quotient.mk p.square (wrapRowOccurrence τ b q))=b) := by
  by_cases hf : rowFirst p (Quotient.mk p.square (Sum.inr b))=b
  · left
    have hroot : wrappedRowDirection p b (wrappedRootRow (τ b))=true := by
      change decide (rowFirst p (Quotient.mk p.square (Sum.inr b))=b)=true
      simpa only [decide_eq_true_eq] using hf
    intro q
    have hq := (hconst q (wrappedRootRow (τ b))).trans hroot
    simpa only [wrappedRowDirection,decide_eq_true_eq] using hq
  · right
    intro q
    have hmem : Quotient.mk p.square (wrapRowOccurrence τ b q)∈squareAt p b :=
      (mem_squareAt_iff p b _).mpr ⟨wrapRowOccurrence τ b q,wrapRowOccurrence_copy τ b q,rfl⟩
    rcases rowClass_first_or_last_of_no_middle p b hz _ hmem with hq | hq
    · have hqdir : wrappedRowDirection p b q=true := by
        simpa only [wrappedRowDirection,decide_eq_true_eq] using hq
      have hroot := (hconst (wrappedRootRow (τ b)) q).trans hqdir
      have hroot' : rowFirst p (Quotient.mk p.square (Sum.inr b))=b := by
        change decide (rowFirst p (Quotient.mk p.square (Sum.inr b))=b)=true at hroot
        simpa only [decide_eq_true_eq] using hroot
      exact False.elim (hf hroot')
    · exact hq

/-- A source hit carries future support to the actual outer port if all
rows are first appearances in a fresh-root copy. -/
theorem fresh_source_hit_future_of_all_rows_first_of_incidence {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (b : Fin K)
    (hinc : ∀ e : Fin ((τ b).interior+2),∃ q : Fin (τ b).squares,0<(τ b).edge q e) (hfresh : ¬RootIsOld p b) (u : Fin 2)
    (hfirst : ∀ q : Fin (τ b).wrap.squares,
      rowFirst p (Quotient.mk p.square (wrapRowOccurrence τ b q))=b)
    (hhit : ∃ e,p.circle.r (sourceCircle τ b e) (outerCircle τ b u)) :
    b < rootedCircleLast p (Quotient.mk p.circle (outerCircle τ b u)) := by
  obtain ⟨e,he⟩ := hhit
  obtain ⟨q,hq⟩ := hinc e
  let x : SourceCircleSlots (τ b) e := ⟨q,⟨0,hq⟩⟩
  have hext := fresh_old_source_slot_external p k W b hfresh e x
  have hf : rowFirst p (Quotient.mk p.square (Sum.inl ⟨b,q⟩))=b := by
    simpa only [wrapRowOccurrence_source] using hfirst ((τ b).wrapEmbedding.square q)
  have hfuture := external_mate_circle_future_of_rowFirst p k W
    (sourceCircleSlot τ k b e x) hext hf
  change b < rootedCircleLast p (Quotient.mk p.circle (sourceCircle τ b e)) at hfuture
  rw [Quotient.sound he] at hfuture
  exact hfuture

theorem fresh_source_hit_future_of_all_rows_first {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (b : Fin K)
    (hshape : ProperHorizontalShape (τ b)) (hfresh : ¬RootIsOld p b) (u : Fin 2)
    (hfirst : ∀ q : Fin (τ b).wrap.squares,
      rowFirst p (Quotient.mk p.square (wrapRowOccurrence τ b q))=b)
    (hhit : ∃ e,p.circle.r (sourceCircle τ b e) (outerCircle τ b u)) :
    b < rootedCircleLast p (Quotient.mk p.circle (outerCircle τ b u)) :=
  fresh_source_hit_future_of_all_rows_first_of_incidence p k W b (source_circle_has_positive_incidence hshape) hfresh u hfirst hhit

/-- The dual source hit carries past support when all rows are last
appearances in a fresh-root copy. -/
theorem fresh_source_hit_past_of_all_rows_last_of_incidence {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (b : Fin K)
    (hinc : ∀ e : Fin ((τ b).interior+2),∃ q : Fin (τ b).squares,0<(τ b).edge q e) (hfresh : ¬RootIsOld p b) (u : Fin 2)
    (hlast : ∀ q : Fin (τ b).wrap.squares,
      rowLast p (Quotient.mk p.square (wrapRowOccurrence τ b q))=b)
    (hhit : ∃ e,p.circle.r (sourceCircle τ b e) (outerCircle τ b u)) :
    rootedCircleFirst p (Quotient.mk p.circle (outerCircle τ b u)) < b := by
  obtain ⟨e,he⟩ := hhit
  obtain ⟨q,hq⟩ := hinc e
  let x : SourceCircleSlots (τ b) e := ⟨q,⟨0,hq⟩⟩
  have hext := fresh_old_source_slot_external p k W b hfresh e x
  have hl : rowLast p (Quotient.mk p.square (Sum.inl ⟨b,q⟩))=b := by
    simpa only [wrapRowOccurrence_source] using hlast ((τ b).wrapEmbedding.square q)
  have hpast := external_mate_circle_past_of_rowLast p k W
    (sourceCircleSlot τ k b e x) hext hl
  change rootedCircleFirst p (Quotient.mk p.circle (sourceCircle τ b e)) < b at hpast
  rw [Quotient.sound he] at hpast
  exact hpast

theorem fresh_source_hit_past_of_all_rows_last {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (b : Fin K)
    (hshape : ProperHorizontalShape (τ b)) (hfresh : ¬RootIsOld p b) (u : Fin 2)
    (hlast : ∀ q : Fin (τ b).wrap.squares,
      rowLast p (Quotient.mk p.square (wrapRowOccurrence τ b q))=b)
    (hhit : ∃ e,p.circle.r (sourceCircle τ b e) (outerCircle τ b u)) :
    rootedCircleFirst p (Quotient.mk p.circle (outerCircle τ b u)) < b :=
  fresh_source_hit_past_of_all_rows_last_of_incidence p k W b (source_circle_has_positive_incidence hshape) hfresh u hlast hhit

/-- The fresh monochrome case is impossible without a positive middle
charge at an interior chronological copy. Circle loss one is not needed. -/
theorem fresh_monochrome_middle_of_incidence {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (hinc : ∀ b, ∀ e : Fin ((τ b).interior+2),∃ q : Fin (τ b).squares,0<(τ b).edge q e) (b : Fin K) (hk : k b=4)
    (hfresh : ¬RootIsOld p b) (hb0 : 0 < b.val) (hb1 : b.val+1 < K)
    (hz : middleRowClasses p b=∅)
    (hconst : ∀ u v : Fin (τ b).wrap.squares,
      wrappedRowDirection p b u=wrappedRowDirection p b v) : 1 ≤ weightedMiddle p b := by
  rcases monochrome_wrapped_rows_first_or_last p b hz hconst with hfirst | hlast
  · by_cases hhit : ∃ e,p.circle.r (sourceCircle τ b e) (outerCircle τ b 0)
    · have hfuture := fresh_source_hit_future_of_all_rows_first_of_incidence p k W b (hinc b) hfresh 0 hfirst hhit
      exact weightedMiddle_pos_of_circle_middle p b _ (circle_class_mem_middle p b
        (outerCircle τ b 0) rfl (incoming_port_has_past p b hb0) hfuture)
    · let r : Fin (extraDegree (k b) 0) := ⟨0,by simp [extraDegree,hk]⟩
      have hext : (W.val.val (rootSlot τ k b 0 r)).1.1 ≠ b :=
        root_outer_mate_external_of_no_source_hit p k W b 0 hhit r
      have hf : rowFirst p (Quotient.mk p.square (Sum.inr b))=b := hfirst (wrappedRootRow (τ b))
      exact incoming_external_root_first_gives_middle p k W b r hb0 hext hf
  · by_cases hhit : ∃ e,p.circle.r (sourceCircle τ b e) (outerCircle τ b 1)
    · have hpast := fresh_source_hit_past_of_all_rows_last_of_incidence p k W b (hinc b) hfresh 1 hlast hhit
      exact weightedMiddle_pos_of_circle_middle p b _ (circle_class_mem_middle p b
        (outerCircle τ b 1) rfl hpast (outgoing_port_has_future p b hb1))
    · let r : Fin (extraDegree (k b) 1) := ⟨0,by simp [extraDegree,hk]⟩
      have hext : (W.val.val (rootSlot τ k b 1 r)).1.1 ≠ b :=
        root_outer_mate_external_of_no_source_hit p k W b 1 hhit r
      have hl : rowLast p (Quotient.mk p.square (Sum.inr b))=b := hlast (wrappedRootRow (τ b))
      exact outgoing_external_root_last_gives_middle p k W b r hb1 hext hl

theorem fresh_monochrome_has_middle {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (b : Fin K) (hk : k b=4)
    (hfresh : ¬RootIsOld p b) (hb0 : 0 < b.val) (hb1 : b.val+1 < K)
    (hz : middleRowClasses p b=∅)
    (hconst : ∀ u v : Fin (τ b).wrap.squares,
      wrappedRowDirection p b u=wrappedRowDirection p b v) : 1 ≤ weightedMiddle p b :=
  fresh_monochrome_middle_of_incidence p k W (fun t => source_circle_has_positive_incidence (hshape t)) b hk hfresh hb0 hb1 hz hconst

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `internal_middle` -/

section

/-! # The complete fresh circle-loss-one local separator

Every nonconstant actual row coloring yields a mixed source circle whose
mates force both chronological directions. A constant coloring instead
uses the two genuine trace ports and the external mates of fresh old rows.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

theorem weightedMiddle_pos_of_fresh_loss_one_internal_of_fresh
    {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (b : Fin K)
    (hk4 : k b=4) (hfresh : ¬RootIsOld p b) (hL : circleLoss p b=1)
    (hb0 : 0 < b.val) (hb1 : b.val+1 < K) : 1≤ weightedMiddle p b := by
  by_cases hpositive : 1≤ weightedMiddle p b
  · exact hpositive
  have hzero : weightedMiddle p b=0 := by omega
  have hz : middleRowClasses p b=∅ := by
    apply Finset.card_eq_zero.mp
    unfold weightedMiddle at hzero
    omega
  by_cases hdir : ∃ u v,wrappedRowDirection p b u≠wrappedRowDirection p b v
  · exact fresh_loss_one_nonconstant_row_directions_middle p k W hshape b hk4 hL hdir hz
  · apply fresh_monochrome_has_middle p k W hshape b hk4 hfresh hb0 hb1 hz
    intro u v
    by_contra hne
    exact hdir ⟨u,v,hne⟩

/-- The final actual sector-four exceptional branch, with freshness
derived from the literal sector marker. -/
theorem weightedMiddle_pos_of_fresh_loss_one_internal
    {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hm : AllSectorMarked p k)
    (b : Fin K) (hk4 : k b=4) (hL : circleLoss p b=1)
    (hb0 : 0 < b.val) (hb1 : b.val+1 < K) : 1≤ weightedMiddle p b := by
  have hk0 : k b≠0 := by rw [hk4];decide
  have hmark := hm b
  simp only [SectorMarked,ite_eq_right hk0,ite_eq_left hk4] at hmark
  exact weightedMiddle_pos_of_fresh_loss_one_internal_of_fresh p k W hshape b
    hk4 hmark.1 hL hb0 hb1

end EllipsoidFitting.Graph.InitialRootedWick

end
