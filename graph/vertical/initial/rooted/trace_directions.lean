import graph.vertical.initial.rooted.trace_count
import graph.vertical.initial.mixed_row_deficit
import graph.vertical.initial.rooted.mate_directions

/-!
# Trace directions

This module collects the following parts, each in its own section:

- `row_deficit`: The actual mixed row charge for every structural rooted pattern
- `row_repeat`: Every actual rooted row class crosses copies
- `trace_directions`: The chronological support supplied by cyclic trace ports
-/

/-! ## `row_deficit` -/

section

/-! # The actual mixed row charge for every structural rooted pattern

Canonical labels enumerate the two quotient class alphabets. Their original
colored numerical pairing is exactly the given structural pairing. Every
sample label is used, so the established numerical row count becomes the
structural quotient-class deficit without an original-pool realization
hypothesis.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

noncomputable local instance rootedRowDeficitQuotientFintype
    {α : Type*} [Finite α] (r : Setoid α) : Fintype (Quotient r) := Fintype.ofFinite _

/-- The actual root/source numerical coordinates extracted from a rooted
labeling are precisely its original factor coordinates. -/
theorem Labeling.copyCoordinate_eq_numericCoordinate {K d m : ℕ}
    {τ : Fin K → FramedShape} (l : Labeling τ d m) :
    copyCoordinate τ l.rootRow l.sourceRows l.sourceCircles l.outerLeft l.outerRight=
      l.numericCoordinate := by
  funext x
  rcases x with ⟨b,x⟩
  cases x with
  | inl x => rfl
  | inr u => fin_cases u <;> rfl

/-- A rooted labeling's complete square label is recovered from its source
labels and the separate root label. -/
theorem Labeling.sampleRowLabel_eq_square {K d m : ℕ}
    {τ : Fin K → FramedShape} (l : Labeling τ d m) :
    sampleRowLabel τ l.rootRow l.sourceRows=l.square := by
  funext x
  cases x <;> rfl

/-- Every structural surviving mixed-sector pattern pays one additional
actual row for each repeated-root copy, even when its quotient alphabets
would not fit in the original numerical label pools. -/
theorem rooted_sample_class_deficit {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hmarked : AllSectorMarked p k) :
    2*Nat.card (Quotient p.square)+Nat.card (RepeatedCopy k) ≤
      Fintype.card (RowOccurrence τ) := by
  classical
  let R := Fintype.card (Quotient p.square)
  let C := Fintype.card (Quotient p.circle)
  let l : Labeling τ C R := p.ofClassLabels
    (Fintype.equivFin (Quotient p.square)).toEmbedding
    (Fintype.equivFin (Quotient p.circle)).toEmbedding
  have hl : l.pattern=p := Pattern.ofClassLabels_pattern p _ _
  have hW : Pairing l.pattern k := by rw [hl]; exact W
  let Wnum : GlobalNumericPairing (copyDegree τ k) l.numericCoordinate :=
    (l.pairingEquiv k).symm hW
  have Wactual : GlobalNumericPairing (copyDegree τ k)
      (copyCoordinate τ l.rootRow l.sourceRows l.sourceCircles l.outerLeft l.outerRight) := by
    rw [l.copyCoordinate_eq_numericCoordinate]
    exact Wnum
  have hm : AllSectorMarked l.pattern k := by rw [hl]; exact hmarked
  have hmnum : ∀ b,Marked (τ b) (k b) (l.rootRow b) (l.sourceRows b)
      (l.sourceCircles b) (l.outerLeft b) (l.outerRight b) :=
    fun b => (l.marked_iff k b).mpr (hm b)
  have hij : ∀ b,l.outerLeft b ≠ l.outerRight b := l.outer_distinct
  have hsurj : Function.Surjective (sampleRowLabel τ l.rootRow l.sourceRows) := by
    rw [l.sampleRowLabel_eq_square]
    intro y
    obtain ⟨x,hx⟩ := Quotient.mk_surjective (s := p.square)
      ((Fintype.equivFin (Quotient p.square)).symm y)
    refine ⟨x,?_⟩
    change Fintype.equivFin (Quotient p.square) (Quotient.mk p.square x)=y
    rw [hx]
    exact (Fintype.equivFin (Quotient p.square)).apply_symm_apply y
  have hused : usedSampleRows τ l.rootRow l.sourceRows=Finset.univ := by
    ext y
    simp only [usedSampleRows,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    obtain ⟨x,hx⟩ := hsurj y
    exact Fintype.card_pos_iff.mpr ⟨⟨x,hx⟩⟩
  have h := mixed_sample_class_deficit τ k l.rootRow l.sourceRows l.sourceCircles
    l.outerLeft l.outerRight Wactual hshape hij hmnum
  rw [hused,Finset.card_univ] at h
  simpa only [Fintype.card_fin,Nat.card_eq_fintype_card,R] using h

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `row_repeat` -/

section

/-! # Every actual rooted row class crosses copies

Old source injectivity excludes same-copy old mates. If an old row mates
to its own root, the repeated-root survival theorem supplies another copy.
Fresh roots already have an external mate. Canonical quotient labels then
transfer these actual statements to every structural rooted pattern.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

noncomputable local instance rootedRowRepeatQuotientFintype
    {α : Type*} [Finite α] (r : Setoid α) : Fintype (Quotient r) := Fintype.ofFinite _

/-- A canonical numerical realization, with exactly one label per quotient
class. Its dimensions are independent of the original finite label pools. -/
noncomputable def Pattern.canonicalLabeling {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : Labeling τ (Fintype.card (Quotient p.circle))
      (Fintype.card (Quotient p.square)) :=
  p.ofClassLabels (Fintype.equivFin (Quotient p.square)).toEmbedding
    (Fintype.equivFin (Quotient p.circle)).toEmbedding

@[simp] theorem Pattern.canonicalLabeling_pattern {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) : p.canonicalLabeling.pattern=p :=
  Pattern.ofClassLabels_pattern p _ _

/-- Canonical realization retains the original colored mate permutation. -/
noncomputable def Pattern.canonicalPairing {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) :
    GlobalNumericPairing (copyDegree τ k)
      (copyCoordinate τ p.canonicalLabeling.rootRow p.canonicalLabeling.sourceRows
        p.canonicalLabeling.sourceCircles p.canonicalLabeling.outerLeft
        p.canonicalLabeling.outerRight) := by
  rw [p.canonicalLabeling.copyCoordinate_eq_numericCoordinate]
  refine ⟨W.val,?_⟩
  intro x
  apply Prod.ext
  · exact congrArg (Fintype.equivFin (Quotient p.square)) (congrArg Prod.fst (W.property x))
  · exact congrArg (Fintype.equivFin (Quotient p.circle)) (congrArg Prod.snd (W.property x))

private theorem rootCoordinate_fst {d m : ℕ} (τ : FramedShape) (a : Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) (i j : Fin d) (u : Fin 4) :
    (extraCoordinate τ a c i j u).1=a := by
  fin_cases u <;> rfl

/-- Every marked root has a literal positive slot in another copy at its
sample label. This includes both repeated and all fresh sectors. -/
theorem marked_root_has_external_sample_slot {B : Type*} {d m : ℕ}
    (τ : B → FramedShape) (k : B → Fin 5) (a : B → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hij : ∀ b,i b ≠ j b)
    (hmarked : ∀ b,Marked (τ b) (k b) (a b) (s b) (c b) (i b) (j b))
    (b : B) : ∃ z : GlobalSlots (copyDegree τ k),
      (copyCoordinate τ a s c i j z.1).1=a b ∧ z.1.1 ≠ b := by
  by_cases hk : k b=0
  · have hrepeat : a b ∈ Set.range (s b) := by
      simpa only [Marked,hk,ite_true] using hmarked b
    exact repeated_root_has_external_sample_slot τ k a s c i j W b hk (hshape b) hrepeat
  · obtain ⟨u,r,hcopy⟩ := fresh_marked_external_root_factor
      τ k a s c i j W b hk (hij b) (hmarked b)
    refine ⟨W.val.val (rootSlot τ k b u r),?_,hcopy⟩
    exact (congrArg Prod.fst (W.property (rootSlot τ k b u r))).trans
      (rootCoordinate_fst (τ b) (a b) (c b) (i b) (j b) u)

/-- Every numerical row occurrence has an equal-sample occurrence in a
strictly different copy; merely being a distinct row is insufficient. -/
theorem mixed_row_has_external_same_sample {B : Type*} {d m : ℕ}
    (τ : B → FramedShape) (k : B → Fin 5) (a : B → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d)
    (W : GlobalNumericPairing (copyDegree τ k) (copyCoordinate τ a s c i j))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hij : ∀ b,i b ≠ j b)
    (hmarked : ∀ b,Marked (τ b) (k b) (a b) (s b) (c b) (i b) (j b))
    (x : RowOccurrence τ) : ∃ y : RowOccurrence τ,
      sampleRowLabel τ a s y=sampleRowLabel τ a s x ∧ rowCopy τ y ≠ rowCopy τ x := by
  cases x with
  | inr b =>
    obtain ⟨z,hz,hcopy⟩ := marked_root_has_external_sample_slot
      τ k a s c i j W hshape hij hmarked b
    refine ⟨factorRow τ z.1,(sampleRowLabel_factorRow τ a s c i j z.1).trans hz,?_⟩
    change rowCopy τ (factorRow τ z.1) ≠ b
    rw [factorRow_copy]
    exact hcopy
  | inl x =>
    rcases x with ⟨b,q⟩
    have hfour : Fintype.card (VerticalRootPairGramWick.SourceRowSlots (τ b) q)=4 := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact degreeFourRows_of_horizontalShape (hshape b) q q.isLt
    have hslots : 0 < Fintype.card (VerticalRootPairGramWick.SourceRowSlots (τ b) q) := by
      rw [hfour]
      decide
    obtain ⟨u⟩ := Fintype.card_pos_iff.mp hslots
    by_cases hcopy : (W.val.val (sourceRowSlot τ k b q u)).1.1=b
    · obtain ⟨v,hv⟩ := source_row_mate_is_root_of_same_copy
        τ k a s c i j W b q u hcopy
      have hs : a b=s b q := by
        have hh := congrArg Prod.fst (W.property (sourceRowSlot τ k b q u))
        rw [hv] at hh
        exact (rootCoordinate_fst (τ b) (a b) (c b) (i b) (j b) v.1).symm.trans hh
      obtain ⟨z,hz,hzcopy⟩ := marked_root_has_external_sample_slot
        τ k a s c i j W hshape hij hmarked b
      refine ⟨factorRow τ z.1,(sampleRowLabel_factorRow τ a s c i j z.1).trans
        (hz.trans hs),?_⟩
      change rowCopy τ (factorRow τ z.1) ≠ b
      rw [factorRow_copy]
      exact hzcopy
    · refine ⟨factorRow τ (W.val.val (sourceRowSlot τ k b q u)).1,?_,?_⟩
      · exact (sampleRowLabel_factorRow τ a s c i j _).trans
          (congrArg Prod.fst (W.property (sourceRowSlot τ k b q u)))
      · change rowCopy τ (factorRow τ (W.val.val (sourceRowSlot τ k b q u)).1) ≠ b
        rw [factorRow_copy]
        exact hcopy

/-- The actual rooted row quotient has no class confined to one copy. -/
theorem every_square_class_crosses_copies {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hmarked : AllSectorMarked p k)
    (x : RowOccurrence τ) : ∃ y : RowOccurrence τ,
      p.square.r y x ∧ rowCopy τ y ≠ rowCopy τ x := by
  let l := p.canonicalLabeling
  have hm : AllSectorMarked l.pattern k := by
    simpa only [l,Pattern.canonicalLabeling_pattern] using hmarked
  have hmnum : ∀ b,Marked (τ b) (k b) (l.rootRow b) (l.sourceRows b)
      (l.sourceCircles b) (l.outerLeft b) (l.outerRight b) :=
    fun b => (l.marked_iff k b).mpr (hm b)
  obtain ⟨y,hy,hcopy⟩ := mixed_row_has_external_same_sample τ k l.rootRow l.sourceRows
    l.sourceCircles l.outerLeft l.outerRight (p.canonicalPairing k W)
    hshape l.outer_distinct hmnum x
  refine ⟨y,?_,hcopy⟩
  rw [l.sampleRowLabel_eq_square] at hy
  have hrel : l.pattern.square.r y x := hy
  have hl : l.pattern=p := Pattern.canonicalLabeling_pattern p
  rw [hl] at hrel
  exact hrel

/-- Every genuine row class has a strictly earlier first copy than its
last copy, as a consequence of the actual original-color pairing. -/
theorem rowFirst_lt_rowLast {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hmarked : AllSectorMarked p k)
    (C : Quotient p.square) : rowFirst p C < rowLast p C := by
  induction C using Quotient.inductionOn with
  | h x =>
    obtain ⟨y,hy,hcopy⟩ := every_square_class_crosses_copies p k W hshape hmarked x
    have hxy : Quotient.mk p.square y=Quotient.mk p.square x := Quotient.sound hy
    have hx0 := OriginalEstimatesProof.firstAppearance_le p.square (rowCopy τ) x
    have hx1 := OriginalEstimatesProof.le_lastAppearance p.square (rowCopy τ) x
    have hy0 := OriginalEstimatesProof.firstAppearance_le p.square (rowCopy τ) y
    have hy1 := OriginalEstimatesProof.le_lastAppearance p.square (rowCopy τ) y
    rw [hxy] at hy0 hy1
    change OriginalEstimatesProof.firstAppearance p.square (rowCopy τ) (Quotient.mk p.square x) <
      OriginalEstimatesProof.lastAppearance p.square (rowCopy τ) (Quotient.mk p.square x)
    by_contra hnot
    have hback := le_of_not_gt hnot
    exact hcopy (le_antisymm (hy1.trans (hback.trans hx0)) (hx1.trans (hback.trans hy0)))

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `trace_directions` -/

section

/-! # The chronological support supplied by cyclic trace ports -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival OriginalEstimatesProof

theorem incoming_port_has_past {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (hb : 0 < b.val) :
    rootedCircleFirst p (Quotient.mk p.circle (outerCircle τ b 0)) < b := by
  let a : Fin K := ⟨b.val-1,by have hh := b.isLt;omega⟩
  have ha : nextIndex a=b := by
    apply Fin.ext
    change (b.val-1+1)%K=b.val
    rw [show b.val-1+1=b.val by omega,Nat.mod_eq_of_lt b.isLt]
  have htrace : Quotient.mk p.circle (outerCircle τ a 1)=
      Quotient.mk p.circle (outerCircle τ b 0) := by
    simpa only [ha] using Quotient.sound (p.trace_boundary a)
  have hf := firstAppearance_le p.circle Sigma.fst (outerCircle τ a 1)
  change rootedCircleFirst p (Quotient.mk p.circle (outerCircle τ a 1)) ≤ a at hf
  rw [htrace] at hf
  have hab : a < b := by change b.val-1 < b.val;omega
  exact lt_of_le_of_lt hf hab

theorem outgoing_port_has_future {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (b : Fin K) (hb : b.val+1 < K) :
    b < rootedCircleLast p (Quotient.mk p.circle (outerCircle τ b 1)) := by
  have htrace := Quotient.sound (p.trace_boundary b)
  have hl := le_lastAppearance p.circle Sigma.fst (outerCircle τ (nextIndex b) 0)
  change nextIndex b ≤ rootedCircleLast p
    (Quotient.mk p.circle (outerCircle τ (nextIndex b) 0)) at hl
  rw [←htrace] at hl
  have hbn : b < nextIndex b := by
    change b.val < (b.val+1)%K
    rw [Nat.mod_eq_of_lt hb]
    omega
  exact lt_of_lt_of_le hbn hl

theorem incoming_external_root_first_gives_middle {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (b : Fin K)
    (r : Fin (extraDegree (k b) 0)) (hb : 0 < b.val)
    (hext : (W.val.val (rootSlot τ k b 0 r)).1.1 ≠ b)
    (hf : rowFirst p (Quotient.mk p.square (Sum.inr b))=b) :
    1 ≤ weightedMiddle p b := by
  have hfuture := external_mate_circle_future_of_rowFirst p k W (rootSlot τ k b 0 r) hext hf
  change b < rootedCircleLast p (Quotient.mk p.circle (outerCircle τ b 0)) at hfuture
  exact weightedMiddle_pos_of_circle_middle p b _
    (circle_class_mem_middle p b (outerCircle τ b 0) rfl (incoming_port_has_past p b hb) hfuture)

theorem outgoing_external_root_last_gives_middle {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (b : Fin K)
    (r : Fin (extraDegree (k b) 1)) (hb : b.val+1 < K)
    (hext : (W.val.val (rootSlot τ k b 1 r)).1.1 ≠ b)
    (hl : rowLast p (Quotient.mk p.square (Sum.inr b))=b) :
    1 ≤ weightedMiddle p b := by
  have hpast := external_mate_circle_past_of_rowLast p k W (rootSlot τ k b 1 r) hext hl
  change rootedCircleFirst p (Quotient.mk p.circle (outerCircle τ b 1)) < b at hpast
  exact weightedMiddle_pos_of_circle_middle p b _
    (circle_class_mem_middle p b (outerCircle τ b 1) rfl hpast (outgoing_port_has_future p b hb))

end EllipsoidFitting.Graph.InitialRootedWick

end
