import graph.offdiag.schur.endpoint.selected
import graph.stationary.source_gram
import graph.vertical.root.pair.free.interval_local_pattern
import graph.stationary.source_terminal_singleton_labels

/-!
# Singleton primitive

This module collects the following parts, each in its own section:

- `leading_label_product`: Native proper numerical labels under a selected actual leading graft. The retained relation is the TRUE active projector U_S. Every local edge retains its original unequal-port condition; no source in
- `singleton_numeric_labels`: Exact proper-pair singleton fiber in the actual selected H2 endpoint chart. The retained relation is the original active projector S, never bottom. No framed source domain, source injectivity, or fres
- `singleton_primitive`: A genuine generated singleton at one fixed strict-interior row is read from its actual mates and complete numerical labels. No framed source hypothesis, reconstructed-port field, or source-injection p
-/

/-! ## `leading_label_product` -/

section

/-! Native proper numerical labels under a selected actual leading graft.
The retained relation is the TRUE active projector U_S. Every local edge
retains its original unequal-port condition; no source injection is used. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
open SchurSourcePhysical.Stationary (setLength)
open VerticalRootPairGramWick.FreeInterval
variable {j n t d m : ℕ}

section Leading
variable (l : Fin j → ℕ) (b : Fin j) (S : Finset (Fin j))
  (p : Fin (n+1)) (g : GramWickPattern t) (W : GramPatternPairing g)
  (ht : 0 < t) (hδ : gramDimensionDeficit g=0)
  (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n)

/-- The old proper pairs and the local proper pairs are precisely the
complete original upper pairs, partitioned by the literal edge chart. -/
theorem leading_split_chartCircleProper_iff
    (X : ChartLabels l b (n+t) S
      (StationaryGramSource.rawInsert (EndpointInterior.retainedDegree l b) p W.val P) d m) :
    ChartCircleProper l b (n+t) S
      (StationaryGramSource.rawInsert (EndpointInterior.retainedDegree l b) p W.val P) X.2 ↔
      ChartCircleProper l b n S P
        (StationaryGramSource.splitNumericalLabels (EndpointInterior.retainedDegree l b)
          (retainedAttachment l b) (retainedFactorCircle l b) (retainedProjector l b S)
          p g W ht hδ P X).old.2 ∧
      ∀e : Fin t,
        (StationaryGramSource.splitNumericalLabels (EndpointInterior.retainedDegree l b)
          (retainedAttachment l b) (retainedFactorCircle l b) (retainedProjector l b S)
          p g W ht hδ P X).circle (Quotient.mk _ (e,0)) ≠
        (StationaryGramSource.splitNumericalLabels (EndpointInterior.retainedDegree l b)
          (retainedAttachment l b) (retainedFactorCircle l b) (retainedProjector l b S)
          p g W ht hδ P X).circle (Quotient.mk _ (e,1)) := by
  let Y := StationaryGramSource.splitNumericalLabels (EndpointInterior.retainedDegree l b)
    (retainedAttachment l b) (retainedFactorCircle l b) (retainedProjector l b S)
    p g W ht hδ P X
  have hret (c : RetainedCircle l b) :
      Y.old.2 (Quotient.mk _ (.inl c))=X.2 (Quotient.mk _ (.inl c)) :=
    StationaryGramSource.splitNumericalLabels_old_circle
      (EndpointInterior.retainedDegree l b) (retainedAttachment l b)
      (retainedFactorCircle l b) (retainedProjector l b S)
      p g W ht hδ P X (.inl c)
  have hold (e : Fin n) (u : Fin 2) :
      Y.old.2 (Quotient.mk _ (.inr (e,u)))=
        X.2 (Quotient.mk _ (.inr (oldEdge (t:=t) p e,u))) :=
    StationaryGramSource.splitNumericalLabels_old_circle
      (EndpointInterior.retainedDegree l b) (retainedAttachment l b)
      (retainedFactorCircle l b) (retainedProjector l b S)
      p g W ht hδ P X (.inr (e,u))
  have hnew (e : Fin t) (u : Fin 2) :
      Y.circle (Quotient.mk _ (e,u))=
        X.2 (Quotient.mk _ (.inr (newEdge (t:=t) p e,u))) :=
    StationaryGramSource.splitNumericalLabels_interval_circle
      (EndpointInterior.retainedDegree l b) (retainedAttachment l b)
      (retainedFactorCircle l b) (retainedProjector l b S)
      p g W ht hδ P X (e,u)
  change ChartCircleProper l b (n+t) S _ X.2 ↔
    ChartCircleProper l b n S P Y.old.2 ∧
      ∀e : Fin t,Y.circle (Quotient.mk _ (e,0)) ≠ Y.circle (Quotient.mk _ (e,1))
  constructor
  · intro hX
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro c e he
      exact hX.1 c e ((hret (.inl ⟨c,e,0⟩)).symm.trans
        (he.trans (hret (.inl ⟨c,e,1⟩))))
    · intro e he
      exact hX.2 (oldEdge (t:=t) p e) ((hold e 0).symm.trans (he.trans (hold e 1)))
    · intro e he
      exact hX.2 (newEdge (t:=t) p e) ((hnew e 0).symm.trans (he.trans (hnew e 1)))
  · rintro ⟨hO,hL⟩
    constructor
    · intro c e he
      exact hO.1 c e ((hret (.inl ⟨c,e,0⟩)).trans
        (he.trans (hret (.inl ⟨c,e,1⟩)).symm))
    · intro e he
      obtain ⟨z,rfl⟩ := (edgeEquiv (t:=t) p).surjective e
      cases z with
      | inl e =>
        change X.2 (Quotient.mk _ (.inr (oldEdge (t:=t) p e,0)))=
          X.2 (Quotient.mk _ (.inr (oldEdge (t:=t) p e,1))) at he
        exact hO.2 e ((hold e 0).trans (he.trans (hold e 1).symm))
      | inr e =>
        change X.2 (Quotient.mk _ (.inr (newEdge (t:=t) p e,0)))=
          X.2 (Quotient.mk _ (.inr (newEdge (t:=t) p e,1))) at he
        exact hL e ((hnew e 0).trans (he.trans (hnew e 1).symm))

/-- These local labels include the LITERAL proper-coordinate subtype.
No old/local inequality is added; arbitrary cross-piece coincidences stay. -/
abbrev LeadingProperData :=
  {Y : StationaryGramSource.LeadingNumericalLabels (EndpointInterior.retainedDegree l b)
    (retainedAttachment l b) (retainedFactorCircle l b) (retainedProjector l b S)
    p g W ht P (d:=d) (m:=m) //
    ChartCircleProper l b n S P Y.old.2 ∧
      ∀e : Fin t,Y.circle (Quotient.mk _ (e,0)) ≠ Y.circle (Quotient.mk _ (e,1))}

noncomputable def leadingProperChartDataEquiv :
    {X : ChartLabels l b (n+t) S
      (StationaryGramSource.rawInsert (EndpointInterior.retainedDegree l b) p W.val P) d m //
      ChartCircleProper l b (n+t) S
        (StationaryGramSource.rawInsert (EndpointInterior.retainedDegree l b) p W.val P) X.2} ≃
      LeadingProperData l b S p g W ht P (d:=d) (m:=m) :=
  (StationaryGramSource.leadingNumericalLabelsEquiv (EndpointInterior.retainedDegree l b)
    (retainedAttachment l b) (retainedFactorCircle l b) (retainedProjector l b S)
    p g W ht hδ P).subtypeEquiv
      (fun X => leading_split_chartCircleProper_iff l b S p g W ht hδ P X)

/-- Only the shared local root is supplied by the old numerical word.
Every other local row and every proper local coordinate label is retained. -/
noncomputable def leadingProperDataRootedEquiv :
    LeadingProperData l b S p g W ht P (d:=d) (m:=m) ≃
      {O : ChartLabels l b n S P d m // ChartCircleProper l b n S P O.2} ×
        RootedIntervalLabels g W ht d m where
  toFun Y := (⟨Y.val.old,Y.property.1⟩,
    (fun q => Y.val.row q.val,⟨Y.val.circle,Y.property.2⟩))
  invFun D := ⟨{
    old := D.1.val
    row := fun q => if h : q=localRowRoot g ht then
      D.1.val.1 (StationaryGramSource.oldRowRoot (EndpointInterior.retainedDegree l b)
        (retainedAttachment l b) p P) else D.2.1 ⟨q,h⟩
    circle := D.2.2.val
    root := by simp },D.1.property,D.2.2.property⟩
  left_inv Y := by
    apply Subtype.ext
    apply StationaryGramSource.LeadingNumericalLabels.ext
    · rfl
    · funext q
      change (if h : q=localRowRoot g ht then
        Y.val.old.1 (StationaryGramSource.oldRowRoot (EndpointInterior.retainedDegree l b)
          (retainedAttachment l b) p P) else Y.val.row q)=Y.val.row q
      by_cases hq : q=localRowRoot g ht
      · subst q
        simp only [dite_eq_ite,ite_true]
        exact Y.val.root
      · simp only [dite_eq_right hq]
    · rfl
  right_inv D := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext q
        change (if h : q.val=localRowRoot g ht then
          D.1.val.1 (StationaryGramSource.oldRowRoot (EndpointInterior.retainedDegree l b)
            (retainedAttachment l b) p P) else D.2.1 ⟨q.val,h⟩)=D.2.1 q
        have hq : q.val ≠ localRowRoot g ht := by
          simpa only [localRowRoot,
            VerticalRootPairGramWick.FreeInterval.localRowRoot] using q.property
        simp only [dite_eq_right hq]
      · rfl

/-- Full native numerical fiber, with actual active-projector relation.
This is a genuine inverse, not a factor-cardinality or kernel premise. -/
noncomputable def leadingNumericLabelProductEquiv :
    NumericSectorLabels
      (EndpointInterior.rawChart l b (n+t)
        (StationaryGramSource.rawInsert (EndpointInterior.retainedDegree l b) p W.val P)) S d m ≃
      NumericSectorLabels (EndpointInterior.rawChart l b n P) S d m ×
        RootedIntervalLabels g W ht d m :=
  (numericSectorLabelsChartEquiv l b (n+t) S
    (StationaryGramSource.rawInsert (EndpointInterior.retainedDegree l b) p W.val P) d m).trans
      ((leadingProperChartDataEquiv l b S p g W ht hδ P).trans
        ((leadingProperDataRootedEquiv l b S p g W ht P).trans
          (Equiv.prodCongr (numericSectorLabelsChartEquiv l b n S P d m).symm
            (Equiv.refl _))))

include hδ in
/-- Exact count of proper numerical labels, valid even for empty palettes. -/
theorem leadingNumericLabels_card :
    Nat.card (NumericSectorLabels
      (EndpointInterior.rawChart l b (n+t)
        (StationaryGramSource.rawInsert (EndpointInterior.retainedDegree l b) p W.val P)) S d m)=
      Nat.card (NumericSectorLabels (EndpointInterior.rawChart l b n P) S d m) *
        Nat.card (RootedIntervalLabels g W ht d m) := by
  rw [Nat.card_congr (leadingNumericLabelProductEquiv l b S p g W ht hδ P),Nat.card_prod]

include hδ in
/-- The per-local-word normalized factor includes every proper Gram pair.
It is not the oriented two-edge clean-cell factor. -/
theorem leadingNumericLabels_normalized_card (N : ℕ) :
    (Nat.card (NumericSectorLabels
      (EndpointInterior.rawChart l b (n+t)
        (StationaryGramSource.rawInsert (EndpointInterior.retainedDegree l b) p W.val P)) S d m) : ℝ) *
        (d : ℝ)⁻¹^(2*(N+t)) =
      ((Nat.card (NumericSectorLabels (EndpointInterior.rawChart l b n P) S d m) : ℝ) *
        (d : ℝ)⁻¹^(2*N)) * gramRootedGeneratedColorWeight W.val ht d m := by
  rw [leadingNumericLabels_card l b S p g W ht hδ P,
    rootedIntervalLabels_card g W ht hδ,Nat.cast_mul,Nat.mul_add,pow_add]
  unfold gramRootedGeneratedColorWeight
  ring

end Leading
end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected

end

/-! ## `singleton_numeric_labels` -/

section

/-! Exact proper-pair singleton fiber in the actual selected H2 endpoint chart.
The retained relation is the original active projector S, never bottom.
No framed source domain, source injectivity, or fresh-circle mass is used. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
open VerticalRootPairGramWick.FreeInterval
variable {j n d m : ℕ}
section Singleton
variable (l : Fin j→ℕ) (b : Fin j) (S : Finset (Fin j)) (e : Fin n)
  (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n)

abbrev SingletonUpperLabels := ChartLabels l b (n+1) S
  (StationaryGramSource.singletonRawInsert (EndpointInterior.retainedDegree l b) e π P) d m
abbrev SingletonLowerLabels := ChartLabels l b n S P d m

noncomputable def singletonSplitLabels
    (X : SingletonUpperLabels l b S e π P (d:=d) (m:=m)) :
    SingletonLowerLabels l b S P (d:=d) (m:=m)×Fin m :=
  StationaryGramSource.singletonLabelsSplit (EndpointInterior.retainedDegree l b)
    (retainedAttachment l b) (retainedFactorCircle l b) (retainedProjector l b S) e π P X

noncomputable def singletonMergeLabels
    (Y : SingletonLowerLabels l b S P (d:=d) (m:=m)×Fin m) :
    SingletonUpperLabels l b S e π P (d:=d) (m:=m) :=
  StationaryGramSource.singletonLabelsMerge (EndpointInterior.retainedDegree l b)
    (retainedAttachment l b) (retainedFactorCircle l b) (retainedProjector l b S) e π P Y

/-- Every retained class, including every active endpoint projector
class, has exactly its original label under the split. -/
theorem singletonSplitLabels_retained_circle
    (X : SingletonUpperLabels l b S e π P (d:=d) (m:=m))
    (q : RetainedCircle l b) :
    (singletonSplitLabels l b S e π P X).1.2 (Quotient.mk _ (.inl q))=
      X.2 (Quotient.mk _ (.inl q)) := by
  change (StationaryGramSource.singletonLabelsSplit (EndpointInterior.retainedDegree l b)
    (retainedAttachment l b) (retainedFactorCircle l b) (retainedProjector l b S)
      e π P X).1.2 (Quotient.mk _ (.inl q))=_
  rw [StationaryGramSource.singletonLabelsSplit_old_circle,
    StationaryGramSource.singletonCircleSection_source]

/-- The inverse also preserves every retained label literally. -/
theorem singletonMergeLabels_retained_circle
    (Y : SingletonLowerLabels l b S P (d:=d) (m:=m)) (v : Fin m)
    (q : RetainedCircle l b) :
    (singletonMergeLabels l b S e π P (Y,v)).2 (Quotient.mk _ (.inl q))=
      Y.2 (Quotient.mk _ (.inl q)) := by
  change Y.2 (Quotient.mk _ (StationaryGramSource.singletonCircleCollapse e π (.inl q)))=_
  rw [StationaryGramSource.singletonCircleCollapse_source]

theorem singletonSplitLabels_chartCircleProper
    (X : SingletonUpperLabels l b S e π P (d:=d) (m:=m))
    (hX : ChartCircleProper l b (n+1) S
      (StationaryGramSource.singletonRawInsert (EndpointInterior.retainedDegree l b) e π P) X.2) :
    ChartCircleProper l b n S P (singletonSplitLabels l b S e π P X).1.2 := by
  constructor
  · intro c a
    simpa only [singletonSplitLabels_retained_circle] using hX.1 c a
  · intro a
    change X.2 ((StationaryGramSource.singletonCircleQuotientEquiv
      (EndpointInterior.retainedDegree l b) (retainedFactorCircle l b)
      (retainedProjector l b S) e π P).symm (Quotient.mk _ (.inr (a,0))))≠
      X.2 ((StationaryGramSource.singletonCircleQuotientEquiv
      (EndpointInterior.retainedDegree l b) (retainedFactorCircle l b)
      (retainedProjector l b S) e π P).symm (Quotient.mk _ (.inr (a,1))))
    rw [StationaryGramSource.singletonCircleQuotient_symm_old,
      StationaryGramSource.singletonCircleQuotient_symm_old,
      StationaryGramSource.singletonCircleSection_gram,
      StationaryGramSource.singletonCircleSection_gram]
    exact hX.2 (oldEdge (t:=1) e.succ a)

private theorem singletonLowerPort_label_injective
    (Y : SingletonLowerLabels l b S P (d:=d) (m:=m))
    (hY : ChartCircleProper l b n S P Y.2) :
    Function.Injective (fun u : Fin 2=>Y.2 (Quotient.mk _ (.inr (e,u)))) := by
  intro u v h
  fin_cases u <;> fin_cases v
  · rfl
  · exact False.elim (hY.2 e h)
  · exact False.elim (hY.2 e h.symm)
  · rfl

theorem singletonMergeLabels_chartCircleProper
    (Y : SingletonLowerLabels l b S P (d:=d) (m:=m))
    (hY : ChartCircleProper l b n S P Y.2) (v : Fin m) :
    ChartCircleProper l b (n+1) S
      (StationaryGramSource.singletonRawInsert (EndpointInterior.retainedDegree l b) e π P)
      (singletonMergeLabels l b S e π P (Y,v)).2 := by
  constructor
  · intro c a
    simpa only [singletonMergeLabels_retained_circle] using hY.1 c a
  · intro a
    change Y.2 (Quotient.mk _ (StationaryGramSource.singletonCircleCollapse e π (.inr (a,0))))≠
      Y.2 (Quotient.mk _ (StationaryGramSource.singletonCircleCollapse e π (.inr (a,1))))
    obtain ⟨w,hw⟩ := (edgeEquiv (t:=1) e.succ).surjective a
    cases w with
    | inl w =>
      change oldEdge (t:=1) e.succ w=a at hw
      subst a
      rw [StationaryGramSource.singletonCircleCollapse_old,
        StationaryGramSource.singletonCircleCollapse_old]
      exact hY.2 w
    | inr w =>
      have hw0 : w=0 := Subsingleton.elim _ _
      subst w
      have ha : a=e.succ := hw.symm.trans (by apply Fin.ext;rfl)
      rw [ha,StationaryGramSource.singletonCircleCollapse_new,
        StationaryGramSource.singletonCircleCollapse_new]
      intro h
      have hh := π.symm.injective (singletonLowerPort_label_injective l b S e P Y hY h)
      exact (by decide : (0 : Fin 2)≠1) hh

/-- Complete proper numerical labels of a fixed-orientation actual
internal singleton equal the lower proper labels times one sample. -/
noncomputable def singletonProperChartLabelsEquiv :
    {X : SingletonUpperLabels l b S e π P (d:=d) (m:=m) //
      ChartCircleProper l b (n+1) S
        (StationaryGramSource.singletonRawInsert (EndpointInterior.retainedDegree l b) e π P) X.2}≃
    {Y : SingletonLowerLabels l b S P (d:=d) (m:=m) //
      ChartCircleProper l b n S P Y.2}×Fin m where
  toFun X := (⟨(singletonSplitLabels l b S e π P X.val).1,
    singletonSplitLabels_chartCircleProper l b S e π P X.val X.property⟩,
      (singletonSplitLabels l b S e π P X.val).2)
  invFun Y := ⟨singletonMergeLabels l b S e π P (Y.1.val,Y.2),
    singletonMergeLabels_chartCircleProper l b S e π P Y.1.val Y.1.property Y.2⟩
  left_inv X := by
    apply Subtype.ext
    exact StationaryGramSource.singletonLabelsMerge_split
      (EndpointInterior.retainedDegree l b) (retainedAttachment l b) (retainedFactorCircle l b)
      (retainedProjector l b S) e π P X.val
  right_inv Y := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (StationaryGramSource.singletonLabelsSplit_merge
        (EndpointInterior.retainedDegree l b) (retainedAttachment l b) (retainedFactorCircle l b)
        (retainedProjector l b S) e π P (Y.1.val,Y.2))
    · change (singletonSplitLabels l b S e π P
        (singletonMergeLabels l b S e π P (Y.1.val,Y.2))).2=Y.2
      exact congrArg Prod.snd (StationaryGramSource.singletonLabelsSplit_merge
        (EndpointInterior.retainedDegree l b) (retainedAttachment l b) (retainedFactorCircle l b)
        (retainedProjector l b S) e π P (Y.1.val,Y.2))

/-- The genuine ACTUAL original numerical fiber. This is a fixed pi
internal singleton, not a two-circle clean-unit mass assertion. -/
noncomputable def numericSectorLabelsSingletonEquiv :
    NumericSectorLabels
      (EndpointInterior.rawChart l b (n+1)
        (StationaryGramSource.singletonRawInsert (EndpointInterior.retainedDegree l b) e π P)) S d m≃
    NumericSectorLabels (EndpointInterior.rawChart l b n P) S d m×Fin m :=
  (numericSectorLabelsChartEquiv l b (n+1) S
    (StationaryGramSource.singletonRawInsert (EndpointInterior.retainedDegree l b) e π P) d m).trans
    ((singletonProperChartLabelsEquiv l b S e π P).trans
      (Equiv.prodCongr (numericSectorLabelsChartEquiv l b n S P d m).symm (Equiv.refl _)))

end Singleton
end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected

end

/-! ## `singleton_primitive` -/

section

/-! A genuine generated singleton at one fixed strict-interior row is read
from its actual mates and complete numerical labels. No framed source
hypothesis, reconstructed-port field, or source-injection premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected
open InitialWrapHermite
variable {j n d m : ℕ}

abbrev ProperSelectedChartWord (l : Fin j→ℕ) (b : Fin j) (S : Finset (Fin j))
    (n d m : ℕ) :=
  ΣP : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) n,
    {Y : ChartLabels l b n S P d m //ChartCircleProper l b n S P Y.2}

abbrev EndpointNumericWord (L : Fin j→ℕ) (S : Finset (Fin j)) (d m : ℕ) :=
  ΣP : SchurEndpointRawPairing L,NumericSectorLabels P S d m

section Primitive
variable (l : Fin j→ℕ) (b : Fin j) (S : Finset (Fin j)) (e : Fin n)

abbrev SingletonChartPrimitiveInput :=
  Equiv.Perm (Fin 2)×(ProperSelectedChartWord l b S n d m×Fin m)

abbrev SingletonChartPrimitiveOutput :=
  {X : ProperSelectedChartWord l b S (n+1) d m //
    ∀v,(StationaryGramSource.rowSetoid (EndpointInterior.retainedDegree l b)
      (retainedAttachment l b) (n+1) X.1).r
      v (StationaryGramSource.singletonRowEquiv e (.inr (0 : Fin 1)))→
      v=StationaryGramSource.singletonRowEquiv e (.inr (0 : Fin 1))}

noncomputable def singletonChartPrimitiveWord
    (X : SingletonChartPrimitiveInput l b S (n:=n) (d:=d) (m:=m)) :
    ProperSelectedChartWord l b S (n+1) d m :=
  ⟨StationaryGramSource.singletonRawInsert (EndpointInterior.retainedDegree l b) e X.1 X.2.1.1,
    (singletonProperChartLabelsEquiv l b S e X.1 X.2.1.1).symm (X.2.1.2,X.2.2)⟩

noncomputable def singletonChartPrimitiveOutput
    (X : SingletonChartPrimitiveInput l b S (n:=n) (d:=d) (m:=m)) :
    SingletonChartPrimitiveOutput l b S e (d:=d) (m:=m) :=
  ⟨singletonChartPrimitiveWord l b S e X,
    StationaryGramSource.singletonRawInsert_generated_singleton
      (EndpointInterior.retainedDegree l b) (retainedAttachment l b) e X.1 X.2.1.1⟩

theorem singletonChartPrimitiveOutput_injective :
    Function.Injective (singletonChartPrimitiveOutput l b S e (d:=d) (m:=m)) := by
  rintro ⟨π,⟨⟨P,Y⟩,v⟩⟩ ⟨ρ,⟨⟨Q,Z⟩,w⟩⟩ h
  have hw := congrArg Subtype.val h
  have hr := congrArg (fun X : ProperSelectedChartWord l b S (n+1) d m=>X.1) hw
  change StationaryGramSource.singletonRawInsert (EndpointInterior.retainedDegree l b) e π P=
    StationaryGramSource.singletonRawInsert (EndpointInterior.retainedDegree l b) e ρ Q at hr
  have hp : (π,P)=(ρ,Q) :=
    StationaryGramSource.singletonRawInsert_joint_injective (EndpointInterior.retainedDegree l b) e hr
  have hπ := congrArg Prod.fst hp
  have hP := congrArg Prod.snd hp
  dsimp only at hπ hP
  subst ρ
  subst Q
  have hL := eq_of_heq (Sigma.mk.inj_iff.mp hw).2
  change (singletonProperChartLabelsEquiv l b S e π P).symm (Y,v)=
    (singletonProperChartLabelsEquiv l b S e π P).symm (Z,w) at hL
  have hh := (singletonProperChartLabelsEquiv l b S e π P).symm.injective hL
  cases hh
  rfl

private theorem properSelectedChartWord_cast_eq
    {P Q : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree l b) (n+1)}
    (h : P=Q) (Y : {Y : ChartLabels l b (n+1) S Q d m //
      ChartCircleProper l b (n+1) S Q Y.2}) :
    (⟨P,h.symm ▸ Y⟩ : ProperSelectedChartWord l b S (n+1) d m)=⟨Q,Y⟩ := by
  cases h
  rfl

/-- The reader obtains the actual orientation from the generated
singleton and its unequal selected Gram pair. It then restricts the
literal original mates; no raw reconstruction condition is supplied. -/
theorem singletonChartPrimitiveOutput_surjective :
    Function.Surjective (singletonChartPrimitiveOutput l b S e (d:=d) (m:=m)) := by
  rintro ⟨⟨Q,Y⟩,hs⟩
  let hd := Y.property.2 e.succ
  let E := StationaryGramSource.singletonActualPortEquiv (EndpointInterior.retainedDegree l b)
    (retainedAttachment l b) (retainedFactorCircle l b) (retainedProjector l b S)
    e Q Y.val hs hd
  let P := StationaryGramSource.singletonActualErasedRaw (EndpointInterior.retainedDegree l b)
    (retainedAttachment l b) (retainedFactorCircle l b) (retainedProjector l b S)
    e Q Y.val hs hd
  have hr : StationaryGramSource.singletonRawInsert (EndpointInterior.retainedDegree l b) e E.symm P=Q :=
    StationaryGramSource.singletonActualErasedRaw_rebuild
      (EndpointInterior.retainedDegree l b) (retainedAttachment l b)
      (retainedFactorCircle l b) (retainedProjector l b S) e Q Y.val hs hd
  let Y' : {Z : ChartLabels l b (n+1) S
      (StationaryGramSource.singletonRawInsert (EndpointInterior.retainedDegree l b) e E.symm P) d m //
      ChartCircleProper l b (n+1) S
        (StationaryGramSource.singletonRawInsert (EndpointInterior.retainedDegree l b) e E.symm P) Z.2} :=
    hr.symm ▸ Y
  let Z := (singletonProperChartLabelsEquiv l b S e E.symm P) Y'
  refine ⟨(E.symm,(⟨P,Z.1⟩,Z.2)),?_⟩
  apply Subtype.ext
  change (⟨StationaryGramSource.singletonRawInsert (EndpointInterior.retainedDegree l b) e E.symm P,
    (singletonProperChartLabelsEquiv l b S e E.symm P).symm Z⟩ :
      ProperSelectedChartWord l b S (n+1) d m)=⟨Q,Y⟩
  have hz := (singletonProperChartLabelsEquiv l b S e E.symm P).symm_apply_apply Y'
  change (singletonProperChartLabelsEquiv l b S e E.symm P).symm Z=Y' at hz
  rw [hz]
  exact properSelectedChartWord_cast_eq l b S hr Y

noncomputable def singletonChartPrimitiveEquiv :
    SingletonChartPrimitiveInput l b S (n:=n) (d:=d) (m:=m)≃
      SingletonChartPrimitiveOutput l b S e (d:=d) (m:=m) :=
  Equiv.ofBijective (singletonChartPrimitiveOutput l b S e)
    ⟨singletonChartPrimitiveOutput_injective l b S e,
      singletonChartPrimitiveOutput_surjective l b S e⟩

/-- The word carrier is the complete original raw pairing and its actual
A/D/c numerical fiber, reindexed by the checked original factor chart. -/
noncomputable def endpointNumericWordChartEquiv (k : ℕ) :
    ProperSelectedChartWord l b S k d m≃
      EndpointNumericWord (SchurSourcePhysical.Stationary.setLength l b k) S d m :=
  Equiv.sigmaCongr (EndpointInterior.rawChart l b k)
    (fun P=>(numericSectorLabelsChartEquiv l b k S P d m).symm)

/-- A computed ACTUAL original physical row, the row at copy b and
strict-interior position e.val+1. There is no row/chart field in the word. -/
noncomputable def singletonPhysicalRow :
    Row (SchurSourcePhysical.Stationary.setLength l b (n+1)) :=
  rowEquiv l b (n+1) (StationaryGramSource.singletonRowEquiv e (.inr (0 : Fin 1)))

def PhysicalSingletonAt
    (P : SchurEndpointRawPairing (SchurSourcePhysical.Stationary.setLength l b (n+1))) : Prop :=
  ∀v,rowSetoid P v (singletonPhysicalRow l b e)→ v=singletonPhysicalRow l b e

/-- Exact original generated-row predicate; the old/new row map is not
assumed to preserve it, but the checked two-way original kernel proves it. -/
theorem singletonChartPredicate_iff_physical
    (X : ProperSelectedChartWord l b S (n+1) d m) :
    (∀v,(StationaryGramSource.rowSetoid (EndpointInterior.retainedDegree l b)
      (retainedAttachment l b) (n+1) X.1).r
      v (StationaryGramSource.singletonRowEquiv e (.inr (0 : Fin 1)))→
      v=StationaryGramSource.singletonRowEquiv e (.inr (0 : Fin 1))) ↔
    PhysicalSingletonAt l b e (endpointNumericWordChartEquiv l b S (n+1) X).1 := by
  constructor
  · intro h v hv
    obtain ⟨w,rfl⟩ := (rowEquiv l b (n+1)).surjective v
    have hw := (rowSetoid_chart_iff l b (n+1) X.1 w
      (StationaryGramSource.singletonRowEquiv e (.inr (0 : Fin 1)))).mpr hv
    exact congrArg (rowEquiv l b (n+1)) (h w hw)
  · intro h v hv
    apply (rowEquiv l b (n+1)).injective
    exact h _ ((rowSetoid_chart_iff l b (n+1) X.1 v
      (StationaryGramSource.singletonRowEquiv e (.inr (0 : Fin 1)))).mp hv)

/-- Full actual word primitive. Every upper actual singleton is reached;
the lower word is arbitrary apart from its original numerical properness. -/
noncomputable def endpointSingletonPrimitiveEquiv :
    (Equiv.Perm (Fin 2)×
      (EndpointNumericWord (SchurSourcePhysical.Stationary.setLength l b n) S d m×Fin m))≃
    {X : EndpointNumericWord (SchurSourcePhysical.Stationary.setLength l b (n+1)) S d m //
      PhysicalSingletonAt l b e X.1} :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
    (endpointNumericWordChartEquiv l b S n).symm (Equiv.refl _))).trans
    ((singletonChartPrimitiveEquiv l b S e).trans
      (Equiv.subtypeEquiv (endpointNumericWordChartEquiv l b S (n+1))
        (fun X=>singletonChartPredicate_iff_physical l b S e X)))

/-- The actual writer raw is the existing original-slot insertion,
not just a pairing with an equivalent generated kernel. -/
theorem endpointSingletonPrimitiveEquiv_raw
    (X : Equiv.Perm (Fin 2)×
      (EndpointNumericWord (SchurSourcePhysical.Stationary.setLength l b n) S d m×Fin m)) :
    (endpointSingletonPrimitiveEquiv l b S e X).val.1=
      EndpointInterior.rawInsert l b e X.1 X.2.1.1 := by
  rfl

/-- The centered endpoint-group predicate is preserved by the actual
original writer, independently of any NoLeading or reduced-row domain. -/
theorem endpointSingletonPrimitiveEquiv_crosses_iff
    (X : Equiv.Perm (Fin 2)×
      (EndpointNumericWord (SchurSourcePhysical.Stationary.setLength l b n) S d m×Fin m)) :
    EverySchurEndpointGroupCrosses (endpointSingletonPrimitiveEquiv l b S e X).val.1 ↔
      EverySchurEndpointGroupCrosses X.2.1.1 := by
  rw [endpointSingletonPrimitiveEquiv_raw]
  exact EndpointInterior.rawInsert_crosses_iff l b e X.1 X.2.1.1

private def singletonCrossingInputProductEquiv :
    (Equiv.Perm (Fin 2)×
      ({X : EndpointNumericWord (SchurSourcePhysical.Stationary.setLength l b n) S d m //
        EverySchurEndpointGroupCrosses X.1}×Fin m))≃
    {X : Equiv.Perm (Fin 2)×
      (EndpointNumericWord (SchurSourcePhysical.Stationary.setLength l b n) S d m×Fin m) //
      EverySchurEndpointGroupCrosses X.2.1.1} where
  toFun X := ⟨(X.1,(X.2.1.val,X.2.2)),X.2.1.property⟩
  invFun X := (X.val.1,(⟨X.val.2.1,X.property⟩,X.val.2.2))
  left_inv X := by rfl
  right_inv X := by apply Subtype.ext;rfl

private def singletonCrossingOutputFlattenEquiv :
    {Y : {Y : EndpointNumericWord (SchurSourcePhysical.Stationary.setLength l b (n+1)) S d m //
      PhysicalSingletonAt l b e Y.1} // EverySchurEndpointGroupCrosses Y.val.1}≃
    {Y : EndpointNumericWord (SchurSourcePhysical.Stationary.setLength l b (n+1)) S d m //
      PhysicalSingletonAt l b e Y.1 ∧EverySchurEndpointGroupCrosses Y.1} where
  toFun Y := ⟨Y.val.val,⟨Y.val.property,Y.property⟩⟩
  invFun Y := ⟨⟨Y.val,Y.property.1⟩,Y.property.2⟩
  left_inv Y := by apply Subtype.ext;apply Subtype.ext;rfl
  right_inv Y := by apply Subtype.ext;rfl

/-- Exact original centered singleton fiber. Its only restriction is the
true endpoint-group crossing predicate on both complete numerical words. -/
noncomputable def endpointCenteredSingletonPrimitiveEquiv :
    (Equiv.Perm (Fin 2)×
      ({X : EndpointNumericWord (SchurSourcePhysical.Stationary.setLength l b n) S d m //
        EverySchurEndpointGroupCrosses X.1}×Fin m))≃
    {Y : EndpointNumericWord (SchurSourcePhysical.Stationary.setLength l b (n+1)) S d m //
      PhysicalSingletonAt l b e Y.1 ∧EverySchurEndpointGroupCrosses Y.1} :=
  (singletonCrossingInputProductEquiv l b S (n:=n) (d:=d) (m:=m)).trans
    ((Equiv.subtypeEquiv (endpointSingletonPrimitiveEquiv l b S e)
      (fun X=>(endpointSingletonPrimitiveEquiv_crosses_iff l b S e X).symm)).trans
        (singletonCrossingOutputFlattenEquiv l b S e))

theorem endpointCenteredSingletonPrimitiveEquiv_raw
    (X : Equiv.Perm (Fin 2)×
      ({X : EndpointNumericWord (SchurSourcePhysical.Stationary.setLength l b n) S d m //
        EverySchurEndpointGroupCrosses X.1}×Fin m)) :
    (endpointCenteredSingletonPrimitiveEquiv l b S e X).val.1=
      EndpointInterior.rawInsert l b e X.1 X.2.1.val.1 := by
  exact endpointSingletonPrimitiveEquiv_raw l b S e (X.1,(X.2.1.val,X.2.2))

end Primitive
end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointSelected

end
