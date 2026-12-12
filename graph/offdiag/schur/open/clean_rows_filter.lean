import graph.offdiag.schur.open.clean
import graph.offdiag.schur.mixed.row_join_euler
import graph.stationary.open_clean_row_fibers
import graph.offdiag.schur.multi_walk_clean_chart
import graph.offdiag.schur.actual.reduced_domain

/-!
# Clean rows filter

This module collects the following parts, each in its own section:

- `clean_dimension`: The same-copy OPEN clean cell adds exactly two physical rows, one actual generated row class and two actual generated circle classes. The original raw dimension deficit is invariant in every output se
- `clean_row_nonsingleton`: Exact common reduced-row status for the actual same-copy open clean primitive. All actual source and other-copy physical rows are retained, and the new generated row has precisely its two fresh physic
- `clean_rows_filter`: Exact row-selector transport on the actual proper label fibers. The selector is the genuine all-copy NoLaterSingleton predicate; equivalence to full nonsingleton rows is proved using original source/o
-/

/-! ## `clean_dimension` -/

section

/-! The same-copy OPEN clean cell adds exactly two physical rows, one
actual generated row class and two actual generated circle classes.
The original raw dimension deficit is invariant in every output sector. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
variable {I : Type} [Fintype I] {n : ℕ}
section Dimension
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
local notation "lo" => rawPairingEquiv τ l s b n P
local notation "up" => openCleanRaw τ l s b B.layout B.side π P

theorem openClean_physical_rows_card :
    Nat.card (Row τ (setLength l b (n+2)))=Nat.card (Row τ (setLength l b n))+2 := by
  have hu : Nat.card (Row τ (setLength l b (n+2)))=Nat.card (RetainedRow τ l b)+(n+3) := by
    calc
      _=Nat.card (StationaryGramSource.PhysicalRow (RetainedRow τ l b) (n+2)) :=
        (Nat.card_congr (rowEquiv τ l b (n+2))).symm
      _=Nat.card (RetainedRow τ l b)+Nat.card (Fin (n+2+1)) := Nat.card_sum
      _=_ := by rw [Nat.card_fin]
  have hl : Nat.card (Row τ (setLength l b n))=Nat.card (RetainedRow τ l b)+(n+1) := by
    calc
      _=Nat.card (StationaryGramSource.PhysicalRow (RetainedRow τ l b) n) :=
        (Nat.card_congr (rowEquiv τ l b n)).symm
      _=Nat.card (RetainedRow τ l b)+Nat.card (Fin (n+1)) := Nat.card_sum
      _=_ := by rw [Nat.card_fin]
  omega

theorem openClean_circle_classes_card :
    Nat.card (Quotient (circleSetoid τ (setLength l b (n+2)) s up))=
      Nat.card (Quotient (circleSetoid τ (setLength l b n) s lo))+2 := by
  rw [Nat.card_congr (openCleanCircleQuotientEquiv τ l s b B.layout B.side π P),
    Nat.card_sum,Nat.card_fin]

theorem openClean_row_classes_card
    (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree τ l s b) B P) :
    Nat.card (Quotient (rowSetoid τ (setLength l b (n+2)) s up))=
      Nat.card (Quotient (rowSetoid τ (setLength l b n) s lo))+1 := by
  rw [Nat.card_congr (openCleanRowQuotientEquiv τ l s b B π P hP),Nat.card_sum,Nat.card_fin]

theorem openClean_raw_dimension_deficit
    (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree τ l s b) B P) :
    mixedRawDimensionDeficit τ (setLength l b (n+2)) s up=
      mixedRawDimensionDeficit τ (setLength l b n) s lo := by
  unfold mixedRawDimensionDeficit
  rw [openClean_physical_rows_card τ l b,
    openClean_row_classes_card τ l s b B π P hP,
    openClean_circle_classes_card τ l s b B π P]
  push_cast
  ring
end Dimension
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `clean_row_nonsingleton` -/

section

/-! Exact common reduced-row status for the actual same-copy open clean
primitive. All actual source and other-copy physical rows are retained,
and the new generated row has precisely its two fresh physical positions. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n : ℕ}

omit [Fintype I] in
private theorem noSingletonPhysicalRows_chart_iff (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) (n : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    NoSingletonPhysicalRows τ (setLength l b n) s (rawPairingEquiv τ l s b n P)↔
      ∀v : StationaryGramSource.PhysicalRow (RetainedRow τ l b) n,∃w,w≠v ∧
        (StationaryGramSource.rowSetoid (retainedDegree τ l s b) (retainedAttachment τ l b) n P).r w v := by
  let E:=rowEquiv τ l b n
  constructor
  · intro h v
    obtain ⟨w,hw,hr⟩:=h (E v)
    refine ⟨E.symm w,?_,?_⟩
    · intro he
      apply hw
      have hh:=congrArg E he
      simpa only [Equiv.apply_symm_apply] using hh
    · apply (rowSetoid_chart_iff τ l s b n P _ _).mpr
      simpa only [E,Equiv.apply_symm_apply] using hr
  · intro h v
    obtain ⟨w,hw,hr⟩:=h (E.symm v)
    refine ⟨E w,?_,?_⟩
    · intro he
      apply hw
      have hh:=congrArg E.symm he
      simpa only [Equiv.symm_apply_apply] using hh
    · have hh:=(rowSetoid_chart_iff τ l s b n P _ _).mp hr
      simpa only [E,Equiv.apply_symm_apply] using hh

omit [Fintype I] in
theorem openClean_noSingletonPhysicalRows_iff (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) (B : FiniteOpenDoubleGap.Boundary n)
    (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree τ l s b) B P) :
    NoSingletonPhysicalRows τ (setLength l b (n+2)) s (openCleanRaw τ l s b B.layout B.side π P)↔
      NoSingletonPhysicalRows τ (setLength l b n) s (rawPairingEquiv τ l s b n P) := by
  unfold openCleanRaw
  rw [noSingletonPhysicalRows_chart_iff,noSingletonPhysicalRows_chart_iff]
  exact StationaryGramSource.OpenClean.noSingletonPhysicalRows_iff
    (retainedDegree τ l s b) (retainedAttachment τ l b) B π P hP

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `clean_rows_filter` -/

section

/-! Exact row-selector transport on the actual proper label fibers. The
selector is the genuine all-copy NoLaterSingleton predicate; equivalence
to full nonsingleton rows is proved using original source/output survival,
not treated as definitional. Empty label fibers contribute zero separately. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type} [Fintype I] {n d m : ℕ}

omit [Fintype I] in
theorem actualNoLaterSingletonOn_of_noSingletonPhysicalRows (τ : I→ FramedShape)
    (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (h : NoSingletonPhysicalRows τ l s P) (R : Finset I) :
    ActualNoLaterSingletonOn τ l s R P := by
  intro c hc q hsingle
  obtain ⟨r,hr,hrel⟩:=h (.inr ⟨c,q.succ⟩)
  exact hr (hsingle r hrel)

theorem GeneratedLabels.rows_domain_iff_noSingletonPhysicalRows (τ : I→ FramedShape)
    (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (X : GeneratedLabels τ l s P d m) (hshape : ∀c,ProperHorizontalShape (τ c)) :
    ActualNoLaterSingletonOn τ l s Finset.univ P↔NoSingletonPhysicalRows τ l s P :=
  ⟨GeneratedLabels.noSingletonPhysicalRows_of_rows_domain τ l s P X hshape,
    fun h=>actualNoLaterSingletonOn_of_noSingletonPhysicalRows τ l s P h Finset.univ⟩

theorem openClean_noLaterSingletonOn_univ_iff (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) (B : FiniteOpenDoubleGap.Boundary n)
    (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree τ l s b) B P)
    (X : GeneratedLabels τ (setLength l b (n+2)) s (openCleanRaw τ l s b B.layout B.side π P) d m)
    (hshape : ∀c,ProperHorizontalShape (τ c)) :
    ActualNoLaterSingletonOn τ (setLength l b (n+2)) s Finset.univ (openCleanRaw τ l s b B.layout B.side π P)↔
      ActualNoLaterSingletonOn τ (setLength l b n) s Finset.univ (rawPairingEquiv τ l s b n P) := by
  let Y:=(openCleanGeneratedLabelProductEquiv τ l s b B π P hP X).1
  rw [GeneratedLabels.rows_domain_iff_noSingletonPhysicalRows τ (setLength l b (n+2)) s _ X hshape,
    GeneratedLabels.rows_domain_iff_noSingletonPhysicalRows τ (setLength l b n) s _ Y hshape]
  exact openClean_noSingletonPhysicalRows_iff τ l s b B π P hP

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
