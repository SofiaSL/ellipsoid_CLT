import graph.vertical.root.pair.full_no_leading_domain
import graph.vertical.root.pair.open.no_leading_selected
import graph.multi.walk.open.other_no_leading
import graph.multi.walk.two.walk_other_no_leading
import graph.vertical.root.pair.structural.clean_stream_equiv
import graph.vertical.root.pair.stem.entry_recovery
import graph.vertical.root.pair.complete_compact_source_collision
import graph.multi.walk.clean.full_signed_family

/-!
# Terminal source resources

This module collects the following parts, each in its own section:

- `no_leading_primitives`: Every actual walk, selected or retained, preserves its exact leading condition under a genuine clean primitive. Structural properness is derived on the actual OPEN domain; no State field or leading or
- `terminal_source_resources`: The actual compact terminal has a genuine ORIGINAL source witness at its canonical quotient palettes. Hence the existing introduced-source cut and run-start bounds apply to that same terminal raw diag
-/

/-! ## `no_leading_primitives` -/

section

/-! Every actual walk, selected or retained, preserves its exact leading
condition under a genuine clean primitive. Structural properness is
derived on the actual OPEN domain; no State field or leading oracle is added. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths)
variable {F I : Type} [Fintype I] {n k : ℕ}

 omit [Fintype I] in
 theorem clean_allNoLeading_iff (r : F→ℕ) (L : I→ℕ) (b c : I) (hbc : b≠c)
    (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree r L b c) n k)
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree r L b c) e f side P) :
    MultiWalkSource.AllNoLeading r (setLengths L b c (n+1) (k+1))
      (rawPairingEquiv r L b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree r L b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)) ↔
      MultiWalkSource.AllNoLeading r (setLengths L b c n k) (rawPairingEquiv r L b c hbc n k P) := by
  let p:=StationaryTwoWalkSource.endpointIndex e (side 0)
  let q:=StationaryTwoWalkSource.endpointIndex f (side 1)
  let Q:=rawPairingEquiv r L b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.rawInsert (retainedDegree r L b c) p q side π P)
  let R:=rawPairingEquiv r L b c hbc n k P
  have heach (j : I) : MultiWalkSource.NoLeadingWalk r (setLengths L b c (n+1) (k+1)) Q j ↔
      MultiWalkSource.NoLeadingWalk r (setLengths L b c n k) R j := by
    by_cases hjb : j=b
    · subst j
      exact clean_left_noLeadingWalk_iff r L b c hbc e f side π P hP
    · by_cases hjc : j=c
      · subst j
        exact clean_right_noLeadingWalk_iff r L b c hbc e f side π P hP
      · simpa only [rawInsert,R,Equiv.symm_apply_apply] using
          (clean_other_noLeadingWalk_iff r L b c hbc p q j hjb hjc side π R)
  constructor
  · intro h j
    exact (heach j).mp (h j)
  · intro h j
    exact (heach j).mpr (h j)
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.OpenCircles
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanSelectedOriginalEdge)
variable {B : Type} [Fintype B] {n : ℕ}

 omit [Fintype B] in
 theorem clean_allNoLeading_iff
    (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ) (b : B⊕B)
    (next : B→ B) (A : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing
      (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b) n)
    (hP : StationaryGramSource.OpenClean.CrossMates
      (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b) A P)
    (hrows : MultiWalkSource.NoSingletonRows (retainedDegree σ κ) (retainedAttachment σ)
      (setLength L b n) (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P))
    (a : MultiWalkSource.CleanEdge (retainedDegree σ κ) (setLength L b n)
      (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P))
    (ha : a.val=openCleanSelectedOriginalEdge L b A 0)
    (hlo : StructurallyAdmissibleAt σ κ (setLength L b n) next
      (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P))
    (hup : StructurallyAdmissibleAt σ κ (setLength L b (n+2)) next
      (MultiWalkSource.OpenClean.rawInsert (retainedDegree σ κ) L b A.layout A.side π
        (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P))) :
    MultiWalkSource.AllNoLeading (retainedDegree σ κ) (setLength L b (n+2))
      (MultiWalkSource.OpenClean.rawInsert (retainedDegree σ κ) L b A.layout A.side π
        (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P)) ↔
      MultiWalkSource.AllNoLeading (retainedDegree σ κ) (setLength L b n)
        (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P) := by
  have heach (j : B⊕B) : MultiWalkSource.NoLeadingWalk (retainedDegree σ κ) (setLength L b (n+2))
      (MultiWalkSource.OpenClean.rawInsert (retainedDegree σ κ) L b A.layout A.side π
        (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P)) j ↔
      MultiWalkSource.NoLeadingWalk (retainedDegree σ κ) (setLength L b n)
        (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P) j := by
    by_cases hj : j=b
    · subst j
      exact clean_noLeadingWalk_iff σ κ L b next A π P hP hrows a ha hlo hup
    · exact MultiWalkSource.OpenClean.clean_other_noLeadingWalk_iff (retainedDegree σ κ)
        L b j hj A.layout A.side π (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P)
  constructor
  · intro h j
    exact (heach j).mp (h j)
  · intro h j
    exact (heach j).mpr (h j)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk.OpenCircles

end

/-! ## `terminal_source_resources` -/

section

/-! The actual compact terminal has a genuine ORIGINAL source witness at
its canonical quotient palettes. Hence the existing introduced-source
cut and run-start bounds apply to that same terminal raw diagram. Both
combined profiles are retained, and the resource is measured by the full
physical row/circle continuation costs, including isolated ghosts. This
is a source-cut bridge, not a bound on every dirty edge or clean cap. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport SourceCollision OriginalEstimatesProof
open MultiWalkSource.RawCleanUnitState
variable {K : ℕ}

 def sourceProfile (L : Fin K⊕Fin K→ℕ) : Fin K→ℕ:=fun b=>L (.inr b)
 def gramProfile (L : Fin K⊕Fin K→ℕ) : Fin K→ℕ:=fun b=>L (.inl b)

 theorem combinedLength_eq (L : Fin K⊕Fin K→ℕ) :
    walkLength (sourceProfile L) (gramProfile L)=L := by
  funext j
  cases j <;> rfl

variable (σ : Fin K→ FramedShape) (κ : Fin K→ Fin 3) (L : Fin K⊕Fin K→ℕ)
  (hσ : ∀b,ProperHorizontalShape (σ b))
  (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)

noncomputable def profileRaw :
    MultiWalkSource.RawPairing (retainedDegree σ κ)
      (walkLength (sourceProfile L) (gramProfile L)):=
  rawLengthCast (retainedDegree σ κ) (combinedLength_eq L).symm P

noncomputable def originalProfileRaw :
    VerticalRootPairGramWick.RawPairing (stemFamily σ (sourceProfile L)) κ (gramProfile L):=
  rawPairingEquiv σ (sourceProfile L) κ (gramProfile L) hσ (profileRaw σ κ L P)

 theorem originalProfileRaw_structurallyAdmissible
    (h : StructurallyAdmissibleAt σ κ L nextIndex P) :
    SourceCollision.StructurallyAdmissible (stemFamily σ (sourceProfile L)) κ (gramProfile L)
      nextIndex (originalProfileRaw σ κ L hσ P) := by
  apply (structurallyAdmissibleAt_iff_original σ (sourceProfile L) κ (gramProfile L)
    hσ nextIndex (profileRaw σ κ L P)).mp
  exact (structurallyAdmissibleAt_lengthCast_iff σ κ (combinedLength_eq L).symm nextIndex P).mpr h

/-- This witness uses canonical ORIGINAL quotient colors; it does not
assert that the terminal is labelable in any prescribed dimensions. -/
noncomputable def originalProfileNumeric
    (h : StructurallyAdmissibleAt σ κ L nextIndex P) :
    SameRawNumericLabels (stemFamily σ (sourceProfile L)) κ (gramProfile L) nextIndex
      (originalProfileRaw σ κ L hσ P)
      (structuralCirclePalette (stemFamily σ (sourceProfile L)) κ (gramProfile L)
        nextIndex (originalProfileRaw σ κ L hσ P))
      (structuralRowPalette (stemFamily σ (sourceProfile L)) κ (gramProfile L)
        (originalProfileRaw σ κ L hσ P)):=
  canonicalStructuralNumeric _ _ _ _ _ (originalProfileRaw_structurallyAdmissible σ κ L hσ P h)

private theorem rowCost_lengthCast {A B I : Type} [Fintype B] [Fintype I]
    (r : A→ℕ) (α : A→ Attachment B I) {l k : I→ℕ} (h : l=k)
    (Q : MultiWalkSource.RawPairing r l) :
    quotientContinuationCost (MultiWalkSource.rowSetoid r α k (rawLengthCast r h Q))=
      quotientContinuationCost (MultiWalkSource.rowSetoid r α l Q) := by
  cases h
  rfl

private theorem circleCost_lengthCast {l k : Fin K⊕Fin K→ℕ} (h : l=k)
    (Q : MultiWalkSource.RawPairing (retainedDegree σ κ) l) :
    quotientContinuationCost (circleSetoidAt σ κ k nextIndex (rawLengthCast (retainedDegree σ κ) h Q))=
      quotientContinuationCost (circleSetoidAt σ κ l nextIndex Q) := by
  cases h
  rfl

 theorem originalProfileRaw_rowCost :
    quotientContinuationCost (generatedRowSetoid (stemFamily σ (sourceProfile L)) κ (gramProfile L)
      (originalProfileRaw σ κ L hσ P))=
      quotientContinuationCost (MultiWalkSource.rowSetoid (retainedDegree σ κ)
        (retainedAttachment σ) L P) := by
  calc
    _=quotientContinuationCost (MultiWalkSource.rowSetoid (retainedDegree σ κ)
        (retainedAttachment σ) (walkLength (sourceProfile L) (gramProfile L)) (profileRaw σ κ L P)):=
      (rowContinuationCost_eq_actual σ (sourceProfile L) κ (gramProfile L) hσ (profileRaw σ κ L P)).symm
    _=_:=rowCost_lengthCast (retainedDegree σ κ) (retainedAttachment σ) (combinedLength_eq L).symm P

 theorem originalProfileRaw_circleCost :
    quotientContinuationCost (generatedCircleSetoid (stemFamily σ (sourceProfile L)) κ (gramProfile L)
      nextIndex (originalProfileRaw σ κ L hσ P))=
      quotientContinuationCost (circleSetoidAt σ κ L nextIndex P) := by
  calc
    _=quotientContinuationCost (circleSetoid σ (sourceProfile L) κ (gramProfile L) nextIndex
        (profileRaw σ κ L P)):=
      (circleContinuationCost_eq_actual σ (sourceProfile L) κ (gramProfile L) hσ nextIndex
        (profileRaw σ κ L P)).symm
    _=quotientContinuationCost (circleSetoidAt σ κ (walkLength (sourceProfile L) (gramProfile L)) nextIndex
        (profileRaw σ κ L P)):=
      (continuationCost_congr _ _ (circleAtAssoc σ (sourceProfile L) (gramProfile L))
        (circleAt_assoc_iff σ (sourceProfile L) κ (gramProfile L) nextIndex (profileRaw σ κ L P))).symm
    _=_:=circleCost_lengthCast σ κ (combinedLength_eq L).symm P

noncomputable def profileSourceCut : Finset (NormalStemRows.Index (sourceProfile L)):=
  NormalStemRuns.cutDepths σ (sourceProfile L) κ (gramProfile L) (originalProfileRaw σ κ L hσ P)

abbrev ProfileSourceRuns:=
  NormalStemRuns.AllRuns σ (sourceProfile L) κ (gramProfile L) (originalProfileRaw σ κ L hσ P)

 theorem profileSourceCut_card_le
    (h : StructurallyAdmissibleAt σ κ L nextIndex P) :
    (profileSourceCut σ κ L hσ P).card≤
      3*quotientContinuationCost (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) L P)+
      2*(K+∑b : Fin K,(σ b).squares)+6*quotientContinuationCost (circleSetoidAt σ κ L nextIndex P) := by
  have hb:=NormalStemRuns.cutDepths_card_le_original_budget σ (sourceProfile L) κ (gramProfile L)
    (originalProfileRaw σ κ L hσ P) (originalProfileNumeric σ κ L hσ P h)
  rw [originalProfileRaw_rowCost σ κ L hσ P,originalProfileRaw_circleCost σ κ L hσ P] at hb
  exact hb

 theorem profileSourceRuns_card_le
    (h : StructurallyAdmissibleAt σ κ L nextIndex P) :
    Nat.card (ProfileSourceRuns σ κ L hσ P)≤ K+
      (3*quotientContinuationCost (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) L P)+
      2*(K+∑b : Fin K,(σ b).squares)+6*quotientContinuationCost (circleSetoidAt σ κ L nextIndex P)) := by
  have hb:=NormalStemRuns.allRuns_card_le_original_budget σ (sourceProfile L) κ (gramProfile L)
    (originalProfileRaw σ κ L hσ P) (originalProfileNumeric σ κ L hσ P h)
  rw [originalProfileRaw_rowCost σ κ L hσ P,originalProfileRaw_circleCost σ κ L hσ P] at hb
  exact hb

 theorem profileCollisionCut_card_le
    (h : StructurallyAdmissibleAt σ κ L nextIndex P)
    (c : RowCodes (stemFamily σ (sourceProfile L)) κ (gramProfile L) (originalProfileRaw σ κ L hσ P))
    (e : CircleCodes (stemFamily σ (sourceProfile L)) κ (gramProfile L) nextIndex (originalProfileRaw σ κ L hσ P)) :
    (collisionAugmentedCut σ (sourceProfile L) κ (gramProfile L) (originalProfileRaw σ κ L hσ P) c e).card≤
      3*quotientContinuationCost (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) L P)+
      2*(K+∑b : Fin K,(σ b).squares)+6*quotientContinuationCost (circleSetoidAt σ κ L nextIndex P)+
      4*FiniteCollision.rank c+8*FiniteCollision.rank e := by
  have hb:=collisionAugmentedCut_card_le_original_budget σ (sourceProfile L) κ (gramProfile L)
    (originalProfileRaw σ κ L hσ P) (originalProfileNumeric σ κ L hσ P h) c e
  rw [originalProfileRaw_rowCost σ κ L hσ P,originalProfileRaw_circleCost σ κ L hσ P] at hb
  exact hb

variable {N : ℕ}
variable (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)

 theorem cleanStream_terminal_sourceCut_card_le
    (h : StructurallyAdmissibleAt σ κ X.length nextIndex X.raw) :
    (profileSourceCut σ κ (cleanStreamEquiv X).1.val.length hσ (cleanStreamEquiv X).1.val.raw).card≤
      3*quotientContinuationCost (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
        (cleanStreamEquiv X).1.val.length (cleanStreamEquiv X).1.val.raw)+
      2*(K+∑b : Fin K,(σ b).squares)+6*quotientContinuationCost (circleSetoidAt σ κ
        (cleanStreamEquiv X).1.val.length nextIndex (cleanStreamEquiv X).1.val.raw) :=
  profileSourceCut_card_le σ κ _ hσ _ ((cleanStreamEquiv_structurallyAdmissibleAt_iff σ κ nextIndex X).mp h)

 theorem cleanStream_terminal_sourceRuns_card_le
    (h : StructurallyAdmissibleAt σ κ X.length nextIndex X.raw) :
    Nat.card (ProfileSourceRuns σ κ (cleanStreamEquiv X).1.val.length hσ (cleanStreamEquiv X).1.val.raw)≤ K+
      (3*quotientContinuationCost (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ)
        (cleanStreamEquiv X).1.val.length (cleanStreamEquiv X).1.val.raw)+
      2*(K+∑b : Fin K,(σ b).squares)+6*quotientContinuationCost (circleSetoidAt σ κ
        (cleanStreamEquiv X).1.val.length nextIndex (cleanStreamEquiv X).1.val.raw)) :=
  profileSourceRuns_card_le σ κ _ hσ _ ((cleanStreamEquiv_structurallyAdmissibleAt_iff σ κ nextIndex X).mp h)

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
