import graph.stationary.source_terminal_singleton_labels
import graph.stationary.source_singleton_circle_kernel
import graph.offdiag.schur.stationary.source
import graph.offdiag.schur.mixed.row_join_euler
import graph.offdiag.schur.stationary.right_boundary
import graph.offdiag.schur.singleton.admissible
import graph.stationary.one_walk_clean_raw
import graph.offdiag.schur.singleton.signed_factor

/-!
# Terminal

This module collects the following parts, each in its own section:

- `singleton_graft`: Actual coupled Schur specialization of terminal singleton smoothing. All other copies and the original source/output factors are retained. The row and full circle quotient identities, and the exact or
- `singleton_admissible`: The complete proper numerical domain of an terminal terminalSingleton is the old proper numerical domain times one arbitrary sample label. Every source embedding and every Gram inequality is transport
- `singleton_primitive_equiv`: The full independent family of an actual terminal singleton is an arbitrary proper shorter stationary word, one orientation and one sample label. The reader derives its orientation and restricted raw 
- `singleton_signed_factor`: Exact signed singleton factor in the actual Schur source family. Output weights, including zero sectors and tracefree signs, are retained before summation. The two true orientations and arbitrary samp
-/

/-! ## `singleton_graft` -/

section

/-! Actual coupled Schur specialization of terminal singleton smoothing.
All other copies and the original source/output factors are retained.
The row and full circle quotient identities, and the exact original
dimension deficit, are derived from the literal Gaussian mate surgery. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n : ℕ}

 omit [Fintype I] in
 theorem rightBoundaryAttachment_exhaustive (τ : I→ FramedShape) (l : I→ℕ) (b : I)
    (f : RetainedFactor τ l b) (h : retainedAttachment τ l b f=.inr (1 : Fin 2)) :
    f∈Set.range (rightBoundaryEmbedding τ l b):=by
  obtain ⟨u,hu⟩:=(retainedAttachment_right_iff τ l b f).mp h
  exact ⟨u,hu⟩

omit [Fintype I] in
noncomputable def terminalSingletonGraftRaw (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    RawPairing τ (setLength l b (n+1)) s:=
  rawPairingEquiv τ l s b (n+1) (StationaryGramSource.terminalRawInsert (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) π P)

 omit [Fintype I] in
 theorem terminalSingletonGraftRaw_joint_injective (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) : Function.Injective (fun X : Equiv.Perm (Fin 2)×
      StationaryGramSource.RawPairing (retainedDegree τ l s b) n=>terminalSingletonGraftRaw τ l s b X.1 X.2):=by
  intro X Y h
  apply StationaryGramSource.terminalRawInsert_joint_injective (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b)
  exact (rawPairingEquiv τ l s b (n+1)).injective h

noncomputable def terminalSingletonGraftRowQuotientEquiv (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    Quotient (rowSetoid τ (setLength l b (n+1)) s (terminalSingletonGraftRaw τ l s b π P))≃
      Quotient (rowSetoid τ (setLength l b n) s (rawPairingEquiv τ l s b n P))⊕Fin 1:=
  (rowQuotientEquiv τ l s b (n+1)
    (StationaryGramSource.terminalRawInsert (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) π P)).symm.trans
      ((StationaryGramSource.terminalRowQuotientEquiv (retainedDegree τ l s b)
        (retainedAttachment τ l b) (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b)
        (rightBoundaryFactor_attachment τ l b) (rightBoundaryAttachment_exhaustive τ l b) π P).trans
          (Equiv.sumCongr (rowQuotientEquiv τ l s b n P) (Equiv.refl _)))

omit [Fintype I] in
noncomputable def terminalSingletonGraftCircleQuotientEquiv (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    Quotient (circleSetoid τ (setLength l b (n+1)) s (terminalSingletonGraftRaw τ l s b π P))≃
      Quotient (circleSetoid τ (setLength l b n) s (rawPairingEquiv τ l s b n P)):=
  (circleQuotientEquiv τ l s b (n+1)
    (StationaryGramSource.terminalRawInsert (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) π P)).symm.trans
      ((StationaryGramSource.terminalCircleQuotientEquiv (retainedDegree τ l s b)
        (retainedFactorCircle τ l b) ⊥ (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) π P).trans (circleQuotientEquiv τ l s b n P))

 theorem terminalSingletonGraftRowQuotient_card (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    Nat.card (Quotient (rowSetoid τ (setLength l b (n+1)) s (terminalSingletonGraftRaw τ l s b π P)))=
      Nat.card (Quotient (rowSetoid τ (setLength l b n) s (rawPairingEquiv τ l s b n P)))+1:=by
  rw [Nat.card_congr (terminalSingletonGraftRowQuotientEquiv τ l s b π P),Nat.card_sum,Nat.card_fin]

 omit [Fintype I] in
 theorem terminalSingletonGraftCircleQuotient_card (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    Nat.card (Quotient (circleSetoid τ (setLength l b (n+1)) s (terminalSingletonGraftRaw τ l s b π P)))=
      Nat.card (Quotient (circleSetoid τ (setLength l b n) s (rawPairingEquiv τ l s b n P))):=
  Nat.card_congr (terminalSingletonGraftCircleQuotientEquiv τ l s b π P)

 theorem terminalSingletonGraftRaw_deficit (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    mixedRawDimensionDeficit τ (setLength l b (n+1)) s (terminalSingletonGraftRaw τ l s b π P)=
      mixedRawDimensionDeficit τ (setLength l b n) s (rawPairingEquiv τ l s b n P):=by
  have hupper : Nat.card (Row τ (setLength l b (n+1)))=Nat.card (RetainedRow τ l b)+(n+2):=by
    rw [←Nat.card_congr (rowEquiv τ l b (n+1)),Nat.card_sum,Nat.card_fin]
  have hlower : Nat.card (Row τ (setLength l b n))=Nat.card (RetainedRow τ l b)+(n+1):=by
    rw [←Nat.card_congr (rowEquiv τ l b n),Nat.card_sum,Nat.card_fin]
  unfold mixedRawDimensionDeficit
  rw [terminalSingletonGraftRowQuotient_card,terminalSingletonGraftCircleQuotient_card,hupper,hlower]
  push_cast
  ring

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `singleton_admissible` -/

section

/-! The complete proper numerical domain of an terminal terminalSingleton is the
old proper numerical domain times one arbitrary sample label. Every
source embedding and every Gram inequality is transported literally;
the new edge uses the recovered two-port permutation. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
open VerticalRootPairGramWick.FreeInterval
variable {I : Type} [Fintype I] {n d m : ℕ}
section Product
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
  (π : Equiv.Perm (Fin 2)) (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)

abbrev TerminalSingletonUpperLabels := StationaryGramSource.NumericalLabels (retainedDegree τ l s b)
  (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ (n+1)
    (StationaryGramSource.terminalRawInsert (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) π P) d m

noncomputable def terminalSingletonSplitLabels (X : TerminalSingletonUpperLabels τ l s b π P (d:=d) (m:=m)) :
    SingletonLowerLabels τ l s b P (d:=d) (m:=m)×Fin m:=
  StationaryGramSource.terminalLabelsSplit (retainedDegree τ l s b) (retainedAttachment τ l b)
    (retainedFactorCircle τ l b) ⊥ (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) (rightBoundaryFactor_attachment τ l b) (rightBoundaryAttachment_exhaustive τ l b) π P X

noncomputable def terminalSingletonMergeLabels (Y : SingletonLowerLabels τ l s b P (d:=d) (m:=m)×Fin m) :
    TerminalSingletonUpperLabels τ l s b π P (d:=d) (m:=m):=
  StationaryGramSource.terminalLabelsMerge (retainedDegree τ l s b) (retainedAttachment τ l b)
    (retainedFactorCircle τ l b) ⊥ (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) (rightBoundaryFactor_attachment τ l b) (rightBoundaryAttachment_exhaustive τ l b) π P Y

omit [Fintype I] in
private theorem terminalSingletonSplit_row_retained
    (X : TerminalSingletonUpperLabels τ l s b π P (d:=d) (m:=m)) (q : RetainedRow τ l b) :
    (terminalSingletonSplitLabels τ l s b π P X).1.1 (Quotient.mk _ (.inl q))=
      X.1 (Quotient.mk _ (.inl q)):=
  StationaryGramSource.terminalLabelsSplit_old_row _ _ _ _ (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) (rightBoundaryFactor_attachment τ l b) (rightBoundaryAttachment_exhaustive τ l b) π P X (.inl q)

omit [Fintype I] in
private theorem terminalSingletonSplit_circle_retained
    (X : TerminalSingletonUpperLabels τ l s b π P (d:=d) (m:=m)) (q : RetainedCircle τ l b) :
    (terminalSingletonSplitLabels τ l s b π P X).1.2 (Quotient.mk _ (.inl q))=
      X.2 (Quotient.mk _ (.inl q)):=
  StationaryGramSource.terminalLabelsSplit_old_circle _ _ _ _ (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) (rightBoundaryFactor_attachment τ l b) (rightBoundaryAttachment_exhaustive τ l b) π P X (.inl q)

omit [Fintype I] in
private theorem terminalSingletonMerge_row_retained
    (Y : SingletonLowerLabels τ l s b P (d:=d) (m:=m)) (v : Fin m) (q : RetainedRow τ l b) :
    (terminalSingletonMergeLabels τ l s b π P (Y,v)).1 (Quotient.mk _ (.inl q))=Y.1 (Quotient.mk _ (.inl q)):=
  StationaryGramSource.terminalLabelsMerge_old_row _ _ _ _ (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) (rightBoundaryFactor_attachment τ l b) (rightBoundaryAttachment_exhaustive τ l b) π P Y v (.inl q)

omit [Fintype I] in
private theorem terminalSingletonMerge_circle_retained
    (Y : SingletonLowerLabels τ l s b P (d:=d) (m:=m)) (v : Fin m) (q : RetainedCircle τ l b) :
    (terminalSingletonMergeLabels τ l s b π P (Y,v)).2 (Quotient.mk _ (.inl q))=Y.2 (Quotient.mk _ (.inl q)):=by
  change Y.2 (Quotient.mk _ (StationaryGramSource.terminalCircleCollapse (retainedFactorCircle τ l b) (rightBoundaryEmbedding τ l b) π (.inl q)))=_
  rw [StationaryGramSource.terminalCircleCollapse_source]

 omit [Fintype I] in
 theorem terminalSingletonSplitLabels_admissible
    (X : TerminalSingletonUpperLabels τ l s b π P (d:=d) (m:=m))
    (hX : ChartAdmissible τ l s b (n+1)
      (StationaryGramSource.terminalRawInsert (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) π P) X) :
    ChartAdmissible τ l s b n P (terminalSingletonSplitLabels τ l s b π P X).1:=by
  constructor
  · intro c u v h
    apply hX.sourceRow_injective c
    simpa only [terminalSingletonSplit_row_retained] using h
  · intro c u v h
    apply hX.sourceCircle_injective c
    simpa only [terminalSingletonSplit_circle_retained] using h
  · intro c a
    simpa only [terminalSingletonSplit_circle_retained] using hX.otherGram_distinct c a
  · intro a h
    have h0:=StationaryGramSource.terminalLabelsSplit_old_circle
      (retainedDegree τ l s b) (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥
      (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b)
      (rightBoundaryFactor_attachment τ l b) (rightBoundaryAttachment_exhaustive τ l b) π P X (.inr (a,0))
    have h1:=StationaryGramSource.terminalLabelsSplit_old_circle
      (retainedDegree τ l s b) (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥
      (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b)
      (rightBoundaryFactor_attachment τ l b) (rightBoundaryAttachment_exhaustive τ l b) π P X (.inr (a,1))
    rw [StationaryGramSource.terminalCircleSection_gram] at h0 h1
    exact hX.selectedGram_distinct a.castSucc ((h0.symm.trans h).trans h1)

omit [Fintype I] in
private theorem terminalSingletonBoundary_label_injective
    (Y : SingletonLowerLabels τ l s b P (d:=d) (m:=m))
    (hY : ChartAdmissible τ l s b n P Y) :
    Function.Injective (fun u : Fin 2=>Y.2 (Quotient.mk _ (.inl
      (retainedFactorCircle τ l b (rightBoundaryEmbedding τ l b u))))):=by
  intro u v h
  have hh:=hY.sourceCircle_injective b h
  exact Fin.ext (congrArg (fun q : Fin ((τ b).interior+2)=>q.val) hh)

 omit [Fintype I] in
 theorem terminalSingletonMergeLabels_admissible
    (Y : SingletonLowerLabels τ l s b P (d:=d) (m:=m))
    (hY : ChartAdmissible τ l s b n P Y) (v : Fin m) :
    ChartAdmissible τ l s b (n+1)
      (StationaryGramSource.terminalRawInsert (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) π P)
      (terminalSingletonMergeLabels τ l s b π P (Y,v)):=by
  constructor
  · intro c u w h
    apply hY.sourceRow_injective c
    simpa only [terminalSingletonMerge_row_retained] using h
  · intro c u w h
    apply hY.sourceCircle_injective c
    simpa only [terminalSingletonMerge_circle_retained] using h
  · intro c a
    simpa only [terminalSingletonMerge_circle_retained] using hY.otherGram_distinct c a
  · intro a
    change Y.2 (Quotient.mk _ (StationaryGramSource.terminalCircleCollapse (retainedFactorCircle τ l b) (rightBoundaryEmbedding τ l b) π (.inr (a,0))))≠
      Y.2 (Quotient.mk _ (StationaryGramSource.terminalCircleCollapse (retainedFactorCircle τ l b) (rightBoundaryEmbedding τ l b) π (.inr (a,1))))
    by_cases ha : a.val< n
    · let w : Fin n:=⟨a.val,ha⟩
      have hw : a=w.castSucc:=by apply Fin.ext;rfl
      rw [hw,StationaryGramSource.terminalCircleCollapse_old,StationaryGramSource.terminalCircleCollapse_old]
      exact hY.selectedGram_distinct w
    · have hw : a=Fin.last n:=by
        apply Fin.ext
        change a.val=n
        have h:=a.isLt
        omega
      rw [hw,StationaryGramSource.terminalCircleCollapse_new,StationaryGramSource.terminalCircleCollapse_new]
      intro h
      have hh:=π.symm.injective (terminalSingletonBoundary_label_injective τ l s b P Y hY h)
      exact (by decide : (0 : Fin 2)≠1) hh

noncomputable def terminalSingletonAdmissibleLabelsEquiv :
    {X : TerminalSingletonUpperLabels τ l s b π P (d:=d) (m:=m) //
      ChartAdmissible τ l s b (n+1) (StationaryGramSource.terminalRawInsert (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) π P) X}≃
    {Y : SingletonLowerLabels τ l s b P (d:=d) (m:=m) //ChartAdmissible τ l s b n P Y}×Fin m where
  toFun X:=(⟨(terminalSingletonSplitLabels τ l s b π P X.val).1,
    terminalSingletonSplitLabels_admissible τ l s b π P X.val X.property⟩,
      (terminalSingletonSplitLabels τ l s b π P X.val).2)
  invFun Y:=⟨terminalSingletonMergeLabels τ l s b π P (Y.1.val,Y.2),
    terminalSingletonMergeLabels_admissible τ l s b π P Y.1.val Y.1.property Y.2⟩
  left_inv X:=by
    apply Subtype.ext
    exact StationaryGramSource.terminalLabelsMerge_split _ _ _ _ (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) (rightBoundaryFactor_attachment τ l b) (rightBoundaryAttachment_exhaustive τ l b) π P X.val
  right_inv Y:=by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (StationaryGramSource.terminalLabelsSplit_merge _ _ _ _ (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) (rightBoundaryFactor_attachment τ l b) (rightBoundaryAttachment_exhaustive τ l b) π P (Y.1.val,Y.2))
    · change (terminalSingletonSplitLabels τ l s b π P
        (terminalSingletonMergeLabels τ l s b π P (Y.1.val,Y.2))).2=Y.2
      exact congrArg Prod.snd (StationaryGramSource.terminalLabelsSplit_merge _ _ _ _ (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) (rightBoundaryFactor_attachment τ l b) (rightBoundaryAttachment_exhaustive τ l b) π P (Y.1.val,Y.2))

noncomputable def terminalSingletonGraftIndependentLabelsEquiv :
    GeneratedLabels τ (setLength l b (n+1)) s (terminalSingletonGraftRaw τ l s b π P) d m≃
      GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m×Fin m:=
  (generatedLabelsChartEquiv τ l s b (n+1)
    (StationaryGramSource.terminalRawInsert (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) π P)).trans
      ((terminalSingletonAdmissibleLabelsEquiv τ l s b π P).trans
        (Equiv.prodCongr (generatedLabelsChartEquiv τ l s b n P).symm (Equiv.refl _)))

 omit [Fintype I] in
 theorem terminalSingletonGraftIndependentLabels_output_circle
    (X : GeneratedLabels τ (setLength l b (n+1)) s (terminalSingletonGraftRaw τ l s b π P) d m) (c : I) :
    (terminalSingletonGraftIndependentLabelsEquiv τ l s b π P X).1.circle
      (Quotient.mk _ (.inr (.inr c)))=X.circle (Quotient.mk _ (.inr (.inr c))):=
  terminalSingletonSplit_circle_retained τ l s b π P
    (numericalLabelsEquiv τ l s b (n+1)
      (StationaryGramSource.terminalRawInsert (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) π P) (X.row,X.circle))
      (.inr (.inr c))
end Product
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `singleton_primitive_equiv` -/

section

/-! The full independent family of an actual terminal singleton is an
arbitrary proper shorter stationary word, one orientation and one sample
label. The reader derives its orientation and restricted raw matching
from the genuine generated singleton, rather than a reconstruction field. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n d m : ℕ}

section Primitive
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)

abbrev TerminalSingletonPrimitiveOutput:={X : ProperChartWord τ l s b (n+1) d m //
  ∀v,(StationaryGramSource.rowSetoid (retainedDegree τ l s b) (retainedAttachment τ l b) (n+1) X.1).r
    v (StationaryGramSource.terminalRowEquiv (RetainedRow τ l b) n (.inr (0 : Fin 1)))→
    v=StationaryGramSource.terminalRowEquiv (RetainedRow τ l b) n (.inr (0 : Fin 1))}

noncomputable def terminalSingletonPrimitiveWord (X : SingletonPrimitiveInput τ l s b (n:=n) (d:=d) (m:=m)) :
    ProperChartWord τ l s b (n+1) d m:=
  ⟨StationaryGramSource.terminalRawInsert (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) X.1 X.2.1.1,
    (terminalSingletonAdmissibleLabelsEquiv τ l s b X.1 X.2.1.1).symm (X.2.1.2,X.2.2)⟩

noncomputable def terminalSingletonPrimitiveOutput (X : SingletonPrimitiveInput τ l s b (n:=n) (d:=d) (m:=m)) :
    TerminalSingletonPrimitiveOutput τ l s b (n:=n) (d:=d) (m:=m):=
  ⟨terminalSingletonPrimitiveWord τ l s b (n:=n) X,
    StationaryGramSource.terminalRawInsert_generated_singleton (retainedDegree τ l s b)
      (retainedAttachment τ l b) (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) (rightBoundaryFactor_attachment τ l b) (rightBoundaryAttachment_exhaustive τ l b) X.1 X.2.1.1⟩

 omit [Fintype I] in
 theorem terminalSingletonPrimitiveOutput_injective :
    Function.Injective (terminalSingletonPrimitiveOutput τ l s b (n:=n) (d:=d) (m:=m)):=by
  rintro ⟨π,⟨⟨P,Y⟩,v⟩⟩ ⟨ρ,⟨⟨Q,Z⟩,w⟩⟩ h
  have hw:=congrArg Subtype.val h
  have hr:=congrArg (fun X : ProperChartWord τ l s b (n+1) d m=>X.1) hw
  change StationaryGramSource.terminalRawInsert (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) π P=
    StationaryGramSource.terminalRawInsert (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) ρ Q at hr
  have hp : (π,P)=(ρ,Q):=StationaryGramSource.terminalRawInsert_joint_injective (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) hr
  have hπ:=congrArg Prod.fst hp
  have hP:=congrArg Prod.snd hp
  dsimp only at hπ hP
  subst ρ
  subst Q
  have hL:=eq_of_heq (Sigma.mk.inj_iff.mp hw).2
  change (terminalSingletonAdmissibleLabelsEquiv τ l s b π P).symm (Y,v)=
    (terminalSingletonAdmissibleLabelsEquiv τ l s b π P).symm (Z,w) at hL
  have hh:=(terminalSingletonAdmissibleLabelsEquiv τ l s b π P).symm.injective hL
  cases hh
  rfl

 omit [Fintype I] in
 theorem terminalSingletonPrimitiveOutput_surjective :
    Function.Surjective (terminalSingletonPrimitiveOutput τ l s b (n:=n) (d:=d) (m:=m)):=by
  rintro ⟨⟨Q,Y⟩,hs⟩
  have hd : Y.val.2 (Quotient.mk _ (.inl
      (retainedFactorCircle τ l b (rightBoundaryEmbedding τ l b 0))))≠
      Y.val.2 (Quotient.mk _ (.inl
      (retainedFactorCircle τ l b (rightBoundaryEmbedding τ l b 1)))):=by
    intro h
    have hh:=Y.property.sourceCircle_injective b h
    have hv:=congrArg Fin.val hh
    norm_num at hv
  let E:=StationaryGramSource.terminalActualPortEquiv (retainedDegree τ l s b)
    (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) (rightBoundaryFactor_attachment τ l b) (rightBoundaryAttachment_exhaustive τ l b) Q Y.val hs hd
  let P:=StationaryGramSource.terminalActualErasedRaw (retainedDegree τ l s b)
    (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) (rightBoundaryFactor_attachment τ l b) (rightBoundaryAttachment_exhaustive τ l b) Q Y.val hs hd
  have hr : StationaryGramSource.terminalRawInsert (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) E P=Q:=
    StationaryGramSource.terminalActualErasedRaw_rebuild _ _ _ _ (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) (rightBoundaryFactor_attachment τ l b) (rightBoundaryAttachment_exhaustive τ l b) Q Y.val hs hd
  let Y' : {Z : StationaryGramSource.NumericalLabels (retainedDegree τ l s b)
      (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ (n+1)
      (StationaryGramSource.terminalRawInsert (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) E P) d m //
      ChartAdmissible τ l s b (n+1) (StationaryGramSource.terminalRawInsert (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) E P) Z}:=
    hr.symm ▸ Y
  let Z:=(terminalSingletonAdmissibleLabelsEquiv τ l s b E P) Y'
  refine ⟨(E,(⟨P,Z.1⟩,Z.2)),?_⟩
  apply Subtype.ext
  change (⟨StationaryGramSource.terminalRawInsert (retainedDegree τ l s b) (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b) E P,
    (terminalSingletonAdmissibleLabelsEquiv τ l s b E P).symm Z⟩ :
      ProperChartWord τ l s b (n+1) d m)=⟨Q,Y⟩
  have hz:=(terminalSingletonAdmissibleLabelsEquiv τ l s b E P).symm_apply_apply Y'
  change (terminalSingletonAdmissibleLabelsEquiv τ l s b E P).symm Z=Y' at hz
  rw [hz]
  exact properChartWord_cast_eq τ l s b hr Y

noncomputable def terminalSingletonPrimitiveEquiv : SingletonPrimitiveInput τ l s b (n:=n) (d:=d) (m:=m)≃
    TerminalSingletonPrimitiveOutput τ l s b (n:=n) (d:=d) (m:=m):=
  Equiv.ofBijective (terminalSingletonPrimitiveOutput τ l s b (n:=n))
    ⟨terminalSingletonPrimitiveOutput_injective τ l s b (n:=n),terminalSingletonPrimitiveOutput_surjective τ l s b (n:=n)⟩
end Primitive
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `singleton_signed_factor` -/

section

/-! Exact signed singleton factor in the actual Schur source family.
Output weights, including zero sectors and tracefree signs, are retained
before summation. The two true orientations and arbitrary sample label
produce exactly 2m/d², with no absolute value or label-freshness loss. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n d m : ℕ}
section Signed
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
  (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
  (kind : I→ VerticalDiagonalMixedRootWick.RootKind d)

 theorem terminalSingletonGraft_signed_root_label_sum (π : Equiv.Perm (Fin 2)) :
    (∑X : GeneratedLabels τ (setLength l b (n+1)) s (terminalSingletonGraftRaw τ l s b π P) d m,
      ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))=
    (m : ℝ)*(∑X : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m,
      ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c))))):=by
  let E:=terminalSingletonGraftIndependentLabelsEquiv τ l s b π P (d:=d) (m:=m)
  let f : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m×Fin m→ℝ:=
    fun X=>∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.1.circle (Quotient.mk _ (.inr (.inr c))))
  have hE:=E.sum_comp f
  have hpoint (X : GeneratedLabels τ (setLength l b (n+1)) s (terminalSingletonGraftRaw τ l s b π P) d m) :
      f (E X)=∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))):=by
    apply Finset.prod_congr rfl
    intro c _
    rw [terminalSingletonGraftIndependentLabels_output_circle]
  simp_rw [hpoint] at hE
  rw [hE,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro X _
  simp only [f,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

 theorem terminalSingletonGraft_normalized_signed_orientation_sum :
    (∑π : Equiv.Perm (Fin 2),
      (∑X : GeneratedLabels τ (setLength l b (n+1)) s (terminalSingletonGraftRaw τ l s b π P) d m,
        ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))*
          (d : ℝ)⁻¹^(2*Nat.card (Row τ (setLength l b (n+1)))))=
    (2*(m : ℝ)*(d : ℝ)⁻¹^2)*
      ((∑X : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m,
        ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))*
          (d : ℝ)⁻¹^(2*Nat.card (Row τ (setLength l b n)))):=by
  have hp : Fintype.card (Equiv.Perm (Fin 2))=2:=by
    rw [Fintype.card_perm,Fintype.card_fin]
    norm_num
  simp_rw [terminalSingletonGraft_signed_root_label_sum τ l s b P kind]
  rw [singletonGraft_physicalRows_card τ l b]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hp,Nat.mul_add,pow_add]
  norm_num
  ring

 theorem terminalSingletonGraft_normalized_signed_orientation_sum_eq_gamma (γ : ℝ) (hd : 0< d)
    (hcal : 2*(m : ℝ)=γ*(d : ℝ)^2) :
    (∑π : Equiv.Perm (Fin 2),
      (∑X : GeneratedLabels τ (setLength l b (n+1)) s (terminalSingletonGraftRaw τ l s b π P) d m,
        ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))*
          (d : ℝ)⁻¹^(2*Nat.card (Row τ (setLength l b (n+1)))))=
    γ*((∑X : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m,
        ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))*
          (d : ℝ)⁻¹^(2*Nat.card (Row τ (setLength l b n)))):=by
  rw [terminalSingletonGraft_normalized_signed_orientation_sum τ l s b P kind]
  have hd0 : (d : ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hd)
  have hfac : 2*(m : ℝ)*(d : ℝ)⁻¹^2=γ:=by
    rw [hcal]
    field_simp [hd0]
  rw [hfac]
end Signed
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
