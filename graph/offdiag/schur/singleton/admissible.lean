import graph.offdiag.schur.copy_slot_fibers
import graph.two.matching
import graph.two.slot_row_mate_recovery
import graph.stationary.source_singleton
import graph.stationary.source_singleton_circle_kernel
import graph.offdiag.schur.stationary.source
import graph.offdiag.schur.mixed.row_join_euler
import graph.stationary.source_terminal_singleton_labels

/-!
# Admissible

This module collects the following parts, each in its own section:

- `copy_pair_excess`: Exact local scalar resource: a genuine singleton original-copy component costs at least four PT excess slots when active, and at least six when inactive. The latter uses two actual original H₂ factors
- `graft`: Actual coupled Schur specialization of internal singleton smoothing. All other copies and the original source/output factors are retained. The row and full circle quotient identities, and the exact or
- `admissible`: The complete proper numerical domain of an internal singleton is the old proper numerical domain times one arbitrary sample label. Every source embedding and every Gram inequality is transported liter
-/

/-! ## `copy_pair_excess` -/

section

/-! Exact local scalar resource: a genuine singleton original-copy
component costs at least four PT excess slots when active, and at least
six when inactive. The latter uses two actual original H₂ factors and
retains the original inactive-root degree correction. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type} [Fintype I]

private theorem resource_slot_ext {F : Type*} {d : F→ℕ} (z w : GlobalSlots d)
    (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w:=by
  rcases z with ⟨f,u⟩
  rcases w with ⟨g,v⟩
  change f=g at hf
  subst g
  exact congrArg (fun i : Fin (d f)=>(⟨f,i⟩ : GlobalSlots d)) (Fin.ext hv)

 omit [Fintype I] in
 theorem mixedAngularMatching_sourceH2_swap (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I)
    (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2))
    (h2 : (τ b).edge q c=2) (j : Fin 2) :
    (mixedAngularMatching τ l s hshape).val
      (sourceRawSlot τ l s b q ⟨c,Fin.cast h2.symm j⟩)=
        sourceRawSlot τ l s b q ⟨c,Fin.cast h2.symm j.rev⟩:=by
  let z:=sourceRawSlot τ l s b q ⟨c,Fin.cast h2.symm j⟩
  let T:=mixedAngularMatching τ l s hshape
  have hf : (T.val z).1=z.1:=mixedAngularMatching_sourceH2_factor τ l s hshape b q c h2 j
  have ht : (T.val z).2.val<2:=(T.val z).2.isLt.trans_eq
    ((congrArg (sectorDegree τ l s) hf).trans h2)
  have hne : (T.val z).2.val≠j.val:=by
    intro he
    exact T.property.2 z (resource_slot_ext _ _ hf he)
  apply resource_slot_ext (T.val z) (sourceRawSlot τ l s b q ⟨c,Fin.cast h2.symm j.rev⟩) hf
  change (T.val z).2.val=j.rev.val
  fin_cases j
  · change (T.val z).2.val=1
    change (T.val z).2.val≠0 at hne
    omega
  · change (T.val z).2.val=0
    change (T.val z).2.val≠1 at hne
    omega

section Actual
variable {d m : ℕ} (τ : I→ FramedShape) (l : I→ℕ)
  (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
  (x : VerticalDiagonalMixedRootWick.Assignment I d) (W : SchurSourceProductPairing τ l S C A D x)
  (hshape : ∀b,ProperHorizontalShape (τ b)) (hD : ∀b e,(D b e).1≠(D b e).2)
include S C A D x W hshape hD

 theorem singletonOriginalCopy_pair_excess (b : I)
    (hcard : Nat.card (OriginalCopyFiber τ l (fun b=>(x b).1) W.val b)=1) :
    (if (x b).1=0 then 4 else 6) ≤ matchingPairExcess
      (originalComponentP τ l (fun b=>(x b).1) W.val (Quotient.mk _ b))
      (originalComponentT τ l (fun b=>(x b).1) hshape W.val (Quotient.mk _ b)):=by
  classical
  let s:=fun b=>(x b).1
  let K:=Quotient.mk (originalCopySetoid τ l s W.val) b
  let V:=OriginalComponentSlots τ l s W.val K
  let P:=originalComponentP τ l s W.val K
  let T:=originalComponentT τ l s hshape W.val K
  let PP:=rawSlotMatching τ l s W.val
  let TT:=mixedAngularMatching τ l s hshape
  have hPT : ∀z : V,P.val z≠T.val z:=originalComponent_no_common τ l S C A D x W hshape hD K
  have hE : matchingPairExcess P T=(Nat.card V : ℤ)-4*(Nat.card (Quotient (pairSetoid P T)) : ℤ):=rfl
  have hM:=originalSingletonSlots_card_add_inactive τ l s hshape W.val b hcard
  change Nat.card V+(if s b=0 then 0 else 2)=4*((τ b).squares+l b+1) at hM
  obtain ⟨q0,q1,c0,c1,hq,hc,h20,h21⟩:=
    VerticalRootPairGramWick.proper_horizontal_exists_two_h2_rows (hshape b)
  let F : QuarticRowPort→ V:=fun p=>
    if p.1=0 then ⟨sourceRawSlot τ l s b q0 ⟨c0,Fin.cast h20.symm p.2⟩,rfl⟩
    else ⟨sourceRawSlot τ l s b q1 ⟨c1,Fin.cast h21.symm p.2⟩,rfl⟩
  have hF : Function.Injective F:=by
    rintro ⟨i,j⟩ ⟨k,t⟩ he
    have he0:=congrArg Subtype.val he
    fin_cases i <;> fin_cases k <;>
      simp only [F] at he0
    · exact Prod.ext rfl (Fin.ext (congrArg (fun z : GlobalSlots (sectorDegree τ l s)=>z.2.val) he0))
    · have hv:=congrArg (fun z : GlobalSlots (sectorDegree τ l s)=>
        match factorRow τ l z.1 with | .inl r=>r.2.val | .inr _=>0) he0
      change q0.val=q1.val at hv
      exact False.elim (hq (Fin.ext hv))
    · have hv:=congrArg (fun z : GlobalSlots (sectorDegree τ l s)=>
        match factorRow τ l z.1 with | .inl r=>r.2.val | .inr _=>0) he0
      change q1.val=q0.val at hv
      exact False.elim (hq (Fin.ext hv.symm))
    · exact Prod.ext rfl (Fin.ext (congrArg (fun z : GlobalSlots (sectorDegree τ l s)=>z.2.val) he0))
  have hFT (i j : Fin 2) : T.val (F (i,j))=F (i,j.rev):=by
    apply Subtype.ext
    fin_cases i
    · exact mixedAngularMatching_sourceH2_swap τ l s hshape b q0 c0 h20 j
    · exact mixedAngularMatching_sourceH2_swap τ l s hshape b q1 c1 h21 j
  have hPF (p q : QuarticRowPort) : P.val (F p)≠F q:=by
    intro he
    rcases p with ⟨i,j⟩
    rcases q with ⟨k,t⟩
    have hf:=congrArg (fun z : V=>z.val.1) he
    fin_cases i <;> fin_cases k <;>
      simp only [F] at hf
    · exact (source_slot_source_mate_copy_ne τ l S C A D x W b q0 ⟨c0,Fin.cast h20.symm j⟩ b q0 c0 hf) rfl
    · exact (source_slot_source_mate_copy_ne τ l S C A D x W b q0 ⟨c0,Fin.cast h20.symm j⟩ b q1 c1 hf) rfl
    · exact (source_slot_source_mate_copy_ne τ l S C A D x W b q1 ⟨c1,Fin.cast h21.symm j⟩ b q0 c0 hf) rfl
    · exact (source_slot_source_mate_copy_ne τ l S C A D x W b q1 ⟨c1,Fin.cast h21.symm j⟩ b q1 c1 hf) rfl
  have hcardLocal (z : V) : matchingPairComponentCard P T (Quotient.mk (pairSetoid P T) z)=
      matchingPairComponentCard PP TT (Quotient.mk (pairSetoid PP TT) z.val):=
    matchingPairComponentCard_closedFiber_at PP TT (originalSlotCopyClass τ l s W.val)
      (originalSlotCopyClass_mate τ l s W.val)
      (originalSlotCopyClass_angular τ l s hshape W.val) K z
  change (if s b=0 then 4 else 6) ≤ matchingPairExcess P T
  by_cases hb : s b=0
  · rw [ite_eq_left hb]
    by_contra hn
    have he0:=matchingPairExcess_nonneg P T hPT
    have heq : matchingPairExcess P T=0:=by
      rw [ite_eq_left hb] at hM
      rw [hE] at he0 hn ⊢
      omega
    have hsmall (p : QuarticRowPort) : (F p).val∉largePairSlots PP TT:=by
      have he:=matchingPairExcess_ge_component P T hPT (Quotient.mk (pairSetoid P T) (F p))
      rw [heq,hcardLocal] at he
      have hc0 : matchingPairComponentCard PP TT (Quotient.mk (pairSetoid PP TT) (F p).val) ≤ 4:=by omega
      simp only [largePairSlots,largePairComponents,Finset.mem_filter,Finset.mem_univ,true_and]
      omega
    have hm (p : QuarticRowPort) : (W.val.val (F p).val).1=Sum.inr b:=by
      rcases p with ⟨i,j⟩
      fin_cases i
      · exact mixedSingletonCopy_sourceH2_mate_root τ l S C A D x W hshape hD b hcard
          q0 c0 h20 j (hsmall (0,j))
      · exact mixedSingletonCopy_sourceH2_mate_root τ l S C A D x W hshape hD b hcard
          q1 c1 h21 j (hsmall (1,j))
    let e : QuarticRowPort→ Fin 2:=fun p=>
      ⟨(W.val.val (F p).val).2.val,(W.val.val (F p).val).2.isLt.trans_le
        (by rw [hm p];change VerticalDiagonalMixedRootWick.rootDegree (s b) ≤ 2
            simp only [VerticalDiagonalMixedRootWick.rootDegree,hb,ite_true];omega)⟩
    have hei : Function.Injective e:=by
      intro p q he
      have he' : W.val.val (F p).val=W.val.val (F q).val:=
        resource_slot_ext _ _ ((hm p).trans (hm q).symm) (congrArg Fin.val he)
      exact hF (Subtype.ext (W.val.val.injective he'))
    have h:=Nat.card_le_card_of_injective e hei
    simp only [QuarticRowPort,Nat.card_prod,Nat.card_fin] at h
    omega
  · rw [ite_eq_right hb]
    have hlarge (p : QuarticRowPort) : F p∈largePairSlots P T:=by
      have hg : (F p).val∈largePairSlots PP TT:=by
        rcases p with ⟨i,j⟩
        fin_cases i
        · exact inactiveSingletonCopy_sourceH2_large τ l S C A D x W hshape hD b hcard hb q0 c0 h20 j
        · exact inactiveSingletonCopy_sourceH2_large τ l S C A D x W hshape hD b hcard hb q1 c1 h21 j
      simp only [largePairSlots,largePairComponents,Finset.mem_filter,Finset.mem_univ,true_and] at hg ⊢
      rw [hcardLocal]
      exact hg
    have he:=matchingPairExcess_ge_four_of_two_pairs P T hPT F hF hFT hPF hlarge
    rw [ite_eq_right hb] at hM
    rw [hE] at he ⊢
    omega

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `graft` -/

section

/-! Actual coupled Schur specialization of internal singleton smoothing.
All other copies and the original source/output factors are retained.
The row and full circle quotient identities, and the exact original
dimension deficit, are derived from the literal Gaussian mate surgery. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n : ℕ}

omit [Fintype I] in
noncomputable def singletonGraftRaw (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (e : Fin n) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    RawPairing τ (setLength l b (n+1)) s:=
  rawPairingEquiv τ l s b (n+1) (StationaryGramSource.singletonRawInsert (retainedDegree τ l s b) e π P)

 omit [Fintype I] in
 theorem singletonGraftRaw_joint_injective (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (e : Fin n) : Function.Injective (fun X : Equiv.Perm (Fin 2)×
      StationaryGramSource.RawPairing (retainedDegree τ l s b) n=>singletonGraftRaw τ l s b e X.1 X.2):=by
  intro X Y h
  apply StationaryGramSource.singletonRawInsert_joint_injective (retainedDegree τ l s b) e
  exact (rawPairingEquiv τ l s b (n+1)).injective h

noncomputable def singletonGraftRowQuotientEquiv (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) (e : Fin n) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    Quotient (rowSetoid τ (setLength l b (n+1)) s (singletonGraftRaw τ l s b e π P))≃
      Quotient (rowSetoid τ (setLength l b n) s (rawPairingEquiv τ l s b n P))⊕Fin 1:=
  (rowQuotientEquiv τ l s b (n+1)
    (StationaryGramSource.singletonRawInsert (retainedDegree τ l s b) e π P)).symm.trans
      ((StationaryGramSource.singletonRowQuotientEquiv (retainedDegree τ l s b)
        (retainedAttachment τ l b) e π P).trans
          (Equiv.sumCongr (rowQuotientEquiv τ l s b n P) (Equiv.refl _)))

omit [Fintype I] in
noncomputable def singletonGraftCircleQuotientEquiv (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) (e : Fin n) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    Quotient (circleSetoid τ (setLength l b (n+1)) s (singletonGraftRaw τ l s b e π P))≃
      Quotient (circleSetoid τ (setLength l b n) s (rawPairingEquiv τ l s b n P)):=
  (circleQuotientEquiv τ l s b (n+1)
    (StationaryGramSource.singletonRawInsert (retainedDegree τ l s b) e π P)).symm.trans
      ((StationaryGramSource.singletonCircleQuotientEquiv (retainedDegree τ l s b)
        (retainedFactorCircle τ l b) ⊥ e π P).trans (circleQuotientEquiv τ l s b n P))

 theorem singletonGraftRowQuotient_card (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (e : Fin n) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    Nat.card (Quotient (rowSetoid τ (setLength l b (n+1)) s (singletonGraftRaw τ l s b e π P)))=
      Nat.card (Quotient (rowSetoid τ (setLength l b n) s (rawPairingEquiv τ l s b n P)))+1:=by
  rw [Nat.card_congr (singletonGraftRowQuotientEquiv τ l s b e π P),Nat.card_sum,Nat.card_fin]

 omit [Fintype I] in
 theorem singletonGraftCircleQuotient_card (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (e : Fin n) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    Nat.card (Quotient (circleSetoid τ (setLength l b (n+1)) s (singletonGraftRaw τ l s b e π P)))=
      Nat.card (Quotient (circleSetoid τ (setLength l b n) s (rawPairingEquiv τ l s b n P))):=
  Nat.card_congr (singletonGraftCircleQuotientEquiv τ l s b e π P)

 theorem singletonGraftRaw_deficit (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (e : Fin n) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) :
    mixedRawDimensionDeficit τ (setLength l b (n+1)) s (singletonGraftRaw τ l s b e π P)=
      mixedRawDimensionDeficit τ (setLength l b n) s (rawPairingEquiv τ l s b n P):=by
  have hupper : Nat.card (Row τ (setLength l b (n+1)))=Nat.card (RetainedRow τ l b)+(n+2):=by
    rw [←Nat.card_congr (rowEquiv τ l b (n+1)),Nat.card_sum,Nat.card_fin]
  have hlower : Nat.card (Row τ (setLength l b n))=Nat.card (RetainedRow τ l b)+(n+1):=by
    rw [←Nat.card_congr (rowEquiv τ l b n),Nat.card_sum,Nat.card_fin]
  unfold mixedRawDimensionDeficit
  rw [singletonGraftRowQuotient_card,singletonGraftCircleQuotient_card,hupper,hlower]
  push_cast
  ring

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `admissible` -/

section

/-! The complete proper numerical domain of an internal singleton is the
old proper numerical domain times one arbitrary sample label. Every
source embedding and every Gram inequality is transported literally;
the new edge uses the recovered two-port permutation. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
open VerticalRootPairGramWick.FreeInterval
variable {I : Type} [Fintype I] {n d m : ℕ}
section Product
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I) (e : Fin n)
  (π : Equiv.Perm (Fin 2)) (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)

abbrev SingletonUpperLabels := StationaryGramSource.NumericalLabels (retainedDegree τ l s b)
  (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ (n+1)
    (StationaryGramSource.singletonRawInsert (retainedDegree τ l s b) e π P) d m

abbrev SingletonLowerLabels := StationaryGramSource.NumericalLabels (retainedDegree τ l s b)
  (retainedAttachment τ l b) (retainedFactorCircle τ l b) ⊥ n P d m

noncomputable def singletonSplitLabels (X : SingletonUpperLabels τ l s b e π P (d:=d) (m:=m)) :
    SingletonLowerLabels τ l s b P (d:=d) (m:=m)×Fin m:=
  StationaryGramSource.singletonLabelsSplit (retainedDegree τ l s b) (retainedAttachment τ l b)
    (retainedFactorCircle τ l b) ⊥ e π P X

noncomputable def singletonMergeLabels (Y : SingletonLowerLabels τ l s b P (d:=d) (m:=m)×Fin m) :
    SingletonUpperLabels τ l s b e π P (d:=d) (m:=m):=
  StationaryGramSource.singletonLabelsMerge (retainedDegree τ l s b) (retainedAttachment τ l b)
    (retainedFactorCircle τ l b) ⊥ e π P Y

omit [Fintype I] in
private theorem singletonSplit_row_retained
    (X : SingletonUpperLabels τ l s b e π P (d:=d) (m:=m)) (q : RetainedRow τ l b) :
    (singletonSplitLabels τ l s b e π P X).1.1 (Quotient.mk _ (.inl q))=
      X.1 (Quotient.mk _ (.inl q)):=
  StationaryGramSource.singletonLabelsSplit_old_row _ _ _ _ e π P X (.inl q)

omit [Fintype I] in
private theorem singletonSplit_circle_retained
    (X : SingletonUpperLabels τ l s b e π P (d:=d) (m:=m)) (q : RetainedCircle τ l b) :
    (singletonSplitLabels τ l s b e π P X).1.2 (Quotient.mk _ (.inl q))=
      X.2 (Quotient.mk _ (.inl q)):=
  StationaryGramSource.singletonLabelsSplit_old_circle _ _ _ _ e π P X (.inl q)

omit [Fintype I] in
private theorem singletonMerge_row_retained
    (Y : SingletonLowerLabels τ l s b P (d:=d) (m:=m)) (v : Fin m) (q : RetainedRow τ l b) :
    (singletonMergeLabels τ l s b e π P (Y,v)).1 (Quotient.mk _ (.inl q))=Y.1 (Quotient.mk _ (.inl q)):=
  StationaryGramSource.singletonLabelsMerge_old_row _ _ _ _ e π P Y v (.inl q)

omit [Fintype I] in
private theorem singletonMerge_circle_retained
    (Y : SingletonLowerLabels τ l s b P (d:=d) (m:=m)) (v : Fin m) (q : RetainedCircle τ l b) :
    (singletonMergeLabels τ l s b e π P (Y,v)).2 (Quotient.mk _ (.inl q))=Y.2 (Quotient.mk _ (.inl q)):=by
  change Y.2 (Quotient.mk _ (StationaryGramSource.singletonCircleCollapse e π (.inl q)))=_
  rw [StationaryGramSource.singletonCircleCollapse_source]

 omit [Fintype I] in
 theorem singletonSplitLabels_admissible
    (X : SingletonUpperLabels τ l s b e π P (d:=d) (m:=m))
    (hX : ChartAdmissible τ l s b (n+1)
      (StationaryGramSource.singletonRawInsert (retainedDegree τ l s b) e π P) X) :
    ChartAdmissible τ l s b n P (singletonSplitLabels τ l s b e π P X).1:=by
  constructor
  · intro c u v h
    apply hX.sourceRow_injective c
    simpa only [singletonSplit_row_retained] using h
  · intro c u v h
    apply hX.sourceCircle_injective c
    simpa only [singletonSplit_circle_retained] using h
  · intro c a
    simpa only [singletonSplit_circle_retained] using hX.otherGram_distinct c a
  · intro a
    change X.2 ((StationaryGramSource.singletonCircleQuotientEquiv _ _ ⊥ e π P).symm
      (Quotient.mk _ (.inr (a,0))))≠X.2 ((StationaryGramSource.singletonCircleQuotientEquiv _ _ ⊥ e π P).symm
      (Quotient.mk _ (.inr (a,1))))
    rw [StationaryGramSource.singletonCircleQuotient_symm_old,
      StationaryGramSource.singletonCircleQuotient_symm_old,
      StationaryGramSource.singletonCircleSection_gram,StationaryGramSource.singletonCircleSection_gram]
    exact hX.selectedGram_distinct (oldEdge (t:=1) e.succ a)

omit [Fintype I] in
private theorem singletonLowerGram_label_injective
    (Y : SingletonLowerLabels τ l s b P (d:=d) (m:=m))
    (hY : ChartAdmissible τ l s b n P Y) :
    Function.Injective (fun u : Fin 2=>Y.2 (Quotient.mk _ (.inr (e,u)))):=by
  intro u v h
  fin_cases u <;> fin_cases v
  · rfl
  · exact False.elim (hY.selectedGram_distinct e h)
  · exact False.elim (hY.selectedGram_distinct e h.symm)
  · rfl

 omit [Fintype I] in
 theorem singletonMergeLabels_admissible
    (Y : SingletonLowerLabels τ l s b P (d:=d) (m:=m))
    (hY : ChartAdmissible τ l s b n P Y) (v : Fin m) :
    ChartAdmissible τ l s b (n+1)
      (StationaryGramSource.singletonRawInsert (retainedDegree τ l s b) e π P)
      (singletonMergeLabels τ l s b e π P (Y,v)):=by
  constructor
  · intro c u w h
    apply hY.sourceRow_injective c
    simpa only [singletonMerge_row_retained] using h
  · intro c u w h
    apply hY.sourceCircle_injective c
    simpa only [singletonMerge_circle_retained] using h
  · intro c a
    simpa only [singletonMerge_circle_retained] using hY.otherGram_distinct c a
  · intro a
    change Y.2 (Quotient.mk _ (StationaryGramSource.singletonCircleCollapse e π (.inr (a,0))))≠
      Y.2 (Quotient.mk _ (StationaryGramSource.singletonCircleCollapse e π (.inr (a,1))))
    obtain ⟨w,hw⟩:=(edgeEquiv (t:=1) e.succ).surjective a
    cases w with
    | inl w=>
      change oldEdge (t:=1) e.succ w=a at hw
      subst a
      rw [StationaryGramSource.singletonCircleCollapse_old,StationaryGramSource.singletonCircleCollapse_old]
      exact hY.selectedGram_distinct w
    | inr w=>
      have hw0 : w=0:=Subsingleton.elim _ _
      subst w
      have ha : a=e.succ:=hw.symm.trans (by apply Fin.ext;rfl)
      rw [ha,StationaryGramSource.singletonCircleCollapse_new,StationaryGramSource.singletonCircleCollapse_new]
      intro h
      have hh:=π.symm.injective (singletonLowerGram_label_injective τ l s b e P Y hY h)
      exact (by decide : (0 : Fin 2)≠1) hh

noncomputable def singletonAdmissibleLabelsEquiv :
    {X : SingletonUpperLabels τ l s b e π P (d:=d) (m:=m) //
      ChartAdmissible τ l s b (n+1) (StationaryGramSource.singletonRawInsert (retainedDegree τ l s b) e π P) X}≃
    {Y : SingletonLowerLabels τ l s b P (d:=d) (m:=m) //ChartAdmissible τ l s b n P Y}×Fin m where
  toFun X:=(⟨(singletonSplitLabels τ l s b e π P X.val).1,
    singletonSplitLabels_admissible τ l s b e π P X.val X.property⟩,
      (singletonSplitLabels τ l s b e π P X.val).2)
  invFun Y:=⟨singletonMergeLabels τ l s b e π P (Y.1.val,Y.2),
    singletonMergeLabels_admissible τ l s b e π P Y.1.val Y.1.property Y.2⟩
  left_inv X:=by
    apply Subtype.ext
    exact StationaryGramSource.singletonLabelsMerge_split _ _ _ _ e π P X.val
  right_inv Y:=by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (StationaryGramSource.singletonLabelsSplit_merge _ _ _ _ e π P (Y.1.val,Y.2))
    · change (singletonSplitLabels τ l s b e π P
        (singletonMergeLabels τ l s b e π P (Y.1.val,Y.2))).2=Y.2
      exact congrArg Prod.snd (StationaryGramSource.singletonLabelsSplit_merge _ _ _ _ e π P (Y.1.val,Y.2))

noncomputable def singletonGraftIndependentLabelsEquiv :
    GeneratedLabels τ (setLength l b (n+1)) s (singletonGraftRaw τ l s b e π P) d m≃
      GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m×Fin m:=
  (generatedLabelsChartEquiv τ l s b (n+1)
    (StationaryGramSource.singletonRawInsert (retainedDegree τ l s b) e π P)).trans
      ((singletonAdmissibleLabelsEquiv τ l s b e π P).trans
        (Equiv.prodCongr (generatedLabelsChartEquiv τ l s b n P).symm (Equiv.refl _)))

 omit [Fintype I] in
 theorem singletonGraftIndependentLabels_output_circle
    (X : GeneratedLabels τ (setLength l b (n+1)) s (singletonGraftRaw τ l s b e π P) d m) (c : I) :
    (singletonGraftIndependentLabelsEquiv τ l s b e π P X).1.circle
      (Quotient.mk _ (.inr (.inr c)))=X.circle (Quotient.mk _ (.inr (.inr c))):=
  singletonSplit_circle_retained τ l s b e π P
    (numericalLabelsEquiv τ l s b (n+1)
      (StationaryGramSource.singletonRawInsert (retainedDegree τ l s b) e π P) (X.row,X.circle))
      (.inr (.inr c))
end Product
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
