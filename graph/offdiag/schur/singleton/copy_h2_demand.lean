import graph.offdiag.schur.angular_pair_slack_charge
import graph.offdiag.schur.root.h2_angular_receiver
import graph.offdiag.schur.normal.source
import graph.seeded_quartic_row_map_count

/-! # Genuine H₂ demand in a singleton occupied copy

A doubled old-source factor fills the actual descendant slot pair, so
angular T preserves that original Hermite color. Outside large PT its
mate must be another H₂ factor. In a P-closed single copy the only possible
receiver is the sole output factor. The two real original source H₂
factors have four distinct slots, forcing at least one actual large PT
slot. No scalar deficit estimate or mixed-sector chart is assumed.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport BipartiteShape MatchingEdges
variable {I : Type*} [Fintype I]

 theorem sourceH2_not_parent {σ : FramedShape} (hσ : ProperHorizontalShape σ)
    (q : Fin σ.squares) (c : Fin (σ.interior+2)) (h2 : σ.edge q c=2) :
    ¬σ.toShape.ExteriorVertex q (Sum.inr c):=by
  obtain ⟨a,b,hab,ha,hb,hm⟩:=properHorizontalShape_parentPairs hσ q
  intro hc
  have hne : σ.toShape.index q c≠0:=by change σ.edge q c≠0;omega
  rcases (hm c).mp ⟨hne,hc⟩ with h|h
  · rw [h] at h2
    change σ.toShape.index q a=2 at h2
    omega
  · rw [h] at h2
    change σ.toShape.index q b=2 at h2
    omega

 omit [Fintype I] in
 theorem sourceAngularMatching_sourceH2_factor (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I)
    (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2))
    (h2 : (τ b).edge q c=2) (j : Fin 2) :
    ((sourceAngularMatching τ l hshape).val
      (sourceRawSlot τ l (fun _=>0) b q ⟨c,Fin.cast h2.symm j⟩)).1=
        (Sum.inl ⟨b,Sum.inl (Sum.inl (q,c))⟩ : Factor τ l):=by
  have hdesc:=sourceH2_not_parent (hshape b) q c h2
  let g : Fin 2→(τ b).toShape.DescendantRowSlot q:=
    fun i=>⟨⟨c,Fin.cast h2.symm i⟩,hdesc⟩
  have hgi : Function.Injective g:=by
    intro i k he
    exact Fin.ext (congrArg (fun v : (τ b).toShape.DescendantRowSlot q=>v.val.2.val) he)
  have hcard : Nat.card ((τ b).toShape.DescendantRowSlot q)=2:=by
    simpa only [Nat.card_fin] using
      (Nat.card_congr (sourceDescendantSlotsEquiv (hshape b) q)).symm
  have hgs : Function.Surjective g:=
    (hgi.bijective_of_nat_card_le (by rw [hcard,Nat.card_fin])).2
  have hcol (v : (τ b).toShape.DescendantRowSlot q) : v.val.1=c:=by
    obtain ⟨i,rfl⟩:=hgs v
    rfl
  let es:=sourceDescendantSlotsEquiv (hshape b) q
  let v:=es.symm (g j)
  have hz : angularGlobalSlotEquiv τ l hshape ⟨Sum.inl ⟨b,q⟩,(1,v)⟩=
      sourceRawSlot τ l (fun _=>0) b q ⟨c,Fin.cast h2.symm j⟩:=by
    change (sourceAngularEnumeration τ l hshape b q (1,v)).val=_
    rw [sourceAngularEnumeration_descendant]
    have hv : es v=g j:=es.apply_symm_apply (g j)
    rw [hv]
    rfl
  rw [←hz,sourceAngularMatching_chart]
  change (sourceRawSlot τ l (fun _=>0) b q (es (Equiv.swap 0 1 v)).val).1=_
  exact congrArg (fun a : Fin ((τ b).interior+2)=>
    (Sum.inl ⟨b,Sum.inl (Sum.inl (q,a))⟩ : Factor τ l)) (hcol _)

section Actual
variable {d m : ℕ} (τ : I→ FramedShape) (l : I→ℕ)
  (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
  (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
  (hshape : ∀b,ProperHorizontalShape (τ b)) (hD : ∀b e,(D b e).1≠(D b e).2)
include S C A D X W hshape hD

 theorem sourceH2_mate_degree_two_of_not_large (b : I)
    (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2))
    (h2 : (τ b).edge q c=2) (j : Fin 2)
    (hn : sourceRawSlot τ l (fun _=>0) b q ⟨c,Fin.cast h2.symm j⟩∉largePairSlots
      (rawSlotMatching τ l (fun _=>0) W.val) (sourceAngularMatching τ l hshape)) :
    sectorDegree τ l (fun _=>0)
      (W.val.val (sourceRawSlot τ l (fun _=>0) b q ⟨c,Fin.cast h2.symm j⟩)).1=2:=by
  let z:=sourceRawSlot τ l (fun _=>0) b q ⟨c,Fin.cast h2.symm j⟩
  have hPT:=schurEndpoint_no_common_mate τ l S C A D X W hshape hD
    (sourceAngularMatching τ l hshape) (sourceAngularMatching_row τ l hshape)
    (sourceAngularMatching_walk_rev τ l hshape)
  have hcomm:=pairMatchings_commute_of_not_mem_largePairSlots
    (rawSlotMatching τ l (fun _=>0) W.val) (sourceAngularMatching τ l hshape) hPT z hn
  change W.val.val ((sourceAngularMatching τ l hshape).val z)=
    (sourceAngularMatching τ l hshape).val (W.val.val z) at hcomm
  have hTz : ((sourceAngularMatching τ l hshape).val z).1=z.1:=
    sourceAngularMatching_sourceH2_factor τ l hshape b q c h2 j
  have hcoord :
      (VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
        (fun b=>A b 0) (fun b=>(0,X b))
        ((sourceAngularMatching τ l hshape).val (W.val.val z)).1).2=
      (VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
        (fun b=>A b 0) (fun b=>(0,X b)) (W.val.val z).1).2:=by
    rw [←hcomm]
    exact (congrArg Prod.snd (W.property ((sourceAngularMatching τ l hshape).val z))).trans
      ((congrArg (fun f : Factor τ l=>
        (VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
          (fun b=>A b 0) (fun b=>(0,X b)) f).2) hTz).trans
        (congrArg Prod.snd (W.property z)).symm)
  apply equal_angular_columns_forces_degree_two τ l S C A D X hshape hD (W.val.val z)
  exact (congrArg Prod.snd (labels_factor τ l S C A D (fun b=>(0,X b)) _)).trans
    (hcoord.trans (congrArg Prod.snd (labels_factor τ l S C A D (fun b=>(0,X b)) _)).symm)

 theorem singletonOccupiedCopy_sourceH2_mate_root (b : I)
    (hcard : Nat.card (SchurOccupiedCopyFiber τ l hshape W.val b)=1)
    (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2))
    (h2 : (τ b).edge q c=2) (j : Fin 2)
    (hn : sourceRawSlot τ l (fun _=>0) b q ⟨c,Fin.cast h2.symm j⟩∉largePairSlots
      (rawSlotMatching τ l (fun _=>0) W.val) (sourceAngularMatching τ l hshape)) :
    (W.val.val (sourceRawSlot τ l (fun _=>0) b q ⟨c,Fin.cast h2.symm j⟩)).1=Sum.inr b:=by
  let z:=sourceRawSlot τ l (fun _=>0) b q ⟨c,Fin.cast h2.symm j⟩
  have hdeg:=sourceH2_mate_degree_two_of_not_large τ l S C A D X W hshape hD b q c h2 j hn
  have hcopy:=schurSingletonOccupiedCopy_mate_closed τ l hshape W.val b hcard z rfl
  rcases sectorDegree_two_cases τ l (W.val.val z).1 hdeg with
    ⟨a,q',c',hf,ha⟩ | ⟨a,hf⟩
  · have hne:=source_slot_source_mate_copy_ne τ l S C A D (fun b=>(0,X b)) W
      b q ⟨c,Fin.cast h2.symm j⟩ a q' c' hf
    have hc : a=b:=(congrArg (factorCopy τ l) hf).symm.trans hcopy
    exact False.elim (hne hc)
  · have hc : a=b:=(congrArg (factorCopy τ l) hf).symm.trans hcopy
    exact hf.trans (congrArg Sum.inr hc)

 theorem singletonOccupiedCopy_has_large_pair_slot (b : I)
    (hcard : Nat.card (SchurOccupiedCopyFiber τ l hshape W.val b)=1) :
    ∃z : GlobalSlots (sectorDegree τ l (fun _=>0)),factorCopy τ l z.1=b ∧
      z∈largePairSlots (rawSlotMatching τ l (fun _=>0) W.val) (sourceAngularMatching τ l hshape):=by
  by_contra hn
  have hsmall (z : GlobalSlots (sectorDegree τ l (fun _=>0))) (hz : factorCopy τ l z.1=b) :
      z∉largePairSlots (rawSlotMatching τ l (fun _=>0) W.val) (sourceAngularMatching τ l hshape):=
    fun h=>hn ⟨z,hz,h⟩
  obtain ⟨q0,q1,c0,c1,hq,hc,h20,h21⟩:=
    VerticalRootPairGramWick.proper_horizontal_exists_two_h2_rows (hshape b)
  let F : QuarticRowPort→ GlobalSlots (sectorDegree τ l (fun _=>0)):=fun p=>
    if p.1=0 then sourceRawSlot τ l (fun _=>0) b q0 ⟨c0,Fin.cast h20.symm p.2⟩
    else sourceRawSlot τ l (fun _=>0) b q1 ⟨c1,Fin.cast h21.symm p.2⟩
  have hF : Function.Injective F:=by
    rintro ⟨i,j⟩ ⟨k,t⟩ he
    fin_cases i <;> fin_cases k <;>
      simp only [F] at he
    · exact Prod.ext rfl (Fin.ext (congrArg (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>z.2.val) he))
    · have hval:=congrArg (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>
        match factorRow τ l z.1 with | .inl r=>r.2.val | .inr _=>0) he
      change q0.val=q1.val at hval
      exact False.elim (hq (Fin.ext hval))
    · have hval:=congrArg (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>
        match factorRow τ l z.1 with | .inl r=>r.2.val | .inr _=>0) he
      change q1.val=q0.val at hval
      exact False.elim (hq (Fin.ext hval.symm))
    · exact Prod.ext rfl (Fin.ext (congrArg (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>z.2.val) he))
  have hm (p : QuarticRowPort) : (W.val.val (F p)).1=Sum.inr b:=by
    rcases p with ⟨i,j⟩
    fin_cases i
    · simp only [F]
      exact singletonOccupiedCopy_sourceH2_mate_root τ l S C A D X W hshape hD b hcard
        q0 c0 h20 j (hsmall _ rfl)
    · simp only [F]
      exact singletonOccupiedCopy_sourceH2_mate_root τ l S C A D X W hshape hD b hcard
        q1 c1 h21 j (hsmall _ rfl)
  let e : QuarticRowPort→ Fin 2:=fun p=>
    ⟨(W.val.val (F p)).2.val,(W.val.val (F p)).2.isLt.trans_eq
      (congrArg (sectorDegree τ l (fun _=>0)) (hm p))⟩
  have hei : Function.Injective e:=by
    intro p q he
    have hv : (W.val.val (F p)).2.val=(W.val.val (F q)).2.val:=congrArg Fin.val he
    have he' : W.val.val (F p)=W.val.val (F q):=
      rowEndpointSlot_ext _ _ ((hm p).trans (hm q).symm) hv
    exact hF (W.val.val.injective he')
  have h:=Nat.card_le_card_of_injective e hei
  simp only [QuarticRowPort,Nat.card_prod,Nat.card_fin] at h
  omega

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
