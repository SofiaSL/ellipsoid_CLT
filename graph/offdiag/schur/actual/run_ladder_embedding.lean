import graph.offdiag.schur.receiver.run_orientation
import graph.offdiag.schur.receiver.incidence_iff
import graph.vertical.root.pair.literal_run_circles

/-! # A genuine diagonal-source normal run has one rooted-ladder map

Every row and circle map below comes from the original Wick two-fibers.
The literal source chart preserves all end circles. Full reverse mate
surjectivity proves target incidence reflection, and the actual receiver
run proves one global orientation. No path or ladder decoder is assumed.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite VerticalRepeatedRowSplit RootedStemPayload
open VerticalRootPairGramWick (literalStemRunRow literalStemRunRow_injective
  literalStemRunCircle literalStemRunCircle_incident literalStemRunCircle_injective
  literalStemRunSharedCircle literalStemRun_shared_incidence literalStemRun_edge_eq
  normalFiberPartner normalFiberPartner_spec normalFiberPartner_injective)
variable {I : Type*} [Fintype I] {d m : ℕ}

omit [Fintype I] in
private theorem receiverLadderRow_depth (r l : I→ℕ) (T : I⊕I)
    (a : Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.receiverLadderLength r l T)) :
    VerticalRootPairGramWick.stemReceiverDepth r l (receiverLadderRow r l T a)=a.val:=by
  cases T <;> rfl

omit [Fintype I] in
private theorem receiverLadderRow_covers_tag (r l : I→ℕ) (T : I⊕I) (Y : StemReceiverRow r l)
    (hT : VerticalRootPairGramWick.stemReceiverTag r l Y=T) :
    ∃a : Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.receiverLadderLength r l T),receiverLadderRow r l T a=Y:=by
  cases Y with
  | inl Y=>
    change (Sum.inl Y.1 : I⊕I)=T at hT
    subst T
    exact ⟨Y.2,rfl⟩
  | inr Y=>
    change (Sum.inr Y.1 : I⊕I)=T at hT
    subst T
    exact ⟨Y.2,rfl⟩

omit [Fintype I] in
private theorem literal_shared_as_run_circle (σ : I→ FramedShape) (r : I→ℕ)
    (b : I) (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1) (a : Fin n) :
    literalStemRunSharedCircle σ r b offset n hbudget a=
      literalStemRunCircle σ r b offset n hbudget ⟨2*(a.val+1),by have ha:=a.isLt;omega⟩:=by
  apply Fin.ext
  change 2*(offset+a.val+1)=2*offset+2*(a.val+1)
  omega

private theorem openStem_pos_iff {N : ℕ} (a : Fin N) (c : Fin (2*N+2)) :
    0<(openStem N).edge a.val c.val ↔LadderIncidence a.val c.val:=by
  have he:=stem_backbone_edge_eq emptyFrame N a.val c.val a.isLt
    (by change c.val<(openStem N).interior+2;rw [openStem_circles];exact c.isLt)
  change (openStem N).edge a.val c.val=(if 2*a.val≤ c.val ∧ c.val<2*a.val+4 then 1 else 0) at he
  rw [he]
  unfold LadderIncidence
  by_cases h : 2*a.val≤ c.val ∧ c.val<2*a.val+4 <;> simp [h]

/-- Actual two-point numerical fibers and the original protected cut yield
an index-preserving simple map into one real source/free receiver ladder. -/
theorem exists_actual_normal_run_ladder_embedding
    (σ : I→ FramedShape) (r l : I→ℕ)
    (S : ∀b,Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).squares ↪ Fin m)
    (C : ∀b,Fin ((EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S C A D x)
    (hshape : ∀b (q : Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).squares),
      ∑c : Fin ((EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).interior+2),(EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).edge q c=4)
    (b : I) (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1)
    (hrows : ∀a : Fin (n+1),Nat.card {Y : Row (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l //
      rowLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A Y=S b (literalStemRunRow σ r b offset n hbudget a)}=2)
    (hprotect : ∀a : Fin (n+1),S b (literalStemRunRow σ r b offset n hbudget a)
      ∉protectedSourceSampleLabels σ r l S A)
    (hcircles : ∀c : Fin (2*(n+1)+2),Nat.card {t : Circle (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l //
      circleLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l C D x t=C b (literalStemRunCircle σ r b offset n hbudget c)}=2)
    (hboundary : ∀(c : Fin (2*(n+1)+2))(j : I)(u : Fin 2),
      C b (literalStemRunCircle σ r b offset n hbudget c)≠C j ⟨u.val,by have hu:=u.isLt;omega⟩) :
    ∃(T : I⊕I)(R : Fin (n+1)↪Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.receiverLadderLength r l T))
      (E : Fin (2*(n+1)+2)↪Fin (2*EllipsoidFitting.Graph.VerticalRootPairGramWick.receiverLadderLength r l T+2)),
      (∀a,stemReceiverPhysical σ r l (receiverLadderRow r l T (R a))=
        normalFiberPartner (rowLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A)
          (.inl ⟨b,literalStemRunRow σ r b offset n hbudget a⟩)) ∧
      (∀c,receiverLadderCircle σ r l T (E c)=normalFiberPartner
        (circleLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l C D x)
          (.inl ⟨b,literalStemRunCircle σ r b offset n hbudget c⟩)) ∧
      (∀a c,LadderIncidence (R a).val (E c).val ↔LadderIncidence a.val c.val) ∧
      (∀a,∀u : VerticalRootPairGramWick.SourceRowSlots (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b) (literalStemRunRow σ r b offset n hbudget a),
        factorRow (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l (W.val.val (sourceSlot (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l x b
          (literalStemRunRow σ r b offset n hbudget a) u)).1=
            stemReceiverPhysical σ r l (receiverLadderRow r l T (R a))) ∧
      ((∀a,(R a).val=(R ⟨0,by omega⟩).val+a.val) ∨
       (∀a,(R a).val+a.val=(R ⟨0,by omega⟩).val)):=by
  let q : Fin (n+1)↪Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b).squares:=
    ⟨literalStemRunRow σ r b offset n hbudget,literalStemRunRow_injective σ r b offset n hbudget⟩
  have hshared (a : Fin n) : Nat.card {t : Circle (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l //
      circleLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l C D x t=C b (literalStemRunSharedCircle σ r b offset n hbudget a)}=2:=by
    rw [literal_shared_as_run_circle]
    exact hcircles _
  have hcutShared (a : Fin n) (j : I) (u : Fin 2) :
      C b (literalStemRunSharedCircle σ r b offset n hbudget a)≠C j ⟨u.val,by have hu:=u.isLt;omega⟩:=by
    rw [literal_shared_as_run_circle]
    exact hboundary _ j u
  obtain ⟨F,hF,hFinj,hW,hAdj,hTag,hOrient⟩:=exists_actual_normal_source_receiver_run σ r l S C A D x W b n q
    (literalStemRunSharedCircle σ r b offset n hbudget)
    (fun a=>by change 2≤2*(offset+a.val+1);omega)
    (fun a=>(literalStemRun_shared_incidence σ r b offset n hbudget a).1)
    (fun a=>(literalStemRun_shared_incidence σ r b offset n hbudget a).2)
    hrows hprotect hshared hcutShared
  let T:=VerticalRootPairGramWick.stemReceiverTag r l (F ⟨0,by omega⟩)
  have hR (a : Fin (n+1)) : ∃v : Fin (EllipsoidFitting.Graph.VerticalRootPairGramWick.receiverLadderLength r l T),receiverLadderRow r l T v=F a:=
    receiverLadderRow_covers_tag r l T (F a) (hTag a)
  choose f hf using hR
  have hfinj : Function.Injective f:=by
    intro a a' he
    apply hFinj
    exact (hf a).symm.trans ((congrArg (receiverLadderRow r l T) he).trans (hf a'))
  have hr (a : Fin (n+1)) : TwoRowFiber (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A
      (.inl ⟨b,literalStemRunRow σ r b offset n hbudget a⟩) (stemReceiverPhysical σ r l (F a)):=by
    rw [hF a]
    have hp:=normalFiberPartner_spec (rowLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A)
      (.inl ⟨b,literalStemRunRow σ r b offset n hbudget a⟩) (hrows a)
    exact ⟨hp.1.symm,Ne.symm hp.2.1,hp.2.2⟩
  let col : Fin (2*(n+1)+2)→ Circle (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l:=
    fun c=>.inl ⟨b,literalStemRunCircle σ r b offset n hbudget c⟩
  let partner : Fin (2*(n+1)+2)→ Circle (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l:=
    fun c=>normalFiberPartner (circleLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l C D x) (col c)
  have ht (c : Fin (2*(n+1)+2)) : TwoCircleFiber (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l C D x (col c) (partner c):=by
    have hp:=normalFiberPartner_spec (circleLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l C D x) (col c) (hcircles c)
    exact ⟨hp.1.symm,Ne.symm hp.2.1,hp.2.2⟩
  have hc2 (c : Fin (2*(n+1)+2)) : 2≤(literalStemRunCircle σ r b offset n hbudget c).val:=by
    by_contra h
    have hu : (literalStemRunCircle σ r b offset n hbudget c).val<2:=by omega
    exact hboundary c b ⟨_,hu⟩ rfl
  have hE (c : Fin (2*(n+1)+2)) : ∃v : Fin (2*EllipsoidFitting.Graph.VerticalRootPairGramWick.receiverLadderLength r l T+2),
      receiverLadderCircle σ r l T v=partner c:=by
    obtain ⟨a,ha⟩:=literalStemRunCircle_incident σ r b offset n hbudget c
    let u : VerticalRootPairGramWick.SourceRowSlots (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r b) (literalStemRunRow σ r b offset n hbudget a):=
      ⟨literalStemRunCircle σ r b offset n hbudget c,⟨0,ha⟩⟩
    let z:=W.val.val (sourceSlot (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l x b (literalStemRunRow σ r b offset n hbudget a) u)
    have hrow : factorRow (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l z.1=
        stemReceiverPhysical σ r l (receiverLadderRow r l T (f a)):=
      (hW a u).trans (congrArg (stemReceiverPhysical σ r l) (hf a).symm)
    obtain ⟨v,hv⟩:=receiverLadderRowSlot_covers σ r l (fun j=>(x j).1) T (f a) z hrow
    have hcircle:=source_interior_circle_mate_of_twoFiber (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S C A D x W b
      (literalStemRunRow σ r b offset n hbudget a) u (hc2 c) (partner c) (ht c)
    exact ⟨receiverLadderPort r l T (f a) v,
      (receiverLadderRowSlot_circle σ r l (fun j=>(x j).1) T (f a) v).symm.trans
        ((congrArg (fun z : GlobalSlots (sectorDegree (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l (fun j=>(x j).1))=>
          factorCircle (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l z.1) hv).trans hcircle)⟩
  choose g hg using hE
  have hginj : Function.Injective g:=by
    intro c c' he
    have hp : partner c=partner c':=(hg c).symm.trans ((congrArg (receiverLadderCircle σ r l T) he).trans (hg c'))
    have hh:=normalFiberPartner_injective (circleLabel (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l C D x) hp
    have hv:=congrArg (fun z : SourceCircles (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r)=>z.2.val) (Sum.inl.inj hh)
    change 2*offset+c.val=2*offset+c'.val at hv
    exact Fin.ext (by omega)
  refine ⟨T,⟨f,hfinj⟩,⟨g,hginj⟩,?_,hg,?_,?_,?_⟩
  · intro a
    exact (congrArg (stemReceiverPhysical σ r l) (hf a)).trans (hF a)
  · intro a c
    have hr' : TwoRowFiber (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l S A
        (.inl ⟨b,literalStemRunRow σ r b offset n hbudget a⟩)
          (stemReceiverPhysical σ r l (receiverLadderRow r l T (f a))):=by rw [hf a];exact hr a
    have ht' : TwoCircleFiber (EllipsoidFitting.Graph.VerticalRootPairGramWick.stemFamily σ r) l C D x (col c) (receiverLadderCircle σ r l T (g c)):=by
      rw [hg c]
      exact ht c
    exact (normal_receiver_ladder_incidence_iff σ r l S C A D x W hshape b
      (literalStemRunRow σ r b offset n hbudget a) (literalStemRunCircle σ r b offset n hbudget c)
      (hc2 c) T (f a) (g c) hr' ht').trans (by
        rw [literalStemRun_edge_eq]
        exact openStem_pos_iff a c)
  · intro a u
    exact (hW a u).trans (congrArg (stemReceiverPhysical σ r l) (hf a).symm)
  · rcases hOrient with h|h
    · left
      intro a
      have hh:=h a
      rw [←hf a,←hf ⟨0,by omega⟩,receiverLadderRow_depth,receiverLadderRow_depth] at hh
      exact hh
    · right
      intro a
      have hh:=h a
      rw [←hf a,←hf ⟨0,by omega⟩,receiverLadderRow_depth,receiverLadderRow_depth] at hh
      exact hh

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
