import graph.vertical.root.pair.pretrace.deficit_decomposition
import graph.vertical.root.pair.outer.transfer_original_record
import graph.vertical.root.pair.receiver.slot_faithfulness
import graph.vertical.root.pair.literal_run_circles
import graph.vertical.root.pair.rooted.receiver

/-!
# Run payload

This module collects the following parts, each in its own section:

- `trace_merge_charge`: The actual chronological trace-merging charge
- `run_ladder_embedding`: The actual normal run embeds in one fixed physical receiver ladder
- `run_payload`: A genuine normal run has the counted rooted original-mate payload
-/

/-! ## `trace_merge_charge` -/

section

/-! # The actual chronological trace-merging charge

The all-port boundary image is exactly the original left-port trace image.
Its genuine incidence Euler inequality therefore controls the exact class
loss from the preceding pretrace decomposition.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof
namespace OuterTransfer
variable {K : ℕ}

 theorem posttraceOuterCircleClasses_eq_left (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3)
    (l : Fin K→ℕ) (P : RawPairing τ k l) :
    posttraceOuterCircleClasses τ k l nextIndex P=outerTraceCircleClasses τ k l P:=by
  classical
  apply Finset.Subset.antisymm
  · intro C hC
    obtain ⟨⟨b,u⟩,_,rfl⟩:=Finset.mem_image.mp hC
    fin_cases u
    · exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨nextIndex b,Finset.mem_univ _,
        (Quotient.sound (generatedCircleSetoid_trace τ k l nextIndex P b)).symm⟩
  · intro C hC
    obtain ⟨b,_,rfl⟩:=Finset.mem_image.mp hC
    exact Finset.mem_image.mpr ⟨(b,0),Finset.mem_univ _,rfl⟩

 theorem actualTraceMergeLoss_add_postBoundary (τ : Fin K→ FramedShape) (k : Fin K→ Fin 3)
    (l : Fin K→ℕ) (P : RawPairing τ k l) :
    actualTraceMergeLoss τ k l nextIndex P+(outerTraceCircleClasses τ k l P).card=
      (pretraceOuterCircleClasses τ k l P).card:=by
  unfold actualTraceMergeLoss
  rw [posttraceOuterCircleClasses_eq_left]
  have h:=posttraceOuterCircleClasses_card_le τ k l nextIndex P
  rw [posttraceOuterCircleClasses_eq_left] at h
  omega

 theorem generatedClassDeficit_ge_pretrace_outer_charge (τ : Fin K→ FramedShape)
    (k : Fin K→ Fin 3) (l : Fin K→ℕ) (hτ : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing τ k l) (hK : 0< K) :
    generatedPretraceDeficit τ k l P+((pretraceOuterCircleClasses τ k l P).card : ℤ)+
      (Nat.card (Quotient (outerCopySetoid (actualOuterMatching τ k l hτ P))) : ℤ)-
        (K : ℤ)-1≤ generatedClassDeficit τ k l nextIndex P:=by
  have hmerge:=congrArg (fun n : ℕ=>(n : ℤ)) (actualTraceMergeLoss_add_postBoundary τ k l P)
  have heuler:=actualOuterCopyComponents_add_traceClasses_le τ k l hτ P hK
  have hei : (Nat.card (Quotient (outerCopySetoid (actualOuterMatching τ k l hτ P))) : ℤ)+
      ((outerTraceCircleClasses τ k l P).card : ℤ)≤(K : ℤ)+1:=by exact_mod_cast heuler
  rw [generatedClassDeficit_pretrace_merge]
  push_cast at hmerge
  omega

end OuterTransfer
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `run_ladder_embedding` -/

section

/-! # The actual normal run embeds in one fixed physical receiver ladder

Both vertex maps are extracted from the original Wick witness. Numerical
two-point fibers give canonical partners; complete actual row charts put
their circle images in a fixed source or Gram ladder. Exact incidence
transport proves the graph index equality and full row support.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite VerticalRepeatedRowSplit RootedStemPayload
  OriginalEstimatesProof

variable {B : Type*}

private theorem receiverLadderRow_covers_tag (r l : B→ℕ) (t : B⊕B) (x : StemReceiverRow r l)
    (ht : stemReceiverTag r l x=t) : ∃a : Fin (receiverLadderLength r l t),receiverLadderRow r l t a=x := by
  cases x with
  | inl x=>
    rcases x with ⟨b,a⟩
    change (Sum.inl b : B⊕B)=t at ht
    subst t
    exact ⟨a,rfl⟩
  | inr x=>
    rcases x with ⟨b,a⟩
    change (Sum.inr b : B⊕B)=t at ht
    subst t
    exact ⟨a,rfl⟩

private theorem literalStemRunRow_circle_covers (σ : B→ FramedShape) (r : B→ℕ) (b : B)
    (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1) (a : Fin (n+1))
    (u : SourceRowSlots (stemFamily σ r b) (literalStemRunRow σ r b offset n hbudget a)) :
    ∃c : Fin (2*(n+1)+2),literalStemRunCircle σ r b offset n hbudget c=u.1 := by
  have ha:=a.isLt
  have hs:=stem_wrap_eq_succ (σ b) (r b)
  have hc : u.1.val<(FramedShape.stem (r b+1) (σ b)).interior+2:=by
    rw [←hs]
    exact u.1.isLt
  have hp : 0<(FramedShape.stem (r b) (σ b).wrap).edge (offset+a.val) u.1.val:=by
    have hh:=u.2.isLt
    change u.2.val<(FramedShape.stem (r b) (σ b).wrap).edge (offset+a.val) u.1.val at hh
    omega
  have hp':=lt_of_lt_of_eq hp (congrArg (fun T : FramedShape=>T.edge (offset+a.val) u.1.val) hs)
  rw [stem_backbone_edge_eq (σ b) (r b+1) (offset+a.val) u.1.val (by omega) hc] at hp'
  have hb : 2*(offset+a.val)≤ u.1.val ∧ u.1.val<2*(offset+a.val)+4 := by
    by_contra hn
    simp only [hn,ite_false] at hp'
    omega
  let c : Fin (2*(n+1)+2):=⟨u.1.val-2*offset,by omega⟩
  refine ⟨c,?_⟩
  apply Fin.ext
  change 2*offset+(u.1.val-2*offset)=u.1.val
  omega

variable {K d m : ℕ}

/-- A literal normal source run has an actual index-preserving embedding
into one canonical receiver ladder, with all target row incidences covered. -/
theorem exists_actual_normal_run_ladder_embedding
    (σ : Fin K→ FramedShape) (r : Fin K→ℕ) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (S : ∀b,Fin ((stemFamily σ r b).squares+1)↪Fin m)
    (C : ∀b,Fin ((stemFamily σ r b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : Fin K→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0) (htrace : ∀b,j b=i (nextIndex b))
    (W : GlobalNumericPairing (productDegree (stemFamily σ r) k l)
      (productCoordinate (stemFamily σ r) l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : Fin K) (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1)
    (hrows : ∀a : Fin (n+1),Nat.card {x : PhysicalRow (stemFamily σ r) l //
      rowLabel (stemFamily σ r) l S A x=(S b) (literalStemRunRow σ r b offset n hbudget a).succ}=2)
    (hprotect : ∀a : Fin (n+1),(S b) (literalStemRunRow σ r b offset n hbudget a).succ
      ∉protectedSourceSampleLabels σ r S)
    (hcircles : ∀c : Fin ((stemFamily σ r b).interior+2),
      (∃a : Fin (n+1),0<(stemFamily σ r b).edge (literalStemRunRow σ r b offset n hbudget a) c)→
      Nat.card {t : PhysicalCircle (stemFamily σ r) l // circleLabel (stemFamily σ r) l C D i j t=
        circleLabel (stemFamily σ r) l C D i j (sourcePhysicalCircle (stemFamily σ r) l ⟨b,c⟩)}=2) :
    ∃(T : Fin K⊕Fin K)
      (R : Fin (n+1)↪Fin (receiverLadderLength r l T))
      (E : Fin (2*(n+1)+2)↪Fin (2*receiverLadderLength r l T+2)),
      (∀a,stemReceiverPhysical σ r l (receiverLadderRow r l T (R a))=
        normalFiberPartner (rowLabel (stemFamily σ r) l S A)
          (Sum.inl ⟨b,literalStemRunRow σ r b offset n hbudget a⟩)) ∧
      (∀c,receiverLadderCircle σ r l T (E c)=
        normalFiberPartner (circleLabel (stemFamily σ r) l C D i j)
          (sourcePhysicalCircle (stemFamily σ r) l ⟨b,literalStemRunCircle σ r b offset n hbudget c⟩)) ∧
      (∀a c,(openStem (receiverLadderLength r l T)).edge (R a).val (E c).val=
        (openStem (n+1)).edge a.val c.val) ∧
      (∀a,∀u : SourceRowSlots (stemFamily σ r b) (literalStemRunRow σ r b offset n hbudget a),
        factorRow (stemFamily σ r) l (W.val.val (sourceSlot (stemFamily σ r) k l b
          (literalStemRunRow σ r b offset n hbudget a) u)).1=
            stemReceiverPhysical σ r l (receiverLadderRow r l T (R a))) ∧
      (∀a d,0<(openStem (receiverLadderLength r l T)).edge (R a).val d.val→∃c,E c=d) ∧
      ((∀a,(R a).val=(R ⟨0,by omega⟩).val+a.val) ∨
       (∀a,(R a).val+a.val=(R ⟨0,by omega⟩).val)) := by
  classical
  obtain ⟨F,hF,hFinj,hW,hAdj⟩:=exists_normal_literal_stem_run_receivers σ r k l S C A D i j
    hanchor htrace W b offset n hbudget hrows hprotect hcircles
  let T:=stemReceiverTag r l (F ⟨0,by omega⟩)
  have htag:= (injective_stem_receiver_run F hFinj hAdj).1
  have hR (a : Fin (n+1)) : ∃v : Fin (receiverLadderLength r l T),receiverLadderRow r l T v=F a:=
    receiverLadderRow_covers_tag r l T (F a) (htag a)
  choose f hf using hR
  have hfinj : Function.Injective f := by
    intro a a' he
    apply hFinj
    exact (hf a).symm.trans ((congrArg (receiverLadderRow r l T) he).trans (hf a'))
  have hr (a : Fin (n+1)) : TwoPhysicalRowFiber (stemFamily σ r) l S A
      (Sum.inl ⟨b,literalStemRunRow σ r b offset n hbudget a⟩) (stemReceiverPhysical σ r l (F a)) := by
    have hs:=normalFiberPartner_spec (rowLabel (stemFamily σ r) l S A)
      (Sum.inl ⟨b,literalStemRunRow σ r b offset n hbudget a⟩) (hrows a)
    rw [hF a]
    exact ⟨hs.1.symm,Ne.symm hs.2.1,hs.2.2⟩
  let col : Fin (2*(n+1)+2)→ PhysicalCircle (stemFamily σ r) l:=
    fun c=>sourcePhysicalCircle (stemFamily σ r) l ⟨b,literalStemRunCircle σ r b offset n hbudget c⟩
  let partner : Fin (2*(n+1)+2)→ PhysicalCircle (stemFamily σ r) l:=
    fun c=>normalFiberPartner (circleLabel (stemFamily σ r) l C D i j) (col c)
  have ht (c : Fin (2*(n+1)+2)) : TwoPhysicalCircleFiber (stemFamily σ r) l C D i j (col c) (partner c) := by
    have hc:=hcircles (literalStemRunCircle σ r b offset n hbudget c)
      (literalStemRunCircle_incident σ r b offset n hbudget c)
    have hs:=normalFiberPartner_spec (circleLabel (stemFamily σ r) l C D i j) (col c) hc
    exact ⟨hs.1.symm,Ne.symm hs.2.1,hs.2.2⟩
  have hE (c : Fin (2*(n+1)+2)) :
      ∃v : Fin (2*receiverLadderLength r l T+2),receiverLadderCircle σ r l T v=partner c := by
    obtain ⟨a,ha⟩:=literalStemRunCircle_incident σ r b offset n hbudget c
    let u : SourceRowSlots (stemFamily σ r b) (literalStemRunRow σ r b offset n hbudget a):=
      ⟨literalStemRunCircle σ r b offset n hbudget c,⟨0,ha⟩⟩
    have hrow : factorRow (stemFamily σ r) l (W.val.val (sourceSlot (stemFamily σ r) k l b
        (literalStemRunRow σ r b offset n hbudget a) u)).1=
          stemReceiverPhysical σ r l (receiverLadderRow r l T (f a)):=
      (hW a u).trans (congrArg (stemReceiverPhysical σ r l) (hf a).symm)
    obtain ⟨v,hv⟩:=receiverLadderRowSlot_covers σ r k l T (f a)
      ⟨W.val.val (sourceSlot (stemFamily σ r) k l b (literalStemRunRow σ r b offset n hbudget a) u),hrow⟩
    have hv':=congrArg (fun z : GlobalSlots (productDegree (stemFamily σ r) k l)=>factorCircle (stemFamily σ r) l z.1) hv
    have hcircle:=source_circle_mate_of_twoPhysicalFiber (stemFamily σ r) k l S C A D i j W b
      (literalStemRunRow σ r b offset n hbudget a) u (partner c) (ht c)
    exact ⟨receiverLadderPortCircle r l T (f a) v,
      (receiverLadderRowSlot_circle σ r k l T (f a) v).symm.trans (hv'.trans hcircle)⟩
  choose g hg using hE
  have hginj : Function.Injective g := by
    intro c c' he
    have hh : partner c=partner c':=(hg c).symm.trans ((congrArg (receiverLadderCircle σ r l T) he).trans (hg c'))
    have hp : col c=col c':=normalFiberPartner_injective (circleLabel (stemFamily σ r) l C D i j) hh
    have hv:=congrArg (fun z : PhysicalCircle (stemFamily σ r) l=>Sum.elim (fun x=>x.2.val) (fun _=>0) z) hp
    change 2*offset+c.val+1+1=2*offset+c'.val+1+1 at hv
    apply Fin.ext
    omega
  refine ⟨T,⟨f,hfinj⟩,⟨g,hginj⟩,?_,hg,?_,?_,?_,?_⟩
  · intro a
    exact (congrArg (stemReceiverPhysical σ r l) (hf a)).trans (hF a)
  · intro a c
    let av : Fin (r b+1):=⟨offset+a.val,by have hh:=a.isLt;omega⟩
    have hphysical : Nat.card (PhysicalIncidenceSlots (stemFamily σ r) k l
        (stemReceiverPhysical σ r l (F a)) (partner c))=
        (stemFamily σ r b).edge (literalStemRunRow σ r b offset n hbudget a)
          (literalStemRunCircle σ r b offset n hbudget c):=
      normal_backbone_incidence_card σ r k l S C A D i j hanchor W b av
        (literalStemRunCircle σ r b offset n hbudget c) (F a) (partner c) (hr a) (ht c)
    calc
      (openStem (receiverLadderLength r l T)).edge (f a).val (g c).val=
          Nat.card (PhysicalIncidenceSlots (stemFamily σ r) k l
            (stemReceiverPhysical σ r l (receiverLadderRow r l T (f a))) (receiverLadderCircle σ r l T (g c))):=
        (receiverLadderIncidence_card σ r k l T (f a) (g c)).symm
      _=Nat.card (PhysicalIncidenceSlots (stemFamily σ r) k l (stemReceiverPhysical σ r l (F a)) (partner c)):=by
        rw [hf a,hg c]
      _=(stemFamily σ r b).edge (literalStemRunRow σ r b offset n hbudget a)
          (literalStemRunCircle σ r b offset n hbudget c):=hphysical
      _=(openStem (n+1)).edge a.val c.val:=literalStemRun_edge_eq σ r b offset n hbudget a c
  · intro a u
    exact (hW a u).trans (congrArg (stemReceiverPhysical σ r l) (hf a).symm)
  · intro a d hd
    have he:=stem_backbone_edge_eq emptyFrame (receiverLadderLength r l T) (f a).val d.val (f a).isLt
      (by change d.val<(openStem (receiverLadderLength r l T)).interior+2;rw [openStem_circles];exact d.isLt)
    have hd':=lt_of_lt_of_eq hd he
    have hb : 2*(f a).val≤ d.val ∧ d.val<2*(f a).val+4 := by
      by_contra hn
      simp only [hn,ite_false] at hd'
      omega
    let v : Fin 4:=⟨d.val-2*(f a).val,by omega⟩
    have hv : receiverLadderPortCircle r l T (f a) v=d:=by
      apply Fin.ext
      change 2*(f a).val+(d.val-2*(f a).val)=d.val
      omega
    let z:=receiverLadderRowSlot σ r k l T (f a) v
    have hzrow : factorRow (stemFamily σ r) l z.1=stemReceiverPhysical σ r l (F a):=
      (receiverLadderRowSlot_row σ r k l T (f a) v).trans (congrArg (stemReceiverPhysical σ r l) (hf a))
    let av : Fin (r b+1):=⟨offset+a.val,by have hh:=a.isLt;omega⟩
    obtain ⟨Q,hQ,hQr⟩:=normal_backbone_row_slot_equiv σ r k l S C A D i j hanchor W b av (F a) (hr a)
    obtain ⟨u,hu⟩:=Q.surjective ⟨z,hzrow⟩
    have hmate : W.val.val (sourceSlot (stemFamily σ r) k l b (literalStemRunRow σ r b offset n hbudget a) u)=z:=
      (hQ u).symm.trans (congrArg Subtype.val hu)
    obtain ⟨c,hc⟩:=literalStemRunRow_circle_covers σ r b offset n hbudget a u
    have htwo : TwoPhysicalCircleFiber (stemFamily σ r) l C D i j
        (sourcePhysicalCircle (stemFamily σ r) l ⟨b,u.1⟩) (partner c):=by
      rw [←hc]
      exact ht c
    have hcircle:=source_circle_mate_of_twoPhysicalFiber (stemFamily σ r) k l S C A D i j W b
      (literalStemRunRow σ r b offset n hbudget a) u (partner c) htwo
    rw [hmate] at hcircle
    have hcanon : factorCircle (stemFamily σ r) l z.1=receiverLadderCircle σ r l T d:=by
      rw [←hv]
      exact receiverLadderRowSlot_circle σ r k l T (f a) v
    refine ⟨c,?_⟩
    exact receiverLadderCircle_injective σ r l T ((hg c).trans (hcircle.symm.trans hcanon))

  · rcases (injective_stem_receiver_run F hFinj hAdj).2 with h|h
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

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `run_payload` -/

section

/-! # A genuine normal run has the counted rooted original-mate payload

The only anchor is the actual mate of its first incoming original slot.
The payload is constructed from true numerical normality and the protected
class cut. Its deterministic decoder reproduces every original source
Gaussian mate on the run. No whole-run isomorphism or decoder premise is
assumed, and the one-row six-map exception is kept outside this theorem.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite VerticalRepeatedRowSplit RootedStemPayload
  OriginalEstimatesProof

private theorem openStem_index_pos_iff (N : ℕ) (a : Fin N) (c : Fin (2*N+2)) :
    0<(openStem N).edge a.val c.val ↔ LadderIncidence a.val c.val := by
  have he:=stem_backbone_edge_eq emptyFrame N a.val c.val a.isLt
    (by change c.val<(openStem N).interior+2;rw [openStem_circles];exact c.isLt)
  change (openStem N).edge a.val c.val=(if 2*a.val≤ c.val ∧ c.val<2*a.val+4 then 1 else 0) at he
  rw [he]
  unfold LadderIncidence
  split_ifs <;> omega

variable {K d m : ℕ}

/-- Every actual complete normal run of at least two rows is decoded by a
member of the true2^N alphabet anchored at its actual entering mate. -/
theorem exists_actual_normal_run_rooted_payload
    (σ : Fin K→ FramedShape) (r : Fin K→ℕ) (k : Fin K→ Fin 3) (l : Fin K→ℕ)
    (S : ∀b,Fin ((stemFamily σ r b).squares+1)↪Fin m)
    (C : ∀b,Fin ((stemFamily σ r b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : Fin K→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0) (htrace : ∀b,j b=i (nextIndex b))
    (W : GlobalNumericPairing (productDegree (stemFamily σ r) k l)
      (productCoordinate (stemFamily σ r) l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : Fin K) (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1) (hN : 2≤ n+1)
    (hrows : ∀a : Fin (n+1),Nat.card {x : PhysicalRow (stemFamily σ r) l //
      rowLabel (stemFamily σ r) l S A x=(S b) (literalStemRunRow σ r b offset n hbudget a).succ}=2)
    (hprotect : ∀a : Fin (n+1),(S b) (literalStemRunRow σ r b offset n hbudget a).succ
      ∉protectedSourceSampleLabels σ r S)
    (hcircles : ∀c : Fin ((stemFamily σ r b).interior+2),
      (∃a : Fin (n+1),0<(stemFamily σ r b).edge (literalStemRunRow σ r b offset n hbudget a) c)→
      Nat.card {t : PhysicalCircle (stemFamily σ r) l // circleLabel (stemFamily σ r) l C D i j t=
        circleLabel (stemFamily σ r) l C D i j (sourcePhysicalCircle (stemFamily σ r) l ⟨b,c⟩)}=2) :
    ∃p : RootedReceiverLadderPayload σ r k l (n+1) hN
      (W.val.val (literalStemRunSlot σ r k l b offset n hbudget ⟨0,by omega⟩ ⟨0,by omega⟩)),
      ∀a u,W.val.val (literalStemRunSlot σ r k l b offset n hbudget a u)=rootedReceiverPayloadMate p a u := by
  classical
  obtain ⟨T,R,E,hR,hE,hindex,hrowsW,hfull,hmono⟩:=exists_actual_normal_run_ladder_embedding σ r k l S C A D i j
    hanchor htrace W b offset n hbudget hrows hprotect hcircles
  have hinc (a : Fin (n+1)) (c : Fin (2*(n+1)+2)) :
      LadderIncidence (R a).val (E c).val ↔ LadderIncidence a.val c.val := by
    rw [←openStem_index_pos_iff (receiverLadderLength r l T) (R a) (E c),
      ←openStem_index_pos_iff (n+1) a c,hindex a c]
  let V : RootedLadderMaps (n+1) (receiverLadderLength r l T) hN
      (R ⟨0,by omega⟩) (E ⟨0,by omega⟩):=⟨(R,E),rfl,rfl,hinc,hmono⟩
  have htwo (c : Fin (2*(n+1)+2)) : TwoPhysicalCircleFiber (stemFamily σ r) l C D i j
      (sourcePhysicalCircle (stemFamily σ r) l ⟨b,literalStemRunCircle σ r b offset n hbudget c⟩)
      (receiverLadderCircle σ r l T (E c)) := by
    have hc:=hcircles (literalStemRunCircle σ r b offset n hbudget c)
      (literalStemRunCircle_incident σ r b offset n hbudget c)
    have hs:=normalFiberPartner_spec (circleLabel (stemFamily σ r) l C D i j)
      (sourcePhysicalCircle (stemFamily σ r) l ⟨b,literalStemRunCircle σ r b offset n hbudget c⟩) hc
    rw [hE c]
    exact ⟨hs.1.symm,Ne.symm hs.2.1,hs.2.2⟩
  have hcircleW (a : Fin (n+1)) (u : Fin 4) :
      factorCircle (stemFamily σ r) l (W.val.val (literalStemRunSlot σ r k l b offset n hbudget a u)).1=
        receiverLadderCircle σ r l T (E ⟨2*a.val+u.val,by have ha:=a.isLt;have hu:=u.isLt;omega⟩) := by
    let c : Fin (2*(n+1)+2):=⟨2*a.val+u.val,by have ha:=a.isLt;have hu:=u.isLt;omega⟩
    let av : Fin (r b+1):=⟨offset+a.val,by have ha:=a.isLt;omega⟩
    let v:=backboneSourceSlot (σ b) (r b) av u
    have hv : v.1=literalStemRunCircle σ r b offset n hbudget c := by
      apply Fin.ext
      change 2*(offset+a.val)+u.val=2*offset+(2*a.val+u.val)
      omega
    have ht : TwoPhysicalCircleFiber (stemFamily σ r) l C D i j
        (sourcePhysicalCircle (stemFamily σ r) l ⟨b,v.1⟩) (receiverLadderCircle σ r l T (E c)) := by
      rw [hv]
      exact htwo c
    exact source_circle_mate_of_twoPhysicalFiber (stemFamily σ r) k l S C A D i j W b
      (literalStemRunRow σ r b offset n hbudget a) v _ ht
  have hentryrow : factorRow (stemFamily σ r) l
      (W.val.val (literalStemRunSlot σ r k l b offset n hbudget ⟨0,by omega⟩ ⟨0,by omega⟩)).1=
      stemReceiverPhysical σ r l (receiverLadderRow r l T (R ⟨0,by omega⟩)):=
    hrowsW ⟨0,by omega⟩ (backboneSourceSlot (σ b) (r b) ⟨offset,by omega⟩ ⟨0,by omega⟩)
  have hentrycircle : factorCircle (stemFamily σ r) l
      (W.val.val (literalStemRunSlot σ r k l b offset n hbudget ⟨0,by omega⟩ ⟨0,by omega⟩)).1=
      receiverLadderCircle σ r l T (E ⟨0,by omega⟩):=
    hcircleW ⟨0,by omega⟩ ⟨0,by omega⟩
  let p : RootedReceiverLadderPayload σ r k l (n+1) hN
      (W.val.val (literalStemRunSlot σ r k l b offset n hbudget ⟨0,by omega⟩ ⟨0,by omega⟩)):=
    ⟨T,R ⟨0,by omega⟩,E ⟨0,by omega⟩,⟨V,hentryrow,hentrycircle⟩⟩
  refine ⟨p,?_⟩
  intro a u
  apply receiverLadderRow_slot_eq_of_circle σ r k l T (R a)
  · exact hrowsW a (backboneSourceSlot (σ b) (r b) ⟨offset+a.val,by have ha:=a.isLt;omega⟩ u)
  · exact rootedReceiverPayloadMate_row p a u
  · exact (hcircleW a u).trans (rootedReceiverPayloadMate_circle p a u).symm

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
