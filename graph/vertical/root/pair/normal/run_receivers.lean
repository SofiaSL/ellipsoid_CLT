import graph.vertical.root.pair.receiver.slot_faithfulness
import graph.projection_obstruction

/-! # Canonical actual receivers of a complete introduced-row run

The run consists of consecutive literal source depths. Its receiver rows
are computed from the full two-point numerical fibers. Protected original
source and marked-root classes are excluded by their actual labels. The
Wick witness then gives every original mate, an injective receiver map,
and consecutive receiver steps. No path, strip isomorphism, or decoder is
supplied as an input.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite VerticalRepeatedRowSplit RootedStemPayload
  OriginalEstimatesProof

variable {B : Type*}

/-- The actual original row at one position of a complete source run. -/
def literalStemRunRow (σ : B→ FramedShape) (r : B→ℕ) (b : B)
    (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1) (a : Fin (n+1)) :
    Fin (stemFamily σ r b).squares:=
  stemBackboneRow (σ b) (r b) ⟨offset+a.val,by have ha:=a.isLt;omega⟩

@[simp] theorem literalStemRunRow_val (σ : B→ FramedShape) (r : B→ℕ) (b : B)
    (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1) (a : Fin (n+1)) :
    (literalStemRunRow σ r b offset n hbudget a).val=offset+a.val:=rfl

theorem literalStemRunRow_injective (σ : B→ FramedShape) (r : B→ℕ) (b : B)
    (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1) :
    Function.Injective (literalStemRunRow σ r b offset n hbudget) := by
  intro a a' h
  have hh:=congrArg Fin.val h
  change offset+a.val=offset+a'.val at hh
  apply Fin.ext
  omega

/-- One of the two actual shared columns at consecutive run depths. -/
def literalStemRunSharedCircle (σ : B→ FramedShape) (r : B→ℕ) (b : B)
    (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1) (a : Fin n) :
    Fin ((stemFamily σ r b).interior+2):=
  ⟨2*(offset+a.val+1),by
    have ha:=a.isLt
    have hs:=stem_wrap_eq_succ (σ b) (r b)
    have hb : 2*(offset+a.val+1)<(FramedShape.stem (r b+1) (σ b)).interior+2:=by
      rw [stem_circle_count]
      omega
    exact lt_of_lt_of_eq hb (congrArg (fun T : FramedShape=>T.interior+2) hs).symm⟩

@[simp] theorem literalStemRunSharedCircle_val (σ : B→ FramedShape) (r : B→ℕ) (b : B)
    (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1) (a : Fin n) :
    (literalStemRunSharedCircle σ r b offset n hbudget a).val=2*(offset+a.val+1):=rfl

/-- Adjacency is verified at the true stem factors, not postulated for a
selected receiver sequence. -/
theorem literalStemRun_shared_incidence (σ : B→ FramedShape) (r : B→ℕ) (b : B)
    (offset n : ℕ) (hbudget : offset+(n+1)≤ r b+1) (a : Fin n) :
    0<(stemFamily σ r b).edge
      (literalStemRunRow σ r b offset n hbudget a.castSucc)
      (literalStemRunSharedCircle σ r b offset n hbudget a) ∧
    0<(stemFamily σ r b).edge
      (literalStemRunRow σ r b offset n hbudget a.succ)
      (literalStemRunSharedCircle σ r b offset n hbudget a) := by
  have ha:=a.isLt
  have hs:=stem_wrap_eq_succ (σ b) (r b)
  have hc : 2*(offset+a.val+1)<(FramedShape.stem (r b+1) (σ b)).interior+2:=by
    rw [stem_circle_count]
    omega
  have hleft : (FramedShape.stem (r b+1) (σ b)).edge (offset+a.val)
      (2*(offset+a.val+1))=1 := by
    rw [stem_backbone_edge_eq (σ b) (r b+1) _ _ (by omega) hc]
    split_ifs <;> omega
  have hright : (FramedShape.stem (r b+1) (σ b)).edge (offset+(a.val+1))
      (2*(offset+a.val+1))=1 := by
    rw [stem_backbone_edge_eq (σ b) (r b+1) _ _ (by omega) hc]
    split_ifs <;> omega
  constructor
  · change 0<(FramedShape.stem (r b) (σ b).wrap).edge (offset+a.val) (2*(offset+a.val+1))
    apply lt_of_lt_of_eq (show 0<(FramedShape.stem (r b+1) (σ b)).edge
      (offset+a.val) (2*(offset+a.val+1)) by rw [hleft];omega)
    exact (congrArg (fun T : FramedShape=>T.edge (offset+a.val) (2*(offset+a.val+1))) hs).symm
  · change 0<(FramedShape.stem (r b) (σ b).wrap).edge (offset+(a.val+1)) (2*(offset+a.val+1))
    apply lt_of_lt_of_eq (show 0<(FramedShape.stem (r b+1) (σ b)).edge
      (offset+(a.val+1)) (2*(offset+a.val+1)) by rw [hright];omega)
    exact (congrArg (fun T : FramedShape=>T.edge (offset+(a.val+1)) (2*(offset+a.val+1))) hs).symm

variable {K d m : ℕ}

/-- A complete normal run has canonical injective actual receiver rows.
Both the row images and their adjacency are derived from the same genuine
Wick matching and the observable full numerical fibers. -/
theorem exists_normal_literal_stem_run_receivers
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
    ∃F : Fin (n+1)→ StemReceiverRow r l,
      (∀a,stemReceiverPhysical σ r l (F a)=normalFiberPartner (rowLabel (stemFamily σ r) l S A)
        (Sum.inl ⟨b,literalStemRunRow σ r b offset n hbudget a⟩)) ∧
      Function.Injective F ∧
      (∀a,∀u : SourceRowSlots (stemFamily σ r b) (literalStemRunRow σ r b offset n hbudget a),
        factorRow (stemFamily σ r) l (W.val.val (sourceSlot (stemFamily σ r) k l b
          (literalStemRunRow σ r b offset n hbudget a) u)).1=stemReceiverPhysical σ r l (F a)) ∧
      (∀a : Fin n,StemReceiverAdjacent r l (F a.castSucc) (F a.succ)) := by
  classical
  let row : Fin (n+1)→ PhysicalRow (stemFamily σ r) l:=
    fun a=>Sum.inl ⟨b,literalStemRunRow σ r b offset n hbudget a⟩
  let partner : Fin (n+1)→ PhysicalRow (stemFamily σ r) l:=
    fun a=>normalFiberPartner (rowLabel (stemFamily σ r) l S A) (row a)
  have hspec (a : Fin (n+1)) :
      rowLabel (stemFamily σ r) l S A (partner a)=rowLabel (stemFamily σ r) l S A (row a) ∧
      partner a≠row a ∧ ∀x,rowLabel (stemFamily σ r) l S A x=
        rowLabel (stemFamily σ r) l S A (row a)→ x=row a ∨ x=partner a:=
    normalFiberPartner_spec (rowLabel (stemFamily σ r) l S A) (row a) (hrows a)
  have hselect (a : Fin (n+1)) : ∃y : StemReceiverRow r l,stemReceiverPhysical σ r l y=partner a := by
    apply unprotected_row_eq_stemReceiver σ r l S A hanchor (partner a)
    rw [(hspec a).1]
    exact hprotect a
  choose F hF using hselect
  have hpairs (a : Fin (n+1)) : TwoPhysicalRowFiber (stemFamily σ r) l S A
      (row a) (stemReceiverPhysical σ r l (F a)) := by
    rw [hF a]
    exact ⟨(hspec a).1.symm,Ne.symm (hspec a).2.1,(hspec a).2.2⟩
  refine ⟨F,hF,?_,?_,?_⟩
  · intro a a' he
    have hh : partner a=partner a':=(hF a).symm.trans ((congrArg (stemReceiverPhysical σ r l) he).trans (hF a'))
    have hr : row a=row a':=normalFiberPartner_injective (rowLabel (stemFamily σ r) l S A) hh
    have hrr:=Sum.inl.inj hr
    have hv:=congrArg (fun x : SourceRows (stemFamily σ r)=>x.2.val) hrr
    change offset+a.val=offset+a'.val at hv
    apply Fin.ext
    omega
  · intro a u
    exact source_row_mate_of_twoPhysicalFiber (stemFamily σ r) k l S C A D i j hanchor W
      ⟨b,literalStemRunRow σ r b offset n hbudget a⟩ _ (hpairs a) u
  · intro a
    let c:=literalStemRunSharedCircle σ r b offset n hbudget a
    have hinc:=literalStemRun_shared_incidence σ r b offset n hbudget a
    have hc : Nat.card {t : PhysicalCircle (stemFamily σ r) l // circleLabel (stemFamily σ r) l C D i j t=
        circleLabel (stemFamily σ r) l C D i j (sourcePhysicalCircle (stemFamily σ r) l ⟨b,c⟩)}=2:=
      hcircles c ⟨a.castSucc,hinc.1⟩
    let t:=normalFiberPartner (circleLabel (stemFamily σ r) l C D i j)
      (sourcePhysicalCircle (stemFamily σ r) l ⟨b,c⟩)
    have ht:=normalFiberPartner_spec (circleLabel (stemFamily σ r) l C D i j)
      (sourcePhysicalCircle (stemFamily σ r) l ⟨b,c⟩) hc
    have hne : literalStemRunRow σ r b offset n hbudget a.castSucc≠
        literalStemRunRow σ r b offset n hbudget a.succ := by
      intro he
      have hh:=congrArg Fin.val he
      change offset+a.val=offset+(a.val+1) at hh
      omega
    exact normal_source_neighbors_receiver_adjacent σ r k l S C A D i j hanchor htrace W b
      _ _ hne c hinc.1 hinc.2 (F a.castSucc) (F a.succ) (hpairs a.castSucc) (hpairs a.succ) t
      ⟨ht.1.symm,Ne.symm ht.2.1,ht.2.2⟩

end EllipsoidFitting.Graph.VerticalRootPairGramWick
