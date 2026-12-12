import graph.vertical.root.pair.gram.normal_row_equiv
import graph.vertical.root.pair.gram.root_survival
import graph.linear_interval_one_gap

/-! # Actual normal adjacency continues along a source backbone

Two different introduced stem rows meeting the same actual circle are
consecutive literal depths. Applying this to the genuine Wick images of
two neighboring normal source rows gives the source-side counterpart of
the checked Gram-neighbor continuation, without a supplied run map.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite VerticalRepeatedRowSplit RootedStemPayload

variable {B : Type*} {d m : ℕ}

theorem stem_wrap_eq_succ (σ : FramedShape) (r : ℕ) :
    FramedShape.stem r σ.wrap=FramedShape.stem (r+1) σ := by
  induction r with
  | zero=>rfl
  | succ r ih=>simp only [FramedShape.stem,ih]

private def sourceCircleCode (τ : B→ FramedShape) (l : B→ℕ) : PhysicalCircle τ l→ℕ:=
  Sum.elim (fun x=>x.2.val) (fun _=>0)

/-- The true original source indices constrain the two receiver depths. -/
theorem backbone_slots_shared_circle_adjacent (σ : B→ FramedShape) (r : B→ℕ)
    (k : B→ Fin 3) (l : B→ℕ) (b : B) (a a' : Fin (r b+1)) (hne : a≠a')
    (z : PhysicalRowSlots (stemFamily σ r) k l (Sum.inl ⟨b,stemBackboneRow (σ b) (r b) a⟩))
    (z' : PhysicalRowSlots (stemFamily σ r) k l (Sum.inl ⟨b,stemBackboneRow (σ b) (r b) a'⟩))
    (hc : factorCircle (stemFamily σ r) l z.val.1=factorCircle (stemFamily σ r) l z'.val.1) :
    a.val+1=a'.val ∨ a'.val+1=a.val := by
  obtain ⟨u,hu⟩:=sourceSlot_covers (stemFamily σ r) k l b (stemBackboneRow (σ b) (r b) a) z
  obtain ⟨v,hv⟩:=sourceSlot_covers (stemFamily σ r) k l b (stemBackboneRow (σ b) (r b) a') z'
  rw [←hu,←hv] at hc
  have hcol:=congrArg (sourceCircleCode (stemFamily σ r) l) hc
  change u.1.val+1+1=v.1.val+1+1 at hcol
  have hcv : u.1.val=v.1.val:=by omega
  have hshape:=stem_wrap_eq_succ (σ b) (r b)
  have hcu : u.1.val<(FramedShape.stem (r b+1) (σ b)).interior+2:=by
    rw [←hshape]
    exact u.1.isLt
  have hcv' : v.1.val<(FramedShape.stem (r b+1) (σ b)).interior+2:=by
    rw [←hshape]
    exact v.1.isLt
  have hfu:=stem_backbone_edge_eq (σ b) (r b+1) a.val u.1.val a.isLt hcu
  have hfv:=stem_backbone_edge_eq (σ b) (r b+1) a'.val v.1.val a'.isLt hcv'
  have hpu : 0<(FramedShape.stem (r b) (σ b).wrap).edge a.val u.1.val:=by
    have hh:=u.2.isLt
    change u.2.val<(FramedShape.stem (r b) (σ b).wrap).edge a.val u.1.val at hh
    omega
  have hpv : 0<(FramedShape.stem (r b) (σ b).wrap).edge a'.val v.1.val:=by
    have hh:=v.2.isLt
    change v.2.val<(FramedShape.stem (r b) (σ b).wrap).edge a'.val v.1.val at hh
    omega
  have hpu' : 0<(FramedShape.stem (r b+1) (σ b)).edge a.val u.1.val:=
    lt_of_lt_of_eq hpu (congrArg (fun T : FramedShape=>T.edge a.val u.1.val) hshape)
  have hpv' : 0<(FramedShape.stem (r b+1) (σ b)).edge a'.val v.1.val:=
    lt_of_lt_of_eq hpv (congrArg (fun T : FramedShape=>T.edge a'.val v.1.val) hshape)
  rw [hfu] at hpu'
  rw [hfv] at hpv'
  have hbu : 2*a.val≤ u.1.val ∧ u.1.val<2*a.val+4 := by
    by_contra h
    simp only [h,ite_false] at hpu'
    omega
  have hbv : 2*a'.val≤ v.1.val ∧ v.1.val<2*a'.val+4 := by
    by_contra h
    simp only [h,ite_false] at hpv'
    omega
  have han : a.val≠a'.val:=fun h=>hne (Fin.ext h)
  omega

/-- Genuine paired source columns force neighboring target backbone depths. -/
theorem normal_source_neighbors_backbone_adjacent [Fintype B]
    (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((stemFamily σ r b).squares+1)↪Fin m)
    (C : ∀b,Fin ((stemFamily σ r b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (W : GlobalNumericPairing (productDegree (stemFamily σ r) k l)
      (productCoordinate (stemFamily σ r) l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : B) (q q' : Fin (stemFamily σ r b).squares) (hqq : q≠q')
    (c : Fin ((stemFamily σ r b).interior+2))
    (hc : 0<(stemFamily σ r b).edge q c) (hc' : 0<(stemFamily σ r b).edge q' c)
    (b' : B) (a a' : Fin (r b'+1))
    (hr : TwoPhysicalRowFiber (stemFamily σ r) l S A (Sum.inl ⟨b,q⟩)
      (Sum.inl ⟨b',stemBackboneRow (σ b') (r b') a⟩))
    (hr' : TwoPhysicalRowFiber (stemFamily σ r) l S A (Sum.inl ⟨b,q'⟩)
      (Sum.inl ⟨b',stemBackboneRow (σ b') (r b') a'⟩))
    (t : PhysicalCircle (stemFamily σ r) l)
    (ht : TwoPhysicalCircleFiber (stemFamily σ r) l C D i j
      (sourcePhysicalCircle (stemFamily σ r) l ⟨b,c⟩) t) :
    a.val+1=a'.val ∨ a'.val+1=a.val := by
  let x : SourceRowSlots (stemFamily σ r b) q:=⟨c,⟨0,hc⟩⟩
  let y : SourceRowSlots (stemFamily σ r b) q':=⟨c,⟨0,hc'⟩⟩
  have hx:=source_row_mate_of_twoPhysicalFiber (stemFamily σ r) k l S C A D i j hanchor W ⟨b,q⟩ _ hr x
  have hy:=source_row_mate_of_twoPhysicalFiber (stemFamily σ r) k l S C A D i j hanchor W ⟨b,q'⟩ _ hr' y
  have hcx:=source_circle_mate_of_twoPhysicalFiber (stemFamily σ r) k l S C A D i j W b q x t ht
  have hcy:=source_circle_mate_of_twoPhysicalFiber (stemFamily σ r) k l S C A D i j W b q' y t ht
  have hne : a≠a' := by
    intro he
    subst a'
    have hs:=hr.sameLabel.trans hr'.sameLabel.symm
    change (S b) q.succ=(S b) q'.succ at hs
    have hh:=congrArg Fin.val ((S b).injective hs)
    change q.val+1=q'.val+1 at hh
    exact hqq (Fin.ext (by omega))
  exact backbone_slots_shared_circle_adjacent σ r k l b' a a' hne
    ⟨W.val.val (sourceSlot (stemFamily σ r) k l b q x),hx⟩
    ⟨W.val.val (sourceSlot (stemFamily σ r) k l b q' y),hy⟩ (hcx.trans hcy.symm)

end EllipsoidFitting.Graph.VerticalRootPairGramWick
