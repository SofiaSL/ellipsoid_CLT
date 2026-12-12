import graph.vertical.root.pair.gram.normal_components
import graph.vertical.root.pair.gram.row_deficit
import graph.vertical.stem.row_depth_split

/-! # True receiver rows after class-invariant original-source cuts

Protected samples are marked roots and original horizontal-source rows in
every copy. A surviving normal source row can receive mates only in an
actual introduced backbone row or a true free Gram position. No partner
depth, component shape, or rooted isomorphism is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite VerticalRepeatedRowSplit

variable {B : Type*} [Fintype B] {d m : ℕ}

abbrev stemFamily (σ : B→ FramedShape) (r : B→ℕ) : B→ FramedShape:=
  fun b=>FramedShape.stem (r b) (σ b).wrap

abbrev StemReceiverRow (r l : B→ℕ):=(Σb : B,Fin (r b+1)) ⊕ FreeRows l

def stemReceiverPhysical (σ : B→ FramedShape) (r l : B→ℕ) :
    StemReceiverRow r l→ PhysicalRow (stemFamily σ r) l:=
  Sum.elim (fun x=>Sum.inl ⟨x.1,stemBackboneRow (σ x.1) (r x.1) x.2⟩)
    (fun x=>Sum.inr ⟨x.1,x.2.castSucc⟩)

noncomputable def protectedSourceSampleLabels (σ : B→ FramedShape) (r : B→ℕ)
    (S : ∀b,Fin ((stemFamily σ r b).squares+1)↪Fin m) : Finset (Fin m):=
  (Finset.univ.image (fun b=>(S b) 0)) ∪
    (Finset.univ.image (fun x : Σb : B,Fin (σ b).squares=>
      (S x.1) (stemOriginalSourceRow (σ x.1) (r x.1) x.2).succ))

theorem root_mem_protectedSourceSampleLabels (σ : B→ FramedShape) (r : B→ℕ)
    (S : ∀b,Fin ((stemFamily σ r b).squares+1)↪Fin m) (b : B) :
    (S b) 0∈protectedSourceSampleLabels σ r S := by
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩

theorem original_mem_protectedSourceSampleLabels (σ : B→ FramedShape) (r : B→ℕ)
    (S : ∀b,Fin ((stemFamily σ r b).squares+1)↪Fin m) (b : B) (q : Fin (σ b).squares) :
    (S b) (stemOriginalSourceRow (σ b) (r b) q).succ∈protectedSourceSampleLabels σ r S := by
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨⟨b,q⟩,Finset.mem_univ _,rfl⟩

/-- Excluding numerical classes protects their representatives in ALL copies. -/
theorem unprotected_row_eq_stemReceiver (σ : B→ FramedShape) (r l : B→ℕ)
    (S : ∀b,Fin ((stemFamily σ r b).squares+1)↪Fin m)
    (A : ∀b,Fin (l b+1)→ Fin m) (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (x : PhysicalRow (stemFamily σ r) l)
    (hx : rowLabel (stemFamily σ r) l S A x∉protectedSourceSampleLabels σ r S) :
    ∃y : StemReceiverRow r l,stemReceiverPhysical σ r l y=x := by
  cases x with
  | inl x=>
    rcases x with ⟨b,q⟩
    cases he : (stemRowSplitEquiv (σ b) (r b)).symm q with
    | inl a=>
      have hq:=congrArg (stemRowSplitEquiv (σ b) (r b)) he
      rw [Equiv.apply_symm_apply] at hq
      change q=stemBackboneRow (σ b) (r b) a at hq
      refine ⟨Sum.inl ⟨b,a⟩,?_⟩
      change (Sum.inl (⟨b,stemBackboneRow (σ b) (r b) a⟩ : SourceRows (stemFamily σ r)) :
        PhysicalRow (stemFamily σ r) l)=Sum.inl ⟨b,q⟩
      rw [←hq]
    | inr a=>
      have hq:=congrArg (stemRowSplitEquiv (σ b) (r b)) he
      rw [Equiv.apply_symm_apply] at hq
      change q=stemOriginalSourceRow (σ b) (r b) a at hq
      apply False.elim
      apply hx
      change (S b) q.succ∈protectedSourceSampleLabels σ r S
      rw [hq]
      exact original_mem_protectedSourceSampleLabels σ r S b a
  | inr x=>
    rcases x with ⟨b,q⟩
    induction q using Fin.lastCases with
    | last=>
      apply False.elim
      apply hx
      change A b (Fin.last (l b))∈protectedSourceSampleLabels σ r S
      rw [hanchor]
      exact root_mem_protectedSourceSampleLabels σ r S b
    | cast q=>exact ⟨Sum.inr ⟨b,q⟩,rfl⟩

/-- A whole source row has one true receiver, without independent slot addresses. -/
theorem exists_normal_stem_row_receiver (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((stemFamily σ r b).squares+1)↪Fin m)
    (C : ∀b,Fin ((stemFamily σ r b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (W : GlobalNumericPairing (productDegree (stemFamily σ r) k l)
      (productCoordinate (stemFamily σ r) l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (b : B) (q : Fin (stemFamily σ r b).squares)
    (hq : Nat.card {x : PhysicalRow (stemFamily σ r) l //
      rowLabel (stemFamily σ r) l S A x=(S b) q.succ}=2)
    (hprotect : (S b) q.succ∉protectedSourceSampleLabels σ r S) :
    ∃y : StemReceiverRow r l,∀u : SourceRowSlots (stemFamily σ r b) q,
      factorRow (stemFamily σ r) l (W.val.val (sourceSlot (stemFamily σ r) k l b q u)).1=
        stemReceiverPhysical σ r l y := by
  let z:=normalFiberPartner (rowLabel (stemFamily σ r) l S A) (Sum.inl ⟨b,q⟩)
  have hz:=normalFiberPartner_spec (rowLabel (stemFamily σ r) l S A) (Sum.inl ⟨b,q⟩) hq
  have hzp : rowLabel (stemFamily σ r) l S A z∉protectedSourceSampleLabels σ r S := by
    rw [hz.1]
    exact hprotect
  obtain ⟨y,hy⟩:=unprotected_row_eq_stemReceiver σ r l S A hanchor z hzp
  refine ⟨y,?_⟩
  intro u
  rw [hy]
  exact source_row_mate_of_twoPhysicalFiber (stemFamily σ r) k l S C A D i j hanchor W ⟨b,q⟩ z
    ⟨hz.1.symm,Ne.symm hz.2.1,hz.2.2⟩ u

end EllipsoidFitting.Graph.VerticalRootPairGramWick
