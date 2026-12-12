import graph.vertical.root.pair.polynomial_trace_moment
import graph.vertical.root.pair.backbone.slot_chart

/-! A fixed retained-source alphabet for all introduced stem lengths.
The two walk kinds are the original Gram path and the internal backbone
path. Four genuine backbone hooks keep their endpoints separate. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite VerticalRepeatedRowSplit
variable {B : Type}

/-- Only the original source and ten fixed factor colors per copy. Empty
old-source colors are harmless and independent of all auxiliary lengths. -/
abbrev RetainedFactor (σ : B→ FramedShape) :=
  Σb : B,(Fin (σ b).squares×Fin ((σ b).interior+2))⊕(Fin 6⊕Fin 4)

def retainedDegree (σ : B→ FramedShape) (κ : B→ Fin 3) : RetainedFactor σ→ℕ
  | ⟨b,.inl (q,c)⟩=>(σ b).edge q c
  | ⟨b,.inr (.inl u)⟩=>VerticalRootPairWick.extraDegree (κ b) u
  | ⟨_,.inr (.inr _)⟩=>1

def walkLength (r l : B→ℕ) : B⊕B→ℕ:=Sum.elim l r

def retainedAttachment (σ : B→ FramedShape) :
    RetainedFactor σ→ MultiWalkSource.Attachment (SourceRows σ) (B⊕B)
  | ⟨b,.inl (q,_)⟩=>.inl ⟨b,q⟩
  | ⟨b,.inr (.inl u)⟩=>.inr (.inl b,if u.val<2 then 0 else 1)
  | ⟨b,.inr (.inr u)⟩=>.inr (.inr b,if u.val<2 then 0 else 1)

abbrev Factor (σ : B→ FramedShape) (r l : B→ℕ) :=
  MultiWalkSource.Factor (RetainedFactor σ) (B⊕B) (walkLength r l)
abbrev Slots (σ : B→ FramedShape) (r : B→ℕ) (κ : B→ Fin 3) (l : B→ℕ) :=
  GlobalSlots (MultiWalkSource.degree (retainedDegree σ κ) (walkLength r l))
abbrev Row (σ : B→ FramedShape) (r l : B→ℕ) :=
  MultiWalkSource.Row (SourceRows σ) (B⊕B) (walkLength r l)

/-- The anchored root remains the LAST original Gram-walk vertex.
The backbone walk has r internal edges and r+1 distinct actual rows. -/
def rowEquiv (σ : B→ FramedShape) (r l : B→ℕ) :
    Row σ r l≃PhysicalRow (stemFamily σ r) l where
  toFun
    | .inl ⟨b,q⟩=>.inl ⟨b,stemOriginalSourceRow (σ b) (r b) q⟩
    | .inr ⟨.inl b,a⟩=>.inr ⟨b,a⟩
    | .inr ⟨.inr b,a⟩=>.inl ⟨b,stemBackboneRow (σ b) (r b) a⟩
  invFun
    | .inl ⟨b,q⟩=>
      match (stemRowSplitEquiv (σ b) (r b)).symm q with
      | .inl a=>.inr ⟨.inr b,a⟩
      | .inr a=>.inl ⟨b,a⟩
    | .inr ⟨b,a⟩=>.inr ⟨.inl b,a⟩
  left_inv x:=by
    cases x with
    | inl x=>
      rcases x with ⟨b,q⟩
      change ((match (stemRowSplitEquiv (σ b) (r b)).symm
        ((stemRowSplitEquiv (σ b) (r b)) (.inr q)) with
        | .inl a=>.inr ⟨.inr b,a⟩
        | .inr a=>.inl ⟨b,a⟩) : Row σ r l)=.inl ⟨b,q⟩
      rw [Equiv.symm_apply_apply]
    | inr x=>
      rcases x with ⟨tag,a⟩
      cases tag with
      | inl b=>rfl
      | inr b=>
        change ((match (stemRowSplitEquiv (σ b) (r b)).symm
          ((stemRowSplitEquiv (σ b) (r b)) (.inl a)) with
          | .inl a=>.inr ⟨.inr b,a⟩
          | .inr a=>.inl ⟨b,a⟩) : Row σ r l)=.inr ⟨.inr b,a⟩
        rw [Equiv.symm_apply_apply]
  right_inv x:=by
    cases x with
    | inl x=>
      rcases x with ⟨b,q⟩
      cases he : (stemRowSplitEquiv (σ b) (r b)).symm q with
      | inl a=>
        have h:=(stemRowSplitEquiv (σ b) (r b)).apply_symm_apply q
        rw [he] at h
        simp only [he]
        change (Sum.inl (⟨b,stemBackboneRow (σ b) (r b) a⟩ : SourceRows (stemFamily σ r)) :
          PhysicalRow (stemFamily σ r) l)=.inl ⟨b,q⟩
        exact congrArg (fun t=>(Sum.inl (⟨b,t⟩ : SourceRows (stemFamily σ r)) :
          PhysicalRow (stemFamily σ r) l)) h
      | inr a=>
        have h:=(stemRowSplitEquiv (σ b) (r b)).apply_symm_apply q
        rw [he] at h
        simp only [he]
        change (Sum.inl (⟨b,stemOriginalSourceRow (σ b) (r b) a⟩ : SourceRows (stemFamily σ r)) :
          PhysicalRow (stemFamily σ r) l)=.inl ⟨b,q⟩
        exact congrArg (fun t=>(Sum.inl (⟨b,t⟩ : SourceRows (stemFamily σ r)) :
          PhysicalRow (stemFamily σ r) l)) h
    | inr x=>rcases x with ⟨b,a⟩;rfl

@[simp] theorem rowEquiv_old (σ : B→ FramedShape) (r l : B→ℕ)
    (b : B) (q : Fin (σ b).squares) :
    rowEquiv σ r l (.inl ⟨b,q⟩)=.inl ⟨b,stemOriginalSourceRow (σ b) (r b) q⟩:=rfl
@[simp] theorem rowEquiv_gram (σ : B→ FramedShape) (r l : B→ℕ)
    (b : B) (q : Fin (l b+1)) :
    rowEquiv σ r l (.inr ⟨.inl b,q⟩)=.inr ⟨b,q⟩:=rfl
@[simp] theorem rowEquiv_backbone (σ : B→ FramedShape) (r l : B→ℕ)
    (b : B) (q : Fin (r b+1)) :
    rowEquiv σ r l (.inr ⟨.inr b,q⟩)=.inl ⟨b,stemBackboneRow (σ b) (r b) q⟩:=rfl

end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
