import graph.vertical.root.pair.generated.normal_root_partner

/-! # Normal source transport cannot cross the anchored-root separator

The source/Gram physical incidence types meet only at an actual anchored
root. If the original source mates avoid those roots, the SAME original
mate transports the source-versus-walk type across every retained source
incidence. Proper-source connectedness and an actual H₂ source mate force
all old-source receiver rows to remain old-source rows.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer InitialRootedWick
variable {B : Type} [Fintype B]

def physicalRowIsOld (τ : B→ FramedShape) (l : B→ℕ) : PhysicalRow τ l→ Bool
  | Sum.inl _=>true
  | Sum.inr _=>false

omit [Fintype B] in
def physicalCircleIsSource (τ : B→ FramedShape) (l : B→ℕ) : PhysicalCircle τ l→ Bool
  | Sum.inl _=>true
  | Sum.inr _=>false

 omit [Fintype B] in
 theorem factor_receiver_type_of_not_root (τ : B→ FramedShape) (l : B→ℕ)
    (f : ProductFactor τ l)
    (hn : ∀g,factorRow τ l f≠Sum.inr ⟨g,Fin.last (l g)⟩) :
    physicalRowIsOld τ l (factorRow τ l f)=physicalCircleIsSource τ l (factorCircle τ l f) := by
  rcases f with ⟨g,f⟩
  cases f with
  | inr x=>rfl
  | inl f=>
    cases f with
    | inl x=>rfl
    | inr v=>
      fin_cases v
      · rfl
      · rfl
      all_goals exact False.elim (hn g rfl)

section Numeric
variable {d m : ℕ}
  (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
  (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
  (b : B) (hshape : ProperHorizontalShape (τ b))
  (hR : ∀q : Fin (τ b).squares,Nat.card {r : PhysicalRow τ l //
    rowLabel τ l S A r=rowLabel τ l S A (Sum.inl ⟨b,q⟩)}=2)
  (hC : ∀c : Fin ((τ b).interior+2),Nat.card {t : PhysicalCircle τ l //
    circleLabel τ l C D i j t=circleLabel τ l C D i j (sourcePhysicalCircle τ l ⟨b,c⟩)}=2)
  (hnoRoot : ∀(q : Fin (τ b).squares)(u : SourceRowSlots (τ b) q)(g : B),
    factorRow τ l (W.val.val (sourceSlot τ k l b q u)).1≠Sum.inr ⟨g,Fin.last (l g)⟩)
include hanchor hshape hR hC hnoRoot

 theorem normal_source_receiver_rows_old :
    ∀(q : Fin (τ b).squares)(u : SourceRowSlots (τ b) q),
      ∃g : B,∃a : Fin (τ g).squares,
        factorRow τ l (W.val.val (sourceSlot τ k l b q u)).1=Sum.inl ⟨g,a⟩ := by
  let R (q : Fin (τ b).squares):=normalFiberPartner (rowLabel τ l S A) (Sum.inl ⟨b,q⟩)
  let T (c : Fin ((τ b).interior+2)):=normalFiberPartner (circleLabel τ l C D i j)
    (sourcePhysicalCircle τ l ⟨b,c⟩)
  have hr (q : Fin (τ b).squares) : TwoPhysicalRowFiber τ l S A (Sum.inl ⟨b,q⟩) (R q):=by
    have h:=normalFiberPartner_spec (rowLabel τ l S A) (Sum.inl ⟨b,q⟩) (hR q)
    exact ⟨h.1.symm,Ne.symm h.2.1,h.2.2⟩
  have ht (c : Fin ((τ b).interior+2)):=normalFiberPartner_spec (circleLabel τ l C D i j)
    (sourcePhysicalCircle τ l ⟨b,c⟩) (hC c)
  have hrow (q : Fin (τ b).squares) (u : SourceRowSlots (τ b) q) :
      factorRow τ l (W.val.val (sourceSlot τ k l b q u)).1=R q:=
    source_row_mate_of_twoPhysicalFiber τ k l S C A D i j hanchor W ⟨b,q⟩ (R q) (hr q) u
  have hcircle (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2)) (u : Fin ((τ b).edge q c)) :
      factorCircle τ l (W.val.val (sourceSlot τ k l b q ⟨c,u⟩)).1=T c:=by
    have hc : factorCircle τ l (sourceSlot τ k l b q ⟨c,u⟩).1=sourcePhysicalCircle τ l ⟨b,c⟩:=rfl
    have hn : circleLabel τ l C D i j (factorCircle τ l (W.val.val (sourceSlot τ k l b q ⟨c,u⟩)).1)=
        circleLabel τ l C D i j (sourcePhysicalCircle τ l ⟨b,c⟩):=by
      have h:=pretraceCircleSetoid_le_numeric τ k l S C A D i j W
        (pretraceCircleSetoid_mate τ k l W.val (sourceSlot τ k l b q ⟨c,u⟩))
      rw [hc] at h
      exact h
    rcases (ht c).2.2 _ hn with h|h
    · exact False.elim (protected_source_slot_mate_circle_ne τ k l S C A D i j W
        (sourceSlot τ k l b q ⟨c,u⟩) b c.succ.succ hc h)
    · exact h
  let F : (τ b).toShape.Vertex→ Bool:=Sum.elim
    (fun q=>physicalRowIsOld τ l (R q)) (fun c=>physicalCircleIsSource τ l (T c))
  have hinc (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2)) (hc : 0<(τ b).edge q c) :
      F (Sum.inl q)=F (Sum.inr c):=by
    let z:=sourceSlot τ k l b q ⟨c,⟨0,hc⟩⟩
    have h:=factor_receiver_type_of_not_root τ l (W.val.val z).1 (hnoRoot q ⟨c,⟨0,hc⟩⟩)
    rw [hrow q ⟨c,⟨0,hc⟩⟩,hcircle q c ⟨0,hc⟩] at h
    exact h
  have hstep (x y : (τ b).toShape.Vertex) (hxy : (τ b).toShape.Adjacent x y) : F x=F y:=by
    cases x with
    | inl q=>
      cases y with
      | inl r=>exact hxy.elim
      | inr c=>exact hinc q c (Nat.pos_of_ne_zero hxy)
    | inr c=>
      cases y with
      | inr e=>exact hxy.elim
      | inl q=>exact (hinc q c (Nat.pos_of_ne_zero hxy)).symm
  have hreach (x : (τ b).toShape.Vertex)
      (hp : Relation.ReflTransGen (τ b).toShape.Adjacent (Sum.inr (τ b).toShape.left) x) :
      F (Sum.inr (τ b).toShape.left)=F x:=by
    induction hp with
    | refl=>rfl
    | tail _ h ih=>exact ih.trans (hstep _ _ h)
  obtain ⟨q₀,c₀,h₂,g,a,e,hgb,hm⟩:=normal_proper_source_has_other_source_mate
    τ k l S C A D i j hanchor W b hshape hR hC
  have hinit : F (Sum.inl q₀)=true:=by
    have h:=hrow q₀ ⟨c₀,⟨0,by omega⟩⟩
    rw [hm] at h
    exact congrArg (physicalRowIsOld τ l) h.symm
  intro q u
  have hf : F (Sum.inl q)=true:=
    (hreach _ (horizontal_source_connected hshape (Sum.inl q))).symm.trans
      ((hreach _ (horizontal_source_connected hshape (Sum.inl q₀))).trans hinit)
  have hh : physicalRowIsOld τ l (factorRow τ l (W.val.val (sourceSlot τ k l b q u)).1)=true:=by
    rw [hrow]
    exact hf
  generalize hz : factorRow τ l (W.val.val (sourceSlot τ k l b q u)).1=z at hh ⊢
  cases z with
  | inl z=>exact ⟨z.1,z.2,rfl⟩
  | inr z=>cases hh
end Numeric
end EllipsoidFitting.Graph.VerticalRootPairGramWick
