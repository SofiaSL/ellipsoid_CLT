import graph.vertical.root.pair.free.loop_raw
import graph.vertical.root.pair.outer.transfer_matching
import Mathlib.GroupTheory.Perm.ViaEmbedding
import graph.vertical.root.pair.free.loop

/-!
# Boundary

This module collects the following parts, each in its own section:

- `boundary_squeeze_slots`: Literal factor chart for the initial free-row squeeze
- `boundary_squeeze_raw`: Actual initial free-row raw insertion
- `boundary_squeeze_identification`: Actual initial-singleton mates agree with the boundary squeeze chart
- `boundary_squeeze_erasure`: Genuine initial-singleton raw erasure and reconstruction
- `boundary_retained_factors`: Literal source and retained-factor transport for the boundary squeeze
- `boundary_rows`: Exact physical-row insertion at the initial sample
- `boundary_row_transport`: The boundary slot chart has its exact original row coordinates
-/

/-! ## `boundary_squeeze_slots` -/

section

/-! # Literal factor chart for the initial free-row squeeze

A newly inserted first edge exchanges its target H₁ pair with the literal
outer H₁ pair. The shorter outer factors therefore sit at the old target
sample; the four added factors sit at the new initial sample. Every
original source factor outside the outer pair is retained.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeBoundary

noncomputable def firstEdge (l : B→ℕ) (b : B) : Fin (FreeLoop.growLength l b b) :=
  ⟨0,by rw [FreeLoop.growLength_same];omega⟩

def outerFactor (τ : B→ FramedShape) (l : B→ℕ) (b : B) (s : Fin 2) : ProductFactor τ l :=
  ⟨b,Sum.inl (Sum.inr ⟨s.val,by have h:=s.isLt;omega⟩)⟩

noncomputable def targetFactor (τ : B→ FramedShape) (l : B→ℕ) (b : B) (u : Fin 2) :
    ProductFactor τ (FreeLoop.growLength l b) :=
  ⟨b,Sum.inr (firstEdge l b,⟨u.val+2,by have h:=u.isLt;omega⟩)⟩

noncomputable def fourFactorMap (τ : B→ FramedShape) (l : B→ℕ) (b : B) :
    Fin 2⊕Fin 2→ ProductFactor τ (FreeLoop.growLength l b)
  | Sum.inl s => outerFactor τ (FreeLoop.growLength l b) b s
  | Sum.inr u => targetFactor τ l b u

 theorem fourFactorMap_injective (τ : B→ FramedShape) (l : B→ℕ) (b : B) :
    Function.Injective (fourFactorMap τ l b) := by
  intro x y h
  cases x with
  | inl s =>
    cases y with
    | inl t =>
      have hh:=eq_of_heq (Sigma.mk.inj_iff.mp h).2
      have hv:=congrArg Fin.val (Sum.inr.inj (Sum.inl.inj hh))
      exact congrArg Sum.inl (Fin.ext hv)
    | inr u => cases h
  | inr u =>
    cases y with
    | inl s => cases h
    | inr v =>
      have hh:=eq_of_heq (Sigma.mk.inj_iff.mp h).2
      have hv:=congrArg (fun x : GramTraceFactor (FreeLoop.growLength l b b) => x.2.val)
        (Sum.inr.inj hh)
      change u.val+2=v.val+2 at hv
      exact congrArg Sum.inr (Fin.ext (by omega))

noncomputable def fourFactorEmbedding (τ : B→ FramedShape) (l : B→ℕ) (b : B) :
    Fin 2⊕Fin 2 ↪ProductFactor τ (FreeLoop.growLength l b) :=
  ⟨fourFactorMap τ l b,fourFactorMap_injective τ l b⟩

 theorem fourFactorMap_degree (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
    (x : Fin 2⊕Fin 2) : productDegree τ k (FreeLoop.growLength l b) (fourFactorMap τ l b x)=1 := by
  cases x with
  | inl s => fin_cases s <;> rfl
  | inr u => rfl

def crossSwap (π : Equiv.Perm (Fin 2)) : Equiv.Perm (Fin 2⊕Fin 2) where
  toFun x:=match x with | Sum.inl s=>Sum.inr (π s) | Sum.inr u=>Sum.inl (π.symm u)
  invFun x:=match x with | Sum.inl s=>Sum.inr (π s) | Sum.inr u=>Sum.inl (π.symm u)
  left_inv x:=by cases x <;> simp
  right_inv x:=by cases x <;> simp

noncomputable def factorSwap (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) : Equiv.Perm (ProductFactor τ (FreeLoop.growLength l b)) :=
  (crossSwap π).viaEmbedding (fourFactorEmbedding τ l b)

 theorem factorSwap_outer (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) (s : Fin 2) :
    factorSwap τ l b π (outerFactor τ (FreeLoop.growLength l b) b s)=targetFactor τ l b (π s) :=
  Equiv.Perm.viaEmbedding_apply (crossSwap π) (fourFactorEmbedding τ l b) (Sum.inl s)

 theorem factorSwap_target (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    factorSwap τ l b π (targetFactor τ l b u)=outerFactor τ (FreeLoop.growLength l b) b (π.symm u) :=
  Equiv.Perm.viaEmbedding_apply (crossSwap π) (fourFactorEmbedding τ l b) (Sum.inr u)

 theorem factorSwap_fixed (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) (f : ProductFactor τ (FreeLoop.growLength l b))
    (hf : f∉Set.range (fourFactorEmbedding τ l b)) : factorSwap τ l b π f=f :=
  Equiv.Perm.viaEmbedding_apply_of_notMem (crossSwap π) (fourFactorEmbedding τ l b) f hf

 theorem factorSwap_degree (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) (f : ProductFactor τ (FreeLoop.growLength l b)) :
    productDegree τ k (FreeLoop.growLength l b) (factorSwap τ l b π f)=
      productDegree τ k (FreeLoop.growLength l b) f := by
  classical
  by_cases hf : f∈Set.range (fourFactorEmbedding τ l b)
  · obtain ⟨x,rfl⟩:=hf
    rw [show factorSwap τ l b π (fourFactorEmbedding τ l b x)=
      fourFactorEmbedding τ l b (crossSwap π x) from
        Equiv.Perm.viaEmbedding_apply (crossSwap π) (fourFactorEmbedding τ l b) x]
    exact (fourFactorMap_degree τ k l b (crossSwap π x)).trans (fourFactorMap_degree τ k l b x).symm
  · rw [factorSwap_fixed τ l b π f hf]

noncomputable def slotSwap (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) : Equiv.Perm (GlobalSlots (productDegree τ k (FreeLoop.growLength l b))) :=
  Equiv.sigmaCongr (factorSwap τ l b π) (fun f => finCongr (factorSwap_degree τ k l b π f).symm)

 theorem slotSwap_factor (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) (z : GlobalSlots (productDegree τ k (FreeLoop.growLength l b))) :
    (slotSwap τ k l b π z).1=factorSwap τ l b π z.1 := rfl

noncomputable def factorEquiv (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) : ProductFactor τ l⊕GramTraceFactor 1≃
      ProductFactor τ (FreeLoop.growLength l b) :=
  (FreeLoop.factorEquiv τ l b 0).trans (factorSwap τ l b π)

noncomputable def slotEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) : GlobalSlots (productDegree τ k l)⊕GramWickSlot 1≃
      GlobalSlots (productDegree τ k (FreeLoop.growLength l b)) :=
  (FreeLoop.slotEquiv τ k l b 0).trans (slotSwap τ k l b π)

 theorem slotEquiv_old_factor (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) (z : GlobalSlots (productDegree τ k l)) :
    (slotEquiv τ k l b π (Sum.inl z)).1=factorEquiv τ l b π (Sum.inl z.1) := rfl

 theorem slotEquiv_new_factor (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) (z : GramWickSlot 1) :
    (slotEquiv τ k l b π (Sum.inr z)).1=factorEquiv τ l b π (Sum.inr z.1) := rfl

end FreeBoundary
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `boundary_squeeze_raw` -/

section

/-! # Actual initial free-row raw insertion

The four newly introduced H₁ factors are the true outer/source-side pair.
The original shorter outer factors become the target-side pair. This is
a proper original raw pairing, without a terminal or kernel hypothesis.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeBoundary

noncomputable def insertedPerm (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) :
    Equiv.Perm (GlobalSlots (productDegree τ k (FreeLoop.growLength l b))) :=
  (slotEquiv τ k l b π).symm.trans
    ((Equiv.sumCongr P.val gramOneLoopRawPairing.val).trans (slotEquiv τ k l b π))

theorem insertedPerm_old (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
    (z : GlobalSlots (productDegree τ k l)) :
    insertedPerm τ k l b π P (slotEquiv τ k l b π (Sum.inl z)) =
      slotEquiv τ k l b π (Sum.inl (P.val z)) := by
  simp only [insertedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl]

theorem insertedPerm_new (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
    (z : GramWickSlot 1) :
    insertedPerm τ k l b π P (slotEquiv τ k l b π (Sum.inr z)) =
      slotEquiv τ k l b π (Sum.inr (gramOneLoopRawPairing.val z)) := by
  simp only [insertedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr]

/-- The full raw constructor retains the actual original factor colors. -/
noncomputable def rawInsert (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) :
    RawPairing τ k (FreeLoop.growLength l b) := by
  refine ⟨insertedPerm τ k l b π P,?_,?_⟩
  · intro z
    obtain ⟨x,rfl⟩:=(slotEquiv τ k l b π).surjective z
    cases x with
    | inl z => rw [insertedPerm_old,insertedPerm_old,P.property.1]
    | inr z => rw [insertedPerm_new,insertedPerm_new,gramOneLoopRawPairing.property.1]
  · intro z h
    obtain ⟨x,rfl⟩:=(slotEquiv τ k l b π).surjective z
    cases x with
    | inl z =>
      rw [insertedPerm_old] at h
      have he := (slotEquiv_old_factor τ k l b π (P.val z)).symm.trans
        (h.trans (slotEquiv_old_factor τ k l b π z))
      exact P.property.2 z (Sum.inl.inj ((factorEquiv τ l b π).injective he))
    | inr z =>
      rw [insertedPerm_new] at h
      have he := (slotEquiv_new_factor τ k l b π (gramOneLoopRawPairing.val z)).symm.trans
        (h.trans (slotEquiv_new_factor τ k l b π z))
      exact gramOneLoopRawPairing.property.2 z (Sum.inr.inj ((factorEquiv τ l b π).injective he))

theorem rawInsert_old (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
    (z : GlobalSlots (productDegree τ k l)) :
    (rawInsert τ k l b π P).val (slotEquiv τ k l b π (Sum.inl z)) =
      slotEquiv τ k l b π (Sum.inl (P.val z)) := insertedPerm_old τ k l b π P z

theorem rawInsert_new (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
    (z : GramWickSlot 1) :
    (rawInsert τ k l b π P).val (slotEquiv τ k l b π (Sum.inr z)) =
      slotEquiv τ k l b π (Sum.inr (gramOneLoopRawPairing.val z)) := insertedPerm_new τ k l b π P z

theorem rawInsert_injective (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (π : Equiv.Perm (Fin 2)) : Function.Injective (rawInsert τ k l b π) := by
  intro P Q h
  apply Wick.Pairing.ext
  intro z
  have hm:=congrArg (fun R : RawPairing τ k (FreeLoop.growLength l b) =>
    R.val (slotEquiv τ k l b π (Sum.inl z))) h
  rw [rawInsert_old,rawInsert_old] at hm
  exact Sum.inl.inj ((slotEquiv τ k l b π).injective hm)

end FreeBoundary
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `boundary_squeeze_identification` -/

section

/-! # Actual initial-singleton mates agree with the boundary squeeze chart

The four removed slots are exactly the genuine outer and first-edge source
slots. Singleton generated-row support forces their common Fin2 orientation.
No generated-circle support hypothesis is imposed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeBoundary

private theorem slot_ext {τ : B→ FramedShape} {k : B→ Fin 3} {l : B→ℕ}
    (x y : GlobalSlots (productDegree τ k l)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨x,r⟩
  rcases y with ⟨y,s⟩
  change x=y at hf
  subst y
  have he : r=s:=Fin.ext hv
  subst s
  rfl

noncomputable def sourceFactor (τ : B→ FramedShape) (l : B→ℕ) (b : B) (u : Fin 2) :
    ProductFactor τ (FreeLoop.growLength l b) :=
  ⟨b,Sum.inr (firstEdge l b,⟨u.val,by have h:=u.isLt;omega⟩)⟩

 theorem sourceFactor_not_range (τ : B→ FramedShape) (l : B→ℕ) (b : B) (u : Fin 2) :
    sourceFactor τ l b u∉Set.range (fourFactorEmbedding τ l b) := by
  rintro ⟨x,hx⟩
  cases x with
  | inl s => cases hx
  | inr v =>
    have hh:=eq_of_heq (Sigma.mk.inj_iff.mp hx).2
    have hv:=congrArg (fun x : GramTraceFactor (FreeLoop.growLength l b b) => x.2.val)
      (Sum.inr.inj hh)
    change v.val+2=u.val at hv
    have hu:=u.isLt
    omega

 theorem factorEquiv_new_source (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    factorEquiv τ l b π (Sum.inr (0,⟨u.val,by have h:=u.isLt;omega⟩))=sourceFactor τ l b u := by
  change factorSwap τ l b π (FreeLoop.factorEquiv τ l b 0 (Sum.inr _))=_
  rw [FreeLoop.factorEquiv_new_literal]
  have he : FreeLoop.upperEdge l b 0 0=firstEdge l b := by apply Fin.ext;rfl
  rw [he]
  exact factorSwap_fixed τ l b π _ (sourceFactor_not_range τ l b u)

 theorem factorEquiv_new_target (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    factorEquiv τ l b π (Sum.inr (0,⟨u.val+2,by have h:=u.isLt;omega⟩))=
      outerFactor τ (FreeLoop.growLength l b) b (π.symm u) := by
  change factorSwap τ l b π (FreeLoop.factorEquiv τ l b 0 (Sum.inr _))=_
  rw [FreeLoop.factorEquiv_new_literal]
  have he : FreeLoop.upperEdge l b 0 0=firstEdge l b := by apply Fin.ext;rfl
  rw [he]
  exact factorSwap_target τ l b π u

 theorem slotEquiv_new_outgoing (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    slotEquiv τ k l b π (Sum.inr (gramOutgoingSlot (0 : Fin 1) u))=
      freeOutgoingSlot τ k (FreeLoop.growLength l b) b (firstEdge l b) u := by
  apply slot_ext
  · rw [slotEquiv_new_factor]
    fin_cases u <;> exact factorEquiv_new_source τ l b π _
  · rfl

 theorem slotEquiv_new_incoming (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    slotEquiv τ k l b π (Sum.inr (gramIncomingSlot (0 : Fin 1) u))=
      freeIncomingSlot τ k (FreeLoop.growLength l b) b (firstEdge l b) (π.symm u) := by
  apply slot_ext
  · rw [slotEquiv_new_factor]
    have hf:=factorEquiv_new_target τ l b π u
    convert hf using 1
    · fin_cases u <;> rfl
    · simp [freeIncomingSlot,freeRowSlot,freeRowFactor,firstEdge,outerFactor,(π.symm u).isLt]
  · rfl

section Actual
variable {d m : ℕ}
  (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
  (S : ∀c,Fin ((τ c).squares+1)↪Fin m) (C : ∀c,Fin ((τ c).interior+4)↪Fin d)
  (A : ∀c,Fin (FreeLoop.growLength l b c+1)→ Fin m)
  (D : ∀c,Fin (FreeLoop.growLength l b c)→ Fin d×Fin d) (i j : B→ Fin d)
  (W : GlobalNumericPairing (productDegree τ k (FreeLoop.growLength l b))
    (productCoordinate τ (FreeLoop.growLength l b) S C (walkOutput (FreeLoop.growLength l b) A) i j
      (fun c => pathLabels (A c) (D c))))
  (hs : ∀x : PhysicalRow τ (FreeLoop.growLength l b),
    (generatedRowSetoid τ k (FreeLoop.growLength l b) W.val).r x
      (Sum.inr ⟨b,(firstEdge l b).castSucc⟩)→ x=Sum.inr ⟨b,(firstEdge l b).castSucc⟩)
  (hD : (D b (firstEdge l b)).1≠(D b (firstEdge l b)).2)

noncomputable def actualOrientation : Equiv.Perm (Fin 2) :=
  (freeSingletonPortEquiv τ k (FreeLoop.growLength l b) S C A D i j W b (firstEdge l b) hs hD).symm

 theorem actual_boundary_new_mates (z : GramWickSlot 1) :
    W.val.val (slotEquiv τ k l b (actualOrientation τ k l b S C A D i j W hs hD) (Sum.inr z))=
      slotEquiv τ k l b (actualOrientation τ k l b S C A D i j W hs hD)
        (Sum.inr (gramOneLoopRawPairing.val z)) := by
  obtain ⟨⟨⟨e,s⟩,u⟩,rfl⟩:=(gramEndpointSlotEquiv 1).surjective z
  have he : e=0:=Subsingleton.elim _ _
  subst e
  fin_cases s
  · change W.val.val (slotEquiv _ _ _ _ _ (Sum.inr (gramOutgoingSlot 0 u)))=
      slotEquiv _ _ _ _ _ (Sum.inr (gramOneLoopRawPairing.val (gramOutgoingSlot 0 u)))
    rw [gramOneLoopRawPairing_outgoing,slotEquiv_new_outgoing,slotEquiv_new_incoming]
    exact freeSingletonPortMap_mate τ k (FreeLoop.growLength l b) S C A D i j W b (firstEdge l b) hs hD u
  · change W.val.val (slotEquiv _ _ _ _ _ (Sum.inr (gramIncomingSlot 0 u)))=
      slotEquiv _ _ _ _ _ (Sum.inr (gramOneLoopRawPairing.val (gramIncomingSlot 0 u)))
    rw [gramOneLoopRawPairing_incoming,slotEquiv_new_incoming,slotEquiv_new_outgoing]
    simpa only [actualOrientation,Equiv.symm_symm,Equiv.symm_apply_apply] using
      freeSingletonPortEquiv_reverse_mate τ k (FreeLoop.growLength l b) S C A D i j W b
        (firstEdge l b) hs hD
        (freeSingletonPortEquiv τ k (FreeLoop.growLength l b) S C A D i j W b (firstEdge l b) hs hD u)
end Actual
end FreeBoundary
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `boundary_squeeze_erasure` -/

section

/-! # Genuine initial-singleton raw erasure and reconstruction

The new four-slot mate rule is derived from the actual singleton generated
row. Restriction yields a proper shorter original colored matching and
reconstructs the entire input from it and its true Fin2 orientation.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeBoundary

section Restriction
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
  (Q : RawPairing τ k (FreeLoop.growLength l b)) (π : Equiv.Perm (Fin 2))
  (hnew : ∀ z : GramWickSlot 1, Q.val (slotEquiv τ k l b π (Sum.inr z)) =
    slotEquiv τ k l b π (Sum.inr (gramOneLoopRawPairing.val z)))

include hnew in
private theorem oldMate_exists (z : GlobalSlots (productDegree τ k l)) :
    ∃ y : GlobalSlots (productDegree τ k l),
      Q.val (slotEquiv τ k l b π (Sum.inl z)) = slotEquiv τ k l b π (Sum.inl y) := by
  obtain ⟨x,hx⟩ := (slotEquiv τ k l b π).surjective (Q.val (slotEquiv τ k l b π (Sum.inl z)))
  cases x with
  | inl y => exact ⟨y,hx.symm⟩
  | inr y =>
    have he : slotEquiv τ k l b π (Sum.inr (gramOneLoopRawPairing.val y)) =
        slotEquiv τ k l b π (Sum.inl z) :=
      (hnew y).symm.trans ((congrArg Q.val hx).trans (Q.property.1 _))
    have hf := (slotEquiv τ k l b π).injective he
    cases hf

private noncomputable def oldMate (z : GlobalSlots (productDegree τ k l)) :
    GlobalSlots (productDegree τ k l) :=
  Classical.choose (oldMate_exists τ k l b Q π hnew z)

private theorem oldMate_spec (z : GlobalSlots (productDegree τ k l)) :
    Q.val (slotEquiv τ k l b π (Sum.inl z)) =
      slotEquiv τ k l b π (Sum.inl (oldMate τ k l b Q π hnew z)) :=
  Classical.choose_spec (oldMate_exists τ k l b Q π hnew z)

private theorem oldMate_involutive : Function.Involutive (oldMate τ k l b Q π hnew) := by
  intro z
  have he : slotEquiv τ k l b π (Sum.inl (oldMate τ k l b Q π hnew
      (oldMate τ k l b Q π hnew z))) = slotEquiv τ k l b π (Sum.inl z) :=
    (oldMate_spec τ k l b Q π hnew _).symm.trans
      ((congrArg Q.val (oldMate_spec τ k l b Q π hnew z)).symm.trans (Q.property.1 _))
  exact Sum.inl.inj ((slotEquiv τ k l b π).injective he)

private noncomputable def oldRaw : RawPairing τ k l := by
  let e : Equiv.Perm (GlobalSlots (productDegree τ k l)) := {
    toFun := oldMate τ k l b Q π hnew
    invFun := oldMate τ k l b Q π hnew
    left_inv := oldMate_involutive τ k l b Q π hnew
    right_inv := oldMate_involutive τ k l b Q π hnew }
  refine ⟨e,oldMate_involutive τ k l b Q π hnew,?_⟩
  intro z hz
  apply Q.property.2 (slotEquiv τ k l b π (Sum.inl z))
  calc
    (Q.val (slotEquiv τ k l b π (Sum.inl z))).1 =
        (slotEquiv τ k l b π (Sum.inl (oldMate τ k l b Q π hnew z))).1 :=
      congrArg Sigma.fst (oldMate_spec τ k l b Q π hnew z)
    _ = factorEquiv τ l b π (Sum.inl (oldMate τ k l b Q π hnew z).1) :=
      slotEquiv_old_factor τ k l b π _
    _ = factorEquiv τ l b π (Sum.inl z.1) :=
      congrArg (fun f => factorEquiv τ l b π (Sum.inl f)) hz
    _ = (slotEquiv τ k l b π (Sum.inl z)).1 := (slotEquiv_old_factor τ k l b π z).symm

private theorem oldRaw_mate (z : GlobalSlots (productDegree τ k l)) :
    Q.val (slotEquiv τ k l b π (Sum.inl z)) =
      slotEquiv τ k l b π (Sum.inl ((oldRaw τ k l b Q π hnew).val z)) :=
  oldMate_spec τ k l b Q π hnew z

private theorem raw_rebuild : rawInsert τ k l b π (oldRaw τ k l b Q π hnew) = Q := by
  apply Wick.Pairing.ext
  intro z
  obtain ⟨x,rfl⟩ := (slotEquiv τ k l b π).surjective z
  cases x with
  | inl x =>
    exact (rawInsert_old τ k l b π (oldRaw τ k l b Q π hnew) x).trans
      (oldRaw_mate τ k l b Q π hnew x).symm
  | inr x => exact (rawInsert_new τ k l b π (oldRaw τ k l b Q π hnew) x).trans (hnew x).symm
end Restriction

section Actual
variable {d m : ℕ}
  (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
  (S : ∀c,Fin ((τ c).squares+1)↪Fin m) (C : ∀c,Fin ((τ c).interior+4)↪Fin d)
  (A : ∀c,Fin (FreeLoop.growLength l b c+1)→ Fin m)
  (D : ∀c,Fin (FreeLoop.growLength l b c)→ Fin d×Fin d) (i j : B→ Fin d)
  (W : GlobalNumericPairing (productDegree τ k (FreeLoop.growLength l b))
    (productCoordinate τ (FreeLoop.growLength l b) S C (walkOutput (FreeLoop.growLength l b) A) i j
      (fun c => pathLabels (A c) (D c))))
  (hs : ∀x : PhysicalRow τ (FreeLoop.growLength l b),
    (generatedRowSetoid τ k (FreeLoop.growLength l b) W.val).r x
      (Sum.inr ⟨b,(firstEdge l b).castSucc⟩)→ x=Sum.inr ⟨b,(firstEdge l b).castSucc⟩)
  (hD : (D b (firstEdge l b)).1≠(D b (firstEdge l b)).2)


noncomputable def erasedRaw : RawPairing τ k l :=
  oldRaw τ k l b W.val (actualOrientation τ k l b S C A D i j W hs hD)
    (actual_boundary_new_mates τ k l b S C A D i j W hs hD)

 theorem erasedRaw_mate (z : GlobalSlots (productDegree τ k l)) :
    W.val.val (slotEquiv τ k l b (actualOrientation τ k l b S C A D i j W hs hD) (Sum.inl z))=
      slotEquiv τ k l b (actualOrientation τ k l b S C A D i j W hs hD)
        (Sum.inl ((erasedRaw τ k l b S C A D i j W hs hD).val z)) :=
  oldRaw_mate τ k l b W.val _ _ z

 theorem erasedRaw_rebuild :
    rawInsert τ k l b (actualOrientation τ k l b S C A D i j W hs hD)
      (erasedRaw τ k l b S C A D i j W hs hD)=W.val :=
  raw_rebuild τ k l b W.val _ _

end Actual
end FreeBoundary
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `boundary_retained_factors` -/

section

/-! # Literal source and retained-factor transport for the boundary squeeze

All source factors outside the two original outer H₁ factors keep their
original colors. Every old Gram edge shifts right by one in the selected
copy. The old outer pair becomes the actual target pair of the first edge.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeBoundary

 theorem sourceColor_not_range (τ : B→ FramedShape) (l : B→ℕ) (b c : B)
    (f : VerticalRootPairWick.Factor (τ c))
    (hf : ∀s : Fin 2,(⟨c,Sum.inl f⟩ : ProductFactor τ (FreeLoop.growLength l b))≠
      outerFactor τ (FreeLoop.growLength l b) b s) :
    (⟨c,Sum.inl f⟩ : ProductFactor τ (FreeLoop.growLength l b))∉
      Set.range (fourFactorEmbedding τ l b) := by
  rintro ⟨x,hx⟩
  cases x with
  | inl s => exact hf s hx.symm
  | inr u => cases hx

 theorem factorEquiv_source_except_outer (τ : B→ FramedShape) (l : B→ℕ) (b c : B)
    (π : Equiv.Perm (Fin 2)) (f : VerticalRootPairWick.Factor (τ c))
    (hf : ∀s : Fin 2,(⟨c,Sum.inl f⟩ : ProductFactor τ (FreeLoop.growLength l b))≠
      outerFactor τ (FreeLoop.growLength l b) b s) :
    factorEquiv τ l b π (Sum.inl ⟨c,Sum.inl f⟩)=⟨c,Sum.inl f⟩ := by
  change factorSwap τ l b π (FreeLoop.factorEquiv τ l b 0 (Sum.inl ⟨c,Sum.inl f⟩))=_
  rw [FreeLoop.factorEquiv_source_literal]
  exact factorSwap_fixed τ l b π _ (sourceColor_not_range τ l b c f hf)

 theorem factorEquiv_source_old (τ : B→ FramedShape) (l : B→ℕ) (b c : B)
    (π : Equiv.Perm (Fin 2)) (f : Fin (τ c).squares×Fin ((τ c).interior+2)) :
    factorEquiv τ l b π (Sum.inl ⟨c,Sum.inl (Sum.inl f)⟩)=⟨c,Sum.inl (Sum.inl f)⟩ := by
  apply factorEquiv_source_except_outer
  intro s h
  have hc:=congrArg Sigma.fst h
  change c=b at hc
  subst c
  have hh:=eq_of_heq (Sigma.mk.inj_iff.mp h).2
  cases hh

 theorem factorEquiv_source_extra (τ : B→ FramedShape) (l : B→ℕ) (b c : B)
    (π : Equiv.Perm (Fin 2)) (v : Fin 6) (hv : 2≤ v.val) :
    factorEquiv τ l b π (Sum.inl ⟨c,Sum.inl (Sum.inr v)⟩)=⟨c,Sum.inl (Sum.inr v)⟩ := by
  apply factorEquiv_source_except_outer
  intro s h
  have hc:=congrArg Sigma.fst h
  change c=b at hc
  subst c
  have hh:=eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hs:=congrArg Fin.val (Sum.inr.inj (Sum.inl.inj hh))
  have hlt:=s.isLt
  change v.val=s.val at hs
  omega

 theorem factorEquiv_outer (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) (s : Fin 2) :
    factorEquiv τ l b π (Sum.inl (outerFactor τ l b s))=targetFactor τ l b (π s) := by
  change factorSwap τ l b π (FreeLoop.factorEquiv τ l b 0 (Sum.inl ⟨b,Sum.inl _⟩))=_
  rw [FreeLoop.factorEquiv_source_literal]
  exact factorSwap_outer τ l b π s

 theorem retainedGramFactor_not_range (τ : B→ FramedShape) (l : B→ℕ) (b c : B)
    (e : Fin (l c)) (u : Fin 4) :
    (⟨c,Sum.inr (FreeLoop.retainedEdge l b 0 c e,u)⟩ : ProductFactor τ (FreeLoop.growLength l b))∉
      Set.range (fourFactorEmbedding τ l b) := by
  rintro ⟨x,hx⟩
  cases x with
  | inl s => cases hx
  | inr v =>
    have hc:=congrArg Sigma.fst hx
    change b=c at hc
    subst c
    have hh:=eq_of_heq (Sigma.mk.inj_iff.mp hx).2
    have he:=congrArg (fun y : GramTraceFactor (FreeLoop.growLength l b b) => y.1.val) (Sum.inr.inj hh)
    change 0=(if b=b ∧ (0 : ℕ)≤ e.val then e.val+1 else e.val) at he
    simp only [true_and,Nat.zero_le,ite_true] at he
    omega

 theorem factorEquiv_old_gram (τ : B→ FramedShape) (l : B→ℕ) (b c : B)
    (π : Equiv.Perm (Fin 2)) (e : Fin (l c)) (u : Fin 4) :
    factorEquiv τ l b π (Sum.inl ⟨c,Sum.inr (e,u)⟩)=
      ⟨c,Sum.inr (FreeLoop.retainedEdge l b 0 c e,u)⟩ := by
  change factorSwap τ l b π (FreeLoop.factorEquiv τ l b 0 (Sum.inl ⟨c,Sum.inr (e,u)⟩))=_
  rw [FreeLoop.factorEquiv_old_literal]
  exact factorSwap_fixed τ l b π _ (retainedGramFactor_not_range τ l b c e u)

end FreeBoundary
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `boundary_rows` -/

section

/-! # Exact physical-row insertion at the initial sample

Every old walk position in the selected copy moves right by one. Source
rows and every other copy retain their original physical occurrences. The
only additional physical row is the actual new initial position.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeBoundary

noncomputable def retainedPosition (l : B→ℕ) (b c : B) (q : Fin (l c+1)) :
    Fin (FreeLoop.growLength l b c+1) :=
  ⟨if c=b then q.val+1 else q.val,by
    have hq:=q.isLt
    by_cases hc:c=b
    · subst c;simp only [ite_true,FreeLoop.growLength_same];omega
    · simp only [hc,ite_false,FreeLoop.growLength_other l b c hc];omega⟩

@[simp] theorem retainedPosition_same_val (l : B→ℕ) (b : B) (q : Fin (l b+1)) :
    (retainedPosition l b b q).val=q.val+1 := by simp [retainedPosition]

 theorem retainedPosition_other_val (l : B→ℕ) (b c : B) (hc : c≠b) (q : Fin (l c+1)) :
    (retainedPosition l b c q).val=q.val := by simp [retainedPosition,hc]

noncomputable def rowMap (τ : B→ FramedShape) (l : B→ℕ) (b : B) :
    PhysicalRow τ l⊕Fin 1→ PhysicalRow τ (FreeLoop.growLength l b)
  | Sum.inl (Sum.inl r) => Sum.inl r
  | Sum.inl (Sum.inr ⟨c,q⟩) => Sum.inr ⟨c,retainedPosition l b c q⟩
  | Sum.inr _ => Sum.inr ⟨b,0⟩

 theorem rowMap_injective (τ : B→ FramedShape) (l : B→ℕ) (b : B) :
    Function.Injective (rowMap τ l b) := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      cases x with
      | inl x =>
        cases y with
        | inl y => exact congrArg (Sum.inl ∘ Sum.inl) (Sum.inl.inj h)
        | inr y => cases h
      | inr x =>
        cases y with
        | inl y => cases h
        | inr y =>
          rcases x with ⟨c,q⟩
          rcases y with ⟨a,r⟩
          have hc:=congrArg Sigma.fst (Sum.inr.inj h)
          change c=a at hc
          subst a
          have hh:=eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
          have hv:=congrArg Fin.val hh
          change (if c=b then q.val+1 else q.val)=(if c=b then r.val+1 else r.val) at hv
          have hr : q=r := by apply Fin.ext;split_ifs at hv <;> omega
          subst r
          rfl
    | inr y =>
      cases x with
      | inl x => cases h
      | inr x =>
        rcases x with ⟨c,q⟩
        have hc:=congrArg Sigma.fst (Sum.inr.inj h)
        change c=b at hc
        subst c
        have hh:=eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
        have hv:=congrArg Fin.val hh
        change (retainedPosition l b b q).val=0 at hv
        rw [retainedPosition_same_val] at hv
        omega
  | inr x =>
    cases y with
    | inl y =>
      cases y with
      | inl y => cases h
      | inr y =>
        rcases y with ⟨c,q⟩
        have hc:=congrArg Sigma.fst (Sum.inr.inj h)
        change b=c at hc
        subst c
        have hh:=eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
        have hv:=congrArg Fin.val hh
        change 0=(retainedPosition l b b q).val at hv
        rw [retainedPosition_same_val] at hv
        omega
    | inr y => exact congrArg Sum.inr (Subsingleton.elim x y)

noncomputable def rowEquiv [Fintype B] (τ : B→ FramedShape) (l : B→ℕ) (b : B) :
    PhysicalRow τ l⊕Fin 1≃PhysicalRow τ (FreeLoop.growLength l b) :=
  Equiv.ofBijective (rowMap τ l b) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rowMap_injective τ l b,Fintype.card_congr (FreeLoop.rowEquiv τ l b 0)⟩)

 theorem rowEquiv_source [Fintype B] (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (r : SourceRows τ) : rowEquiv τ l b (Sum.inl (Sum.inl r))=Sum.inl r := rfl

 theorem rowEquiv_walk [Fintype B] (τ : B→ FramedShape) (l : B→ℕ) (b c : B)
    (q : Fin (l c+1)) :
    rowEquiv τ l b (Sum.inl (Sum.inr ⟨c,q⟩))=Sum.inr ⟨c,retainedPosition l b c q⟩ := rfl

 theorem rowEquiv_new [Fintype B] (τ : B→ FramedShape) (l : B→ℕ) (b : B) (j : Fin 1) :
    rowEquiv τ l b (Sum.inr j)=Sum.inr ⟨b,0⟩ := rfl

end FreeBoundary
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `boundary_row_transport` -/

section

/-! # The boundary slot chart has its exact original row coordinates

Retained slots lie over the retained original physical row. All four new
slots lie over the one fresh initial row, as proved from their actual
outer/source-side factor chart.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeBoundary

 omit [Fintype B] in
 theorem retainedPosition_last (l : B→ℕ) (b c : B) :
    retainedPosition l b c (Fin.last (l c))=Fin.last (FreeLoop.growLength l b c) := by
  apply Fin.ext
  by_cases hc:c=b
  · subst c
    simp only [retainedPosition_same_val,Fin.val_last,FreeLoop.growLength_same]
  · simp only [retainedPosition_other_val l b c hc,Fin.val_last,FreeLoop.growLength_other l b c hc]

 omit [Fintype B] in
 theorem retainedPosition_castSucc (l : B→ℕ) (b c : B) (e : Fin (l c)) :
    retainedPosition l b c e.castSucc=(FreeLoop.retainedEdge l b 0 c e).castSucc := by
  apply Fin.ext
  by_cases hc:c=b
  · simp [retainedPosition,FreeLoop.retainedEdge,hc]
  · simp [retainedPosition,FreeLoop.retainedEdge,hc]

 omit [Fintype B] in
 theorem retainedPosition_succ (l : B→ℕ) (b c : B) (e : Fin (l c)) :
    retainedPosition l b c e.succ=(FreeLoop.retainedEdge l b 0 c e).succ := by
  apply Fin.ext
  by_cases hc:c=b
  · simp [retainedPosition,FreeLoop.retainedEdge,hc,Nat.add_assoc]
  · simp [retainedPosition,FreeLoop.retainedEdge,hc]

 theorem factorRow_outer (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) (s : Fin 2) :
    factorRow τ (FreeLoop.growLength l b) (factorEquiv τ l b π (Sum.inl (outerFactor τ l b s)))=
      rowEquiv τ l b (Sum.inl (factorRow τ l (outerFactor τ l b s))) := by
  rw [factorEquiv_outer]
  have hs : s.val<2:=s.isLt
  have ht : ¬(π s).val+2<2:=by omega
  simp only [factorRow,targetFactor,outerFactor,hs,ite_true,ht,ite_false,rowEquiv_walk]
  apply congrArg (fun q => (Sum.inr (⟨b,q⟩ : WalkRows (FreeLoop.growLength l b)) :
    PhysicalRow τ (FreeLoop.growLength l b)))
  apply Fin.ext
  rw [retainedPosition_same_val]
  rfl

 theorem factorRow_old (τ : B→ FramedShape) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) (f : ProductFactor τ l) :
    factorRow τ (FreeLoop.growLength l b) (factorEquiv τ l b π (Sum.inl f))=
      rowEquiv τ l b (Sum.inl (factorRow τ l f)) := by
  rcases f with ⟨c,f⟩
  cases f with
  | inl f =>
    cases f with
    | inl f => rw [factorEquiv_source_old];rfl
    | inr v =>
      by_cases hv:v.val<2
      · by_cases hc:c=b
        · subst c
          let s : Fin 2:=⟨v.val,hv⟩
          have he : (⟨b,Sum.inl (Sum.inr v)⟩ : ProductFactor τ l)=outerFactor τ l b s := by
            apply congrArg (fun u => (⟨b,Sum.inl (Sum.inr u)⟩ : ProductFactor τ l))
            apply Fin.ext
            rfl
          rw [he]
          exact factorRow_outer τ l b π s
        · rw [factorEquiv_source_except_outer τ l b c π (Sum.inr v) (by
            intro s h
            have hh:=congrArg Sigma.fst h
            exact hc hh)]
          simp only [factorRow,hv,ite_true,rowEquiv_walk]
          apply congrArg (fun q => (Sum.inr (⟨c,q⟩ : WalkRows (FreeLoop.growLength l b)) :
            PhysicalRow τ (FreeLoop.growLength l b)))
          apply Fin.ext
          rw [retainedPosition_other_val l b c hc]
          rfl
      · rw [factorEquiv_source_extra τ l b c π v (by omega)]
        simp only [factorRow,hv,ite_false,rowEquiv_walk,retainedPosition_last]
  | inr f =>
    rcases f with ⟨e,u⟩
    rw [factorEquiv_old_gram]
    fin_cases u <;> simp only [factorRow,show (0 : ℕ)<2 by omega,
      show (1 : ℕ)<2 by omega,show ¬(2 : ℕ)<2 by omega,show ¬(3 : ℕ)<2 by omega,
      ite_true,ite_false,rowEquiv_walk,retainedPosition_castSucc,retainedPosition_succ]

 theorem slotEquiv_old_row (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) (z : GlobalSlots (productDegree τ k l)) :
    factorRow τ (FreeLoop.growLength l b) (slotEquiv τ k l b π (Sum.inl z)).1=
      rowEquiv τ l b (Sum.inl (factorRow τ l z.1)) := by
  rw [slotEquiv_old_factor]
  exact factorRow_old τ l b π z.1

 theorem slotEquiv_new_row (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
    (π : Equiv.Perm (Fin 2)) (z : GramWickSlot 1) :
    factorRow τ (FreeLoop.growLength l b) (slotEquiv τ k l b π (Sum.inr z)).1=
      rowEquiv τ l b (Sum.inr (0 : Fin 1)) := by
  obtain ⟨⟨⟨e,s⟩,u⟩,rfl⟩:=(gramEndpointSlotEquiv 1).surjective z
  have he : e=0:=Subsingleton.elim _ _
  subst e
  fin_cases s
  · change factorRow τ (FreeLoop.growLength l b)
        (slotEquiv τ k l b π (Sum.inr (gramOutgoingSlot (0 : Fin 1) u))).1= _
    rw [slotEquiv_new_outgoing,freeOutgoingSlot_row,rowEquiv_new]
    congr 2
  · change factorRow τ (FreeLoop.growLength l b)
        (slotEquiv τ k l b π (Sum.inr (gramIncomingSlot (0 : Fin 1) u))).1= _
    rw [slotEquiv_new_incoming,rowEquiv_new]
    exact freeRowSlot_row τ k (FreeLoop.growLength l b) b (firstEdge l b) _

end FreeBoundary
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
