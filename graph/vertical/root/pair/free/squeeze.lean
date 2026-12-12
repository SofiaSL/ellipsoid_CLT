import graph.vertical.root.pair.free.loop_raw
import graph.vertical.root.pair.free.loop
import graph.offdiag.gram.fresh.sample

/-!
# Squeeze

This module collects the following parts, each in its own section:

- `squeeze_slots`: Literal interior fresh-sample squeeze/expansion slots
- `squeeze_raw`: Actual raw expansion inverse to the interior singleton squeeze
- `squeeze_endpoints`: Literal endpoint laws and joint recovery for the singleton squeeze
- `squeeze_restriction`: Exact raw restriction through the interior singleton chart
- `squeeze_identification`: Every genuine interior singleton gives the computed squeeze
- `squeeze_retained_factors`: Actual retained outer factors in the singleton squeeze
- `squeeze_circles`: Physical coordinate collapse of the genuine singleton squeeze
-/

/-! ## `squeeze_slots` -/

section

/-! # Literal interior fresh-sample squeeze/expansion slots

One old Gram edge is split into two consecutive original edges. Its outer
four factors are retained, while the four middle factors are a genuine
new singleton-sample pair. Every source factor stays literal. The record
contains only the two-port permutation and shorter original word.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeSqueeze

noncomputable abbrev growLength := @FreeLoop.growLength

noncomputable def oldSplitEdge (l : B → ℕ) (b : B) (i : Fin (l b)) : Fin (growLength l b b) :=
  FreeLoop.retainedEdge l b i.succ b i

noncomputable def newSplitEdge (l : B → ℕ) (b : B) (i : Fin (l b)) : Fin (growLength l b b) :=
  FreeLoop.upperEdge l b i.succ 0

theorem oldSplitEdge_val (l : B → ℕ) (b : B) (i : Fin (l b)) :
    (oldSplitEdge l b i).val=i.val := by
  change (if b=b ∧ i.val+1 ≤ i.val then i.val+1 else i.val)=i.val
  simp

theorem newSplitEdge_val (l : B → ℕ) (b : B) (i : Fin (l b)) :
    (newSplitEdge l b i).val=i.val+1 := by
  change i.val+1+0=i.val+1
  omega

theorem splitEdges_ne (l : B → ℕ) (b : B) (i : Fin (l b)) :
    oldSplitEdge l b i ≠ newSplitEdge l b i := by
  intro h
  have hv:=congrArg Fin.val h
  rw [oldSplitEdge_val,newSplitEdge_val] at hv
  omega

private def incomingSwap {n : ℕ} (a c : Fin n) : Equiv.Perm ((Fin n×Fin 2)×Fin 2) where
  toFun x := ((if x.1.2=0 then x.1.1 else Equiv.swap a c x.1.1,x.1.2),x.2)
  invFun x := ((if x.1.2=0 then x.1.1 else Equiv.swap a c x.1.1,x.1.2),x.2)
  left_inv x := by rcases x with ⟨⟨e,s⟩,u⟩;by_cases hs:s=0 <;> simp [hs]
  right_inv x := by rcases x with ⟨⟨e,s⟩,u⟩;by_cases hs:s=0 <;> simp [hs]

private def newPorts {n : ℕ} (c : Fin n) (π : Equiv.Perm (Fin 2)) : Equiv.Perm ((Fin n×Fin 2)×Fin 2) where
  toFun x := (x.1,if x.1.1=c then π x.2 else x.2)
  invFun x := (x.1,if x.1.1=c then π.symm x.2 else x.2)
  left_inv x := by by_cases h:x.1.1=c <;> simp [h]
  right_inv x := by by_cases h:x.1.1=c <;> simp [h]

noncomputable def gramSwitch {n : ℕ} (a c : Fin n) (π : Equiv.Perm (Fin 2)) : Equiv.Perm (GramTraceFactor n) :=
  (gramFreshFactorSlotEquiv n).trans ((gramEndpointSlotEquiv n).symm.trans
    ((incomingSwap a c).trans ((newPorts c π).trans
      ((gramEndpointSlotEquiv n).trans (gramFreshFactorSlotEquiv n).symm))))

theorem gramSwitch_endpoint {n : ℕ} (a c e : Fin n) (π : Equiv.Perm (Fin 2)) (s u : Fin 2) :
    gramSwitch a c π (gramEndpointSlot (e,s) u).1=
      (gramEndpointSlot ((if s=0 then e else Equiv.swap a c e),s)
        (if (if s=0 then e else Equiv.swap a c e)=c then π u else u)).1 := by
  change ((gramEndpointSlotEquiv n) ((newPorts c π) ((incomingSwap a c)
    ((gramEndpointSlotEquiv n).symm ((gramFreshFactorSlotEquiv n) (gramEndpointSlot (e,s) u).1))))).1=_
  have hs : gramFreshFactorSlotEquiv n (gramEndpointSlot (e,s) u).1=gramEndpointSlot (e,s) u := by
    exact (gramFreshFactorSlotEquiv n).apply_symm_apply _
  rw [hs]
  change ((gramEndpointSlotEquiv n) ((newPorts c π) ((incomingSwap a c)
    ((gramEndpointSlotEquiv n).symm ((gramEndpointSlotEquiv n) ((e,s),u)))))).1=_
  rw [Equiv.symm_apply_apply]
  rfl

noncomputable def factorSwitch (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (π : Equiv.Perm (Fin 2)) : Equiv.Perm (ProductFactor τ (growLength l b)) :=
  Equiv.sigmaCongrRight (fun c => Equiv.sumCongr (Equiv.refl _) (if hc:c=b then Eq.ndrec (motive:=fun c => Equiv.Perm (GramTraceFactor (growLength l b c)))
    (gramSwitch (oldSplitEdge l b i) (newSplitEdge l b i) π) hc.symm else Equiv.refl _))

theorem factorSwitch_source (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (π : Equiv.Perm (Fin 2)) (c : B) (f : VerticalRootPairWick.Factor (τ c)) :
    factorSwitch τ l b i π ⟨c,Sum.inl f⟩=⟨c,Sum.inl f⟩ := rfl

theorem factorSwitch_selected (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (π : Equiv.Perm (Fin 2)) (f : GramTraceFactor (growLength l b b)) :
    factorSwitch τ l b i π ⟨b,Sum.inr f⟩=
      ⟨b,Sum.inr (gramSwitch (oldSplitEdge l b i) (newSplitEdge l b i) π f)⟩ := by
  simp [factorSwitch]

theorem factorSwitch_other (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (π : Equiv.Perm (Fin 2)) (c : B) (hc : c ≠ b) (f : GramTraceFactor (growLength l b c)) :
    factorSwitch τ l b i π ⟨c,Sum.inr f⟩=⟨c,Sum.inr f⟩ := by
  simp [factorSwitch,hc]

theorem factorSwitch_degree (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
    (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (f : ProductFactor τ (growLength l b)) :
    productDegree τ k (growLength l b) (factorSwitch τ l b i π f)=productDegree τ k (growLength l b) f := by
  rcases f with ⟨c,f⟩
  cases f with
  | inl f => rw [factorSwitch_source]
  | inr f =>
    by_cases hc : c=b
    · subst c
      rw [factorSwitch_selected]
      rfl
    · rw [factorSwitch_other τ l b i π c hc]

noncomputable def slotSwitch (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
    (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) :
    Equiv.Perm (GlobalSlots (productDegree τ k (growLength l b))) :=
  Equiv.sigmaCongr (factorSwitch τ l b i π)
    (fun f => finCongr (factorSwitch_degree τ k l b i π f).symm)

theorem slotSwitch_factor (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
    (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (z : GlobalSlots (productDegree τ k (growLength l b))) :
    (slotSwitch τ k l b i π z).1=factorSwitch τ l b i π z.1 := rfl

noncomputable def slotEquiv (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
    (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) :
    GlobalSlots (productDegree τ k l) ⊕ GramWickSlot 1 ≃ GlobalSlots (productDegree τ k (growLength l b)) :=
  (FreeLoop.slotEquiv τ k l b i.succ).trans (slotSwitch τ k l b i π)

end FreeSqueeze
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `squeeze_raw` -/

section

/-! # Actual raw expansion inverse to the interior singleton squeeze

The shorter original matching and one two-port permutation determine the
whole expanded original matching. No coordinate-support-cardinality or
leading-kernel premise is used in this literal constructor.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeSqueeze

noncomputable def factorEquiv (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) :
    ProductFactor τ l ⊕ GramTraceFactor 1 ≃ ProductFactor τ (growLength l b) :=
  (FreeLoop.factorEquiv τ l b i.succ).trans (factorSwitch τ l b i π)

theorem slotEquiv_old_factor (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (z : GlobalSlots (productDegree τ k l)) :
    (slotEquiv τ k l b i π (Sum.inl z)).1=factorEquiv τ l b i π (Sum.inl z.1) := rfl

theorem slotEquiv_new_factor (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (z : GramWickSlot 1) :
    (slotEquiv τ k l b i π (Sum.inr z)).1=factorEquiv τ l b i π (Sum.inr z.1) := rfl

noncomputable def insertedPerm (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) :
    Equiv.Perm (GlobalSlots (productDegree τ k (growLength l b))) :=
  (slotEquiv τ k l b i π).symm.trans
    ((Equiv.sumCongr P.val gramOneLoopRawPairing.val).trans (slotEquiv τ k l b i π))

theorem insertedPerm_old (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
    (z : GlobalSlots (productDegree τ k l)) :
    insertedPerm τ k l b i π P (slotEquiv τ k l b i π (Sum.inl z))=
      slotEquiv τ k l b i π (Sum.inl (P.val z)) := by
  simp only [insertedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl]

theorem insertedPerm_new (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
    (z : GramWickSlot 1) :
    insertedPerm τ k l b i π P (slotEquiv τ k l b i π (Sum.inr z))=
      slotEquiv τ k l b i π (Sum.inr (gramOneLoopRawPairing.val z)) := by
  simp only [insertedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr]

noncomputable def rawInsert (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) :
    RawPairing τ k (growLength l b) := by
  refine ⟨insertedPerm τ k l b i π P,?_,?_⟩
  · intro z
    obtain ⟨x,rfl⟩:=(slotEquiv τ k l b i π).surjective z
    cases x with
    | inl z => rw [insertedPerm_old,insertedPerm_old,P.property.1]
    | inr z => rw [insertedPerm_new,insertedPerm_new,gramOneLoopRawPairing.property.1]
  · intro z h
    obtain ⟨x,rfl⟩:=(slotEquiv τ k l b i π).surjective z
    cases x with
    | inl z =>
      rw [insertedPerm_old] at h
      have hh:=(slotEquiv_old_factor τ k l b i π (P.val z)).symm.trans
        (h.trans (slotEquiv_old_factor τ k l b i π z))
      exact P.property.2 z (Sum.inl.inj ((factorEquiv τ l b i π).injective hh))
    | inr z =>
      rw [insertedPerm_new] at h
      have hh:=(slotEquiv_new_factor τ k l b i π (gramOneLoopRawPairing.val z)).symm.trans
        (h.trans (slotEquiv_new_factor τ k l b i π z))
      exact gramOneLoopRawPairing.property.2 z (Sum.inr.inj ((factorEquiv τ l b i π).injective hh))

theorem rawInsert_old (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
    (z : GlobalSlots (productDegree τ k l)) :
    (rawInsert τ k l b i π P).val (slotEquiv τ k l b i π (Sum.inl z))=
      slotEquiv τ k l b i π (Sum.inl (P.val z)) := insertedPerm_old τ k l b i π P z

theorem rawInsert_new (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
    (z : GramWickSlot 1) :
    (rawInsert τ k l b i π P).val (slotEquiv τ k l b i π (Sum.inr z))=
      slotEquiv τ k l b i π (Sum.inr (gramOneLoopRawPairing.val z)) := insertedPerm_new τ k l b i π P z

theorem rawInsert_injective (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) :
    Function.Injective (rawInsert τ k l b i π) := by
  intro P Q h
  apply Wick.Pairing.ext
  intro z
  have hm:=congrArg (fun R : RawPairing τ k (growLength l b) =>
    R.val (slotEquiv τ k l b i π (Sum.inl z))) h
  rw [rawInsert_old,rawInsert_old] at hm
  exact Sum.inl.inj ((slotEquiv τ k l b i π).injective hm)

end FreeSqueeze
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `squeeze_endpoints` -/

section

/-! # Literal endpoint laws and joint recovery for the singleton squeeze

The middle mate reads the one stored port permutation. After recovering
it, restriction recovers the entire shorter original word jointly.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeSqueeze

private theorem squeezeSlot_ext {τ : B → FramedShape} {k : B → Fin 3} {l : B → ℕ}
    (x y : GlobalSlots (productDegree τ k l)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨x,a⟩
  rcases y with ⟨y,b⟩
  change x=y at hf
  subst y
  have he : a=b:=Fin.ext hv
  subst b
  rfl

noncomputable def endpointSlot (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (e : Fin (l b)) (s u : Fin 2) : GlobalSlots (productDegree τ k l) :=
  ⟨⟨b,Sum.inr (gramEndpointSlot (e,s) u).1⟩,⟨0,by change 0<1;omega⟩⟩

theorem endpointSlot_outgoing (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (e : Fin (l b)) (u : Fin 2) : endpointSlot τ k l b e 0 u=freeOutgoingSlot τ k l b e u := by
  fin_cases u <;> rfl

theorem endpointSlot_incoming (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (e : Fin (l b)) (u : Fin 2) : endpointSlot τ k l b e 1 u=gramEdgeRightSlot τ k l b e u := by
  fin_cases u <;> rfl

theorem slotSwitch_endpoint (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
    (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (e : Fin (growLength l b b)) (s u : Fin 2) :
    slotSwitch τ k l b i π (endpointSlot τ k (growLength l b) b e s u)=
      endpointSlot τ k (growLength l b) b
        (if s=0 then e else Equiv.swap (oldSplitEdge l b i) (newSplitEdge l b i) e) s
        (if (if s=0 then e else Equiv.swap (oldSplitEdge l b i) (newSplitEdge l b i) e)=newSplitEdge l b i
          then π u else u) := by
  apply squeezeSlot_ext
  · rw [slotSwitch_factor]
    change factorSwitch τ l b i π ⟨b,Sum.inr (gramEndpointSlot (e,s) u).1⟩=_
    rw [factorSwitch_selected,gramSwitch_endpoint]
    rfl
  · rfl

theorem slotEquiv_new_outgoing (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
    (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    slotEquiv τ k l b i π (Sum.inr (gramOutgoingSlot (0 : Fin 1) u))=
      freeOutgoingSlot τ k (growLength l b) b (newSplitEdge l b i) (π u) := by
  change slotSwitch τ k l b i π (FreeLoop.slotEquiv τ k l b i.succ (Sum.inr (gramOutgoingSlot 0 u)))=_
  rw [FreeLoop.slotEquiv_new_outgoing]
  change slotSwitch τ k l b i π (freeOutgoingSlot τ k (growLength l b) b (newSplitEdge l b i) u)=_
  rw [←endpointSlot_outgoing,slotSwitch_endpoint]
  simp only [ite_true,endpointSlot_outgoing]

theorem slotEquiv_new_incoming (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
    (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    slotEquiv τ k l b i π (Sum.inr (gramIncomingSlot (0 : Fin 1) u))=
      gramEdgeRightSlot τ k (growLength l b) b (oldSplitEdge l b i) u := by
  change slotSwitch τ k l b i π (FreeLoop.slotEquiv τ k l b i.succ (Sum.inr (gramIncomingSlot 0 u)))=_
  rw [FreeLoop.slotEquiv_new_incoming]
  change slotSwitch τ k l b i π (gramEdgeRightSlot τ k (growLength l b) b (newSplitEdge l b i) u)=_
  rw [←endpointSlot_incoming,slotSwitch_endpoint]
  simp only [show (1 : Fin 2) ≠ 0 by decide,ite_false,Equiv.swap_apply_right,
    ite_eq_right (splitEdges_ne l b i),endpointSlot_incoming]

theorem rawInsert_middle_incoming (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
    (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) (u : Fin 2) :
    (rawInsert τ k l b i π P).val (gramEdgeRightSlot τ k (growLength l b) b (oldSplitEdge l b i) u)=
      freeOutgoingSlot τ k (growLength l b) b (newSplitEdge l b i) (π u) := by
  rw [←slotEquiv_new_incoming τ k l b i π u,rawInsert_new,gramOneLoopRawPairing_incoming,slotEquiv_new_outgoing]

theorem rawInsert_middle_outgoing (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
    (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) (u : Fin 2) :
    (rawInsert τ k l b i π P).val (freeOutgoingSlot τ k (growLength l b) b (newSplitEdge l b i) (π u))=
      gramEdgeRightSlot τ k (growLength l b) b (oldSplitEdge l b i) u := by
  rw [←slotEquiv_new_outgoing τ k l b i π u,rawInsert_new,gramOneLoopRawPairing_outgoing,slotEquiv_new_incoming]

theorem rawInsert_joint_injective (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
    (i : Fin (l b)) : Function.Injective
      (fun x : Equiv.Perm (Fin 2) × RawPairing τ k l => rawInsert τ k l b i x.1 x.2) := by
  intro x y h
  have hπ : x.1=y.1 := by
    apply Equiv.ext
    intro u
    have hm:=congrArg (fun Q : RawPairing τ k (growLength l b) =>
      Q.val (gramEdgeRightSlot τ k (growLength l b) b (oldSplitEdge l b i) u)) h
    rw [rawInsert_middle_incoming,rawInsert_middle_incoming] at hm
    exact freeOutgoingSlot_injective τ k (growLength l b) b (newSplitEdge l b i) hm
  apply Prod.ext hπ
  apply rawInsert_injective τ k l b i x.1
  simpa only [←hπ] using h

end FreeSqueeze
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `squeeze_restriction` -/

section

/-! # Exact raw restriction through the interior singleton chart

This original-slot restriction and full rebuild use the computed local
four-slot matching. The actual singleton proof supplies these equations
in the next child; no desired cardinality or factorization is presumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeSqueeze
section Restriction
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
  (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (Q : RawPairing τ k (growLength l b))
  (hnew : ∀z : GramWickSlot 1,Q.val (slotEquiv τ k l b i π (Sum.inr z))=
    slotEquiv τ k l b i π (Sum.inr (gramOneLoopRawPairing.val z)))

include hnew in
private theorem oldMate_exists (z : GlobalSlots (productDegree τ k l)) :
    ∃ y : GlobalSlots (productDegree τ k l),
      Q.val (slotEquiv τ k l b i π (Sum.inl z)) = slotEquiv τ k l b i π (Sum.inl y) := by
  obtain ⟨x,hx⟩ := (slotEquiv τ k l b i π).surjective (Q.val (slotEquiv τ k l b i π (Sum.inl z)))
  cases x with
  | inl y => exact ⟨y,hx.symm⟩
  | inr y =>
    have he : slotEquiv τ k l b i π (Sum.inr (gramOneLoopRawPairing.val y)) =
        slotEquiv τ k l b i π (Sum.inl z) :=
      (hnew y).symm.trans ((congrArg Q.val hx).trans (Q.property.1 _))
    have hf := (slotEquiv τ k l b i π).injective he
    cases hf

private noncomputable def oldMate (z : GlobalSlots (productDegree τ k l)) :
    GlobalSlots (productDegree τ k l) :=
  Classical.choose (oldMate_exists τ k l b i π Q hnew z)

private theorem oldMate_spec (z : GlobalSlots (productDegree τ k l)) :
    Q.val (slotEquiv τ k l b i π (Sum.inl z)) =
      slotEquiv τ k l b i π (Sum.inl (oldMate τ k l b i π Q hnew z)) :=
  Classical.choose_spec (oldMate_exists τ k l b i π Q hnew z)

private theorem oldMate_involutive : Function.Involutive (oldMate τ k l b i π Q hnew) := by
  intro z
  have he : slotEquiv τ k l b i π (Sum.inl (oldMate τ k l b i π Q hnew
      (oldMate τ k l b i π Q hnew z))) = slotEquiv τ k l b i π (Sum.inl z) :=
    (oldMate_spec τ k l b i π Q hnew _).symm.trans
      ((congrArg Q.val (oldMate_spec τ k l b i π Q hnew z)).symm.trans (Q.property.1 _))
  exact Sum.inl.inj ((slotEquiv τ k l b i π).injective he)

noncomputable def restrictedRaw : RawPairing τ k l := by
  let e : Equiv.Perm (GlobalSlots (productDegree τ k l)) := {
    toFun := oldMate τ k l b i π Q hnew
    invFun := oldMate τ k l b i π Q hnew
    left_inv := oldMate_involutive τ k l b i π Q hnew
    right_inv := oldMate_involutive τ k l b i π Q hnew }
  refine ⟨e,oldMate_involutive τ k l b i π Q hnew,?_⟩
  intro z hz
  apply Q.property.2 (slotEquiv τ k l b i π (Sum.inl z))
  calc
    (Q.val (slotEquiv τ k l b i π (Sum.inl z))).1 =
        (slotEquiv τ k l b i π (Sum.inl (oldMate τ k l b i π Q hnew z))).1 :=
      congrArg Sigma.fst (oldMate_spec τ k l b i π Q hnew z)
    _ = factorEquiv τ l b i π (Sum.inl (oldMate τ k l b i π Q hnew z).1) :=
      slotEquiv_old_factor τ k l b i π _
    _ = factorEquiv τ l b i π (Sum.inl z.1) :=
      congrArg (fun f => factorEquiv τ l b i π (Sum.inl f)) hz
    _ = (slotEquiv τ k l b i π (Sum.inl z)).1 := (slotEquiv_old_factor τ k l b i π z).symm

theorem restrictedRaw_mate (z : GlobalSlots (productDegree τ k l)) :
    Q.val (slotEquiv τ k l b i π (Sum.inl z)) =
      slotEquiv τ k l b i π (Sum.inl ((restrictedRaw τ k l b i π Q hnew).val z)) :=
  oldMate_spec τ k l b i π Q hnew z

theorem restrictedRaw_rebuild : rawInsert τ k l b i π (restrictedRaw τ k l b i π Q hnew) = Q := by
  apply Wick.Pairing.ext
  intro z
  obtain ⟨x,rfl⟩ := (slotEquiv τ k l b i π).surjective z
  cases x with
  | inl x =>
    exact (rawInsert_old τ k l b i π (restrictedRaw τ k l b i π Q hnew) x).trans
      (restrictedRaw_mate τ k l b i π Q hnew x).symm
  | inr x => exact (rawInsert_new τ k l b i π (restrictedRaw τ k l b i π Q hnew) x).trans (hnew x).symm
end Restriction
end FreeSqueeze
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `squeeze_identification` -/

section

/-! # Every genuine interior singleton gives the computed squeeze

Only the actual generated sample singleton and the true two unequal
Gram coordinates are required. Circle classes may have arbitrary size.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeSqueeze

section Actual
variable [Fintype B] {d m : ℕ}
  (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B) (i : Fin (l b))
  (S : ∀ c,Fin ((τ c).squares+1) ↪ Fin m)
  (C : ∀ c,Fin ((τ c).interior+4) ↪ Fin d)
  (A : ∀ c,Fin (growLength l b c+1) → Fin m)
  (D : ∀ c,Fin (growLength l b c) → Fin d × Fin d) (s t : B → Fin d)
  (W : GlobalNumericPairing (productDegree τ k (growLength l b))
    (productCoordinate τ (growLength l b) S C (walkOutput (growLength l b) A) s t
      (fun c => pathLabels (A c) (D c))))
  (hs : GeneratedFreeSingleton τ k (growLength l b) W.val b (newSplitEdge l b i))
  (hD : (D b (newSplitEdge l b i)).1 ≠ (D b (newSplitEdge l b i)).2)

noncomputable def singletonOrientation : Equiv.Perm (Fin 2) :=
  (freeSingletonPortEquiv τ k (growLength l b) S C A D s t W b (newSplitEdge l b i) hs hD).symm

omit [Fintype B] in
theorem newSplitEdge_pos : 0<(newSplitEdge l b i).val := by
  rw [newSplitEdge_val]
  omega

omit [Fintype B] in
theorem incoming_at_new (u : Fin 2) :
    freeIncomingSlot τ k (growLength l b) b (newSplitEdge l b i) u=
      gramEdgeRightSlot τ k (growLength l b) b (oldSplitEdge l b i) u := by
  rw [freeIncomingSlot_eq_preceding τ k (growLength l b) b (newSplitEdge l b i) (newSplitEdge_pos l b i)]
  congr 1
  apply Fin.ext
  change (newSplitEdge l b i).val-1=(oldSplitEdge l b i).val
  rw [newSplitEdge_val,oldSplitEdge_val]
  omega

include hs hD in
omit [Fintype B] in
theorem actual_singleton_new_mates (z : GramWickSlot 1) :
    W.val.val (slotEquiv τ k l b i (singletonOrientation τ k l b i S C A D s t W hs hD) (Sum.inr z))=
      slotEquiv τ k l b i (singletonOrientation τ k l b i S C A D s t W hs hD)
        (Sum.inr (gramOneLoopRawPairing.val z)) := by
  let E:=freeSingletonPortEquiv τ k (growLength l b) S C A D s t W b (newSplitEdge l b i) hs hD
  obtain ⟨⟨⟨e,a⟩,u⟩,rfl⟩:=(gramEndpointSlotEquiv 1).surjective z
  fin_cases e
  fin_cases a
  · change W.val.val (slotEquiv τ k l b i _ (Sum.inr (gramOutgoingSlot 0 u)))=_
    change W.val.val (slotEquiv τ k l b i _ (Sum.inr (gramOutgoingSlot 0 u)))=
      slotEquiv τ k l b i _ (Sum.inr (gramOneLoopRawPairing.val (gramOutgoingSlot 0 u)))
    rw [gramOneLoopRawPairing_outgoing,slotEquiv_new_outgoing,slotEquiv_new_incoming]
    have hm:=freeSingletonPortMap_mate τ k (growLength l b) S C A D s t W b (newSplitEdge l b i) hs hD (E.symm u)
    change W.val.val (freeOutgoingSlot τ k (growLength l b) b (newSplitEdge l b i) (E.symm u))=
      freeIncomingSlot τ k (growLength l b) b (newSplitEdge l b i) (E (E.symm u)) at hm
    rw [Equiv.apply_symm_apply,incoming_at_new] at hm
    exact hm
  · change W.val.val (slotEquiv τ k l b i _ (Sum.inr (gramIncomingSlot 0 u)))=_
    change W.val.val (slotEquiv τ k l b i _ (Sum.inr (gramIncomingSlot 0 u)))=
      slotEquiv τ k l b i _ (Sum.inr (gramOneLoopRawPairing.val (gramIncomingSlot 0 u)))
    rw [gramOneLoopRawPairing_incoming,slotEquiv_new_incoming,slotEquiv_new_outgoing]
    have hm:=freeSingletonPortEquiv_reverse_mate τ k (growLength l b) S C A D s t W b
      (newSplitEdge l b i) hs hD u
    rw [incoming_at_new] at hm
    exact hm

noncomputable def erasedRaw : RawPairing τ k l :=
  restrictedRaw τ k l b i (singletonOrientation τ k l b i S C A D s t W hs hD) W.val
    (actual_singleton_new_mates τ k l b i S C A D s t W hs hD)

include hs hD in
omit [Fintype B] in
theorem erasedRaw_mate (z : GlobalSlots (productDegree τ k l)) :
    W.val.val (slotEquiv τ k l b i (singletonOrientation τ k l b i S C A D s t W hs hD) (Sum.inl z))=
      slotEquiv τ k l b i (singletonOrientation τ k l b i S C A D s t W hs hD)
        (Sum.inl ((erasedRaw τ k l b i S C A D s t W hs hD).val z)) :=
  restrictedRaw_mate τ k l b i _ W.val (actual_singleton_new_mates τ k l b i S C A D s t W hs hD) z

include hs hD in
omit [Fintype B] in
theorem erasedRaw_rebuild :
    rawInsert τ k l b i (singletonOrientation τ k l b i S C A D s t W hs hD)
      (erasedRaw τ k l b i S C A D s t W hs hD)=W.val :=
  restrictedRaw_rebuild τ k l b i _ W.val (actual_singleton_new_mates τ k l b i S C A D s t W hs hD)

end Actual
end FreeSqueeze
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `squeeze_retained_factors` -/

section

/-! # Actual retained outer factors in the singleton squeeze

The split edge's outgoing factors stay at its old source, and its incoming
factors move to the new target with the same stored port permutation.
All other original factors have the literal increasing edge image.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeSqueeze

noncomputable def retainedEdge (l : B → ℕ) (b : B) (i : Fin (l b)) (c : B) (e : Fin (l c)) :
    Fin (growLength l b c) := FreeLoop.retainedEdge l b i.succ c e

theorem retainedEdge_ne_new (l : B → ℕ) (b : B) (i e : Fin (l b)) :
    retainedEdge l b i b e ≠ newSplitEdge l b i := by
  intro h
  have hv:=congrArg Fin.val h
  rw [newSplitEdge_val] at hv
  change (if b=b ∧ i.val+1 ≤ e.val then e.val+1 else e.val)=i.val+1 at hv
  simp only [true_and] at hv
  split_ifs at hv <;> omega

theorem retainedEdge_injective (l : B → ℕ) (b : B) (i : Fin (l b)) (c : B) :
    Function.Injective (retainedEdge l b i c) := by
  intro e f h
  have hv:=congrArg Fin.val h
  change (if c=b ∧ i.val+1 ≤ e.val then e.val+1 else e.val)=
    (if c=b ∧ i.val+1 ≤ f.val then f.val+1 else f.val) at hv
  apply Fin.ext
  by_cases hc:c=b
  · subst c
    simp only [true_and] at hv
    split_ifs at hv <;> omega
  · simpa only [hc,false_and,ite_false] using hv

theorem retainedEdge_ne_old (l : B → ℕ) (b : B) (i e : Fin (l b)) (he : e ≠ i) :
    retainedEdge l b i b e ≠ oldSplitEdge l b i := by
  intro h
  exact he (retainedEdge_injective l b i b h)

theorem factorEquiv_source (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (π : Equiv.Perm (Fin 2)) (c : B) (f : VerticalRootPairWick.Factor (τ c)) :
    factorEquiv τ l b i π (Sum.inl ⟨c,Sum.inl f⟩)=⟨c,Sum.inl f⟩ := by
  change factorSwitch τ l b i π (FreeLoop.factorEquiv τ l b i.succ (Sum.inl ⟨c,Sum.inl f⟩))=_
  rw [FreeLoop.factorEquiv_source_literal,factorSwitch_source]

theorem factorEquiv_other (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (π : Equiv.Perm (Fin 2)) (c : B) (hc : c ≠ b) (e : Fin (l c)) (u : Fin 4) :
    factorEquiv τ l b i π (Sum.inl ⟨c,Sum.inr (e,u)⟩)=⟨c,Sum.inr (retainedEdge l b i c e,u)⟩ := by
  change factorSwitch τ l b i π (FreeLoop.factorEquiv τ l b i.succ (Sum.inl ⟨c,Sum.inr (e,u)⟩))=_
  rw [FreeLoop.factorEquiv_old_literal,factorSwitch_other τ l b i π c hc]
  rfl

private theorem factorEquiv_endpoint (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (π : Equiv.Perm (Fin 2)) (e : Fin (l b)) (s u : Fin 2) :
    factorEquiv τ l b i π (Sum.inl ⟨b,Sum.inr (gramEndpointSlot (e,s) u).1⟩)=
      ⟨b,Sum.inr (gramEndpointSlot
        ((if s=0 then retainedEdge l b i b e else
          Equiv.swap (oldSplitEdge l b i) (newSplitEdge l b i) (retainedEdge l b i b e)),s)
        (if (if s=0 then retainedEdge l b i b e else
          Equiv.swap (oldSplitEdge l b i) (newSplitEdge l b i) (retainedEdge l b i b e))=newSplitEdge l b i
            then π u else u)).1⟩ := by
  change factorSwitch τ l b i π (FreeLoop.factorEquiv τ l b i.succ
    (Sum.inl ⟨b,Sum.inr (gramEndpointSlot (e,s) u).1⟩))=_
  have hf : FreeLoop.factorEquiv τ l b i.succ (Sum.inl ⟨b,Sum.inr (gramEndpointSlot (e,s) u).1⟩)=
      ⟨b,Sum.inr (gramEndpointSlot (retainedEdge l b i b e,s) u).1⟩ := by
    fin_cases s <;> fin_cases u <;> exact FreeLoop.factorEquiv_old_literal τ l b b i.succ e _
  rw [hf,factorSwitch_selected,gramSwitch_endpoint]

theorem factorEquiv_outgoing (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (π : Equiv.Perm (Fin 2)) (e : Fin (l b)) (u : Fin 2) :
    factorEquiv τ l b i π (Sum.inl ⟨b,Sum.inr (gramOutgoingSlot e u).1⟩)=
      ⟨b,Sum.inr (gramOutgoingSlot (retainedEdge l b i b e) u).1⟩ := by
  change factorEquiv τ l b i π (Sum.inl ⟨b,Sum.inr (gramEndpointSlot (e,0) u).1⟩)=_
  rw [factorEquiv_endpoint]
  simp only [ite_true,ite_eq_right (retainedEdge_ne_new l b i e)]
  rfl

theorem factorEquiv_incoming_selected (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    factorEquiv τ l b i π (Sum.inl ⟨b,Sum.inr (gramIncomingSlot i u).1⟩)=
      ⟨b,Sum.inr (gramIncomingSlot (newSplitEdge l b i) (π u)).1⟩ := by
  change factorEquiv τ l b i π (Sum.inl ⟨b,Sum.inr (gramEndpointSlot (i,1) u).1⟩)=_
  rw [factorEquiv_endpoint]
  change (⟨b,Sum.inr (gramEndpointSlot
    ((if (1 : Fin 2)=0 then oldSplitEdge l b i else
      Equiv.swap (oldSplitEdge l b i) (newSplitEdge l b i) (oldSplitEdge l b i)),1)
    (if (if (1 : Fin 2)=0 then oldSplitEdge l b i else
      Equiv.swap (oldSplitEdge l b i) (newSplitEdge l b i) (oldSplitEdge l b i))=newSplitEdge l b i
        then π u else u)).1⟩ : ProductFactor τ (growLength l b))=_
  simp only [show (1 : Fin 2) ≠ 0 by decide,ite_false,Equiv.swap_apply_left,ite_true]
  rfl

theorem factorEquiv_incoming_other (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (π : Equiv.Perm (Fin 2)) (e : Fin (l b)) (he : e ≠ i) (u : Fin 2) :
    factorEquiv τ l b i π (Sum.inl ⟨b,Sum.inr (gramIncomingSlot e u).1⟩)=
      ⟨b,Sum.inr (gramIncomingSlot (retainedEdge l b i b e) u).1⟩ := by
  change factorEquiv τ l b i π (Sum.inl ⟨b,Sum.inr (gramEndpointSlot (e,1) u).1⟩)=_
  rw [factorEquiv_endpoint]
  simp only [show (1 : Fin 2) ≠ 0 by decide,ite_false,
    Equiv.swap_apply_of_ne_of_ne (retainedEdge_ne_old l b i e he) (retainedEdge_ne_new l b i e),
      ite_eq_right (retainedEdge_ne_new l b i e)]
  rfl

end FreeSqueeze
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `squeeze_circles` -/

section

/-! # Physical coordinate collapse of the genuine singleton squeeze

The two physical new-edge coordinate occurrences are identified with the
old selected pair using the recovered port permutation. Original source
and outer coordinate occurrences remain literal.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeSqueeze

noncomputable def circleSection (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (x : PhysicalCircle τ l) : PhysicalCircle τ (growLength l b) :=
  FreeLoop.circleEquiv τ l b i.succ (Sum.inl x)

noncomputable def circleCollapse (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (π : Equiv.Perm (Fin 2)) (x : PhysicalCircle τ (growLength l b)) : PhysicalCircle τ l :=
  match (FreeLoop.circleEquiv τ l b i.succ).symm x with
  | Sum.inl c => c
  | Sum.inr a => Sum.inr (Sum.inr ⟨b,i,π.symm a.2⟩)

theorem circleCollapse_section (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (π : Equiv.Perm (Fin 2)) (x : PhysicalCircle τ l) :
    circleCollapse τ l b i π (circleSection τ l b i x)=x := by
  simp only [circleCollapse,circleSection,Equiv.symm_apply_apply]

theorem circleSection_source (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (c : B) (u : Fin ((τ c).interior+4)) :
    circleSection τ l b i (Sum.inl ⟨c,u⟩)=Sum.inl ⟨c,u⟩ :=
  FreeLoop.circleEquiv_source τ l b c i.succ u

theorem circleSection_outer (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (c : B) (u : Fin 2) :
    circleSection τ l b i (Sum.inr (Sum.inl (c,u)))=Sum.inr (Sum.inl (c,u)) :=
  FreeLoop.circleEquiv_outer τ l b c i.succ u

theorem circleSection_gram (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (c : B) (e : Fin (l c)) (u : Fin 2) :
    circleSection τ l b i (Sum.inr (Sum.inr ⟨c,e,u⟩))=
      Sum.inr (Sum.inr ⟨c,retainedEdge l b i c e,u⟩) := by
  have h:=FreeLoop.factorCircle_old τ l b i.succ ⟨c,Sum.inr (gramOutgoingSlot e u).1⟩
  rw [FreeLoop.factorEquiv_old_literal] at h
  fin_cases u <;> exact h.symm

theorem circleCollapse_source (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (π : Equiv.Perm (Fin 2)) (c : B) (u : Fin ((τ c).interior+4)) :
    circleCollapse τ l b i π (Sum.inl ⟨c,u⟩)=Sum.inl ⟨c,u⟩ := by
  rw [←circleSection_source τ l b i c u,circleCollapse_section]

theorem circleCollapse_outer (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (π : Equiv.Perm (Fin 2)) (c : B) (u : Fin 2) :
    circleCollapse τ l b i π (Sum.inr (Sum.inl (c,u)))=Sum.inr (Sum.inl (c,u)) := by
  rw [←circleSection_outer τ l b i c u,circleCollapse_section]

theorem circleCollapse_gram_old (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (π : Equiv.Perm (Fin 2)) (c : B) (e : Fin (l c)) (u : Fin 2) :
    circleCollapse τ l b i π (Sum.inr (Sum.inr ⟨c,retainedEdge l b i c e,u⟩))=
      Sum.inr (Sum.inr ⟨c,e,u⟩) := by
  rw [←circleSection_gram τ l b i c e u,circleCollapse_section]

theorem circleCollapse_new (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    circleCollapse τ l b i π (Sum.inr (Sum.inr ⟨b,newSplitEdge l b i,u⟩))=
      Sum.inr (Sum.inr ⟨b,i,π.symm u⟩) := by
  have hn:=FreeLoop.circleEquiv_new τ l b i.succ 0 u
  change FreeLoop.circleEquiv τ l b i.succ (Sum.inr (0,u))=
    Sum.inr (Sum.inr ⟨b,newSplitEdge l b i,u⟩) at hn
  rw [←hn]
  simp only [circleCollapse,Equiv.symm_apply_apply]

private theorem factorCircle_outgoing (τ : B → FramedShape) (l : B → ℕ)
    (b : B) (e : Fin (l b)) (u : Fin 2) :
    factorCircle τ l ⟨b,Sum.inr (gramOutgoingSlot e u).1⟩=Sum.inr (Sum.inr ⟨b,e,u⟩) := by
  fin_cases u <;> rfl

private theorem factorCircle_incoming (τ : B → FramedShape) (l : B → ℕ)
    (b : B) (e : Fin (l b)) (u : Fin 2) :
    factorCircle τ l ⟨b,Sum.inr (gramIncomingSlot e u).1⟩=Sum.inr (Sum.inr ⟨b,e,u⟩) := by
  fin_cases u <;> norm_num [factorCircle,gramIncomingSlot,gramCoordinateRightFactor,
    gramCoordinateFlipFactor,gramCoordinateLeftFactor,gramFactorSlot]

theorem factorCircle_old_collapse (τ : B → FramedShape) (l : B → ℕ) (b : B) (i : Fin (l b))
    (π : Equiv.Perm (Fin 2)) (f : ProductFactor τ l) :
    circleCollapse τ l b i π (factorCircle τ (growLength l b) (factorEquiv τ l b i π (Sum.inl f)))=
      factorCircle τ l f := by
  rcases f with ⟨c,f⟩
  cases f with
  | inl f =>
    rw [factorEquiv_source]
    cases f with
    | inl f => exact circleCollapse_source τ l b i π c f.2.succ.succ
    | inr u =>
      fin_cases u
      · exact circleCollapse_outer τ l b i π c 0
      · exact circleCollapse_outer τ l b i π c 1
      · exact circleCollapse_source τ l b i π c 0
      · exact circleCollapse_source τ l b i π c 1
      · exact circleCollapse_source τ l b i π c 2
      · exact circleCollapse_source τ l b i π c 3
  | inr f =>
    obtain ⟨⟨⟨e,a⟩,u⟩,hh⟩:=(gramEndpointSlotEquiv (l c)).surjective (gramFreshFactorSlotEquiv (l c) f)
    have hf : (gramEndpointSlot (e,a) u).1=f:=congrArg Sigma.fst hh
    rw [←hf]
    fin_cases a
    · change circleCollapse τ l b i π (factorCircle τ (growLength l b)
        (factorEquiv τ l b i π (Sum.inl ⟨c,Sum.inr (gramOutgoingSlot e u).1⟩)))=
        factorCircle τ l ⟨c,Sum.inr (gramOutgoingSlot e u).1⟩
      by_cases hc:c=b
      · subst c
        rw [factorEquiv_outgoing,factorCircle_outgoing,factorCircle_outgoing,circleCollapse_gram_old]
      · rw [factorEquiv_other τ l b i π c hc]
        change circleCollapse τ l b i π (factorCircle τ (growLength l b)
          ⟨c,Sum.inr (gramOutgoingSlot (retainedEdge l b i c e) u).1⟩)=
            factorCircle τ l ⟨c,Sum.inr (gramOutgoingSlot e u).1⟩
        rw [factorCircle_outgoing,factorCircle_outgoing,circleCollapse_gram_old]
    · change circleCollapse τ l b i π (factorCircle τ (growLength l b)
        (factorEquiv τ l b i π (Sum.inl ⟨c,Sum.inr (gramIncomingSlot e u).1⟩)))=
        factorCircle τ l ⟨c,Sum.inr (gramIncomingSlot e u).1⟩
      by_cases hc:c=b
      · subst c
        by_cases he:e=i
        · subst e
          rw [factorEquiv_incoming_selected,factorCircle_incoming,factorCircle_incoming,circleCollapse_new,Equiv.symm_apply_apply]
        · rw [factorEquiv_incoming_other τ l b i π e he,factorCircle_incoming,factorCircle_incoming,circleCollapse_gram_old]
      · rw [factorEquiv_other τ l b i π c hc]
        change circleCollapse τ l b i π (factorCircle τ (growLength l b)
          ⟨c,Sum.inr (gramIncomingSlot (retainedEdge l b i c e) u).1⟩)=
            factorCircle τ l ⟨c,Sum.inr (gramIncomingSlot e u).1⟩
        rw [factorCircle_incoming,factorCircle_incoming,circleCollapse_gram_old]

theorem slotCircle_old_collapse (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
    (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (z : GlobalSlots (productDegree τ k l)) :
    circleCollapse τ l b i π (factorCircle τ (growLength l b) (slotEquiv τ k l b i π (Sum.inl z)).1)=
      factorCircle τ l z.1 := by
  rw [slotEquiv_old_factor,factorCircle_old_collapse]

theorem slotCircle_new_collapse (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
    (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (z : GramWickSlot 1) :
    circleCollapse τ l b i π (factorCircle τ (growLength l b) (slotEquiv τ k l b i π (Sum.inr z)).1)=
      Sum.inr (Sum.inr ⟨b,i,(gramFactorCoordinate z.1).2⟩) := by
  obtain ⟨⟨⟨e,a⟩,u⟩,rfl⟩:=(gramEndpointSlotEquiv 1).surjective z
  fin_cases e
  fin_cases a
  · change circleCollapse τ l b i π (factorCircle τ (growLength l b)
      (slotEquiv τ k l b i π (Sum.inr (gramOutgoingSlot 0 u))).1)=_
    rw [slotEquiv_new_outgoing,freeOutgoingSlot_circle,circleCollapse_new,Equiv.symm_apply_apply]
    fin_cases u <;> rfl
  · change circleCollapse τ l b i π (factorCircle τ (growLength l b)
      (slotEquiv τ k l b i π (Sum.inr (gramIncomingSlot 0 u))).1)=_
    rw [slotEquiv_new_incoming,gramEdgeRightSlot_circle]
    change circleCollapse τ l b i π (Sum.inr (Sum.inr ⟨b,retainedEdge l b i b i,u⟩))=_
    rw [circleCollapse_gram_old]
    fin_cases u <;> rfl

end FreeSqueeze
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
