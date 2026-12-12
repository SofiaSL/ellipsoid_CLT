import graph.vertical.root.pair.singleton.unified_flags
import graph.vertical.root.pair.free.boundary
import graph.vertical.root.pair.free.boundary_label_coordinates

/-! The actual initial singleton never creates a leading interval.
Its first Gram edge has a literal mate in the outer H1 pair, hence no
closed Gram interval contains that edge. All remaining original Gram
intervals translate without changing their raw restriction or deficit.
This includes zero lower length and every true Fin3 sector/trace. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeBoundary
open FreeInterval FreeLinearInterval

noncomputable def singletonOldSlots (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (π : Equiv.Perm (Fin 2)) :
    GlobalSlots (productDegree τ k l)↪GlobalSlots (productDegree τ k (FreeLoop.growLength l b)) :=
  Function.Embedding.inl.trans (slotEquiv τ k l b π).toEmbedding

omit [Fintype B] in
theorem singletonOldSlots_mate (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
    (z : GlobalSlots (productDegree τ k l)) :
    (rawInsert τ k l b π P).val (singletonOldSlots τ k l b π z)=
      singletonOldSlots τ k l b π (P.val z) := rawInsert_old τ k l b π P z

omit [Fintype B] in
private theorem singletonSlot_ext {τ : B→ FramedShape} {k : B→ Fin 3} {l : B→ℕ}
    (z w : GlobalSlots (productDegree τ k l)) (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w := by
  rcases z with ⟨f,u⟩
  rcases w with ⟨g,v⟩
  change f=g at hf
  subst g
  have he : u=v:=Fin.ext hv
  subst v
  rfl

omit [Fintype B] in
theorem closed_selected_start_pos (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
    (J : LinearSite (FreeLoop.growLength l b)) (hc : J.1=b)
    (hJ : Closed τ k J (rawInsert τ k l b π P)) : 0< J.start := by
  by_contra hn
  have hs : J.start=0:=by omega
  let z : GramWickSlot J.length:=⟨(⟨0,J.length_pos⟩,0),0⟩
  have hz : slot τ k J z=
      freeOutgoingSlot τ k (FreeLoop.growLength l b) b (firstEdge l b) 0 := by
    rcases J with ⟨c,J⟩
    change c=b at hc
    subst c
    apply singletonSlot_ext
    · change (⟨b,Sum.inr (edge (⟨b,J⟩ : LinearSite _) z.1.1,z.1.2)⟩ :
        ProductFactor τ (FreeLoop.growLength l b))=_
      have he : edge (⟨b,J⟩ : LinearSite _) z.1.1=firstEdge l b:=by
        apply Fin.ext
        change J.val.1.val+0=0
        exact hs
      rw [he]
      rfl
    · rfl
  obtain ⟨w,hw⟩:=hJ z
  rw [hz,rawInsert_first_outgoing] at hw
  have hf:=congrArg Sigma.fst hw
  have hi : (freeIncomingSlot τ k (FreeLoop.growLength l b) b (firstEdge l b) (π.symm 0)).1=
      outerFactor τ (FreeLoop.growLength l b) b (π.symm 0) := by
    simp [freeIncomingSlot,freeRowSlot,freeRowFactor,firstEdge,outerFactor,(π.symm 0).isLt]
  rw [hi] at hf
  have he:=congrArg (fun f : ProductFactor τ (FreeLoop.growLength l b)=>
    match f.2 with | .inl _=>false | .inr _=>true) hf
  change true=false at he
  cases he

noncomputable def retainedSite {l : B→ℕ} (I : LinearSite l) (b : B) :
    LinearSite (FreeLoop.growLength l b) :=
  ⟨I.1,⟨(⟨I.start+(if I.1=b then 1 else 0),by
      have hs:=I.2.val.1.isLt
      change I.start< l I.1+1 at hs
      by_cases hc : I.1=b
      · subst b;simp only [FreeLoop.growLength_same,ite_true];omega
      · simp only [FreeLoop.growLength_other l b I.1 hc,ite_eq_right hc,Nat.add_zero];exact hs⟩,
    ⟨I.stop+(if I.1=b then 1 else 0),by
      have hs:=I.2.val.2.isLt
      change I.stop< l I.1+1 at hs
      by_cases hc : I.1=b
      · subst b;simp only [FreeLoop.growLength_same,ite_true];omega
      · simp only [FreeLoop.growLength_other l b I.1 hc,ite_eq_right hc,Nat.add_zero];exact hs⟩),by
      have h:=I.2.property
      change I.start< I.stop at h
      dsimp
      omega⟩⟩

omit [Fintype B] in
theorem retainedSite_length {l : B→ℕ} (I : LinearSite l) (b : B) :
    (retainedSite I b).length=I.length := by
  change (I.stop+(if I.1=b then 1 else 0))-(I.start+(if I.1=b then 1 else 0))=I.stop-I.start
  omega

omit [Fintype B] in
theorem retainedSite_slot (τ : B→ FramedShape) (k : B→ Fin 3) {l : B→ℕ}
    (I : LinearSite l) (b : B) (π : Equiv.Perm (Fin 2))
    (z : GramWickSlot (retainedSite I b).length) :
    slot τ k (retainedSite I b) z=singletonOldSlots τ k l b π
      (slot τ k I (gramWickSlotLengthCast (retainedSite_length I b) z)) := by
  apply singletonSlot_ext
  · change factor τ (retainedSite I b) z.1=factorEquiv τ l b π (.inl (factor τ I
      (gramWickSlotLengthCast (retainedSite_length I b) z).1))
    dsimp only [factor]
    rw [factorEquiv_old_gram]
    apply congrArg (fun f : Factor (τ I.1) (FreeLoop.growLength l b I.1)=>
      (⟨I.1,f⟩ : ProductFactor τ (FreeLoop.growLength l b)))
    apply congrArg Sum.inr
    apply Prod.ext
    · apply Fin.ext
      have he:=gramWickSlotLengthCast_edge_val (retainedSite_length I b) z
      change I.start+(if I.1=b then 1 else 0)+z.1.1.val=
        if I.1=b ∧ (0 : ℕ)≤ I.start+
          (gramWickSlotLengthCast (retainedSite_length I b) z).1.1.val
        then I.start+(gramWickSlotLengthCast (retainedSite_length I b) z).1.1.val+1
        else I.start+(gramWickSlotLengthCast (retainedSite_length I b) z).1.1.val
      by_cases hc : I.1=b <;> simp only [hc,true_and,false_and,ite_true,ite_false,Nat.zero_le,
        ite_true,ite_false,he] <;> omega
    · exact (gramWickSlotLengthCast_port (retainedSite_length I b) z).symm
  · rfl

omit [Fintype B] in
theorem retainedSite_leading_iff (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    {l : B→ℕ} (I : LinearSite l) (b : B) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
    {d m d' m' : ℕ} (X : SameRawNumericLabels τ k l next P d m)
    (Y : SameRawNumericLabels τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) d' m') :
    LeadingAt τ k next (rawInsert τ k l b π P) Y (retainedSite I b)↔
      LeadingAt τ k next P X I :=
  embedded_leading_iff τ k l _ I (retainedSite I b) P _ (singletonOldSlots τ k l b π)
    next X Y (retainedSite_length I b) (retainedSite_slot τ k I b π)
    (singletonOldSlots_mate τ k l b π P)

noncomputable def compressedSite {l : B→ℕ} (b : B)
    (J : LinearSite (FreeLoop.growLength l b)) (hs : J.1=b→0< J.start) : LinearSite l :=
  ⟨J.1,⟨(⟨J.start-(if J.1=b then 1 else 0),by
      have h:=J.2.val.1.isLt
      change J.start< FreeLoop.growLength l b J.1+1 at h
      by_cases hc : J.1=b
      · have hp:=hs hc
        have hlen : FreeLoop.growLength l b J.1=l J.1+1 := by
          unfold FreeLoop.growLength
          rw [ite_eq_left hc]
          exact congrArg (fun c=>l c+1) hc.symm
        rw [hlen] at h
        simp only [ite_eq_left hc]
        omega
      · simp only [FreeLoop.growLength_other l b J.1 hc] at h;simp only [ite_eq_right hc,Nat.sub_zero];exact h⟩,
    ⟨J.stop-(if J.1=b then 1 else 0),by
      have h:=J.2.val.2.isLt
      have hJ:=J.2.property
      change J.start< J.stop at hJ
      change J.stop< FreeLoop.growLength l b J.1+1 at h
      by_cases hc : J.1=b
      · have hp:=hs hc
        have hlen : FreeLoop.growLength l b J.1=l J.1+1 := by
          unfold FreeLoop.growLength
          rw [ite_eq_left hc]
          exact congrArg (fun c=>l c+1) hc.symm
        rw [hlen] at h
        simp only [ite_eq_left hc]
        omega
      · simp only [FreeLoop.growLength_other l b J.1 hc] at h;simp only [ite_eq_right hc,Nat.sub_zero];exact h⟩),by
      have hJ:=J.2.property
      change J.start< J.stop at hJ
      dsimp
      by_cases hc : J.1=b
      · have hp:=hs hc;simp only [ite_eq_left hc];omega
      · simp only [ite_eq_right hc,Nat.sub_zero];exact hJ⟩⟩

omit [Fintype B] in
theorem retainedSite_compressed {l : B→ℕ} (b : B)
    (J : LinearSite (FreeLoop.growLength l b)) (hs : J.1=b→0< J.start) :
    retainedSite (compressedSite b J hs) b=J := by
  apply site_ext
  · rfl
  · change J.start-(if J.1=b then 1 else 0)+(if J.1=b then 1 else 0)=J.start
    by_cases hc : J.1=b
    · have hp:=hs hc;simp only [ite_eq_left hc];omega
    · simp only [ite_eq_right hc,Nat.sub_zero,Nat.add_zero]
  · change J.stop-(if J.1=b then 1 else 0)+(if J.1=b then 1 else 0)=J.stop
    have hJ:=J.2.property
    change J.start< J.stop at hJ
    by_cases hc : J.1=b
    · have hp:=hs hc;simp only [ite_eq_left hc];omega
    · simp only [ite_eq_right hc,Nat.sub_zero,Nat.add_zero]

omit [Fintype B] in
theorem rawInsert_noLeadingWord_iff (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    (l : B→ℕ) (b : B) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
    {d m d' m' : ℕ} (X : SameRawNumericLabels τ k l next P d m)
    (Y : SameRawNumericLabels τ k (FreeLoop.growLength l b) next (rawInsert τ k l b π P) d' m') :
    NoLeadingWord τ k next (⟨rawInsert τ k l b π P,Y⟩ : ProtectedFreeEar.Word τ k next d' m' _)↔
      NoLeadingWord τ k next (⟨P,X⟩ : ProtectedFreeEar.Word τ k next d m l) := by
  constructor
  · intro h I hI
    exact h (retainedSite I b) ((retainedSite_leading_iff τ k next I b π P X Y).mpr hI)
  · intro h J hJ
    obtain ⟨hclosed,hδ⟩:=hJ
    have hlead : LeadingAt τ k next (rawInsert τ k l b π P) Y J:=⟨hclosed,hδ⟩
    let hs : J.1=b→0< J.start:=fun hc=>closed_selected_start_pos τ k l b π P J hc hclosed
    let I:=compressedSite b J hs
    have he : retainedSite I b=J:=retainedSite_compressed b J hs
    have hj : LeadingAt τ k next _ Y (retainedSite I b):=he.symm ▸ hlead
    exact h I ((retainedSite_leading_iff τ k next I b π P X Y).mp hj)

end FreeBoundary
end EllipsoidFitting.Graph.VerticalRootPairGramWick
