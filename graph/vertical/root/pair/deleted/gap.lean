import graph.vertical.root.pair.chronological
import graph.vertical.root.pair.canonical

/-!
# Gap

This module collects the following parts, each in its own section:

- `gap_slots`: Original slots in each actual deleted chronological interval
- `gap_pairing`: The actual original raw pairing on every maximal deleted gap
-/

/-! ## `gap_slots` -/

section

/-! # Original slots in each actual deleted chronological interval

The complement of the retained source word consists of literal Gram
slots. Every individual computed gap is mate closed in the SAME raw word.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace ProtectedFreeEar

abbrev literalGramSlot (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (e : Fin (l b)) (u : Fin 4) : GlobalSlots (productDegree τ k l) :=
  ⟨⟨b,Sum.inr (e,u)⟩,⟨0,by change 0<1;omega⟩⟩

omit [Fintype B] in
theorem literalGramSlot_eq_of_factor (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (z : GlobalSlots (productDegree τ k l)) (b : B) (e : Fin (l b)) (u : Fin 4)
    (hz : z.1=⟨b,Sum.inr (e,u)⟩) : z=literalGramSlot τ k l b e u := by
  rcases z with ⟨f,a⟩
  change f=⟨b,Sum.inr (e,u)⟩ at hz
  subst f
  congr 1
  apply Fin.ext
  have ha:=a.isLt
  change a.val<1 at ha
  change a.val=0
  omega

omit [Fintype B] in
theorem retainedSlotMap_literalGramSlot (τ : B → FramedShape) (k : B → Fin 3) {l r : B → ℕ}
    (E : ∀ b,Fin (l b) ↪ Fin (r b)) (b : B) (e : Fin (l b)) (u : Fin 4) :
    retainedSlotMap τ k E (literalGramSlot τ k l b e u)=literalGramSlot τ k r b (E b e) u :=
  literalGramSlot_eq_of_factor τ k r _ b (E b e) u rfl

omit [Fintype B] in
theorem literalGramSlot_mem_retained_range_iff (τ : B → FramedShape) (k : B → Fin 3) {l r : B → ℕ}
    (E : ∀ b,Fin (l b) ↪ Fin (r b)) (b : B) (e : Fin (r b)) (u : Fin 4) :
    literalGramSlot τ k r b e u ∈ Set.range (retainedSlotMap τ k E) ↔ e ∈ Set.range (E b) := by
  constructor
  · rintro ⟨⟨⟨c,f⟩,a⟩,ha⟩
    have hf:=congrArg (fun z : GlobalSlots (productDegree τ k r) => z.1) ha
    rw [retainedSlotMap_factor] at hf
    have hc : c=b:=congrArg Sigma.fst hf
    subst c
    cases f with
    | inl f =>
      have hh:=eq_of_heq (Sigma.mk.inj_iff.mp hf).2
      cases hh
    | inr f =>
      rcases f with ⟨edge,v⟩
      have hh : (E b edge,v)=(e,u):=Sum.inr.inj (eq_of_heq (Sigma.mk.inj_iff.mp hf).2)
      exact ⟨edge,congrArg Prod.fst hh⟩
  · rintro ⟨a,rfl⟩
    exact ⟨literalGramSlot τ k l b a u,retainedSlotMap_literalGramSlot τ k E b a u⟩

section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
  {d m : ℕ} {l r : B → ℕ} (X : Word τ k next d m r) (Y : Word τ k next d m l)
  (E : ∀ b,Fin (l b) ↪ Fin (r b))
  (hR : Retains τ k next X Y E) (hL : DeletedIntervals τ k X.1 E)

include hR hL

omit [Fintype B] in
theorem deleted_gap_mate (b : B) (j : Fin (l b+1)) (e : Fin (r b))
    (he : e ∈ chronologicalGapEdges (E b) j) (u : Fin 4) :
    ∃ (f : Fin (r b)) (v : Fin 4),
      (X.1.val (literalGramSlot τ k r b e u)).1=⟨b,Sum.inr (f,v)⟩ ∧
        f ∈ chronologicalGapEdges (E b) j := by
  have hen:=(mem_chronologicalGapEdges (E b) j e).mp he
  have hz : literalGramSlot τ k r b e u ∉ Set.range (retainedSlotMap τ k E) :=
    fun h => hen.1 ((literalGramSlot_mem_retained_range_iff τ k E b e u).mp h)
  obtain ⟨c,e',f,u',v,hz',hf,hgap⟩:=hL _ hz
  have hc : b=c:=congrArg Sigma.fst hz'
  subst c
  have hh : (e,u)=(e',u'):=Sum.inr.inj (eq_of_heq (Sigma.mk.inj_iff.mp hz').2)
  have hei : e=e':=congrArg Prod.fst hh
  have hui : u=u':=congrArg Prod.snd hh
  subst e'
  subst u'
  have hm : X.1.val (literalGramSlot τ k r b e u) ∉ Set.range (retainedSlotMap τ k E) :=
    (Retains.mate_not_mem_range_iff τ k next hR _).mpr hz
  have hfn : f ∉ Set.range (E b) := by
    intro h
    apply hm
    rw [literalGramSlot_eq_of_factor τ k r _ b f v hf]
    exact (literalGramSlot_mem_retained_range_iff τ k E b f v).mpr h
  refine ⟨f,v,hf,(mem_chronologicalGapEdges (E b) j f).mpr ⟨hfn,?_⟩⟩
  exact ((chronologicalGap_eq_iff (E b) e f).mpr hgap).symm.trans hen.2

end Actual

noncomputable def deletedGapSlotEmbedding (τ : B → FramedShape) (k : B → Fin 3) {l r : B → ℕ}
    (E : ∀ b,Fin (l b) ↪ Fin (r b)) (b : B) (j : Fin (l b+1)) :
    GramWickSlot (chronologicalGapEdges (E b) j).card ↪ GlobalSlots (productDegree τ k r) where
  toFun z := literalGramSlot τ k r b (chronologicalGapEmbedding (E b) j z.1.1) z.1.2
  inj' := by
    rintro ⟨⟨e,u⟩,a⟩ ⟨⟨f,v⟩,c⟩ h
    have hh:=congrArg (fun z : GlobalSlots (productDegree τ k r) => z.1) h
    have ht : (chronologicalGapEmbedding (E b) j e,u)=(chronologicalGapEmbedding (E b) j f,v):=
      Sum.inr.inj (eq_of_heq (Sigma.mk.inj_iff.mp hh).2)
    have he : e=f:=(chronologicalGapEmbedding (E b) j).injective (congrArg Prod.fst ht)
    have hu : u=v:=congrArg Prod.snd ht
    subst f
    subst v
    have ha : a=c:=Subsingleton.elim _ _
    subst c
    rfl

omit [Fintype B] in
theorem deletedGapSlotEmbedding_factor (τ : B → FramedShape) (k : B → Fin 3) {l r : B → ℕ}
    (E : ∀ b,Fin (l b) ↪ Fin (r b)) (b : B) (j : Fin (l b+1))
    (z : GramWickSlot (chronologicalGapEdges (E b) j).card) :
    (deletedGapSlotEmbedding τ k E b j z).1=
      ⟨b,Sum.inr (chronologicalGapEmbedding (E b) j z.1.1,z.1.2)⟩ := rfl

omit [Fintype B] in
theorem deletedGapSlotEmbedding_mate_closed (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l r : B → ℕ} (X : Word τ k next d m r) (Y : Word τ k next d m l)
    (E : ∀ b,Fin (l b) ↪ Fin (r b)) (hR : Retains τ k next X Y E)
    (hL : DeletedIntervals τ k X.1 E) (b : B) (j : Fin (l b+1))
    (z : GramWickSlot (chronologicalGapEdges (E b) j).card) :
    ∃ w,deletedGapSlotEmbedding τ k E b j w=X.1.val (deletedGapSlotEmbedding τ k E b j z) := by
  obtain ⟨f,v,hf,hmem⟩:=deleted_gap_mate τ k next X Y E hR hL b j
    (chronologicalGapEmbedding (E b) j z.1.1) (chronologicalGapEmbedding_mem (E b) j z.1.1) z.1.2
  have hr : f ∈ Set.range (chronologicalGapEmbedding (E b) j) := by
    rw [chronologicalGapEmbedding_range]
    exact hmem
  obtain ⟨a,rfl⟩:=hr
  refine ⟨⟨(a,v),⟨0,by change 0<1;omega⟩⟩,?_⟩
  exact (literalGramSlot_eq_of_factor τ k r _ b _ v hf).symm

end ProtectedFreeEar
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `gap_pairing` -/

section

/-! # The actual original raw pairing on every maximal deleted gap

Restriction keeps the literal sorted original factors and slot ordinals.
The local word is reconstructed from the SAME original mate equations;
zero defect and full independent leading fibers are separate obligations.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace ProtectedFreeEar
section Restrict
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
  {d m : ℕ} {l r : B → ℕ} (X : Word τ k next d m r) (Y : Word τ k next d m l)
  (E : ∀ b,Fin (l b) ↪ Fin (r b)) (hR : Retains τ k next X Y E)
  (hL : DeletedIntervals τ k X.1 E) (b : B) (j : Fin (l b+1))

noncomputable def deletedGapMate (z : GramWickSlot (chronologicalGapEdges (E b) j).card) :
    GramWickSlot (chronologicalGapEdges (E b) j).card :=
  Classical.choose (deletedGapSlotEmbedding_mate_closed τ k next X Y E hR hL b j z)

omit [Fintype B] in
theorem deletedGapMate_spec (z : GramWickSlot (chronologicalGapEdges (E b) j).card) :
    deletedGapSlotEmbedding τ k E b j (deletedGapMate τ k next X Y E hR hL b j z)=
      X.1.val (deletedGapSlotEmbedding τ k E b j z) :=
  Classical.choose_spec (deletedGapSlotEmbedding_mate_closed τ k next X Y E hR hL b j z)

omit [Fintype B] in
theorem deletedGapMate_involutive : Function.Involutive (deletedGapMate τ k next X Y E hR hL b j) := by
  intro z
  apply (deletedGapSlotEmbedding τ k E b j).injective
  rw [deletedGapMate_spec,deletedGapMate_spec,X.1.property.1]

noncomputable def deletedGapPerm : Equiv.Perm (GramWickSlot (chronologicalGapEdges (E b) j).card) :=
  Equiv.ofBijective (deletedGapMate τ k next X Y E hR hL b j)
    (deletedGapMate_involutive τ k next X Y E hR hL b j).bijective

noncomputable def deletedGapRawPairing : GramRawPairing (chronologicalGapEdges (E b) j).card := by
  refine ⟨deletedGapPerm τ k next X Y E hR hL b j,deletedGapMate_involutive τ k next X Y E hR hL b j,?_⟩
  intro z hz
  apply X.1.property.2 (deletedGapSlotEmbedding τ k E b j z)
  have h :=congrArg (fun f : GramTraceFactor (chronologicalGapEdges (E b) j).card =>
    (⟨b,Sum.inr (chronologicalGapEmbedding (E b) j f.1,f.2)⟩ : ProductFactor τ r)) hz
  exact (congrArg (fun z : GlobalSlots (productDegree τ k r) => z.1)
    (deletedGapMate_spec τ k next X Y E hR hL b j z)).symm.trans h

omit [Fintype B] in
theorem deletedGapRawPairing_mate (z : GramWickSlot (chronologicalGapEdges (E b) j).card) :
    deletedGapSlotEmbedding τ k E b j ((deletedGapRawPairing τ k next X Y E hR hL b j).val z)=
      X.1.val (deletedGapSlotEmbedding τ k E b j z) :=
  deletedGapMate_spec τ k next X Y E hR hL b j z

omit [Fintype B] in
theorem deletedGapRawPairing_unique (Q : GramRawPairing (chronologicalGapEdges (E b) j).card)
    (hQ : ∀ z,deletedGapSlotEmbedding τ k E b j (Q.val z)=
      X.1.val (deletedGapSlotEmbedding τ k E b j z)) :
    Q=deletedGapRawPairing τ k next X Y E hR hL b j := by
  apply Wick.Pairing.ext
  intro z
  apply (deletedGapSlotEmbedding τ k E b j).injective
  exact (hQ z).trans (deletedGapRawPairing_mate τ k next X Y E hR hL b j z).symm

end Restrict

section Normalized
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
  {d m : ℕ} (X : Configuration τ k next d m)

noncomputable def normalizedGapRawPairing (b : B) (j : Fin ((normalize τ k next X).1 b+1)) :
    GramRawPairing (chronologicalGapEdges (normalizedGapEdges τ k next X b) j).card :=
  deletedGapRawPairing τ k next X.2 (normalize τ k next X).2 (normalizedGapEdges τ k next X)
    (normalizedGapEdges_retains τ k next X) (normalizedGapEdges_deletedIntervals τ k next X) b j

theorem normalizedGapRawPairing_mate (b : B) (j : Fin ((normalize τ k next X).1 b+1))
    (z : GramWickSlot (chronologicalGapEdges (normalizedGapEdges τ k next X b) j).card) :
    deletedGapSlotEmbedding τ k (normalizedGapEdges τ k next X) b j
        ((normalizedGapRawPairing τ k next X b j).val z)=
      X.2.1.val (deletedGapSlotEmbedding τ k (normalizedGapEdges τ k next X) b j z) :=
  deletedGapRawPairing_mate τ k next X.2 (normalize τ k next X).2 (normalizedGapEdges τ k next X)
    (normalizedGapEdges_retains τ k next X) (normalizedGapEdges_deletedIntervals τ k next X) b j z

end Normalized
end ProtectedFreeEar
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
