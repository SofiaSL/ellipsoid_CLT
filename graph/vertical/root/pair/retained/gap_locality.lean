import graph.vertical.root.pair.free.ear

/-!
# Gap locality

This module collects the following parts, each in its own section:

- `slot_embeddings`: Literal retained original-slot maps for mixed-word pruning
- `gap_locality`: Actual chronological gap locality of deleted original mates
-/

/-! ## `slot_embeddings` -/

section

/-! # Literal retained original-slot maps for mixed-word pruning

A per-copy chronological edge embedding lifts to all original factors and
Hermite slot ordinals, fixing every source factor and retained mark.
Composition retains the actual original mate intertwining equation.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace ProtectedFreeEar

noncomputable def retainedFactorMap (τ : B → FramedShape) {l r : B → ℕ}
    (E : ∀ b,Fin (l b) ↪ Fin (r b)) : ProductFactor τ l ↪ ProductFactor τ r :=
  Function.Embedding.sigmaMap (Function.Embedding.refl B) (fun b =>
    Function.Embedding.sumMap (Function.Embedding.refl (VerticalRootPairWick.Factor (τ b)))
      (Function.Embedding.prodMap (E b) (Function.Embedding.refl (Fin 4))))

omit [Fintype B] in
theorem retainedFactorMap_degree (τ : B → FramedShape) (k : B → Fin 3) {l r : B → ℕ}
    (E : ∀ b,Fin (l b) ↪ Fin (r b)) (f : ProductFactor τ l) :
    productDegree τ k r (retainedFactorMap τ E f)=productDegree τ k l f := by
  rcases f with ⟨b,f⟩
  cases f <;> rfl

noncomputable def retainedSlotMap (τ : B → FramedShape) (k : B → Fin 3) {l r : B → ℕ}
    (E : ∀ b,Fin (l b) ↪ Fin (r b)) :
    GlobalSlots (productDegree τ k l) ↪ GlobalSlots (productDegree τ k r) :=
  Function.Embedding.sigmaMap (retainedFactorMap τ E)
    (fun f => (finCongr (retainedFactorMap_degree τ k E f).symm).toEmbedding)

omit [Fintype B] in
theorem retainedSlotMap_factor (τ : B → FramedShape) (k : B → Fin 3) {l r : B → ℕ}
    (E : ∀ b,Fin (l b) ↪ Fin (r b)) (z : GlobalSlots (productDegree τ k l)) :
    (retainedSlotMap τ k E z).1=retainedFactorMap τ E z.1 := rfl

omit [Fintype B] in
theorem retainedSlotMap_ordinal (τ : B → FramedShape) (k : B → Fin 3) {l r : B → ℕ}
    (E : ∀ b,Fin (l b) ↪ Fin (r b)) (z : GlobalSlots (productDegree τ k l)) :
    (retainedSlotMap τ k E z).2.val=z.2.val := rfl

omit [Fintype B] in
private theorem originalSlot_ext {τ : B → FramedShape} {k : B → Fin 3} {l : B → ℕ}
    (x y : GlobalSlots (productDegree τ k l)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨x,r⟩
  rcases y with ⟨y,s⟩
  change x=y at hf
  subst y
  have he : r=s:=Fin.ext hv
  subst s
  rfl

omit [Fintype B] in
theorem retainedFactorMap_comp (τ : B → FramedShape) {l r s : B → ℕ}
    (E : ∀ b,Fin (r b) ↪ Fin (s b)) (F : ∀ b,Fin (l b) ↪ Fin (r b)) (f : ProductFactor τ l) :
    retainedFactorMap τ E (retainedFactorMap τ F f)=retainedFactorMap τ (fun b => (F b).trans (E b)) f := by
  rcases f with ⟨b,f⟩
  cases f <;> rfl

omit [Fintype B] in
theorem retainedSlotMap_comp (τ : B → FramedShape) (k : B → Fin 3) {l r s : B → ℕ}
    (E : ∀ b,Fin (r b) ↪ Fin (s b)) (F : ∀ b,Fin (l b) ↪ Fin (r b))
    (z : GlobalSlots (productDegree τ k l)) :
    retainedSlotMap τ k E (retainedSlotMap τ k F z)=retainedSlotMap τ k (fun b => (F b).trans (E b)) z := by
  apply originalSlot_ext
  · exact retainedFactorMap_comp τ E F z.1
  · rfl

omit [Fintype B] in
theorem retainedSlotMap_refl (τ : B → FramedShape) (k : B → Fin 3) {l : B → ℕ}
    (z : GlobalSlots (productDegree τ k l)) : retainedSlotMap τ k (fun b => Function.Embedding.refl (Fin (l b))) z=z := by
  apply originalSlot_ext
  · rcases z with ⟨⟨b,f⟩,u⟩;cases f <;> rfl
  · rfl

noncomputable def slotLengthEquiv (τ : B → FramedShape) (k : B → Fin 3) {l r : B → ℕ}
    (h : l=r) : GlobalSlots (productDegree τ k l) ≃ GlobalSlots (productDegree τ k r) :=
  Equiv.cast (congrArg (fun a => GlobalSlots (productDegree τ k a)) h)

noncomputable def factorLengthEquiv (τ : B → FramedShape) {l r : B → ℕ}
    (h : l=r) : ProductFactor τ l ≃ ProductFactor τ r := Equiv.cast (congrArg (ProductFactor τ) h)

omit [Fintype B] in
theorem slotLengthEquiv_factor (τ : B → FramedShape) (k : B → Fin 3) {l r : B → ℕ}
    (h : l=r) (z : GlobalSlots (productDegree τ k l)) :
    (slotLengthEquiv τ k h z).1=factorLengthEquiv τ h z.1 := by cases h;rfl

omit [Fintype B] in
theorem slotLengthEquiv_ordinal (τ : B → FramedShape) (k : B → Fin 3) {l r : B → ℕ}
    (h : l=r) (z : GlobalSlots (productDegree τ k l)) :
    (slotLengthEquiv τ k h z).2.val=z.2.val := by cases h;rfl

omit [Fintype B] in
theorem factorLengthEquiv_source (τ : B → FramedShape) {l r : B → ℕ} (h : l=r)
    (b : B) (f : VerticalRootPairWick.Factor (τ b)) :
    factorLengthEquiv τ h ⟨b,Sum.inl f⟩=⟨b,Sum.inl f⟩ := by cases h;rfl

omit [Fintype B] in
theorem factorLengthEquiv_gram (τ : B → FramedShape) {l r : B → ℕ} (h : l=r)
    (b : B) (e : Fin (l b)) (u : Fin 4) :
    factorLengthEquiv τ h ⟨b,Sum.inr (e,u)⟩=⟨b,Sum.inr (Fin.cast (congrFun h b) e,u)⟩ := by cases h;rfl

omit [Fintype B] in
theorem wordCast_raw_inverse (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l r : B → ℕ} (h : l=r) (X : Word τ k next d m r)
    (z : GlobalSlots (productDegree τ k l)) :
    X.1.val (slotLengthEquiv τ k h z)=
      slotLengthEquiv τ k h ((wordCast τ k next h.symm X).1.val z) := by cases h;rfl

def Retains (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ} {l r : B → ℕ}
    (X : Word τ k next d m r) (Y : Word τ k next d m l) (E : ∀ b,Fin (l b) ↪ Fin (r b)) : Prop :=
  ∀ z, X.1.val (retainedSlotMap τ k E z)=retainedSlotMap τ k E (Y.1.val z)

omit [Fintype B] in
theorem Retains.comp (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l r s : B → ℕ} {X : Word τ k next d m s} {U : Word τ k next d m r}
    {Y : Word τ k next d m l} {E : ∀ b,Fin (r b) ↪ Fin (s b)} {F : ∀ b,Fin (l b) ↪ Fin (r b)}
    (hE : Retains τ k next X U E) (hF : Retains τ k next U Y F) :
    Retains τ k next X Y (fun b => (F b).trans (E b)) := by
  intro z
  calc
    X.1.val (retainedSlotMap τ k (fun b => (F b).trans (E b)) z)=
        X.1.val (retainedSlotMap τ k E (retainedSlotMap τ k F z)) :=
      congrArg X.1.val (retainedSlotMap_comp τ k E F z).symm
    _=retainedSlotMap τ k E (U.1.val (retainedSlotMap τ k F z)) := hE _
    _=retainedSlotMap τ k E (retainedSlotMap τ k F (Y.1.val z)) := congrArg (retainedSlotMap τ k E) (hF z)
    _=retainedSlotMap τ k (fun b => (F b).trans (E b)) (Y.1.val z) := retainedSlotMap_comp τ k E F _

end ProtectedFreeEar
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `gap_locality` -/

section

/-! # Actual chronological gap locality of deleted original mates

This property distinguishes individual chronological gaps from the total
deleted range. It is closed under genuine increasing retained subwords.
No leading classification or independent interval family is asserted.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace ProtectedFreeEar

/-- Every deleted slot and its original mate lie in one copy and on the
same side of every retained chronological edge. -/
def DeletedIntervals (τ : B → FramedShape) (k : B → Fin 3) {l r : B → ℕ}
    (P : RawPairing τ k r) (E : ∀ b,Fin (l b) ↪ Fin (r b)) : Prop :=
  ∀ z : GlobalSlots (productDegree τ k r), z ∉ Set.range (retainedSlotMap τ k E) →
    ∃ (b : B) (e f : Fin (r b)) (u v : Fin 4),
      z.1=⟨b,Sum.inr (e,u)⟩ ∧ (P.val z).1=⟨b,Sum.inr (f,v)⟩ ∧
        ∀ a : Fin (l b), E b a< e ↔ E b a< f

omit [Fintype B] in
private theorem retained_factor_gram (τ : B → FramedShape) (k : B → Fin 3) {l r : B → ℕ}
    (E : ∀ b,Fin (l b) ↪ Fin (r b)) (z : GlobalSlots (productDegree τ k l))
    (b : B) (e : Fin (l b)) (u : Fin 4) (hz : z.1=⟨b,Sum.inr (e,u)⟩) :
    (retainedSlotMap τ k E z).1=⟨b,Sum.inr (E b e,u)⟩ := by
  rw [retainedSlotMap_factor,hz]
  rfl

omit [Fintype B] in
theorem DeletedIntervals.refl (τ : B → FramedShape) (k : B → Fin 3) {l : B → ℕ}
    (P : RawPairing τ k l) :
    DeletedIntervals τ k P (fun b => Function.Embedding.refl (Fin (l b))) := by
  intro z hz
  exact False.elim (hz ⟨z,retainedSlotMap_refl τ k z⟩)

theorem DeletedIntervals.comp (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l r s : B → ℕ} {X : Word τ k next d m s} {U : Word τ k next d m r}
    {E : ∀ b,Fin (r b) ↪ Fin (s b)} {F : ∀ b,Fin (l b) ↪ Fin (r b)}
    (hE : Retains τ k next X U E) (hMono : ∀ b,StrictMono (E b))
    (hLocalE : DeletedIntervals τ k X.1 E) (hLocalF : DeletedIntervals τ k U.1 F) :
    DeletedIntervals τ k X.1 (fun b => (F b).trans (E b)) := by
  intro z hz
  by_cases hze : z ∈ Set.range (retainedSlotMap τ k E)
  · obtain ⟨w,rfl⟩:=hze
    have hw : w ∉ Set.range (retainedSlotMap τ k F) := by
      rintro ⟨a,rfl⟩
      exact hz ⟨a,(retainedSlotMap_comp τ k E F a).symm⟩
    obtain ⟨b,e,f,u,v,he,hf,hgap⟩:=hLocalF w hw
    refine ⟨b,E b e,E b f,u,v,retained_factor_gram τ k E w b e u he,?_,?_⟩
    · rw [hE w]
      exact retained_factor_gram τ k E (U.1.val w) b f v hf
    · intro a
      exact ((hMono b).lt_iff_lt).trans ((hgap a).trans ((hMono b).lt_iff_lt).symm)
  · obtain ⟨b,e,f,u,v,he,hf,hgap⟩:=hLocalE z hze
    exact ⟨b,e,f,u,v,he,hf,fun a => hgap (F b a)⟩

end ProtectedFreeEar
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
