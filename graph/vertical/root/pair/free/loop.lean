import graph.vertical.root.pair.free.loop_raw
import graph.vertical.root.pair.free.loop_identification
import graph.vertical.root.pair.free.bubble
import graph.offdiag.gram.fresh.sample_restriction

/-!
# Loop

This module collects the following parts, each in its own section:

- `loop_erasure`: Actual generated one-edge loop erasure and full raw reconstruction
- `loop_circles`: Literal physical-circle split of an inserted free bubble
- `loop_circle_transport`: Circle transport of every original factor under free-bubble insertion
- `loop_circle_kernel`: Exact generated-circle quotient of the actual one-edge primitive
- `loop_rows`: Physical sample-position collapse of a genuine free loop
-/

/-! ## `loop_erasure` -/

section

/-! # Actual generated one-edge loop erasure and full raw reconstruction

Singleton generated coordinate classes force the four original loop
mates. Restricting the genuine raw pairing through its literal edge gap
then yields a proper shorter word and reconstructs the whole original.
The attachment sample may be an original source or retained root class.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeLoop

noncomputable def upperEdge (l : B → ℕ) (b : B) (p : Fin (l b+1)) (e : Fin 1) :
    Fin (growLength l b b) := Fin.cast (growLength_same l b).symm (newEdge p e)

@[simp] theorem upperEdge_val (l : B → ℕ) (b : B) (p : Fin (l b+1)) (e : Fin 1) :
    (upperEdge l b p e).val=p.val+e.val := rfl

private theorem factorCast_gram (τ : FramedShape) {n r : ℕ} (h : n=r)
    (e : Fin n) (u : Fin 4) :
    cast (congrArg (Factor τ) h) (Sum.inr (e,u)) = Sum.inr (Fin.cast h e,u) := by
  cases h
  rfl

theorem factorEquiv_new_literal (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (e : Fin 1) (u : Fin 4) :
    factorEquiv τ l b p (Sum.inr (e,u)) = ⟨b,Sum.inr (upperEdge l b p e,u)⟩ := by
  rw [factorEquiv_new]
  change (⟨b,cast _ (localFactorEquiv (τ b) p (Sum.inr (e,u)))⟩ : ProductFactor τ (growLength l b)) = _
  rw [localFactorEquiv_new]
  exact congrArg (fun f : Factor (τ b) (growLength l b b) =>
    (⟨b,f⟩ : ProductFactor τ (growLength l b)))
      (factorCast_gram (τ b) (growLength_same l b).symm (newEdge p e) u)

theorem slotEquiv_new_ordinal (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (z : GramWickSlot 1) :
    (slotEquiv τ k l b p (Sum.inr z)).2.val = z.2.val := rfl

private theorem loopSlot_ext {τ : B → FramedShape} {k : B → Fin 3} {l : B → ℕ}
    (x y : GlobalSlots (productDegree τ k l)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨x,r⟩
  rcases y with ⟨y,s⟩
  change x=y at hf
  subst y
  have he : r=s := Fin.ext hv
  subst s
  rfl

theorem slotEquiv_new_outgoing (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (e : Fin 1) (u : Fin 2) :
    slotEquiv τ k l b p (Sum.inr (gramOutgoingSlot e u)) =
      freeOutgoingSlot τ k (growLength l b) b (upperEdge l b p e) u := by
  apply loopSlot_ext
  · rw [slotEquiv_new_factor]
    fin_cases u <;> exact factorEquiv_new_literal τ l b p e _
  · rw [slotEquiv_new_ordinal]
    rfl

theorem slotEquiv_new_incoming (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (e : Fin 1) (u : Fin 2) :
    slotEquiv τ k l b p (Sum.inr (gramIncomingSlot e u)) =
      gramEdgeRightSlot τ k (growLength l b) b (upperEdge l b p e) u := by
  apply loopSlot_ext
  · rw [slotEquiv_new_factor]
    fin_cases u <;> exact factorEquiv_new_literal τ l b p e _
  · rw [slotEquiv_new_ordinal]
    rfl

section Restriction
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B) (p : Fin (l b+1))
  (Q : RawPairing τ k (growLength l b)) (hnew : ∀ z : GramWickSlot 1, Q.val (slotEquiv τ k l b p (Sum.inr z)) =
    slotEquiv τ k l b p (Sum.inr (gramOneLoopRawPairing.val z)))

include hnew in
private theorem oldMate_exists (z : GlobalSlots (productDegree τ k l)) :
    ∃ y : GlobalSlots (productDegree τ k l),
      Q.val (slotEquiv τ k l b p (Sum.inl z)) = slotEquiv τ k l b p (Sum.inl y) := by
  obtain ⟨x,hx⟩ := (slotEquiv τ k l b p).surjective (Q.val (slotEquiv τ k l b p (Sum.inl z)))
  cases x with
  | inl y => exact ⟨y,hx.symm⟩
  | inr y =>
    have he : slotEquiv τ k l b p (Sum.inr (gramOneLoopRawPairing.val y)) =
        slotEquiv τ k l b p (Sum.inl z) :=
      (hnew y).symm.trans ((congrArg Q.val hx).trans (Q.property.1 _))
    have hf := (slotEquiv τ k l b p).injective he
    cases hf

private noncomputable def oldMate (z : GlobalSlots (productDegree τ k l)) :
    GlobalSlots (productDegree τ k l) :=
  Classical.choose (oldMate_exists τ k l b p Q hnew z)

private theorem oldMate_spec (z : GlobalSlots (productDegree τ k l)) :
    Q.val (slotEquiv τ k l b p (Sum.inl z)) =
      slotEquiv τ k l b p (Sum.inl (oldMate τ k l b p Q hnew z)) :=
  Classical.choose_spec (oldMate_exists τ k l b p Q hnew z)

private theorem oldMate_involutive : Function.Involutive (oldMate τ k l b p Q hnew) := by
  intro z
  have he : slotEquiv τ k l b p (Sum.inl (oldMate τ k l b p Q hnew
      (oldMate τ k l b p Q hnew z))) = slotEquiv τ k l b p (Sum.inl z) :=
    (oldMate_spec τ k l b p Q hnew _).symm.trans
      ((congrArg Q.val (oldMate_spec τ k l b p Q hnew z)).symm.trans (Q.property.1 _))
  exact Sum.inl.inj ((slotEquiv τ k l b p).injective he)

private noncomputable def oldRaw : RawPairing τ k l := by
  let e : Equiv.Perm (GlobalSlots (productDegree τ k l)) := {
    toFun := oldMate τ k l b p Q hnew
    invFun := oldMate τ k l b p Q hnew
    left_inv := oldMate_involutive τ k l b p Q hnew
    right_inv := oldMate_involutive τ k l b p Q hnew }
  refine ⟨e,oldMate_involutive τ k l b p Q hnew,?_⟩
  intro z hz
  apply Q.property.2 (slotEquiv τ k l b p (Sum.inl z))
  calc
    (Q.val (slotEquiv τ k l b p (Sum.inl z))).1 =
        (slotEquiv τ k l b p (Sum.inl (oldMate τ k l b p Q hnew z))).1 :=
      congrArg Sigma.fst (oldMate_spec τ k l b p Q hnew z)
    _ = factorEquiv τ l b p (Sum.inl (oldMate τ k l b p Q hnew z).1) :=
      slotEquiv_old_factor τ k l b p _
    _ = factorEquiv τ l b p (Sum.inl z.1) :=
      congrArg (fun f => factorEquiv τ l b p (Sum.inl f)) hz
    _ = (slotEquiv τ k l b p (Sum.inl z)).1 := (slotEquiv_old_factor τ k l b p z).symm

private theorem oldRaw_mate (z : GlobalSlots (productDegree τ k l)) :
    Q.val (slotEquiv τ k l b p (Sum.inl z)) =
      slotEquiv τ k l b p (Sum.inl ((oldRaw τ k l b p Q hnew).val z)) :=
  oldMate_spec τ k l b p Q hnew z

private theorem raw_rebuild : rawInsert τ k l b p (oldRaw τ k l b p Q hnew) = Q := by
  apply Wick.Pairing.ext
  intro z
  obtain ⟨x,rfl⟩ := (slotEquiv τ k l b p).surjective z
  cases x with
  | inl x =>
    exact (rawInsert_old τ k l b p (oldRaw τ k l b p Q hnew) x).trans
      (oldRaw_mate τ k l b p Q hnew x).symm
  | inr x => exact (rawInsert_new τ k l b p (oldRaw τ k l b p Q hnew) x).trans (hnew x).symm
end Restriction

section Actual
variable [Fintype B] (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
  (b : B) (p : Fin (l b+1)) (next : B → B) (Q : RawPairing τ k (growLength l b))
  (hs : ∀ u : Fin 2, ∀ x : PhysicalCircle τ (growLength l b),
    (generatedCircleSetoid τ k (growLength l b) next Q).r x
      (Sum.inr (Sum.inr ⟨b,upperEdge l b p 0,u⟩)) →
        x=Sum.inr (Sum.inr ⟨b,upperEdge l b p 0,u⟩))

include hs in
omit [Fintype B] in
theorem actual_loop_new_mates (z : GramWickSlot 1) :
    Q.val (slotEquiv τ k l b p (Sum.inr z)) =
      slotEquiv τ k l b p (Sum.inr (gramOneLoopRawPairing.val z)) := by
  obtain ⟨⟨⟨e,s⟩,u⟩,rfl⟩ := (gramEndpointSlotEquiv 1).surjective z
  fin_cases e
  fin_cases s
  · change Q.val (slotEquiv τ k l b p (Sum.inr (gramOutgoingSlot 0 u))) =
      slotEquiv τ k l b p (Sum.inr (gramOneLoopRawPairing.val (gramOutgoingSlot 0 u)))
    rw [gramOneLoopRawPairing_outgoing,slotEquiv_new_outgoing,slotEquiv_new_incoming]
    exact free_loop_left_mate τ k (growLength l b) next Q b (upperEdge l b p 0) hs u
  · change Q.val (slotEquiv τ k l b p (Sum.inr (gramIncomingSlot 0 u))) =
      slotEquiv τ k l b p (Sum.inr (gramOneLoopRawPairing.val (gramIncomingSlot 0 u)))
    rw [gramOneLoopRawPairing_incoming,slotEquiv_new_incoming,slotEquiv_new_outgoing]
    exact free_loop_right_mate τ k (growLength l b) next Q b (upperEdge l b p 0) hs u

noncomputable def erasedRaw : RawPairing τ k l :=
  oldRaw τ k l b p Q (actual_loop_new_mates τ k l b p next Q hs)

include hs in
omit [Fintype B] in
theorem erasedRaw_mate (z : GlobalSlots (productDegree τ k l)) :
    Q.val (slotEquiv τ k l b p (Sum.inl z)) =
      slotEquiv τ k l b p (Sum.inl ((erasedRaw τ k l b p next Q hs).val z)) :=
  oldRaw_mate τ k l b p Q _ z

include hs in
omit [Fintype B] in
theorem erasedRaw_rebuild : rawInsert τ k l b p (erasedRaw τ k l b p next Q hs)=Q :=
  raw_rebuild τ k l b p Q _
end Actual

end FreeLoop
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `loop_circles` -/

section

/-! # Literal physical-circle split of an inserted free bubble

All stationary source/outer circles stay literal. The two new physical
Gram circles are separate occurrences before taking the generated mate
quotient. Numerical labels are not identified with physical occurrences.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeLoop

def localCirclesEquiv (τ : B → FramedShape) (l : B → ℕ) :
    (Σ b, FreeBubble.LocalCircle (τ b) (l b)) ≃ PhysicalCircle τ l where
  toFun x := match x with
    | ⟨b,Sum.inl (Sum.inl c)⟩ => Sum.inl ⟨b,c⟩
    | ⟨b,Sum.inl (Sum.inr u)⟩ => Sum.inr (Sum.inl (b,u))
    | ⟨b,Sum.inr (e,u)⟩ => Sum.inr (Sum.inr ⟨b,e,u⟩)
  invFun x := match x with
    | Sum.inl ⟨b,c⟩ => ⟨b,Sum.inl (Sum.inl c)⟩
    | Sum.inr (Sum.inl (b,u)) => ⟨b,Sum.inl (Sum.inr u)⟩
    | Sum.inr (Sum.inr ⟨b,e,u⟩) => ⟨b,Sum.inr (e,u)⟩
  left_inv x := by rcases x with ⟨b,(c | u) | ⟨e,u⟩⟩ <;> rfl
  right_inv x := by rcases x with ⟨b,c⟩ | (⟨b,u⟩ | ⟨b,e,u⟩) <;> rfl

noncomputable def localCircleEquiv (τ : FramedShape) {n : ℕ} (p : Fin (n+1)) :
    FreeBubble.LocalCircle τ n ⊕ GramCoordinateOccurrence 1 ≃ FreeBubble.LocalCircle τ (n+1) :=
  (Equiv.sumAssoc (Fin (τ.interior+4) ⊕ Fin 2) (Fin n × Fin 2) (Fin 1 × Fin 2)).trans
    (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumProdDistrib (Fin n) (Fin 1) (Fin 2)).symm.trans
      (Equiv.prodCongr (edgeEquiv p) (Equiv.refl _))))

theorem localCircleEquiv_source (τ : FramedShape) {n : ℕ} (p : Fin (n+1)) (c : Fin (τ.interior+4)) :
    localCircleEquiv τ p (Sum.inl (Sum.inl (Sum.inl c))) = Sum.inl (Sum.inl c) := rfl

theorem localCircleEquiv_outer (τ : FramedShape) {n : ℕ} (p : Fin (n+1)) (u : Fin 2) :
    localCircleEquiv τ p (Sum.inl (Sum.inl (Sum.inr u))) = Sum.inl (Sum.inr u) := rfl

theorem localCircleEquiv_old (τ : FramedShape) {n : ℕ} (p : Fin (n+1)) (e : Fin n) (u : Fin 2) :
    localCircleEquiv τ p (Sum.inl (Sum.inr (e,u))) = Sum.inr (oldEdge p e,u) := rfl

theorem localCircleEquiv_new (τ : FramedShape) {n : ℕ} (p : Fin (n+1)) (e : Fin 1) (u : Fin 2) :
    localCircleEquiv τ p (Sum.inr (e,u)) = Sum.inr (newEdge p e,u) := rfl

private noncomputable def circleSigmaSelected (α : B → Type*) (b : B) :
    (Σ c, α c) ≃ α b ⊕ (Σ c : {c : B // c ≠ b}, α c.val) where
  toFun x := if h : x.1=b then Sum.inl (h ▸ x.2) else Sum.inr ⟨⟨x.1,h⟩,x.2⟩
  invFun x := match x with | Sum.inl y => ⟨b,y⟩ | Sum.inr y => ⟨y.1.val,y.2⟩
  left_inv x := by rcases x with ⟨c,x⟩;by_cases h:c=b;subst c;simp; simp [h]
  right_inv x := by
    cases x with
    | inl x => simp
    | inr x => rcases x with ⟨⟨c,hc⟩,x⟩;simp [hc]

private theorem circleSigmaSelected_same (α : B → Type*) (b : B) (x : α b) :
    circleSigmaSelected α b ⟨b,x⟩ = Sum.inl x := by simp [circleSigmaSelected]

private theorem circleSigmaSelected_other (α : B → Type*) (b c : B) (hc : c ≠ b) (x : α c) :
    circleSigmaSelected α b ⟨c,x⟩ = Sum.inr ⟨⟨c,hc⟩,x⟩ := by simp [circleSigmaSelected,hc]

private def circleSumMoveRight (α β ν : Type*) : (α ⊕ β) ⊕ ν ≃ (α ⊕ ν) ⊕ β where
  toFun x := match x with
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr b) => Sum.inr b
    | Sum.inr v => Sum.inl (Sum.inr v)
  invFun x := match x with
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr v) => Sum.inr v
    | Sum.inr b => Sum.inl (Sum.inr b)
  left_inv x := by rcases x with (a | b) | v <;> rfl
  right_inv x := by rcases x with (a | v) | b <;> rfl

private noncomputable def circleSigmaSplice (α β : B → Type*) (b : B) (ν : Type*)
    (e : α b ⊕ ν ≃ β b) (f : ∀ c : {c : B // c ≠ b}, α c.val ≃ β c.val) :
    (Σ c, α c) ⊕ ν ≃ Σ c, β c :=
  (Equiv.sumCongr (circleSigmaSelected α b) (Equiv.refl _)).trans
    ((circleSumMoveRight _ _ _).trans
      ((Equiv.sumCongr e (Equiv.sigmaCongrRight f)).trans (circleSigmaSelected β b).symm))

private theorem circleSigmaSplice_same (α β : B → Type*) (b : B) (ν : Type*)
    (e : α b ⊕ ν ≃ β b) (f : ∀ c : {c : B // c ≠ b}, α c.val ≃ β c.val) (x : α b) :
    circleSigmaSplice α β b ν e f (Sum.inl ⟨b,x⟩) = ⟨b,e (Sum.inl x)⟩ := by
  simp only [circleSigmaSplice,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,circleSigmaSelected_same]
  rfl

private theorem circleSigmaSplice_other (α β : B → Type*) (b c : B) (hc : c ≠ b) (ν : Type*)
    (e : α b ⊕ ν ≃ β b) (f : ∀ c : {c : B // c ≠ b}, α c.val ≃ β c.val) (x : α c) :
    circleSigmaSplice α β b ν e f (Sum.inl ⟨c,x⟩) = ⟨c,f ⟨c,hc⟩ x⟩ := by
  simp only [circleSigmaSplice,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,circleSigmaSelected_other α b c hc]
  rfl

private theorem circleSigmaSplice_new (α β : B → Type*) (b : B) (ν : Type*)
    (e : α b ⊕ ν ≃ β b) (f : ∀ c : {c : B // c ≠ b}, α c.val ≃ β c.val) (x : ν) :
    circleSigmaSplice α β b ν e f (Sum.inr x) = ⟨b,e (Sum.inr x)⟩ := rfl


private noncomputable def selectedCircleEquiv (τ : B → FramedShape) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) :
    FreeBubble.LocalCircle (τ b) (l b) ⊕ GramCoordinateOccurrence 1 ≃ FreeBubble.LocalCircle (τ b) (growLength l b b) :=
  (localCircleEquiv (τ b) p).trans (Equiv.cast (by rw [growLength_same]))

private noncomputable def otherCircleEquiv (τ : B → FramedShape) (l : B → ℕ)
    (b : B) (c : {c : B // c ≠ b}) : FreeBubble.LocalCircle (τ c.val) (l c.val) ≃
      FreeBubble.LocalCircle (τ c.val) (growLength l b c.val) :=
  Equiv.cast (by rw [growLength_other l b c.val c.property])

noncomputable def circleEquiv (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1)) :
    PhysicalCircle τ l ⊕ GramCoordinateOccurrence 1 ≃ PhysicalCircle τ (growLength l b) :=
  (Equiv.sumCongr (localCirclesEquiv τ l).symm (Equiv.refl _)).trans
    ((circleSigmaSplice (fun c => FreeBubble.LocalCircle (τ c) (l c))
      (fun c => FreeBubble.LocalCircle (τ c) (growLength l b c)) b (GramCoordinateOccurrence 1)
      (selectedCircleEquiv τ l b p) (otherCircleEquiv τ l b)).trans
        (localCirclesEquiv τ (growLength l b)))

theorem circleEquiv_same_local (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (x : FreeBubble.LocalCircle (τ b) (l b)) :
    circleEquiv τ l b p (Sum.inl (localCirclesEquiv τ l ⟨b,x⟩)) =
      localCirclesEquiv τ (growLength l b) ⟨b,
        cast (congrArg (FreeBubble.LocalCircle (τ b)) (growLength_same l b).symm)
          (localCircleEquiv (τ b) p (Sum.inl x))⟩ := by
  simp only [circleEquiv,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,
    Equiv.symm_apply_apply]
  rw [circleSigmaSplice_same]
  rfl

theorem circleEquiv_other_local (τ : B → FramedShape) (l : B → ℕ) (b c : B) (hc : c ≠ b)
    (p : Fin (l b+1)) (x : FreeBubble.LocalCircle (τ c) (l c)) :
    circleEquiv τ l b p (Sum.inl (localCirclesEquiv τ l ⟨c,x⟩)) =
      localCirclesEquiv τ (growLength l b) ⟨c,
        cast (congrArg (FreeBubble.LocalCircle (τ c)) (growLength_other l b c hc).symm) x⟩ := by
  simp only [circleEquiv,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,
    Equiv.symm_apply_apply]
  rw [circleSigmaSplice_other _ _ b c hc]
  rfl

private theorem circleCast_source (τ : FramedShape) {n r : ℕ} (h : n=r) (c : Fin (τ.interior+4)) :
    cast (congrArg (FreeBubble.LocalCircle τ) h) (Sum.inl (Sum.inl c)) = Sum.inl (Sum.inl c) := by cases h;rfl

private theorem circleCast_outer (τ : FramedShape) {n r : ℕ} (h : n=r) (u : Fin 2) :
    cast (congrArg (FreeBubble.LocalCircle τ) h) (Sum.inl (Sum.inr u)) = Sum.inl (Sum.inr u) := by cases h;rfl

private theorem circleCast_gram (τ : FramedShape) {n r : ℕ} (h : n=r) (e : Fin n) (u : Fin 2) :
    cast (congrArg (FreeBubble.LocalCircle τ) h) (Sum.inr (e,u)) = Sum.inr (Fin.cast h e,u) := by cases h;rfl

theorem circleEquiv_source (τ : B → FramedShape) (l : B → ℕ) (b c : B)
    (p : Fin (l b+1)) (u : Fin ((τ c).interior+4)) :
    circleEquiv τ l b p (Sum.inl (Sum.inl ⟨c,u⟩)) = Sum.inl ⟨c,u⟩ := by
  by_cases hc : c=b
  · subst c
    change localCirclesEquiv τ (growLength l b)
      (circleSigmaSplice (fun c => FreeBubble.LocalCircle (τ c) (l c)) (fun c => FreeBubble.LocalCircle (τ c) (growLength l b c)) b (GramCoordinateOccurrence 1) (selectedCircleEquiv τ l b p) (otherCircleEquiv τ l b) (Sum.inl ⟨b,Sum.inl (Sum.inl u)⟩)) = _
    rw [circleSigmaSplice_same]
    change localCirclesEquiv τ (growLength l b) ⟨b,cast _
      (localCircleEquiv (τ b) p (Sum.inl (Sum.inl (Sum.inl u))))⟩ = _
    rw [localCircleEquiv_source,circleCast_source (τ b) (growLength_same l b).symm]
    rfl
  · change localCirclesEquiv τ (growLength l b)
      (circleSigmaSplice (fun c => FreeBubble.LocalCircle (τ c) (l c)) (fun c => FreeBubble.LocalCircle (τ c) (growLength l b c)) b (GramCoordinateOccurrence 1) (selectedCircleEquiv τ l b p) (otherCircleEquiv τ l b) (Sum.inl ⟨c,Sum.inl (Sum.inl u)⟩)) = _
    rw [circleSigmaSplice_other _ _ b c hc]
    change localCirclesEquiv τ (growLength l b) ⟨c,cast _ (Sum.inl (Sum.inl u))⟩ = _
    rw [circleCast_source (τ c) (growLength_other l b c hc).symm]
    rfl

theorem circleEquiv_outer (τ : B → FramedShape) (l : B → ℕ) (b c : B)
    (p : Fin (l b+1)) (u : Fin 2) :
    circleEquiv τ l b p (Sum.inl (Sum.inr (Sum.inl (c,u)))) = Sum.inr (Sum.inl (c,u)) := by
  by_cases hc : c=b
  · subst c
    change localCirclesEquiv τ (growLength l b)
      (circleSigmaSplice (fun c => FreeBubble.LocalCircle (τ c) (l c)) (fun c => FreeBubble.LocalCircle (τ c) (growLength l b c)) b (GramCoordinateOccurrence 1) (selectedCircleEquiv τ l b p) (otherCircleEquiv τ l b) (Sum.inl ⟨b,Sum.inl (Sum.inr u)⟩)) = _
    rw [circleSigmaSplice_same]
    change localCirclesEquiv τ (growLength l b) ⟨b,cast _
      (localCircleEquiv (τ b) p (Sum.inl (Sum.inl (Sum.inr u))))⟩ = _
    rw [localCircleEquiv_outer,circleCast_outer (τ b) (growLength_same l b).symm]
    rfl
  · change localCirclesEquiv τ (growLength l b)
      (circleSigmaSplice (fun c => FreeBubble.LocalCircle (τ c) (l c)) (fun c => FreeBubble.LocalCircle (τ c) (growLength l b c)) b (GramCoordinateOccurrence 1) (selectedCircleEquiv τ l b p) (otherCircleEquiv τ l b) (Sum.inl ⟨c,Sum.inl (Sum.inr u)⟩)) = _
    rw [circleSigmaSplice_other _ _ b c hc]
    change localCirclesEquiv τ (growLength l b) ⟨c,cast _ (Sum.inl (Sum.inr u))⟩ = _
    rw [circleCast_outer (τ c) (growLength_other l b c hc).symm]
    rfl

theorem circleEquiv_new (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (e : Fin 1) (u : Fin 2) :
    circleEquiv τ l b p (Sum.inr (e,u)) = Sum.inr (Sum.inr ⟨b,upperEdge l b p e,u⟩) := by
  change localCirclesEquiv τ (growLength l b)
    (circleSigmaSplice (fun c => FreeBubble.LocalCircle (τ c) (l c)) (fun c => FreeBubble.LocalCircle (τ c) (growLength l b c)) b (GramCoordinateOccurrence 1) (selectedCircleEquiv τ l b p) (otherCircleEquiv τ l b) (Sum.inr (e,u))) = _
  rw [circleSigmaSplice_new]
  change localCirclesEquiv τ (growLength l b) ⟨b,cast _
    (localCircleEquiv (τ b) p (Sum.inr (e,u)))⟩ = _
  rw [localCircleEquiv_new,circleCast_gram]
  rfl

end FreeLoop
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `loop_circle_transport` -/

section

/-! # Circle transport of every original factor under free-bubble insertion

The literal physical-circle chart commutes with each original slot map.
This includes all source circles and actual outer trace circles; no
numerical label or generated-kernel compatibility is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeLoop

def localFactorCircle (τ : FramedShape) (n : ℕ) : Factor τ n → FreeBubble.LocalCircle τ n
  | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl x.2.succ.succ)
  | Sum.inl (Sum.inr u) => if hu : u.val < 2 then Sum.inl (Sum.inr ⟨u.val,hu⟩)
      else Sum.inl (Sum.inl ⟨u.val-2,by have h:=u.isLt;omega⟩)
  | Sum.inr x => Sum.inr (x.1,⟨x.2.val%2,Nat.mod_lt _ (by omega)⟩)

theorem localCirclesEquiv_factor (τ : B → FramedShape) (l : B → ℕ) (f : ProductFactor τ l) :
    localCirclesEquiv τ l ⟨f.1,localFactorCircle (τ f.1) (l f.1) f.2⟩ = factorCircle τ l f := by
  rcases f with ⟨b,f⟩
  cases f with
  | inl f =>
    cases f with
    | inl x => rfl
    | inr u => fin_cases u <;> rfl
  | inr x => rcases x with ⟨e,u⟩;fin_cases u <;> rfl

private theorem localFactorCircle_cast (τ : FramedShape) {n r : ℕ} (h : n=r) (f : Factor τ n) :
    localFactorCircle τ r (cast (congrArg (Factor τ) h) f) =
      cast (congrArg (FreeBubble.LocalCircle τ) h) (localFactorCircle τ n f) := by cases h;rfl

private theorem localFactorCircle_insert_old (τ : FramedShape) {n : ℕ} (p : Fin (n+1))
    (f : Factor τ n) :
    localFactorCircle τ (n+1) (localFactorEquiv τ p (Sum.inl f)) =
      localCircleEquiv τ p (Sum.inl (localFactorCircle τ n f)) := by
  cases f with
  | inl f =>
    cases f with
    | inl x => rfl
    | inr u => fin_cases u <;> rfl
  | inr x => rcases x with ⟨e,u⟩;fin_cases u <;> rfl

theorem factorCircle_old (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (f : ProductFactor τ l) :
    factorCircle τ (growLength l b) (factorEquiv τ l b p (Sum.inl f)) =
      circleEquiv τ l b p (Sum.inl (factorCircle τ l f)) := by
  rcases f with ⟨c,f⟩
  by_cases hc : c=b
  · subst c
    rw [factorEquiv_same]
    change factorCircle τ (growLength l b) ⟨b,
      cast (congrArg (Factor (τ b)) (growLength_same l b).symm)
        (localFactorEquiv (τ b) p (Sum.inl f))⟩ = _
    rw [←localCirclesEquiv_factor τ (growLength l b)
      ⟨b,cast (congrArg (Factor (τ b)) (growLength_same l b).symm)
        (localFactorEquiv (τ b) p (Sum.inl f))⟩]
    rw [←localCirclesEquiv_factor τ l ⟨b,f⟩,circleEquiv_same_local]
    apply congrArg (fun x : FreeBubble.LocalCircle (τ b) (growLength l b b) =>
      localCirclesEquiv τ (growLength l b) ⟨b,x⟩)
    exact (localFactorCircle_cast (τ b) (growLength_same l b).symm _).trans
      (congrArg (cast (congrArg (FreeBubble.LocalCircle (τ b)) (growLength_same l b).symm))
        (localFactorCircle_insert_old (τ b) p f))
  · rw [factorEquiv_other τ l b c hc]
    change factorCircle τ (growLength l b) ⟨c,
      cast (congrArg (Factor (τ c)) (growLength_other l b c hc).symm) f⟩ = _
    rw [←localCirclesEquiv_factor τ (growLength l b)
      ⟨c,cast (congrArg (Factor (τ c)) (growLength_other l b c hc).symm) f⟩]
    rw [←localCirclesEquiv_factor τ l ⟨c,f⟩,circleEquiv_other_local τ l b c hc]
    exact congrArg (fun x : FreeBubble.LocalCircle (τ c) (growLength l b c) =>
      localCirclesEquiv τ (growLength l b) ⟨c,x⟩)
        (localFactorCircle_cast (τ c) (growLength_other l b c hc).symm f)

theorem factorCircle_new (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (f : GramTraceFactor 1) :
    factorCircle τ (growLength l b) (factorEquiv τ l b p (Sum.inr f)) =
      circleEquiv τ l b p (Sum.inr (gramFactorCoordinate f)) := by
  rcases f with ⟨e,u⟩
  rw [factorEquiv_new_literal]
  fin_cases u <;> rw [circleEquiv_new] <;> norm_num [factorCircle,gramFactorCoordinate]

theorem slotCircle_old (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (z : GlobalSlots (productDegree τ k l)) :
    factorCircle τ (growLength l b) (slotEquiv τ k l b p (Sum.inl z)).1 =
      circleEquiv τ l b p (Sum.inl (factorCircle τ l z.1)) := by
  rw [slotEquiv_old_factor,factorCircle_old]

theorem slotCircle_new (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (z : GramWickSlot 1) :
    factorCircle τ (growLength l b) (slotEquiv τ k l b p (Sum.inr z)).1 =
      circleEquiv τ l b p (Sum.inr (gramFactorCoordinate z.1)) := by
  rw [slotEquiv_new_factor,factorCircle_new]

end FreeLoop
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `loop_circle_kernel` -/

section

/-! # Exact generated-circle quotient of the actual one-edge primitive

The original outer trace joins remain in the retained piece. No mate or
trace generator crosses to the new one-edge coordinate classes. This
proves a genuine disjoint quotient split and exactly two new classes.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeLoop

section Kernel
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) (p : Fin (l b+1)) (P : RawPairing τ k l)

noncomputable def circleLabel (c : PhysicalCircle τ (growLength l b)) :
    Quotient (generatedCircleSetoid τ k l next P) ⊕ Quotient (gramCoordinateSetoid gramOneLoopRawPairing) :=
  match (circleEquiv τ l b p).symm c with
  | Sum.inl c => Sum.inl (Quotient.mk _ c)
  | Sum.inr c => Sum.inr (Quotient.mk _ c)

theorem circleLabel_old (c : PhysicalCircle τ l) :
    circleLabel τ k l next b p P (circleEquiv τ l b p (Sum.inl c)) = Sum.inl (Quotient.mk _ c) := by
  simp only [circleLabel,Equiv.symm_apply_apply]

theorem circleLabel_new (c : GramCoordinateOccurrence 1) :
    circleLabel τ k l next b p P (circleEquiv τ l b p (Sum.inr c)) = Sum.inr (Quotient.mk _ c) := by
  simp only [circleLabel,Equiv.symm_apply_apply]

theorem circleSetoid_le_label :
    generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b p P) ≤
      Setoid.ker (circleLabel τ k l next b p P) := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate z =>
    obtain ⟨x,rfl⟩ := (slotEquiv τ k l b p).surjective z
    cases x with
    | inl z =>
      change circleLabel τ k l next b p P
        (factorCircle τ (growLength l b) ((rawInsert τ k l b p P).val (slotEquiv τ k l b p (Sum.inl z))).1) = _
      rw [rawInsert_old,slotCircle_old,slotCircle_old,circleLabel_old,circleLabel_old]
      exact congrArg Sum.inl (Quotient.sound (generatedCircleSetoid_mate τ k l next P z))
    | inr z =>
      change circleLabel τ k l next b p P
        (factorCircle τ (growLength l b) ((rawInsert τ k l b p P).val (slotEquiv τ k l b p (Sum.inr z))).1) = _
      rw [rawInsert_new,slotCircle_new,slotCircle_new,circleLabel_new,circleLabel_new]
      exact congrArg Sum.inr (Quotient.sound (Relation.EqvGen.rel _ _ (GramCoordinateStep.mate z)))
  | trace c =>
    have h0:=circleLabel_old τ k l next b p P (Sum.inr (Sum.inl (c,1)))
    have h1:=circleLabel_old τ k l next b p P (Sum.inr (Sum.inl (next c,0)))
    rw [circleEquiv_outer] at h0 h1
    change circleLabel τ k l next b p P (Sum.inr (Sum.inl (c,1))) =
      circleLabel τ k l next b p P (Sum.inr (Sum.inl (next c,0)))
    rw [h0,h1]
    exact congrArg Sum.inl (Quotient.sound (generatedCircleSetoid_trace τ k l next P c))

theorem circleSetoid_old_lift : generatedCircleSetoid τ k l next P ≤
    Setoid.comap (fun c => circleEquiv τ l b p (Sum.inl c))
      (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b p P)) := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate z =>
    have hg:=generatedCircleSetoid_mate τ k (growLength l b) next (rawInsert τ k l b p P)
      (slotEquiv τ k l b p (Sum.inl z))
    rw [rawInsert_old,slotCircle_old,slotCircle_old] at hg
    exact hg
  | trace c =>
    change (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b p P)).r
      (circleEquiv τ l b p (Sum.inl (Sum.inr (Sum.inl (c,1)))))
      (circleEquiv τ l b p (Sum.inl (Sum.inr (Sum.inl (next c,0)))))
    rw [circleEquiv_outer,circleEquiv_outer]
    exact generatedCircleSetoid_trace τ k (growLength l b) next (rawInsert τ k l b p P) c

theorem circleSetoid_new_lift : gramCoordinateSetoid gramOneLoopRawPairing ≤
    Setoid.comap (fun c => circleEquiv τ l b p (Sum.inr c))
      (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b p P)) := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate z =>
    have hg:=generatedCircleSetoid_mate τ k (growLength l b) next (rawInsert τ k l b p P)
      (slotEquiv τ k l b p (Sum.inr z))
    rw [rawInsert_new,slotCircle_new,slotCircle_new] at hg
    exact hg

theorem circleLabel_kernel_le : Setoid.ker (circleLabel τ k l next b p P) ≤
    generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b p P) := by
  intro c d h
  obtain ⟨x,rfl⟩ := (circleEquiv τ l b p).surjective c
  obtain ⟨y,rfl⟩ := (circleEquiv τ l b p).surjective d
  change circleLabel τ k l next b p P (circleEquiv τ l b p x) =
    circleLabel τ k l next b p P (circleEquiv τ l b p y) at h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      rw [circleLabel_old,circleLabel_old] at h
      exact circleSetoid_old_lift τ k l next b p P (Quotient.exact (Sum.inl.inj h))
    | inr y => rw [circleLabel_old,circleLabel_new] at h;cases h
  | inr x =>
    cases y with
    | inl y => rw [circleLabel_new,circleLabel_old] at h;cases h
    | inr y =>
      rw [circleLabel_new,circleLabel_new] at h
      exact circleSetoid_new_lift τ k l next b p P (Quotient.exact (Sum.inr.inj h))

noncomputable def circleQuotientMap :
    Quotient (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b p P)) →
      Quotient (generatedCircleSetoid τ k l next P) ⊕ Quotient (gramCoordinateSetoid gramOneLoopRawPairing) :=
  Quotient.lift (circleLabel τ k l next b p P) (fun _ _ h => circleSetoid_le_label τ k l next b p P h)

noncomputable def circleQuotientEquiv :
    Quotient (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b p P)) ≃
      Quotient (generatedCircleSetoid τ k l next P) ⊕ Quotient (gramCoordinateSetoid gramOneLoopRawPairing) := by
  apply Equiv.ofBijective (circleQuotientMap τ k l next b p P)
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y => intro h;exact Quotient.sound (circleLabel_kernel_le τ k l next b p P h)
  · intro x
    cases x with
    | inl x =>
      induction x using Quotient.inductionOn with
      | h c => exact ⟨Quotient.mk _ (circleEquiv τ l b p (Sum.inl c)),circleLabel_old τ k l next b p P c⟩
    | inr x =>
      induction x using Quotient.inductionOn with
      | h c => exact ⟨Quotient.mk _ (circleEquiv τ l b p (Sum.inr c)),circleLabel_new τ k l next b p P c⟩
end Kernel

theorem circleQuotient_card [Fintype B] (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (b : B) (p : Fin (l b+1)) (P : RawPairing τ k l) :
    Nat.card (Quotient (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b p P))) =
      Nat.card (Quotient (generatedCircleSetoid τ k l next P)) + 2 := by
  rw [Nat.card_congr (circleQuotientEquiv τ k l next b p P),Nat.card_sum,gramOneLoopGenerated_coordinate_card]

end FreeLoop
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `loop_rows` -/

section

/-! # Physical sample-position collapse of a genuine free loop

The inserted walk position is identified with its retained neighbor by
actual new mates. No sample class is deleted from the generated quotient.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeLoop

private noncomputable def rowSigmaSelected (α : B → Type*) (b : B) :
    (Σ c, α c) ≃ α b ⊕ (Σ c : {c : B // c ≠ b}, α c.val) where
  toFun x := if h : x.1=b then Sum.inl (h ▸ x.2) else Sum.inr ⟨⟨x.1,h⟩,x.2⟩
  invFun x := match x with | Sum.inl y => ⟨b,y⟩ | Sum.inr y => ⟨y.1.val,y.2⟩
  left_inv x := by rcases x with ⟨c,x⟩;by_cases h:c=b;subst c;simp; simp [h]
  right_inv x := by
    cases x with
    | inl x => simp
    | inr x => rcases x with ⟨⟨c,hc⟩,x⟩;simp [hc]

private theorem rowSigmaSelected_same (α : B → Type*) (b : B) (x : α b) :
    rowSigmaSelected α b ⟨b,x⟩ = Sum.inl x := by simp [rowSigmaSelected]

private theorem rowSigmaSelected_other (α : B → Type*) (b c : B) (hc : c ≠ b) (x : α c) :
    rowSigmaSelected α b ⟨c,x⟩ = Sum.inr ⟨⟨c,hc⟩,x⟩ := by simp [rowSigmaSelected,hc]

private def rowSumMoveRight (α β ν : Type*) : (α ⊕ β) ⊕ ν ≃ (α ⊕ ν) ⊕ β where
  toFun x := match x with
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr b) => Sum.inr b
    | Sum.inr v => Sum.inl (Sum.inr v)
  invFun x := match x with
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr v) => Sum.inr v
    | Sum.inr b => Sum.inl (Sum.inr b)
  left_inv x := by rcases x with (a | b) | v <;> rfl
  right_inv x := by rcases x with (a | v) | b <;> rfl

private noncomputable def rowSigmaSplice (α β : B → Type*) (b : B) (ν : Type*)
    (e : α b ⊕ ν ≃ β b) (f : ∀ c : {c : B // c ≠ b}, α c.val ≃ β c.val) :
    (Σ c, α c) ⊕ ν ≃ Σ c, β c :=
  (Equiv.sumCongr (rowSigmaSelected α b) (Equiv.refl _)).trans
    ((rowSumMoveRight _ _ _).trans
      ((Equiv.sumCongr e (Equiv.sigmaCongrRight f)).trans (rowSigmaSelected β b).symm))

private theorem rowSigmaSplice_same (α β : B → Type*) (b : B) (ν : Type*)
    (e : α b ⊕ ν ≃ β b) (f : ∀ c : {c : B // c ≠ b}, α c.val ≃ β c.val) (x : α b) :
    rowSigmaSplice α β b ν e f (Sum.inl ⟨b,x⟩) = ⟨b,e (Sum.inl x)⟩ := by
  simp only [rowSigmaSplice,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,rowSigmaSelected_same]
  rfl

private theorem rowSigmaSplice_other (α β : B → Type*) (b c : B) (hc : c ≠ b) (ν : Type*)
    (e : α b ⊕ ν ≃ β b) (f : ∀ c : {c : B // c ≠ b}, α c.val ≃ β c.val) (x : α c) :
    rowSigmaSplice α β b ν e f (Sum.inl ⟨c,x⟩) = ⟨c,f ⟨c,hc⟩ x⟩ := by
  simp only [rowSigmaSplice,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,rowSigmaSelected_other α b c hc]
  rfl

private theorem rowSigmaSplice_new (α β : B → Type*) (b : B) (ν : Type*)
    (e : α b ⊕ ν ≃ β b) (f : ∀ c : {c : B // c ≠ b}, α c.val ≃ β c.val) (x : ν) :
    rowSigmaSplice α β b ν e f (Sum.inr x) = ⟨b,e (Sum.inr x)⟩ := rfl


private noncomputable def selectedWalkEquiv (l : B → ℕ) (b : B) (p : Fin (l b+1)) :
    Fin (l b+1) ⊕ Fin 1 ≃ Fin (growLength l b b+1) :=
  (edgeEquiv p.succ).trans (finCongr (by rw [growLength_same]))

private noncomputable def otherWalkEquiv (l : B → ℕ) (b : B) (c : {c : B // c ≠ b}) :
    Fin (l c.val+1) ≃ Fin (growLength l b c.val+1) :=
  finCongr (by rw [growLength_other l b c.val c.property])

noncomputable def walkRowEquiv (l : B → ℕ) (b : B) (p : Fin (l b+1)) :
    WalkRows l ⊕ Fin 1 ≃ WalkRows (growLength l b) :=
  rowSigmaSplice (fun c => Fin (l c+1)) (fun c => Fin (growLength l b c+1)) b
    (Fin 1) (selectedWalkEquiv l b p) (otherWalkEquiv l b)

noncomputable def rowEquiv (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1)) :
    PhysicalRow τ l ⊕ Fin 1 ≃ PhysicalRow τ (growLength l b) :=
  (Equiv.sumAssoc (SourceRows τ) (WalkRows l) (Fin 1)).trans
    (Equiv.sumCongr (Equiv.refl _) (walkRowEquiv l b p))

theorem rowEquiv_source (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (q : SourceRows τ) : rowEquiv τ l b p (Sum.inl (Sum.inl q)) = Sum.inl q := rfl

theorem rowEquiv_walk_same (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (q : Fin (l b+1)) : rowEquiv τ l b p (Sum.inl (Sum.inr ⟨b,q⟩)) =
      Sum.inr ⟨b,selectedWalkEquiv l b p (Sum.inl q)⟩ := by
  change Sum.inr (walkRowEquiv l b p (Sum.inl ⟨b,q⟩)) = _
  exact congrArg Sum.inr (rowSigmaSplice_same (fun c => Fin (l c+1))
    (fun c => Fin (growLength l b c+1)) b (Fin 1) (selectedWalkEquiv l b p) (otherWalkEquiv l b) q)

theorem rowEquiv_walk_other (τ : B → FramedShape) (l : B → ℕ) (b c : B) (hc : c ≠ b)
    (p : Fin (l b+1)) (q : Fin (l c+1)) : rowEquiv τ l b p (Sum.inl (Sum.inr ⟨c,q⟩)) =
      Sum.inr ⟨c,otherWalkEquiv l b ⟨c,hc⟩ q⟩ := by
  change Sum.inr (walkRowEquiv l b p (Sum.inl ⟨c,q⟩)) = _
  exact congrArg Sum.inr (rowSigmaSplice_other (fun c => Fin (l c+1))
    (fun c => Fin (growLength l b c+1)) b c hc (Fin 1) (selectedWalkEquiv l b p) (otherWalkEquiv l b) q)

theorem rowEquiv_new (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1)) (j : Fin 1) :
    rowEquiv τ l b p (Sum.inr j) = Sum.inr ⟨b,selectedWalkEquiv l b p (Sum.inr j)⟩ := by
  change Sum.inr (walkRowEquiv l b p (Sum.inr j)) = _
  exact congrArg Sum.inr (rowSigmaSplice_new (fun c => Fin (l c+1))
    (fun c => Fin (growLength l b c+1)) b (Fin 1) (selectedWalkEquiv l b p) (otherWalkEquiv l b) j)

noncomputable def rowCollapse (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (x : PhysicalRow τ (growLength l b)) : PhysicalRow τ l :=
  match (rowEquiv τ l b p).symm x with
  | Sum.inl r => r
  | Sum.inr _ => Sum.inr ⟨b,p⟩

theorem rowCollapse_old (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (x : PhysicalRow τ l) : rowCollapse τ l b p (rowEquiv τ l b p (Sum.inl x))=x := by
  simp only [rowCollapse,Equiv.symm_apply_apply]

theorem rowCollapse_new (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1)) (j : Fin 1) :
    rowCollapse τ l b p (rowEquiv τ l b p (Sum.inr j))=Sum.inr ⟨b,p⟩ := by
  simp only [rowCollapse,Equiv.symm_apply_apply]

noncomputable def rowSection (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (r : PhysicalRow τ l) : PhysicalRow τ (growLength l b) := rowEquiv τ l b p (Sum.inl r)

theorem rowCollapse_section (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (r : PhysicalRow τ l) : rowCollapse τ l b p (rowSection τ l b p r)=r :=
  rowCollapse_old τ l b p r

theorem rowCollapse_kernel_le (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (r : Setoid (PhysicalRow τ (growLength l b)))
    (hjoin : r.r (rowEquiv τ l b p (Sum.inl (Sum.inr ⟨b,p⟩))) (rowEquiv τ l b p (Sum.inr 0))) :
    Setoid.ker (rowCollapse τ l b p) ≤ r := by
  intro x y h
  obtain ⟨u,rfl⟩ := (rowEquiv τ l b p).surjective x
  obtain ⟨v,rfl⟩ := (rowEquiv τ l b p).surjective y
  change rowCollapse τ l b p (rowEquiv τ l b p u)=rowCollapse τ l b p (rowEquiv τ l b p v) at h
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      rw [rowCollapse_old,rowCollapse_old] at h
      subst v
      exact r.refl _
    | inr v =>
      fin_cases v
      rw [rowCollapse_old,rowCollapse_new] at h
      subst u
      exact hjoin
  | inr u =>
    fin_cases u
    cases v with
    | inl v =>
      rw [rowCollapse_new,rowCollapse_old] at h
      subst v
      exact r.symm hjoin
    | inr v =>
      fin_cases v
      exact r.refl _

end FreeLoop
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
