import graph.vertical.root.pair.free.bubble_raw
import graph.vertical.root.pair.free.loop_identification
import graph.offdiag.gram.fresh.sample_restriction

/-!
# Bubble

This module collects the following parts, each in its own section:

- `bubble_identification`: The actual regular free leaf has exactly the inserted eight mates
- `bubble_erasure`: Actual regular free-bubble erasure and complete raw rebuild
- `bubble_circles`: Literal physical-circle split of an inserted free bubble
- `bubble_circle_transport`: Circle transport of every original factor under free-bubble insertion
- `bubble_circle_kernel`: Exact generated-circle quotient of the actual two-edge primitive
-/

/-! ## `bubble_identification` -/

section

/-! # The actual regular free leaf has exactly the inserted eight mates

This identifies the explicit two-edge slot layout with the genuine
singleton/two-circle leaf. The eight original mates are derived from the
actual Wick involution and generated physical supports, not postulated.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeBubble

noncomputable def upperEdge (l : B → ℕ) (b : B) (p : Fin (l b+1)) (e : Fin 2) :
    Fin (growLength l b b) := Fin.cast (growLength_same l b).symm (newEdge p e)

@[simp] theorem upperEdge_val (l : B → ℕ) (b : B) (p : Fin (l b+1)) (e : Fin 2) :
    (upperEdge l b p e).val = p.val+e.val := rfl

theorem upperEdge_second_pos (l : B → ℕ) (b : B) (p : Fin (l b+1)) :
    0 < (upperEdge l b p 1).val := by rw [upperEdge_val];omega

theorem upperEdge_preceding (l : B → ℕ) (b : B) (p : Fin (l b+1)) :
    freePrecedingEdge (growLength l b) b (upperEdge l b p 1) (upperEdge_second_pos l b p) =
      upperEdge l b p 0 := by
  apply Fin.ext
  change (upperEdge l b p 1).val-1 = (upperEdge l b p 0).val
  rw [upperEdge_val,upperEdge_val]
  omega

private theorem factorCast_gram (τ : FramedShape) {n r : ℕ} (h : n=r)
    (e : Fin n) (u : Fin 4) :
    cast (congrArg (Factor τ) h) (Sum.inr (e,u)) = Sum.inr (Fin.cast h e,u) := by
  cases h
  rfl

theorem factorEquiv_new_literal (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (e : Fin 2) (u : Fin 4) :
    factorEquiv τ l b p (Sum.inr (e,u)) = ⟨b,Sum.inr (upperEdge l b p e,u)⟩ := by
  rw [factorEquiv_new]
  change (⟨b,cast _ (localFactorEquiv (τ b) p (Sum.inr (e,u)))⟩ : ProductFactor τ (growLength l b)) = _
  rw [localFactorEquiv_new]
  exact congrArg (fun f : Factor (τ b) (growLength l b b) =>
    (⟨b,f⟩ : ProductFactor τ (growLength l b)))
      (factorCast_gram (τ b) (growLength_same l b).symm (newEdge p e) u)

theorem slotEquiv_new_ordinal (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (z : GramWickSlot 2) :
    (slotEquiv τ k l b p (Sum.inr z)).2.val = z.2.val := rfl

private theorem bubbleSlot_ext {τ : B → FramedShape} {k : B → Fin 3} {l : B → ℕ}
    (x y : GlobalSlots (productDegree τ k l)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨x,r⟩
  rcases y with ⟨y,s⟩
  change x=y at hf
  subst y
  have he : r=s := Fin.ext hv
  subst s
  rfl

theorem slotEquiv_new_outgoing (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (e u : Fin 2) :
    slotEquiv τ k l b p (Sum.inr (gramOutgoingSlot e u)) =
      freeOutgoingSlot τ k (growLength l b) b (upperEdge l b p e) u := by
  apply bubbleSlot_ext
  · rw [slotEquiv_new_factor]
    fin_cases u <;> exact factorEquiv_new_literal τ l b p e _
  · rw [slotEquiv_new_ordinal]
    rfl

theorem slotEquiv_new_incoming (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (e u : Fin 2) :
    slotEquiv τ k l b p (Sum.inr (gramIncomingSlot e u)) =
      gramEdgeRightSlot τ k (growLength l b) b (upperEdge l b p e) u := by
  apply bubbleSlot_ext
  · rw [slotEquiv_new_factor]
    fin_cases u <;> exact factorEquiv_new_literal τ l b p e _
  · rw [slotEquiv_new_ordinal]
    rfl

private theorem localRaw_commutes_of_second {α : Type*} (P : Equiv.Perm α)
    (hP : Function.Involutive P) (E : GramWickSlot 2 → α) (π : Equiv.Perm (Fin 2))
    (hout : ∀ u, P (E (gramOutgoingSlot (1 : Fin 2) u)) =
      E ((localRaw π).val (gramOutgoingSlot (1 : Fin 2) u)))
    (hin : ∀ u, P (E (gramIncomingSlot (1 : Fin 2) u)) =
      E ((localRaw π).val (gramIncomingSlot (1 : Fin 2) u))) :
    ∀ z, P (E z) = E ((localRaw π).val z) := by
  intro z
  obtain ⟨⟨⟨e,s⟩,u⟩,rfl⟩ := (gramEndpointSlotEquiv 2).surjective z
  fin_cases e <;> fin_cases s
  · change P (E (gramOutgoingSlot (0 : Fin 2) u)) = E ((localRaw π).val (gramOutgoingSlot 0 u))
    have hq : (localRaw π).val (gramIncomingSlot (1 : Fin 2) (π.symm u)) = gramOutgoingSlot 0 u := by
      rw [localRaw_other,π.apply_symm_apply]
    rw [←hq,(localRaw π).property.1,←hin (π.symm u),hP]
  · change P (E (gramIncomingSlot (0 : Fin 2) u)) = E ((localRaw π).val (gramIncomingSlot 0 u))
    have hq : (localRaw π).val (gramOutgoingSlot (1 : Fin 2) (π.symm u)) = gramIncomingSlot 0 u := by
      rw [localRaw_middle,π.apply_symm_apply]
    rw [←hq,(localRaw π).property.1,←hout (π.symm u),hP]
  · exact hout u
  · exact hin u

section Actual
variable [Fintype B] {d m : ℕ}
  (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B) (p : Fin (l b+1))
  (next : B → B)
  (S : ∀ c, Fin ((τ c).squares+1) ↪ Fin m)
  (C : ∀ c, Fin ((τ c).interior+4) ↪ Fin d)
  (A : ∀ c, Fin (growLength l b c+1) → Fin m)
  (D : ∀ c, Fin (growLength l b c) → Fin d × Fin d)
  (i j : B → Fin d)
  (W : GlobalNumericPairing (productDegree τ k (growLength l b))
    (productCoordinate τ (growLength l b) S C (walkOutput (growLength l b) A) i j
      (fun c => pathLabels (A c) (D c))))
  (hs : GeneratedFreeSingleton τ k (growLength l b) W.val b (upperEdge l b p 1))
  (hD : (D b (upperEdge l b p 1)).1 ≠ (D b (upperEdge l b p 1)).2)
  (hcircle : ∀ u : Fin 2, Nat.card {x : PhysicalCircle τ (growLength l b) //
    (generatedCircleSetoid τ k (growLength l b) next W.val).r x
      (Sum.inr (Sum.inr ⟨b,upperEdge l b p 1,u⟩))}=2)

include hs hD hcircle in
/-- The actual generated leaf supplies every mate of the inserted eight
original factors, with its genuine computed orientation. -/
theorem actual_leaf_new_mates (z : GramWickSlot 2) :
    W.val.val (slotEquiv τ k l b p (Sum.inr z)) = slotEquiv τ k l b p
      (Sum.inr ((localRaw (freeSingletonPortEquiv τ k (growLength l b) S C A D i j W b
        (upperEdge l b p 1) hs hD)).val z)) := by
  let π := freeSingletonPortEquiv τ k (growLength l b) S C A D i j W b (upperEdge l b p 1) hs hD
  apply localRaw_commutes_of_second W.val.val W.val.property.1
    (fun z => slotEquiv τ k l b p (Sum.inr z)) π
  · intro u
    rw [slotEquiv_new_outgoing,localRaw_middle,slotEquiv_new_incoming]
    have hm:=freeSingletonPortMap_mate τ k (growLength l b) S C A D i j W b
      (upperEdge l b p 1) hs hD u
    change W.val.val (freeOutgoingSlot τ k (growLength l b) b (upperEdge l b p 1) u) =
      freeIncomingSlot τ k (growLength l b) b (upperEdge l b p 1) (π u) at hm
    rw [freeIncomingSlot_eq_preceding τ k (growLength l b) b (upperEdge l b p 1)
      (upperEdge_second_pos l b p),upperEdge_preceding] at hm
    exact hm
  · intro u
    rw [slotEquiv_new_incoming,localRaw_other,slotEquiv_new_outgoing]
    have hm:=free_singleton_regular_remaining_mate τ k (growLength l b) next S C A D i j W b
      (upperEdge l b p 1) (upperEdge_second_pos l b p) hs hD hcircle u
    rw [upperEdge_preceding] at hm
    exact hm
end Actual
end FreeBubble
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `bubble_erasure` -/

section

/-! # Actual regular free-bubble erasure and complete raw rebuild

The target hypotheses are genuine generated singleton/two-circle facts.
They imply all eight removed mates. Restriction through the checked literal
slot layout yields a proper shorter mixed original pairing and reconstructs
the full target raw word. Numerical label/weight transport is separate.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeBubble

section Restriction
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B) (p : Fin (l b+1))
  (Q : RawPairing τ k (growLength l b)) (π : Equiv.Perm (Fin 2))
  (hnew : ∀ z : GramWickSlot 2, Q.val (slotEquiv τ k l b p (Sum.inr z)) =
    slotEquiv τ k l b p (Sum.inr ((localRaw π).val z)))

include hnew in
private theorem oldMate_exists (z : GlobalSlots (productDegree τ k l)) :
    ∃ y : GlobalSlots (productDegree τ k l),
      Q.val (slotEquiv τ k l b p (Sum.inl z)) = slotEquiv τ k l b p (Sum.inl y) := by
  obtain ⟨x,hx⟩ := (slotEquiv τ k l b p).surjective (Q.val (slotEquiv τ k l b p (Sum.inl z)))
  cases x with
  | inl y => exact ⟨y,hx.symm⟩
  | inr y =>
    have he : slotEquiv τ k l b p (Sum.inr ((localRaw π).val y)) =
        slotEquiv τ k l b p (Sum.inl z) :=
      (hnew y).symm.trans ((congrArg Q.val hx).trans (Q.property.1 _))
    have hf := (slotEquiv τ k l b p).injective he
    cases hf

private noncomputable def oldMate (z : GlobalSlots (productDegree τ k l)) :
    GlobalSlots (productDegree τ k l) :=
  Classical.choose (oldMate_exists τ k l b p Q π hnew z)

private theorem oldMate_spec (z : GlobalSlots (productDegree τ k l)) :
    Q.val (slotEquiv τ k l b p (Sum.inl z)) =
      slotEquiv τ k l b p (Sum.inl (oldMate τ k l b p Q π hnew z)) :=
  Classical.choose_spec (oldMate_exists τ k l b p Q π hnew z)

private theorem oldMate_involutive : Function.Involutive (oldMate τ k l b p Q π hnew) := by
  intro z
  have he : slotEquiv τ k l b p (Sum.inl (oldMate τ k l b p Q π hnew
      (oldMate τ k l b p Q π hnew z))) = slotEquiv τ k l b p (Sum.inl z) :=
    (oldMate_spec τ k l b p Q π hnew _).symm.trans
      ((congrArg Q.val (oldMate_spec τ k l b p Q π hnew z)).symm.trans (Q.property.1 _))
  exact Sum.inl.inj ((slotEquiv τ k l b p).injective he)

private noncomputable def oldRaw : RawPairing τ k l := by
  let e : Equiv.Perm (GlobalSlots (productDegree τ k l)) := {
    toFun := oldMate τ k l b p Q π hnew
    invFun := oldMate τ k l b p Q π hnew
    left_inv := oldMate_involutive τ k l b p Q π hnew
    right_inv := oldMate_involutive τ k l b p Q π hnew }
  refine ⟨e,oldMate_involutive τ k l b p Q π hnew,?_⟩
  intro z hz
  apply Q.property.2 (slotEquiv τ k l b p (Sum.inl z))
  calc
    (Q.val (slotEquiv τ k l b p (Sum.inl z))).1 =
        (slotEquiv τ k l b p (Sum.inl (oldMate τ k l b p Q π hnew z))).1 :=
      congrArg Sigma.fst (oldMate_spec τ k l b p Q π hnew z)
    _ = factorEquiv τ l b p (Sum.inl (oldMate τ k l b p Q π hnew z).1) :=
      slotEquiv_old_factor τ k l b p _
    _ = factorEquiv τ l b p (Sum.inl z.1) :=
      congrArg (fun f => factorEquiv τ l b p (Sum.inl f)) hz
    _ = (slotEquiv τ k l b p (Sum.inl z)).1 := (slotEquiv_old_factor τ k l b p z).symm

private theorem oldRaw_mate (z : GlobalSlots (productDegree τ k l)) :
    Q.val (slotEquiv τ k l b p (Sum.inl z)) =
      slotEquiv τ k l b p (Sum.inl ((oldRaw τ k l b p Q π hnew).val z)) :=
  oldMate_spec τ k l b p Q π hnew z

private theorem raw_rebuild : rawInsert τ k l b p π (oldRaw τ k l b p Q π hnew) = Q := by
  apply Wick.Pairing.ext
  intro z
  obtain ⟨x,rfl⟩ := (slotEquiv τ k l b p).surjective z
  cases x with
  | inl x =>
    exact (rawInsert_old τ k l b p π (oldRaw τ k l b p Q π hnew) x).trans
      (oldRaw_mate τ k l b p Q π hnew x).symm
  | inr x => exact (rawInsert_new τ k l b p π (oldRaw τ k l b p Q π hnew) x).trans (hnew x).symm
end Restriction

section Actual
variable [Fintype B] {d m : ℕ}
  (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B) (p : Fin (l b+1))
  (next : B → B)
  (S : ∀ c, Fin ((τ c).squares+1) ↪ Fin m)
  (C : ∀ c, Fin ((τ c).interior+4) ↪ Fin d)
  (A : ∀ c, Fin (growLength l b c+1) → Fin m)
  (D : ∀ c, Fin (growLength l b c) → Fin d × Fin d)
  (i j : B → Fin d)
  (W : GlobalNumericPairing (productDegree τ k (growLength l b))
    (productCoordinate τ (growLength l b) S C (walkOutput (growLength l b) A) i j
      (fun c => pathLabels (A c) (D c))))
  (hs : GeneratedFreeSingleton τ k (growLength l b) W.val b (upperEdge l b p 1))
  (hD : (D b (upperEdge l b p 1)).1 ≠ (D b (upperEdge l b p 1)).2)
  (hcircle : ∀ u : Fin 2, Nat.card {x : PhysicalCircle τ (growLength l b) //
    (generatedCircleSetoid τ k (growLength l b) next W.val).r x
      (Sum.inr (Sum.inr ⟨b,upperEdge l b p 1,u⟩))}=2)

/-- A proper original pairing on the genuinely shorter mixed word. -/
noncomputable def erasedRaw : RawPairing τ k l :=
  oldRaw τ k l b p W.val
    (freeSingletonPortEquiv τ k (growLength l b) S C A D i j W b (upperEdge l b p 1) hs hD)
    (actual_leaf_new_mates τ k l b p next S C A D i j W hs hD hcircle)

include hs hD hcircle in
theorem erasedRaw_mate (z : GlobalSlots (productDegree τ k l)) :
    W.val.val (slotEquiv τ k l b p (Sum.inl z)) =
      slotEquiv τ k l b p (Sum.inl ((erasedRaw τ k l b p next S C A D i j W hs hD hcircle).val z)) :=
  oldRaw_mate τ k l b p W.val _ _ z

include hs hD hcircle in
/-- Full raw reconstruction is derived from the actual generated leaf;
no original raw word is stored in the smaller matching. -/
theorem erasedRaw_rebuild :
    rawInsert τ k l b p
      (freeSingletonPortEquiv τ k (growLength l b) S C A D i j W b (upperEdge l b p 1) hs hD)
      (erasedRaw τ k l b p next S C A D i j W hs hD hcircle) = W.val :=
  raw_rebuild τ k l b p W.val _ _
end Actual
end FreeBubble
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `bubble_circles` -/

section

/-! # Literal physical-circle split of an inserted free bubble

All stationary source/outer circles stay literal. The four new physical
Gram circles are separate occurrences before taking the generated mate
quotient. Numerical labels are not identified with physical occurrences.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeBubble

abbrev LocalCircle (τ : FramedShape) (n : ℕ) :=
  (Fin (τ.interior+4) ⊕ Fin 2) ⊕ (Fin n × Fin 2)

def localCirclesEquiv (τ : B → FramedShape) (l : B → ℕ) :
    (Σ b, LocalCircle (τ b) (l b)) ≃ PhysicalCircle τ l where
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
    LocalCircle τ n ⊕ GramCoordinateOccurrence 2 ≃ LocalCircle τ (n+2) :=
  (Equiv.sumAssoc (Fin (τ.interior+4) ⊕ Fin 2) (Fin n × Fin 2) (Fin 2 × Fin 2)).trans
    (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumProdDistrib (Fin n) (Fin 2) (Fin 2)).symm.trans
      (Equiv.prodCongr (edgeEquiv p) (Equiv.refl _))))

theorem localCircleEquiv_source (τ : FramedShape) {n : ℕ} (p : Fin (n+1)) (c : Fin (τ.interior+4)) :
    localCircleEquiv τ p (Sum.inl (Sum.inl (Sum.inl c))) = Sum.inl (Sum.inl c) := rfl

theorem localCircleEquiv_outer (τ : FramedShape) {n : ℕ} (p : Fin (n+1)) (u : Fin 2) :
    localCircleEquiv τ p (Sum.inl (Sum.inl (Sum.inr u))) = Sum.inl (Sum.inr u) := rfl

theorem localCircleEquiv_old (τ : FramedShape) {n : ℕ} (p : Fin (n+1)) (e : Fin n) (u : Fin 2) :
    localCircleEquiv τ p (Sum.inl (Sum.inr (e,u))) = Sum.inr (oldEdge p e,u) := rfl

theorem localCircleEquiv_new (τ : FramedShape) {n : ℕ} (p : Fin (n+1)) (e u : Fin 2) :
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
    LocalCircle (τ b) (l b) ⊕ GramCoordinateOccurrence 2 ≃ LocalCircle (τ b) (growLength l b b) :=
  (localCircleEquiv (τ b) p).trans (Equiv.cast (by rw [growLength_same]))

private noncomputable def otherCircleEquiv (τ : B → FramedShape) (l : B → ℕ)
    (b : B) (c : {c : B // c ≠ b}) : LocalCircle (τ c.val) (l c.val) ≃
      LocalCircle (τ c.val) (growLength l b c.val) :=
  Equiv.cast (by rw [growLength_other l b c.val c.property])

noncomputable def circleEquiv (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1)) :
    PhysicalCircle τ l ⊕ GramCoordinateOccurrence 2 ≃ PhysicalCircle τ (growLength l b) :=
  (Equiv.sumCongr (localCirclesEquiv τ l).symm (Equiv.refl _)).trans
    ((circleSigmaSplice (fun c => LocalCircle (τ c) (l c))
      (fun c => LocalCircle (τ c) (growLength l b c)) b (GramCoordinateOccurrence 2)
      (selectedCircleEquiv τ l b p) (otherCircleEquiv τ l b)).trans
        (localCirclesEquiv τ (growLength l b)))

theorem circleEquiv_same_local (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (x : LocalCircle (τ b) (l b)) :
    circleEquiv τ l b p (Sum.inl (localCirclesEquiv τ l ⟨b,x⟩)) =
      localCirclesEquiv τ (growLength l b) ⟨b,
        cast (congrArg (LocalCircle (τ b)) (growLength_same l b).symm)
          (localCircleEquiv (τ b) p (Sum.inl x))⟩ := by
  simp only [circleEquiv,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,
    Equiv.symm_apply_apply]
  rw [circleSigmaSplice_same]
  rfl

theorem circleEquiv_other_local (τ : B → FramedShape) (l : B → ℕ) (b c : B) (hc : c ≠ b)
    (p : Fin (l b+1)) (x : LocalCircle (τ c) (l c)) :
    circleEquiv τ l b p (Sum.inl (localCirclesEquiv τ l ⟨c,x⟩)) =
      localCirclesEquiv τ (growLength l b) ⟨c,
        cast (congrArg (LocalCircle (τ c)) (growLength_other l b c hc).symm) x⟩ := by
  simp only [circleEquiv,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,
    Equiv.symm_apply_apply]
  rw [circleSigmaSplice_other _ _ b c hc]
  rfl

private theorem circleCast_source (τ : FramedShape) {n r : ℕ} (h : n=r) (c : Fin (τ.interior+4)) :
    cast (congrArg (LocalCircle τ) h) (Sum.inl (Sum.inl c)) = Sum.inl (Sum.inl c) := by cases h;rfl

private theorem circleCast_outer (τ : FramedShape) {n r : ℕ} (h : n=r) (u : Fin 2) :
    cast (congrArg (LocalCircle τ) h) (Sum.inl (Sum.inr u)) = Sum.inl (Sum.inr u) := by cases h;rfl

private theorem circleCast_gram (τ : FramedShape) {n r : ℕ} (h : n=r) (e : Fin n) (u : Fin 2) :
    cast (congrArg (LocalCircle τ) h) (Sum.inr (e,u)) = Sum.inr (Fin.cast h e,u) := by cases h;rfl

theorem circleEquiv_source (τ : B → FramedShape) (l : B → ℕ) (b c : B)
    (p : Fin (l b+1)) (u : Fin ((τ c).interior+4)) :
    circleEquiv τ l b p (Sum.inl (Sum.inl ⟨c,u⟩)) = Sum.inl ⟨c,u⟩ := by
  by_cases hc : c=b
  · subst c
    change localCirclesEquiv τ (growLength l b)
      (circleSigmaSplice (fun c => LocalCircle (τ c) (l c)) (fun c => LocalCircle (τ c) (growLength l b c)) b (GramCoordinateOccurrence 2) (selectedCircleEquiv τ l b p) (otherCircleEquiv τ l b) (Sum.inl ⟨b,Sum.inl (Sum.inl u)⟩)) = _
    rw [circleSigmaSplice_same]
    change localCirclesEquiv τ (growLength l b) ⟨b,cast _
      (localCircleEquiv (τ b) p (Sum.inl (Sum.inl (Sum.inl u))))⟩ = _
    rw [localCircleEquiv_source,circleCast_source (τ b) (growLength_same l b).symm]
    rfl
  · change localCirclesEquiv τ (growLength l b)
      (circleSigmaSplice (fun c => LocalCircle (τ c) (l c)) (fun c => LocalCircle (τ c) (growLength l b c)) b (GramCoordinateOccurrence 2) (selectedCircleEquiv τ l b p) (otherCircleEquiv τ l b) (Sum.inl ⟨c,Sum.inl (Sum.inl u)⟩)) = _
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
      (circleSigmaSplice (fun c => LocalCircle (τ c) (l c)) (fun c => LocalCircle (τ c) (growLength l b c)) b (GramCoordinateOccurrence 2) (selectedCircleEquiv τ l b p) (otherCircleEquiv τ l b) (Sum.inl ⟨b,Sum.inl (Sum.inr u)⟩)) = _
    rw [circleSigmaSplice_same]
    change localCirclesEquiv τ (growLength l b) ⟨b,cast _
      (localCircleEquiv (τ b) p (Sum.inl (Sum.inl (Sum.inr u))))⟩ = _
    rw [localCircleEquiv_outer,circleCast_outer (τ b) (growLength_same l b).symm]
    rfl
  · change localCirclesEquiv τ (growLength l b)
      (circleSigmaSplice (fun c => LocalCircle (τ c) (l c)) (fun c => LocalCircle (τ c) (growLength l b c)) b (GramCoordinateOccurrence 2) (selectedCircleEquiv τ l b p) (otherCircleEquiv τ l b) (Sum.inl ⟨c,Sum.inl (Sum.inr u)⟩)) = _
    rw [circleSigmaSplice_other _ _ b c hc]
    change localCirclesEquiv τ (growLength l b) ⟨c,cast _ (Sum.inl (Sum.inr u))⟩ = _
    rw [circleCast_outer (τ c) (growLength_other l b c hc).symm]
    rfl

theorem circleEquiv_new (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (e u : Fin 2) :
    circleEquiv τ l b p (Sum.inr (e,u)) = Sum.inr (Sum.inr ⟨b,upperEdge l b p e,u⟩) := by
  change localCirclesEquiv τ (growLength l b)
    (circleSigmaSplice (fun c => LocalCircle (τ c) (l c)) (fun c => LocalCircle (τ c) (growLength l b c)) b (GramCoordinateOccurrence 2) (selectedCircleEquiv τ l b p) (otherCircleEquiv τ l b) (Sum.inr (e,u))) = _
  rw [circleSigmaSplice_new]
  change localCirclesEquiv τ (growLength l b) ⟨b,cast _
    (localCircleEquiv (τ b) p (Sum.inr (e,u)))⟩ = _
  rw [localCircleEquiv_new,circleCast_gram]
  rfl

end FreeBubble
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `bubble_circle_transport` -/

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
namespace FreeBubble

def localFactorCircle (τ : FramedShape) (n : ℕ) : Factor τ n → LocalCircle τ n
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
      cast (congrArg (LocalCircle τ) h) (localFactorCircle τ n f) := by cases h;rfl

private theorem localFactorCircle_insert_old (τ : FramedShape) {n : ℕ} (p : Fin (n+1))
    (f : Factor τ n) :
    localFactorCircle τ (n+2) (localFactorEquiv τ p (Sum.inl f)) =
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
    apply congrArg (fun x : LocalCircle (τ b) (growLength l b b) =>
      localCirclesEquiv τ (growLength l b) ⟨b,x⟩)
    exact (localFactorCircle_cast (τ b) (growLength_same l b).symm _).trans
      (congrArg (cast (congrArg (LocalCircle (τ b)) (growLength_same l b).symm))
        (localFactorCircle_insert_old (τ b) p f))
  · rw [factorEquiv_other τ l b c hc]
    change factorCircle τ (growLength l b) ⟨c,
      cast (congrArg (Factor (τ c)) (growLength_other l b c hc).symm) f⟩ = _
    rw [←localCirclesEquiv_factor τ (growLength l b)
      ⟨c,cast (congrArg (Factor (τ c)) (growLength_other l b c hc).symm) f⟩]
    rw [←localCirclesEquiv_factor τ l ⟨c,f⟩,circleEquiv_other_local τ l b c hc]
    exact congrArg (fun x : LocalCircle (τ c) (growLength l b c) =>
      localCirclesEquiv τ (growLength l b) ⟨c,x⟩)
        (localFactorCircle_cast (τ c) (growLength_other l b c hc).symm f)

theorem factorCircle_new (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (f : GramTraceFactor 2) :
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
    (b : B) (p : Fin (l b+1)) (z : GramWickSlot 2) :
    factorCircle τ (growLength l b) (slotEquiv τ k l b p (Sum.inr z)).1 =
      circleEquiv τ l b p (Sum.inr (gramFactorCoordinate z.1)) := by
  rw [slotEquiv_new_factor,factorCircle_new]

end FreeBubble
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `bubble_circle_kernel` -/

section

/-! # Exact generated-circle quotient of the actual two-edge primitive

The original outer trace joins remain in the retained piece. No mate or
trace generator crosses to the new two-edge coordinate classes. This
proves a genuine disjoint quotient split and exactly two new classes.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeBubble

section Kernel
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) (p : Fin (l b+1)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)

noncomputable def circleLabel (c : PhysicalCircle τ (growLength l b)) :
    Quotient (generatedCircleSetoid τ k l next P) ⊕ Quotient (gramCoordinateSetoid (localRaw π)) :=
  match (circleEquiv τ l b p).symm c with
  | Sum.inl c => Sum.inl (Quotient.mk _ c)
  | Sum.inr c => Sum.inr (Quotient.mk _ c)

theorem circleLabel_old (c : PhysicalCircle τ l) :
    circleLabel τ k l next b p π P (circleEquiv τ l b p (Sum.inl c)) = Sum.inl (Quotient.mk _ c) := by
  simp only [circleLabel,Equiv.symm_apply_apply]

theorem circleLabel_new (c : GramCoordinateOccurrence 2) :
    circleLabel τ k l next b p π P (circleEquiv τ l b p (Sum.inr c)) = Sum.inr (Quotient.mk _ c) := by
  simp only [circleLabel,Equiv.symm_apply_apply]

theorem circleSetoid_le_label :
    generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b p π P) ≤
      Setoid.ker (circleLabel τ k l next b p π P) := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate z =>
    obtain ⟨x,rfl⟩ := (slotEquiv τ k l b p).surjective z
    cases x with
    | inl z =>
      change circleLabel τ k l next b p π P
        (factorCircle τ (growLength l b) ((rawInsert τ k l b p π P).val (slotEquiv τ k l b p (Sum.inl z))).1) = _
      rw [rawInsert_old,slotCircle_old,slotCircle_old,circleLabel_old,circleLabel_old]
      exact congrArg Sum.inl (Quotient.sound (generatedCircleSetoid_mate τ k l next P z))
    | inr z =>
      change circleLabel τ k l next b p π P
        (factorCircle τ (growLength l b) ((rawInsert τ k l b p π P).val (slotEquiv τ k l b p (Sum.inr z))).1) = _
      rw [rawInsert_new,slotCircle_new,slotCircle_new,circleLabel_new,circleLabel_new]
      exact congrArg Sum.inr (Quotient.sound (Relation.EqvGen.rel _ _ (GramCoordinateStep.mate z)))
  | trace c =>
    have h0:=circleLabel_old τ k l next b p π P (Sum.inr (Sum.inl (c,1)))
    have h1:=circleLabel_old τ k l next b p π P (Sum.inr (Sum.inl (next c,0)))
    rw [circleEquiv_outer] at h0 h1
    change circleLabel τ k l next b p π P (Sum.inr (Sum.inl (c,1))) =
      circleLabel τ k l next b p π P (Sum.inr (Sum.inl (next c,0)))
    rw [h0,h1]
    exact congrArg Sum.inl (Quotient.sound (generatedCircleSetoid_trace τ k l next P c))

theorem circleSetoid_old_lift : generatedCircleSetoid τ k l next P ≤
    Setoid.comap (fun c => circleEquiv τ l b p (Sum.inl c))
      (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b p π P)) := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate z =>
    have hg:=generatedCircleSetoid_mate τ k (growLength l b) next (rawInsert τ k l b p π P)
      (slotEquiv τ k l b p (Sum.inl z))
    rw [rawInsert_old,slotCircle_old,slotCircle_old] at hg
    exact hg
  | trace c =>
    change (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b p π P)).r
      (circleEquiv τ l b p (Sum.inl (Sum.inr (Sum.inl (c,1)))))
      (circleEquiv τ l b p (Sum.inl (Sum.inr (Sum.inl (next c,0)))))
    rw [circleEquiv_outer,circleEquiv_outer]
    exact generatedCircleSetoid_trace τ k (growLength l b) next (rawInsert τ k l b p π P) c

theorem circleSetoid_new_lift : gramCoordinateSetoid (localRaw π) ≤
    Setoid.comap (fun c => circleEquiv τ l b p (Sum.inr c))
      (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b p π P)) := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate z =>
    have hg:=generatedCircleSetoid_mate τ k (growLength l b) next (rawInsert τ k l b p π P)
      (slotEquiv τ k l b p (Sum.inr z))
    rw [rawInsert_new,slotCircle_new,slotCircle_new] at hg
    exact hg

theorem circleLabel_kernel_le : Setoid.ker (circleLabel τ k l next b p π P) ≤
    generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b p π P) := by
  intro c d h
  obtain ⟨x,rfl⟩ := (circleEquiv τ l b p).surjective c
  obtain ⟨y,rfl⟩ := (circleEquiv τ l b p).surjective d
  change circleLabel τ k l next b p π P (circleEquiv τ l b p x) =
    circleLabel τ k l next b p π P (circleEquiv τ l b p y) at h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      rw [circleLabel_old,circleLabel_old] at h
      exact circleSetoid_old_lift τ k l next b p π P (Quotient.exact (Sum.inl.inj h))
    | inr y => rw [circleLabel_old,circleLabel_new] at h;cases h
  | inr x =>
    cases y with
    | inl y => rw [circleLabel_new,circleLabel_old] at h;cases h
    | inr y =>
      rw [circleLabel_new,circleLabel_new] at h
      exact circleSetoid_new_lift τ k l next b p π P (Quotient.exact (Sum.inr.inj h))

noncomputable def circleQuotientMap :
    Quotient (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b p π P)) →
      Quotient (generatedCircleSetoid τ k l next P) ⊕ Quotient (gramCoordinateSetoid (localRaw π)) :=
  Quotient.lift (circleLabel τ k l next b p π P) (fun _ _ h => circleSetoid_le_label τ k l next b p π P h)

noncomputable def circleQuotientEquiv :
    Quotient (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b p π P)) ≃
      Quotient (generatedCircleSetoid τ k l next P) ⊕ Quotient (gramCoordinateSetoid (localRaw π)) := by
  apply Equiv.ofBijective (circleQuotientMap τ k l next b p π P)
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y => intro h;exact Quotient.sound (circleLabel_kernel_le τ k l next b p π P h)
  · intro x
    cases x with
    | inl x =>
      induction x using Quotient.inductionOn with
      | h c => exact ⟨Quotient.mk _ (circleEquiv τ l b p (Sum.inl c)),circleLabel_old τ k l next b p π P c⟩
    | inr x =>
      induction x using Quotient.inductionOn with
      | h c => exact ⟨Quotient.mk _ (circleEquiv τ l b p (Sum.inr c)),circleLabel_new τ k l next b p π P c⟩
end Kernel

theorem localRaw_circle_card (π : Equiv.Perm (Fin 2)) :
    Nat.card (Quotient (gramCoordinateSetoid (localRaw π))) = 2 :=
  (gramFreshCoordinateClasses_card 0 π.symm gramOneLoopRawPairing).trans gramOneLoopGenerated_coordinate_card

theorem circleQuotient_card [Fintype B] (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (b : B) (p : Fin (l b+1)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) :
    Nat.card (Quotient (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b p π P))) =
      Nat.card (Quotient (generatedCircleSetoid τ k l next P)) + 2 := by
  rw [Nat.card_congr (circleQuotientEquiv τ k l next b p π P),Nat.card_sum,localRaw_circle_card]

end FreeBubble
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
