import graph.vertical.root.pair.free.bubble_row_transport
import graph.vertical.root.pair.free.bubble
import graph.vertical.root.pair.generated.continuation_ledger

/-!
# Bubble forward regular

This module collects the following parts, each in its own section:

- `bubble_row_kernel`: Exact generated sample quotient of the actual free-bubble primitive
- `bubble_erased_quotients`: Actual shorter-word quotient identities for regular free bubbles
- `bubble_label_coordinates`: Source and paired-coordinate charts for the true bubble quotients
- `bubble_forward_regular`: Every independent raw bubble has the genuine regular free leaf
-/

/-! ## `bubble_row_kernel` -/

section

/-! # Exact generated sample quotient of the actual free-bubble primitive

All retained original mate generators lift, the two neighboring physical
positions join through genuine new mates, and the middle is a new class.
The resulting quotient is the old generated sample quotient plus Unit.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeBubble

theorem factorRow_old_collapse (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (f : ProductFactor τ l) :
    rowCollapse τ l b p (factorRow τ (growLength l b) (factorEquiv τ l b p (Sum.inl f))) =
      Sum.inl (factorRow τ l f) := by
  rcases f with ⟨c,f⟩
  cases f with
  | inl f =>
    rw [factorEquiv_source_literal]
    cases f with
    | inl x => exact rowCollapse_source τ l b p ⟨c,x.1⟩
    | inr u =>
      fin_cases u
      · exact rowCollapse_walk_zero τ l b c p
      · exact rowCollapse_walk_zero τ l b c p
      · exact rowCollapse_walk_last τ l b c p
      · exact rowCollapse_walk_last τ l b c p
      · exact rowCollapse_walk_last τ l b c p
      · exact rowCollapse_walk_last τ l b c p
  | inr x =>
    rcases x with ⟨e,u⟩
    rw [factorEquiv_old_literal]
    fin_cases u
    · exact rowCollapse_retained_left τ l b c p e
    · exact rowCollapse_retained_left τ l b c p e
    · exact rowCollapse_retained_right τ l b c p e
    · exact rowCollapse_retained_right τ l b c p e

theorem slotRow_old_collapse (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (z : GlobalSlots (productDegree τ k l)) :
    rowCollapse τ l b p (factorRow τ (growLength l b) (slotEquiv τ k l b p (Sum.inl z)).1) =
      Sum.inl (factorRow τ l z.1) := by rw [slotEquiv_old_factor,factorRow_old_collapse]

def newRowValue (τ : B → FramedShape) (l : B → ℕ) (b : B) (p : Fin (l b+1)) (s : Fin 2) :
    PhysicalRow τ l ⊕ Unit := if s=0 then Sum.inl (Sum.inr ⟨b,p⟩) else Sum.inr ()

theorem slotRow_new_collapse (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (z : GramWickSlot 2) :
    rowCollapse τ l b p (factorRow τ (growLength l b) (slotEquiv τ k l b p (Sum.inr z)).1) =
      newRowValue τ l b p (gramFactorSample z.1) := by
  obtain ⟨⟨⟨e,s⟩,u⟩,rfl⟩ := (gramEndpointSlotEquiv 2).surjective z
  fin_cases s
  · change rowCollapse τ l b p (factorRow τ (growLength l b)
      (slotEquiv τ k l b p (Sum.inr (gramOutgoingSlot e u))).1) =
        newRowValue τ l b p (gramFactorSample (gramOutgoingSlot e u).1)
    rw [rowCollapse_new_outgoing,gramOutgoingSlot_sample]
    rfl
  · change rowCollapse τ l b p (factorRow τ (growLength l b)
      (slotEquiv τ k l b p (Sum.inr (gramIncomingSlot e u))).1) =
        newRowValue τ l b p (gramFactorSample (gramIncomingSlot e u).1)
    rw [rowCollapse_new_incoming,gramIncomingSlot_sample]
    fin_cases e <;> norm_num [newRowValue,OriginalEstimatesProof.nextIndex]

theorem localRaw_sample (π : Equiv.Perm (Fin 2)) (z : GramWickSlot 2) :
    gramFactorSample ((localRaw π).val z).1 = gramFactorSample z.1 := by
  obtain ⟨x,rfl⟩ := (gramFreshSlotEquiv 0 π.symm).surjective z
  cases x with
  | inl z =>
    change gramFactorSample ((gramFreshInsert 0 π.symm gramOneLoopRawPairing).val
      (gramFreshOldSlot 0 π.symm z)).1 = gramFactorSample (gramFreshOldSlot 0 π.symm z).1
    rw [gramFreshInsert_old,gramFreshOldSlot_sample,gramFreshOldSlot_sample]
    apply congrArg Fin.castSucc
    apply Fin.ext
    have h0:=(gramFactorSample (gramOneLoopRawPairing.val z).1).isLt
    have h1:=(gramFactorSample z.1).isLt
    omega
  | inr z =>
    change gramFactorSample ((gramFreshInsert 0 π.symm gramOneLoopRawPairing).val
      (gramFreshNewSlot 0 π.symm z)).1 = gramFactorSample (gramFreshNewSlot 0 π.symm z).1
    rw [gramFreshInsert_new,gramFreshNewSlot_sample,gramFreshNewSlot_sample]

section Kernel
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
  (p : Fin (l b+1)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)

noncomputable def rowLabel (x : PhysicalRow τ (growLength l b)) :
    Quotient (generatedRowSetoid τ k l P) ⊕ Unit :=
  Sum.map (Quotient.mk _) id (rowCollapse τ l b p x)

theorem rowLabel_old (x : PhysicalRow τ l) :
    rowLabel τ k l b p P (rowEquiv τ l b p (Sum.inl x)) = Sum.inl (Quotient.mk _ x) := by
  simp only [rowLabel,rowCollapse_old,Sum.map_inl]

theorem rowLabel_middle :
    rowLabel τ k l b p P (rowEquiv τ l b p (Sum.inr 0)) = Sum.inr () := by
  simp [rowLabel,rowCollapse_new]

theorem rowSetoid_le_label : generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p π P) ≤
    Setoid.ker (rowLabel τ k l b p P) := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate z =>
    obtain ⟨x,rfl⟩ := (slotEquiv τ k l b p).surjective z
    cases x with
    | inl z =>
      change Sum.map (Quotient.mk _) id (rowCollapse τ l b p (factorRow τ (growLength l b)
        ((rawInsert τ k l b p π P).val (slotEquiv τ k l b p (Sum.inl z))).1)) = _
      rw [rawInsert_old,slotRow_old_collapse]
      change Sum.inl (Quotient.mk _ (factorRow τ l (P.val z).1)) =
        Sum.map (Quotient.mk _) id (rowCollapse τ l b p (factorRow τ (growLength l b)
          (slotEquiv τ k l b p (Sum.inl z)).1))
      rw [slotRow_old_collapse]
      exact congrArg Sum.inl (Quotient.sound (generatedRowSetoid_mate τ k l P z))
    | inr z =>
      change Sum.map (Quotient.mk _) id (rowCollapse τ l b p (factorRow τ (growLength l b)
        ((rawInsert τ k l b p π P).val (slotEquiv τ k l b p (Sum.inr z))).1)) =
        Sum.map (Quotient.mk _) id (rowCollapse τ l b p (factorRow τ (growLength l b)
          (slotEquiv τ k l b p (Sum.inr z)).1))
      rw [rawInsert_new]
      exact congrArg (Sum.map (Quotient.mk (generatedRowSetoid τ k l P)) id)
        ((slotRow_new_collapse τ k l b p ((localRaw π).val z)).trans
          ((congrArg (newRowValue τ l b p) (localRaw_sample π z)).trans
            (slotRow_new_collapse τ k l b p z).symm))

theorem rowSetoid_old_lift : generatedRowSetoid τ k l P ≤
    Setoid.comap (fun x => rowEquiv τ l b p (Sum.inl x))
      (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p π P)) := by
  have hc:=rowCollapse_kernel_le_inserted τ k l b p π P
  have hat (x : PhysicalRow τ (growLength l b)) (c : PhysicalRow τ l)
      (hx : rowCollapse τ l b p x=Sum.inl c) :
      (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p π P)).r
        (rowEquiv τ l b p (Sum.inl c)) x :=
    hc ((rowCollapse_old τ l b p c).trans hx.symm)
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate z =>
    have hg:=generatedRowSetoid_mate τ k (growLength l b) (rawInsert τ k l b p π P)
      (slotEquiv τ k l b p (Sum.inl z))
    rw [rawInsert_old] at hg
    exact (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p π P)).trans
      (hat _ _ (slotRow_old_collapse τ k l b p (P.val z)))
        ((generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p π P)).trans hg
          ((generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p π P)).symm
            (hat _ _ (slotRow_old_collapse τ k l b p z))))

theorem rowLabel_kernel_le : Setoid.ker (rowLabel τ k l b p P) ≤
    generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p π P) := by
  intro x y h
  have hc:=rowCollapse_kernel_le_inserted τ k l b p π P
  have hat (x : PhysicalRow τ (growLength l b)) (c : PhysicalRow τ l)
      (hx : rowCollapse τ l b p x=Sum.inl c) :
      (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p π P)).r
        (rowEquiv τ l b p (Sum.inl c)) x :=
    hc ((rowCollapse_old τ l b p c).trans hx.symm)
  change Sum.map (Quotient.mk _) id (rowCollapse τ l b p x) =
    Sum.map (Quotient.mk _) id (rowCollapse τ l b p y) at h
  cases hx : rowCollapse τ l b p x with
  | inl c =>
    cases hy : rowCollapse τ l b p y with
    | inl d =>
      rw [hx,hy] at h
      have hr:=rowSetoid_old_lift τ k l b p π P (Quotient.exact (Sum.inl.inj h))
      exact (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p π P)).trans
        ((generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p π P)).symm (hat x c hx))
          ((generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p π P)).trans hr (hat y d hy))
    | inr u => rw [hx,hy] at h;cases h
  | inr u =>
    cases hy : rowCollapse τ l b p y with
    | inl d => rw [hx,hy] at h;cases h
    | inr v =>
      cases u;cases v
      exact hc (hx.trans hy.symm)

noncomputable def rowQuotientMap : Quotient (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p π P)) →
    Quotient (generatedRowSetoid τ k l P) ⊕ Unit :=
  Quotient.lift (rowLabel τ k l b p P) (fun _ _ h => rowSetoid_le_label τ k l b p π P h)

noncomputable def rowQuotientEquiv : Quotient (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p π P)) ≃
    Quotient (generatedRowSetoid τ k l P) ⊕ Unit := by
  apply Equiv.ofBijective (rowQuotientMap τ k l b p π P)
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y => intro h;exact Quotient.sound (rowLabel_kernel_le τ k l b p π P h)
  · intro x
    cases x with
    | inl x =>
      induction x using Quotient.inductionOn with
      | h x => exact ⟨Quotient.mk _ (rowEquiv τ l b p (Sum.inl x)),rowLabel_old τ k l b p P x⟩
    | inr u => cases u;exact ⟨Quotient.mk _ (rowEquiv τ l b p (Sum.inr 0)),rowLabel_middle τ k l b p P⟩
end Kernel

theorem rowQuotient_card [Fintype B] (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) :
    Nat.card (Quotient (generatedRowSetoid τ k (growLength l b) (rawInsert τ k l b p π P))) =
      Nat.card (Quotient (generatedRowSetoid τ k l P))+1 := by
  rw [Nat.card_congr (rowQuotientEquiv τ k l b p π P),Nat.card_sum,show Nat.card Unit=1 from Nat.card_unique]

end FreeBubble
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `bubble_erased_quotients` -/

section

/-! # Actual shorter-word quotient identities for regular free bubbles

The exact quotient splits apply to the original numeric pairing through
its proved full raw reconstruction. No numerical-label injectivity across
classes, supplied quotient equality, or desired dimension count is used.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeBubble

section Rules
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
  (p : Fin (l b+1)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)

theorem rowQuotientEquiv_old (x : PhysicalRow τ l) :
    rowQuotientEquiv τ k l b p π P
      (Quotient.mk _ (rowEquiv τ l b p (Sum.inl x))) = Sum.inl (Quotient.mk _ x) :=
  rowLabel_old τ k l b p P x

theorem rowQuotientEquiv_middle :
    rowQuotientEquiv τ k l b p π P
      (Quotient.mk _ (rowEquiv τ l b p (Sum.inr 0))) = Sum.inr () :=
  rowLabel_middle τ k l b p P

theorem circleQuotientEquiv_old (next : B → B) (x : PhysicalCircle τ l) :
    circleQuotientEquiv τ k l next b p π P
      (Quotient.mk _ (circleEquiv τ l b p (Sum.inl x))) = Sum.inl (Quotient.mk _ x) :=
  circleLabel_old τ k l next b p π P x
end Rules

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

noncomputable def erasedRowQuotientEquiv :
    Quotient (generatedRowSetoid τ k (growLength l b) W.val) ≃
      Quotient (generatedRowSetoid τ k l
        (erasedRaw τ k l b p next S C A D i j W hs hD hcircle)) ⊕ Unit :=
  (Equiv.cast (congrArg (fun Q : RawPairing τ k (growLength l b) =>
    Quotient (generatedRowSetoid τ k (growLength l b) Q))
      (erasedRaw_rebuild τ k l b p next S C A D i j W hs hD hcircle).symm)).trans
    (rowQuotientEquiv τ k l b p
      (freeSingletonPortEquiv τ k (growLength l b) S C A D i j W b (upperEdge l b p 1) hs hD)
      (erasedRaw τ k l b p next S C A D i j W hs hD hcircle))

noncomputable def erasedCircleQuotientEquiv :
    Quotient (generatedCircleSetoid τ k (growLength l b) next W.val) ≃
      Quotient (generatedCircleSetoid τ k l next
        (erasedRaw τ k l b p next S C A D i j W hs hD hcircle)) ⊕
      Quotient (gramCoordinateSetoid (localRaw
        (freeSingletonPortEquiv τ k (growLength l b) S C A D i j W b (upperEdge l b p 1) hs hD))) :=
  (Equiv.cast (congrArg (fun Q : RawPairing τ k (growLength l b) =>
    Quotient (generatedCircleSetoid τ k (growLength l b) next Q))
      (erasedRaw_rebuild τ k l b p next S C A D i j W hs hD hcircle).symm)).trans
    (circleQuotientEquiv τ k l next b p
      (freeSingletonPortEquiv τ k (growLength l b) S C A D i j W b (upperEdge l b p 1) hs hD)
      (erasedRaw τ k l b p next S C A D i j W hs hD hcircle))

include hs hD hcircle in
theorem erasedRowQuotient_card :
    Nat.card (Quotient (generatedRowSetoid τ k (growLength l b) W.val)) =
      Nat.card (Quotient (generatedRowSetoid τ k l
        (erasedRaw τ k l b p next S C A D i j W hs hD hcircle)))+1 := by
  rw [Nat.card_congr (erasedRowQuotientEquiv τ k l b p next S C A D i j W hs hD hcircle),
    Nat.card_sum,show Nat.card Unit=1 from Nat.card_unique]

include hs hD hcircle in
theorem erasedCircleQuotient_card :
    Nat.card (Quotient (generatedCircleSetoid τ k (growLength l b) next W.val)) =
      Nat.card (Quotient (generatedCircleSetoid τ k l next
        (erasedRaw τ k l b p next S C A D i j W hs hD hcircle)))+2 := by
  rw [Nat.card_congr (erasedCircleQuotientEquiv τ k l b p next S C A D i j W hs hD hcircle),
    Nat.card_sum,localRaw_circle_card]
end Actual

end FreeBubble
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `bubble_label_coordinates` -/

section

/-! # Source and paired-coordinate charts for the true bubble quotients

The quotient split fixes every original source and outer circle. Every
upper Gram edge is either one retained lower edge or one of the two new
literal edges, with both coordinate ports transported together.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeBubble

noncomputable def localCoordinateEquiv (π : Equiv.Perm (Fin 2)) :
    Quotient (gramCoordinateSetoid (localRaw π)) ≃ Fin 2 :=
  (gramFreshCoordinateQuotientEquiv 0 π.symm gramOneLoopRawPairing).trans
    (gramOneCoordinateQuotientEquiv gramOneLoopPattern)

 theorem localCoordinateEquiv_first (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    localCoordinateEquiv π (Quotient.mk _ ((0 : Fin 2),u))=u := rfl

 theorem localCoordinateEquiv_second (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    localCoordinateEquiv π (Quotient.mk _ ((1 : Fin 2),u))=π u := by
  change (gramFreshCoordinateCollapse 0 π.symm ((1 : Fin 2),u)).2=π u
  rw [show (1 : Fin 2)=Fin.last (0+1) from rfl,gramFreshCoordinateCollapse_last]
  rfl

 theorem localCoordinateEquiv_port_injective (π : Equiv.Perm (Fin 2)) (e : Fin 2) :
    Function.Injective (fun u : Fin 2 => localCoordinateEquiv π (Quotient.mk _ (e,u))) := by
  fin_cases e
  · exact fun _ _ h => h
  · intro u v h
    change localCoordinateEquiv π (Quotient.mk _ ((1 : Fin 2),u))=
      localCoordinateEquiv π (Quotient.mk _ ((1 : Fin 2),v)) at h
    rw [localCoordinateEquiv_second,localCoordinateEquiv_second] at h
    exact π.injective h

section Fixed
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) (p : Fin (l b+1)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)

 theorem rowQuotient_source (c : B) (a : Fin ((τ c).squares+1)) :
    rowQuotientEquiv τ k l b p π P
      (generatedSourceRowClass τ k (growLength l b) (rawInsert τ k l b p π P) c a)=
        Sum.inl (generatedSourceRowClass τ k l P c a) := by
  induction a using Fin.cases with
  | zero =>
    change Sum.map (Quotient.mk _) id (rowCollapse τ l b p (Sum.inr ⟨c,Fin.last (growLength l b c)⟩))=_
    rw [rowCollapse_walk_last]
    rfl
  | succ a =>
    change Sum.map (Quotient.mk _) id (rowCollapse τ l b p (Sum.inl ⟨c,a⟩))=_
    rw [rowCollapse_source]
    rfl

 theorem circleQuotient_source (c : B) (a : Fin ((τ c).interior+4)) :
    circleQuotientEquiv τ k l next b p π P
      (generatedSourceCircleClass τ k (growLength l b) next (rawInsert τ k l b p π P) c a)=
        Sum.inl (generatedSourceCircleClass τ k l next P c a) := by
  have h:=circleLabel_old τ k l next b p π P (Sum.inl ⟨c,a⟩)
  rw [circleEquiv_source] at h
  exact h

 theorem circleQuotient_outer (c : B) (a : Fin 2) :
    circleQuotientEquiv τ k l next b p π P
      (Quotient.mk _ (Sum.inr (Sum.inl (c,a))))=
        Sum.inl (Quotient.mk _ (Sum.inr (Sum.inl (c,a)))) := by
  have h:=circleLabel_old τ k l next b p π P (Sum.inr (Sum.inl (c,a)))
  rw [circleEquiv_outer] at h
  exact h

include k in
 theorem circleEquiv_retained (c : B) (e : Fin (l c)) (u : Fin 2) :
    circleEquiv τ l b p (Sum.inl (Sum.inr (Sum.inr ⟨c,e,u⟩)))=
      Sum.inr (Sum.inr ⟨c,retainedEdge l b p c e,u⟩) := by
  have h:=factorCircle_old τ l b p (freeOutgoingSlot τ k l c e u).1
  rw [freeOutgoingSlot_circle] at h
  change factorCircle τ (growLength l b)
    (factorEquiv τ l b p (Sum.inl ⟨c,Sum.inr (e,⟨u.val,by have hu:=u.isLt;omega⟩)⟩))=
      circleEquiv τ l b p (Sum.inl (Sum.inr (Sum.inr ⟨c,e,u⟩))) at h
  rw [factorEquiv_old_literal] at h
  change factorCircle τ (growLength l b)
    ⟨c,Sum.inr (retainedEdge l b p c e,⟨u.val,by have hu:=u.isLt;omega⟩)⟩=_ at h
  have h0:=freeOutgoingSlot_circle τ k (growLength l b) c (retainedEdge l b p c e) u
  exact h.symm.trans h0

 theorem circleQuotient_retained (c : B) (e : Fin (l c)) (u : Fin 2) :
    circleQuotientEquiv τ k l next b p π P
      (generatedGramClass τ k (growLength l b) next (rawInsert τ k l b p π P)
        c (retainedEdge l b p c e) u)=Sum.inl (generatedGramClass τ k l next P c e u) := by
  have h:=circleLabel_old τ k l next b p π P (Sum.inr (Sum.inr ⟨c,e,u⟩))
  rw [circleEquiv_retained τ k l b p c e u] at h
  exact h

 theorem circleQuotient_new (e u : Fin 2) :
    circleQuotientEquiv τ k l next b p π P
      (generatedGramClass τ k (growLength l b) next (rawInsert τ k l b p π P)
        b (upperEdge l b p e) u)=Sum.inr (Quotient.mk _ (e,u)) := by
  have h:=circleLabel_new τ k l next b p π P (e,u)
  rw [circleEquiv_new] at h
  exact h
end Fixed

 theorem gramEdge_old_or_new (l : B → ℕ) (b c : B) (p : Fin (l b+1))
    (e : Fin (growLength l b c)) :
    (∃ f : Fin (l c), e=retainedEdge l b p c f) ∨
      ∃ h : c=b, ∃ f : Fin 2, Fin.cast (congrArg (growLength l b) h) e=upperEdge l b p f := by
  by_cases hc : c=b
  · subst c
    have he : e.val< l b+2 := by simpa only [growLength_same] using e.isLt
    by_cases h0 : e.val< p.val
    · left
      refine ⟨⟨e.val,by have hp:=p.isLt;omega⟩,?_⟩
      apply Fin.ext
      change e.val=(if b=b ∧ p.val≤ e.val then e.val+2 else e.val)
      simp only [true_and,show ¬p.val≤ e.val from by omega,ite_false]
    · by_cases h1 : e.val< p.val+2
      · right
        refine ⟨rfl,⟨e.val-p.val,by omega⟩,?_⟩
        apply Fin.ext
        change e.val=p.val+(e.val-p.val)
        omega
      · left
        refine ⟨⟨e.val-2,by omega⟩,?_⟩
        apply Fin.ext
        change e.val=(if b=b ∧ p.val≤ e.val-2 then e.val-2+2 else e.val-2)
        simp only [true_and,show p.val≤ e.val-2 from by omega,ite_true]
        omega
  · left
    refine ⟨⟨e.val,by simpa only [growLength_other l b c hc] using e.isLt⟩,?_⟩
    apply Fin.ext
    change e.val=(if c=b ∧ p.val≤ e.val then e.val+2 else e.val)
    simp only [hc,false_and,ite_false]

end FreeBubble
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `bubble_forward_regular` -/

section

/-! # Every independent raw bubble has the genuine regular free leaf

The middle physical row is a singleton generated class. Each new
coordinate class has exactly the two literal edge representatives.
These are forward consequences of the raw constructor, with no labels
or normality predicate on its input.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeBubble
section Fixed
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) (p : Fin (l b+1)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)

theorem rawInsert_middle_singleton :
    GeneratedFreeSingleton τ k (growLength l b) (rawInsert τ k l b p π P) b (upperEdge l b p 1) := by
  have hm : (Sum.inr ⟨b,(upperEdge l b p 1).castSucc⟩ : PhysicalRow τ (growLength l b)) =
      rowEquiv τ l b p (Sum.inr 0) := by
    rw [rowEquiv_new_literal,upperEdge_castSucc_position]
    rfl
  intro x hx
  rw [hm] at hx ⊢
  obtain ⟨v,rfl⟩ := (rowEquiv τ l b p).surjective x
  have hh:=rowSetoid_le_label τ k l b p π P hx
  change rowLabel τ k l b p P (rowEquiv τ l b p v)=
    rowLabel τ k l b p P (rowEquiv τ l b p (Sum.inr 0)) at hh
  cases v with
  | inl x =>
    rw [rowLabel_old,rowLabel_middle] at hh
    cases hh
  | inr v =>
    fin_cases v
    · rfl
    · simp only [rowLabel,rowCollapse_new,
        ite_true,Sum.map_inr,id_eq] at hh
      cases hh

theorem rawInsert_circle_support_iff (x : PhysicalCircle τ (growLength l b)) (u : Fin 2) :
    (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b p π P)).r x
      (circleEquiv τ l b p (Sum.inr ((1 : Fin 2),u))) ↔
    x=circleEquiv τ l b p (Sum.inr ((0 : Fin 2),π u)) ∨
      x=circleEquiv τ l b p (Sum.inr ((1 : Fin 2),u)) := by
  constructor
  · intro hx
    obtain ⟨v,rfl⟩ := (circleEquiv τ l b p).surjective x
    have hh:=circleSetoid_le_label τ k l next b p π P hx
    change circleLabel τ k l next b p π P (circleEquiv τ l b p v)=
      circleLabel τ k l next b p π P (circleEquiv τ l b p (Sum.inr ((1 : Fin 2),u))) at hh
    cases v with
    | inl v => rw [circleLabel_old,circleLabel_new] at hh;cases hh
    | inr v =>
      rw [circleLabel_new,circleLabel_new] at hh
      have hp:=congrArg (localCoordinateEquiv π) (Sum.inr.inj hh)
      rcases v with ⟨e,v⟩
      fin_cases e
      · change localCoordinateEquiv π (Quotient.mk _ ((0 : Fin 2),v))=
          localCoordinateEquiv π (Quotient.mk _ ((1 : Fin 2),u)) at hp
        rw [localCoordinateEquiv_first,localCoordinateEquiv_second] at hp
        subst v
        exact Or.inl rfl
      · change localCoordinateEquiv π (Quotient.mk _ ((1 : Fin 2),v))=
          localCoordinateEquiv π (Quotient.mk _ ((1 : Fin 2),u)) at hp
        rw [localCoordinateEquiv_second,localCoordinateEquiv_second] at hp
        have he:=π.injective hp
        subst v
        exact Or.inr rfl
  · intro hx
    rcases hx with rfl|rfl
    · apply circleLabel_kernel_le τ k l next b p π P
      change circleLabel τ k l next b p π P (circleEquiv τ l b p (Sum.inr ((0 : Fin 2),π u)))=
        circleLabel τ k l next b p π P (circleEquiv τ l b p (Sum.inr ((1 : Fin 2),u)))
      rw [circleLabel_new,circleLabel_new]
      apply congrArg Sum.inr
      apply (localCoordinateEquiv π).injective
      rw [localCoordinateEquiv_first,localCoordinateEquiv_second]
    · exact (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b p π P)).refl _

theorem rawInsert_circle_support_card [Fintype B] (u : Fin 2) :
    Nat.card {x : PhysicalCircle τ (growLength l b) //
      (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b p π P)).r x
        (Sum.inr (Sum.inr ⟨b,upperEdge l b p 1,u⟩))}=2 := by
  let x0:=circleEquiv τ l b p (Sum.inr ((0 : Fin 2),π u))
  let x1:=circleEquiv τ l b p (Sum.inr ((1 : Fin 2),u))
  have hne : x0≠x1 := by
    intro h
    have he:=(circleEquiv τ l b p).injective h
    have hv:=congrArg (fun c : GramCoordinateOccurrence 2 => c.1.val) (Sum.inr.inj he)
    norm_num at hv
  have he : {x : PhysicalCircle τ (growLength l b) //
      (generatedCircleSetoid τ k (growLength l b) next (rawInsert τ k l b p π P)).r x
        (Sum.inr (Sum.inr ⟨b,upperEdge l b p 1,u⟩))} ≃
      {x : PhysicalCircle τ (growLength l b) // x∈({x0,x1} : Finset _)} :=
    Equiv.subtypeEquivRight (fun x => by
      rw [←circleEquiv_new τ l b p 1 u,rawInsert_circle_support_iff]
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rfl)
  rw [Nat.card_congr he,Nat.card_eq_fintype_card,Fintype.card_coe]
  exact Finset.card_pair_eq_two_iff.mpr hne
end Fixed
end FreeBubble
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
