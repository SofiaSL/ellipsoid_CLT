import graph.vertical.root.pair.moving_slot_chart
import graph.wick.copy_partition
import graph.offdiag.gram.fresh.sample

/-!
# Bubble raw

This module collects the following parts, each in its own section:

- `singleton_split`: Literal singleton-row restriction and original raw reconstruction
- `bubble_slots`: Literal insertion of two consecutive Gram edges in one true copy
- `bubble_numeric_chart`: Literal retained numeric chronology after a two-edge free bubble
- `bubble_raw`: Genuine raw two-edge free-bubble insertion
-/

/-! ## `singleton_split` -/

section

/-! # Literal singleton-row restriction and original raw reconstruction

The smaller payload is the genuine pairing on the complement of four
original slots. Its explicit reader, together with the recovered two-port
orientation, reconstructs every original mate. No lower source/Gram-word
presentation or free-leading family factorization is asserted here.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} {d m : ℕ}

def GeneratedFreeSingleton (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (P : RawPairing τ k l) (b : B) (q : Fin (l b)) : Prop :=
  ∀ x : PhysicalRow τ l, (generatedRowSetoid τ k l P).r x (Sum.inr ⟨b,q.castSucc⟩) →
    x = Sum.inr ⟨b,q.castSucc⟩

abbrev FreeRowRetainedSlots (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (q : Fin (l b)) :=
  {z : GlobalSlots (productDegree τ k l) // factorRow τ l z.1 ≠ Sum.inr ⟨b,q.castSucc⟩}

abbrev FreeRowRetainedPairing (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (q : Fin (l b)) :=
  Wick.Pairing (fun z : FreeRowRetainedSlots τ k l b q => z.val.1)

theorem generatedFreeSingleton_retained_mate (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (P : RawPairing τ k l) (b : B) (q : Fin (l b))
    (hs : GeneratedFreeSingleton τ k l P b q) (z : FreeRowRetainedSlots τ k l b q) :
    factorRow τ l (P.val z.val).1 ≠ Sum.inr ⟨b,q.castSucc⟩ := by
  intro he
  have hr:=generatedRowSetoid_mate τ k l P (P.val z.val)
  rw [P.property.1 z.val,he] at hr
  exact z.property (hs _ hr)

/-- Actual restriction to the closed complementary original-slot domain. -/
noncomputable def freeSingletonRetainedPairing (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (P : RawPairing τ k l) (b : B) (q : Fin (l b))
    (hs : GeneratedFreeSingleton τ k l P b q) : FreeRowRetainedPairing τ k l b q := by
  let e : Equiv.Perm (FreeRowRetainedSlots τ k l b q) := {
    toFun := fun z => ⟨P.val z.val,generatedFreeSingleton_retained_mate τ k l P b q hs z⟩
    invFun := fun z => ⟨P.val z.val,generatedFreeSingleton_retained_mate τ k l P b q hs z⟩
    left_inv := fun z => Subtype.ext (P.property.1 z.val)
    right_inv := fun z => Subtype.ext (P.property.1 z.val) }
  exact ⟨e,(fun z => Subtype.ext (P.property.1 z.val)),fun z => P.property.2 z.val⟩

theorem freeSingletonRetainedPairing_apply (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (P : RawPairing τ k l) (b : B) (q : Fin (l b))
    (hs : GeneratedFreeSingleton τ k l P b q) (z : FreeRowRetainedSlots τ k l b q) :
    ((freeSingletonRetainedPairing τ k l P b q hs).val z).val = P.val z.val := rfl

noncomputable def freeSingletonSlotSplit (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (b : B) (q : Fin (l b)) :
    Fin 4 ⊕ FreeRowRetainedSlots τ k l b q ≃ GlobalSlots (productDegree τ k l) :=
  (Equiv.sumCongr (freeRowSlotsEquiv τ k l b q) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun z : GlobalSlots (productDegree τ k l) =>
      factorRow τ l z.1 = Sum.inr ⟨b,q.castSucc⟩))

theorem freeSingletonSlotSplit_row (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (b : B) (q : Fin (l b)) (u : Fin 4) :
    freeSingletonSlotSplit τ k l b q (Sum.inl u) = freeRowSlot τ k l b q u := rfl

theorem freeSingletonSlotSplit_retained (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (b : B) (q : Fin (l b)) (z : FreeRowRetainedSlots τ k l b q) :
    freeSingletonSlotSplit τ k l b q (Sum.inr z) = z.val := rfl

theorem freeSingletonRetainedSlots_card [Fintype B] (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (b : B) (q : Fin (l b)) :
    Nat.card (GlobalSlots (productDegree τ k l)) = 4 + Nat.card (FreeRowRetainedSlots τ k l b q) := by
  rw [←Nat.card_congr (freeSingletonSlotSplit τ k l b q),Nat.card_sum,Nat.card_fin]

def freeRowMateIndex (π : Equiv.Perm (Fin 2)) (u : Fin 4) : Fin 4 :=
  if hu : u.val < 2 then ⟨(π.symm ⟨u.val,hu⟩).val+2,by have h:=(π.symm ⟨u.val,hu⟩).isLt;omega⟩
  else ⟨(π ⟨u.val-2,by have h:=u.isLt;omega⟩).val,by have h:=(π ⟨u.val-2,by omega⟩).isLt;omega⟩

/-- This reader receives only the two-port orientation and the smaller
retained matching; the original complete pairing is not a data field. -/
noncomputable def freeSingletonRawDecode (τ : B → FramedShape) (k : B → Fin 3)
    (l : B → ℕ) (b : B) (q : Fin (l b)) (π : Equiv.Perm (Fin 2))
    (R : FreeRowRetainedPairing τ k l b q) (z : GlobalSlots (productDegree τ k l)) :
    GlobalSlots (productDegree τ k l) :=
  let E:=freeSingletonSlotSplit τ k l b q
  E (Sum.map (freeRowMateIndex π) R.val (E.symm z))

section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
  (S : ∀ b, Fin ((τ b).squares+1) ↪ Fin m)
  (C : ∀ b, Fin ((τ b).interior+4) ↪ Fin d)
  (A : ∀ b, Fin (l b+1) → Fin m) (D : ∀ b, Fin (l b) → Fin d × Fin d)
  (i j : B → Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b => pathLabels (A b) (D b))))
  (b : B) (q : Fin (l b))
  (hs : GeneratedFreeSingleton τ k l W.val b q) (hD : (D b q).1 ≠ (D b q).2)

include hs hD in
theorem freeSingleton_mate_chart (u : Fin 4) :
    W.val.val (freeRowSlot τ k l b q u) = freeRowSlot τ k l b q
      (freeRowMateIndex (freeSingletonPortEquiv τ k l S C A D i j W b q hs hD) u) := by
  let E:=freeSingletonPortEquiv τ k l S C A D i j W b q hs hD
  have hin (v : Fin 2) : W.val.val (freeRowSlot τ k l b q ⟨v.val,by have h:=v.isLt;omega⟩) =
      freeRowSlot τ k l b q ⟨(E.symm v).val+2,by have h:=(E.symm v).isLt;omega⟩ := by
    exact (freeSingletonPortEquiv_reverse_mate τ k l S C A D i j W b q hs hD v).trans
      (freeOutgoingSlot_chart τ k l b q (E.symm v))
  have hout (v : Fin 2) : W.val.val (freeRowSlot τ k l b q ⟨v.val+2,by have h:=v.isLt;omega⟩) =
      freeRowSlot τ k l b q ⟨(E v).val,by have h:=(E v).isLt;omega⟩ := by
    have hm:=freeSingletonPortMap_mate τ k l S C A D i j W b q hs hD v
    rw [freeOutgoingSlot_chart] at hm
    exact hm
  fin_cases u
  · exact hin 0
  · exact hin 1
  · exact hout 0
  · exact hout 1

include hs hD in
theorem freeSingletonRawDecode_actual (z : GlobalSlots (productDegree τ k l)) :
    freeSingletonRawDecode τ k l b q
      (freeSingletonPortEquiv τ k l S C A D i j W b q hs hD)
      (freeSingletonRetainedPairing τ k l W.val b q hs) z = W.val.val z := by
  let E:=freeSingletonSlotSplit τ k l b q
  obtain ⟨x,rfl⟩:=E.surjective z
  change E (Sum.map _ _ (E.symm (E x))) = W.val.val (E x)
  rw [E.symm_apply_apply]
  cases x with
  | inl u =>
    change freeRowSlot τ k l b q _ = W.val.val (freeRowSlot τ k l b q u)
    exact (freeSingleton_mate_chart τ k l S C A D i j W b q hs hD u).symm
  | inr z => rfl

include hs in
theorem freeSingletonRetainedPairing_preserves (z : FreeRowRetainedSlots τ k l b q) :
    productCoordinate τ l S C (walkOutput l A) i j (fun b => pathLabels (A b) (D b))
      ((freeSingletonRetainedPairing τ k l W.val b q hs).val z).val.1 =
    productCoordinate τ l S C (walkOutput l A) i j (fun b => pathLabels (A b) (D b)) z.val.1 :=
  W.property z.val

include hs hD in
/-- Both pieces of the code determine the full actual original raw word. -/
theorem freeSingleton_raw_eq_of_code_eq
    (V : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b => pathLabels (A b) (D b))))
    (hv : GeneratedFreeSingleton τ k l V.val b q)
    (hπ : freeSingletonPortEquiv τ k l S C A D i j W b q hs hD =
      freeSingletonPortEquiv τ k l S C A D i j V b q hv hD)
    (hR : freeSingletonRetainedPairing τ k l W.val b q hs =
      freeSingletonRetainedPairing τ k l V.val b q hv) : W.val = V.val := by
  apply Wick.Pairing.ext
  intro z
  calc
    W.val.val z = freeSingletonRawDecode τ k l b q
        (freeSingletonPortEquiv τ k l S C A D i j W b q hs hD)
        (freeSingletonRetainedPairing τ k l W.val b q hs) z :=
      (freeSingletonRawDecode_actual τ k l S C A D i j W b q hs hD z).symm
    _ = freeSingletonRawDecode τ k l b q
        (freeSingletonPortEquiv τ k l S C A D i j V b q hv hD)
        (freeSingletonRetainedPairing τ k l V.val b q hv) z := by rw [hπ,hR]
    _ = V.val.val z := freeSingletonRawDecode_actual τ k l S C A D i j V b q hv hD z

end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `bubble_slots` -/

section

/-! # Literal insertion of two consecutive Gram edges in one true copy

Every old factor retains its color through an explicit factor equivalence.
The two new edges occupy a specified linear gap, including the initial and
terminal gaps. All original source factors and retained marks are literal.
This is an actual slot layout, with no supplied mate or reconstruction law.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}

namespace FreeBubble

def oldEdge {n : ℕ} (p : Fin (n+1)) (e : Fin n) : Fin (n+2) :=
  ⟨if e.val < p.val then e.val else e.val+2,by have he:=e.isLt;split_ifs <;> omega⟩

def newEdge {n : ℕ} (p : Fin (n+1)) (e : Fin 2) : Fin (n+2) :=
  ⟨p.val+e.val,by have hp:=p.isLt;have he:=e.isLt;omega⟩

def edgeMap {n : ℕ} (p : Fin (n+1)) : Fin n ⊕ Fin 2 → Fin (n+2)
  | Sum.inl e => oldEdge p e
  | Sum.inr e => newEdge p e

theorem edgeMap_injective {n : ℕ} (p : Fin (n+1)) : Function.Injective (edgeMap p) := by
  intro x y h
  cases x with
  | inl e =>
    cases y with
    | inl f =>
      have hv:=congrArg Fin.val h
      change (if e.val < p.val then e.val else e.val+2) =
        (if f.val < p.val then f.val else f.val+2) at hv
      have he : e=f := by apply Fin.ext;split_ifs at hv <;> omega
      exact congrArg Sum.inl he
    | inr f =>
      have hv:=congrArg Fin.val h
      change (if e.val < p.val then e.val else e.val+2) = p.val+f.val at hv
      have hf:=f.isLt
      split_ifs at hv <;> omega
  | inr e =>
    cases y with
    | inl f =>
      have hv:=congrArg Fin.val h
      change p.val+e.val = (if f.val < p.val then f.val else f.val+2) at hv
      have he:=e.isLt
      split_ifs at hv <;> omega
    | inr f =>
      have hv:=congrArg Fin.val h
      change p.val+e.val = p.val+f.val at hv
      exact congrArg Sum.inr (Fin.ext (by omega))

noncomputable def edgeEquiv {n : ℕ} (p : Fin (n+1)) : Fin n ⊕ Fin 2 ≃ Fin (n+2) :=
  Equiv.ofBijective (edgeMap p) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨edgeMap_injective p,by simp⟩)

noncomputable def gramFactorEquiv {n : ℕ} (p : Fin (n+1)) :
    GramTraceFactor n ⊕ GramTraceFactor 2 ≃ GramTraceFactor (n+2) :=
  (Equiv.sumProdDistrib (Fin n) (Fin 2) (Fin 4)).symm.trans
    (Equiv.prodCongr (edgeEquiv p) (Equiv.refl _))

noncomputable def localFactorEquiv (τ : FramedShape) {n : ℕ} (p : Fin (n+1)) :
    Factor τ n ⊕ GramTraceFactor 2 ≃ Factor τ (n+2) :=
  (Equiv.sumAssoc (VerticalRootPairWick.Factor τ) (GramTraceFactor n) (GramTraceFactor 2)).trans
    (Equiv.sumCongr (Equiv.refl _) (gramFactorEquiv p))

theorem localFactorEquiv_source (τ : FramedShape) {n : ℕ} (p : Fin (n+1))
    (f : VerticalRootPairWick.Factor τ) :
    localFactorEquiv τ p (Sum.inl (Sum.inl f)) = Sum.inl f := rfl

theorem localFactorEquiv_old (τ : FramedShape) {n : ℕ} (p : Fin (n+1))
    (e : Fin n) (u : Fin 4) :
    localFactorEquiv τ p (Sum.inl (Sum.inr (e,u))) = Sum.inr (oldEdge p e,u) := rfl

theorem localFactorEquiv_new (τ : FramedShape) {n : ℕ} (p : Fin (n+1))
    (e : Fin 2) (u : Fin 4) :
    localFactorEquiv τ p (Sum.inr (e,u)) = Sum.inr (newEdge p e,u) := rfl

theorem localFactorEquiv_degree (τ : FramedShape) (k : Fin 3) {n : ℕ} (p : Fin (n+1))
    (f : Factor τ n ⊕ GramTraceFactor 2) :
    degree τ k (n+2) (localFactorEquiv τ p f) = Sum.elim (degree τ k n) (fun _ => 1) f := by
  cases f with
  | inl f => cases f <;> rfl
  | inr f => rfl

private noncomputable def sigmaSelected (α : B → Type*) (b : B) :
    (Σ c, α c) ≃ α b ⊕ (Σ c : {c : B // c ≠ b}, α c.val) where
  toFun x := if h : x.1=b then Sum.inl (h ▸ x.2) else Sum.inr ⟨⟨x.1,h⟩,x.2⟩
  invFun x := match x with | Sum.inl y => ⟨b,y⟩ | Sum.inr y => ⟨y.1.val,y.2⟩
  left_inv x := by rcases x with ⟨c,x⟩;by_cases h:c=b;subst c;simp; simp [h]
  right_inv x := by
    cases x with
    | inl x => simp
    | inr x => rcases x with ⟨⟨c,hc⟩,x⟩;simp [hc]

private theorem sigmaSelected_same (α : B → Type*) (b : B) (x : α b) :
    sigmaSelected α b ⟨b,x⟩ = Sum.inl x := by simp [sigmaSelected]

private theorem sigmaSelected_other (α : B → Type*) (b c : B) (hc : c ≠ b) (x : α c) :
    sigmaSelected α b ⟨c,x⟩ = Sum.inr ⟨⟨c,hc⟩,x⟩ := by simp [sigmaSelected,hc]

private def sumMoveRight (α β ν : Type*) : (α ⊕ β) ⊕ ν ≃ (α ⊕ ν) ⊕ β where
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

private noncomputable def sigmaSplice (α β : B → Type*) (b : B) (ν : Type*)
    (e : α b ⊕ ν ≃ β b) (f : ∀ c : {c : B // c ≠ b}, α c.val ≃ β c.val) :
    (Σ c, α c) ⊕ ν ≃ Σ c, β c :=
  (Equiv.sumCongr (sigmaSelected α b) (Equiv.refl _)).trans
    ((sumMoveRight _ _ _).trans
      ((Equiv.sumCongr e (Equiv.sigmaCongrRight f)).trans (sigmaSelected β b).symm))

private theorem sigmaSplice_same (α β : B → Type*) (b : B) (ν : Type*)
    (e : α b ⊕ ν ≃ β b) (f : ∀ c : {c : B // c ≠ b}, α c.val ≃ β c.val) (x : α b) :
    sigmaSplice α β b ν e f (Sum.inl ⟨b,x⟩) = ⟨b,e (Sum.inl x)⟩ := by
  simp only [sigmaSplice,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,sigmaSelected_same]
  rfl

private theorem sigmaSplice_other (α β : B → Type*) (b c : B) (hc : c ≠ b) (ν : Type*)
    (e : α b ⊕ ν ≃ β b) (f : ∀ c : {c : B // c ≠ b}, α c.val ≃ β c.val) (x : α c) :
    sigmaSplice α β b ν e f (Sum.inl ⟨c,x⟩) = ⟨c,f ⟨c,hc⟩ x⟩ := by
  simp only [sigmaSplice,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,sigmaSelected_other α b c hc]
  rfl

private theorem sigmaSplice_new (α β : B → Type*) (b : B) (ν : Type*)
    (e : α b ⊕ ν ≃ β b) (f : ∀ c : {c : B // c ≠ b}, α c.val ≃ β c.val) (x : ν) :
    sigmaSplice α β b ν e f (Sum.inr x) = ⟨b,e (Sum.inr x)⟩ := rfl

noncomputable def growLength (l : B → ℕ) (b : B) (c : B) : ℕ := if c=b then l b+2 else l c

@[simp] theorem growLength_same (l : B → ℕ) (b : B) : growLength l b b = l b+2 := by simp [growLength]
@[simp] theorem growLength_other (l : B → ℕ) (b c : B) (hc : c ≠ b) :
    growLength l b c = l c := by simp [growLength,hc]

private noncomputable def selectedFactorEquiv (τ : B → FramedShape) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) :
    Factor (τ b) (l b) ⊕ GramTraceFactor 2 ≃ Factor (τ b) (growLength l b b) :=
  (localFactorEquiv (τ b) p).trans (Equiv.cast (by rw [growLength_same]))

private noncomputable def otherFactorEquiv (τ : B → FramedShape) (l : B → ℕ)
    (b : B) (c : {c : B // c ≠ b}) : Factor (τ c.val) (l c.val) ≃
      Factor (τ c.val) (growLength l b c.val) :=
  Equiv.cast (by rw [growLength_other l b c.val c.property])

noncomputable def factorEquiv (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) : ProductFactor τ l ⊕ GramTraceFactor 2 ≃ ProductFactor τ (growLength l b) :=
  sigmaSplice (fun c => Factor (τ c) (l c)) (fun c => Factor (τ c) (growLength l b c)) b
    (GramTraceFactor 2) (selectedFactorEquiv τ l b p) (otherFactorEquiv τ l b)

theorem factorEquiv_same (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (f : Factor (τ b) (l b)) :
    factorEquiv τ l b p (Sum.inl ⟨b,f⟩) = ⟨b,selectedFactorEquiv τ l b p (Sum.inl f)⟩ :=
  sigmaSplice_same (fun c => Factor (τ c) (l c)) (fun c => Factor (τ c) (growLength l b c)) b
    (GramTraceFactor 2) (selectedFactorEquiv τ l b p) (otherFactorEquiv τ l b) f

theorem factorEquiv_other (τ : B → FramedShape) (l : B → ℕ) (b c : B) (hc : c ≠ b)
    (p : Fin (l b+1)) (f : Factor (τ c) (l c)) :
    factorEquiv τ l b p (Sum.inl ⟨c,f⟩) = ⟨c,otherFactorEquiv τ l b ⟨c,hc⟩ f⟩ :=
  sigmaSplice_other (fun c => Factor (τ c) (l c)) (fun c => Factor (τ c) (growLength l b c)) b c hc
    (GramTraceFactor 2) (selectedFactorEquiv τ l b p) (otherFactorEquiv τ l b) f

theorem factorEquiv_new (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (f : GramTraceFactor 2) :
    factorEquiv τ l b p (Sum.inr f) = ⟨b,selectedFactorEquiv τ l b p (Sum.inr f)⟩ :=
  sigmaSplice_new (fun c => Factor (τ c) (l c)) (fun c => Factor (τ c) (growLength l b c)) b
    (GramTraceFactor 2) (selectedFactorEquiv τ l b p) (otherFactorEquiv τ l b) f

private theorem factorCast_degree (τ : FramedShape) (k : Fin 3) {n r : ℕ}
    (h : n=r) (f : Factor τ n) :
    degree τ k r (cast (congrArg (Factor τ) h) f) = degree τ k n f := by
  cases h
  rfl

theorem factorEquiv_degree (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (f : ProductFactor τ l ⊕ GramTraceFactor 2) :
    productDegree τ k (growLength l b) (factorEquiv τ l b p f) =
      Sum.elim (productDegree τ k l) (fun _ => 1) f := by
  cases f with
  | inl f =>
    rcases f with ⟨c,f⟩
    by_cases hc : c=b
    · subst c
      rw [factorEquiv_same]
      change degree (τ b) (k b) (growLength l b b)
        (cast _ (localFactorEquiv (τ b) p (Sum.inl f))) = degree (τ b) (k b) (l b) f
      exact (factorCast_degree (τ b) (k b) (growLength_same l b).symm _).trans
        (localFactorEquiv_degree (τ b) (k b) p (Sum.inl f))
    · rw [factorEquiv_other τ l b c hc]
      change degree (τ c) (k c) (growLength l b c) (cast _ f) = degree (τ c) (k c) (l c) f
      exact factorCast_degree (τ c) (k c) (growLength_other l b c hc).symm f
  | inr f =>
    rw [factorEquiv_new]
    change degree (τ b) (k b) (growLength l b b)
      (cast _ (localFactorEquiv (τ b) p (Sum.inr f))) = 1
    exact (factorCast_degree (τ b) (k b) (growLength_same l b).symm _).trans
      (localFactorEquiv_degree (τ b) (k b) p (Sum.inr f))

noncomputable def slotEquiv (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) :
    GlobalSlots (productDegree τ k l) ⊕ GramWickSlot 2 ≃
      GlobalSlots (productDegree τ k (growLength l b)) :=
  (Equiv.sumSigmaDistrib (fun f : ProductFactor τ l ⊕ GramTraceFactor 2 =>
    Fin (Sum.elim (productDegree τ k l) (fun _ => 1) f))).symm.trans
      (Equiv.sigmaCongr (factorEquiv τ l b p)
        (fun f => finCongr (factorEquiv_degree τ k l b p f).symm))

theorem slotEquiv_old_factor (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (z : GlobalSlots (productDegree τ k l)) :
    (slotEquiv τ k l b p (Sum.inl z)).1 = factorEquiv τ l b p (Sum.inl z.1) := rfl

theorem slotEquiv_new_factor (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (z : GramWickSlot 2) :
    (slotEquiv τ k l b p (Sum.inr z)).1 = factorEquiv τ l b p (Sum.inr z.1) := rfl

end FreeBubble
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `bubble_numeric_chart` -/

section

/-! # Literal retained numeric chronology after a two-edge free bubble

The incoming retained representative of the joined sample is selected.
The outgoing representative may differ at the one cut position; its true
numeric equality is the sole local join used here. Source labels and
outer coordinate labels remain the original ones.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeBubble

noncomputable def retainedEdge (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (c : B) (e : Fin (l c)) : Fin (growLength l b c) :=
  ⟨if c=b ∧ p.val≤ e.val then e.val+2 else e.val,by
    by_cases hc:c=b
    · subst c
      rw [growLength_same]
      have h:=e.isLt
      split_ifs <;> omega
    · rw [growLength_other l b c hc]
      simp only [hc,false_and,ite_false]
      exact e.isLt⟩

noncomputable def retainedPosition (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (c : B) (a : Fin (l c+1)) : Fin (growLength l b c+1) :=
  ⟨if c=b ∧ p.val< a.val then a.val+2 else a.val,by
    by_cases hc:c=b
    · subst c
      rw [growLength_same]
      have h:=a.isLt
      split_ifs <;> omega
    · rw [growLength_other l b c hc]
      simp only [hc,false_and,ite_false]
      exact a.isLt⟩

noncomputable def bubblePosition (l : B → ℕ) (b : B) (p : Fin (l b+1)) (t : Fin 3) :
    Fin (growLength l b b+1) :=
  ⟨p.val+t.val,by rw [growLength_same];have hp:=p.isLt;have ht:=t.isLt;omega⟩

 theorem retainedPosition_zero (l : B → ℕ) (b : B) (p : Fin (l b+1)) (c : B) :
    retainedPosition l b p c 0=0 := by
  apply Fin.ext
  change (if c=b ∧ p.val<0 then 0+2 else 0)=0
  simp only [Nat.not_lt_zero,and_false,ite_false]

 theorem retainedPosition_succ (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (c : B) (e : Fin (l c)) :
    retainedPosition l b p c e.succ=(retainedEdge l b p c e).succ := by
  apply Fin.ext
  change (if c=b ∧ p.val< e.val+1 then e.val+1+2 else e.val+1)=
    (if c=b ∧ p.val≤ e.val then e.val+2 else e.val)+1
  by_cases hc:c=b <;> simp only [hc,true_and,false_and,ite_false]
  split_ifs <;> omega

section Numeric
variable {m : ℕ} (l : B → ℕ) (b : B) (p : Fin (l b+1))
  (A : ∀ c, Fin (growLength l b c+1) → Fin m)
  (hjoin : A b (bubblePosition l b p 0)=A b (bubblePosition l b p 2))

include hjoin

 theorem retainedPosition_left_label (c : B) (e : Fin (l c)) :
    A c (retainedPosition l b p c e.castSucc)=A c (retainedEdge l b p c e).castSucc := by
  by_cases hc:c=b
  · subst c
    by_cases he:e.val=p.val
    · have h0 : retainedPosition l b p b e.castSucc=bubblePosition l b p 0 := by
        apply Fin.ext
        change (if b=b ∧ p.val< e.val then e.val+2 else e.val)=p.val+0
        simp only [he,lt_self_iff_false,and_false,ite_false,Nat.add_zero]
      have h2 : (retainedEdge l b p b e).castSucc=bubblePosition l b p 2 := by
        apply Fin.ext
        change (if b=b ∧ p.val≤ e.val then e.val+2 else e.val)=p.val+2
        simp only [he,le_refl,and_self,ite_true]
      rw [h0,h2]
      exact hjoin
    · apply congrArg (A b)
      apply Fin.ext
      change (if b=b ∧ p.val< e.val then e.val+2 else e.val)=
        (if b=b ∧ p.val≤ e.val then e.val+2 else e.val)
      simp only [true_and]
      split_ifs <;> omega
  · apply congrArg (A c)
    apply Fin.ext
    simp only [retainedPosition,retainedEdge,hc,false_and,ite_false,Fin.val_castSucc]

 theorem retainedPosition_last_label (c : B) :
    A c (retainedPosition l b p c (Fin.last (l c)))=A c (Fin.last (growLength l b c)) := by
  by_cases hc:c=b
  · subst c
    by_cases hp:p.val=l b
    · have h0 : retainedPosition l b p b (Fin.last (l b))=bubblePosition l b p 0 := by
        apply Fin.ext
        change (if b=b ∧ p.val< l b then l b+2 else l b)=p.val+0
        simp only [hp,lt_self_iff_false,and_false,ite_false,Nat.add_zero]
      have h2 : (Fin.last (growLength l b b))=bubblePosition l b p 2 := by
        apply Fin.ext
        change growLength l b b=p.val+2
        rw [growLength_same,hp]
      rw [h0,h2]
      exact hjoin
    · apply congrArg (A b)
      apply Fin.ext
      change (if b=b ∧ p.val< l b then l b+2 else l b)=growLength l b b
      rw [growLength_same]
      have hp':=p.isLt
      simp only [true_and]
      split_ifs <;> omega
  · apply congrArg (A c)
    apply Fin.ext
    change (if c=b ∧ p.val< l c then l c+2 else l c)=growLength l b c
    simp only [hc,false_and,ite_false,growLength_other l b c hc]
end Numeric

noncomputable def retainedWalkRows {m : ℕ} (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (A : ∀ c, Fin (growLength l b c+1) → Fin m) (c : B) (a : Fin (l c+1)) : Fin m :=
  A c (retainedPosition l b p c a)

noncomputable def retainedGramCircles {d : ℕ} (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (D : ∀ c, Fin (growLength l b c) → Fin d × Fin d) (c : B) (e : Fin (l c)) : Fin d × Fin d :=
  D c (retainedEdge l b p c e)

private theorem numericFactorCast_source (τ : FramedShape) {n r : ℕ} (h : n=r)
    (f : VerticalRootPairWick.Factor τ) :
    cast (congrArg (Factor τ) h) (Sum.inl f)=Sum.inl f := by cases h;rfl

private theorem numericFactorCast_gram (τ : FramedShape) {n r : ℕ} (h : n=r)
    (e : Fin n) (u : Fin 4) :
    cast (congrArg (Factor τ) h) (Sum.inr (e,u))=Sum.inr (Fin.cast h e,u) := by cases h;rfl

 theorem factorEquiv_source_literal (τ : B → FramedShape) (l : B → ℕ) (b c : B)
    (p : Fin (l b+1)) (f : VerticalRootPairWick.Factor (τ c)) :
    factorEquiv τ l b p (Sum.inl ⟨c,Sum.inl f⟩)=⟨c,Sum.inl f⟩ := by
  by_cases hc:c=b
  · subst c
    rw [factorEquiv_same]
    change (⟨b,cast (congrArg (Factor (τ b)) (growLength_same l b).symm) (localFactorEquiv (τ b) p (Sum.inl (Sum.inl f)))⟩ : ProductFactor τ (growLength l b))=_
    rw [localFactorEquiv_source]
    exact congrArg (fun f : Factor (τ b) (growLength l b b) => (⟨b,f⟩ : ProductFactor τ (growLength l b)))
      (numericFactorCast_source (τ b) (growLength_same l b).symm f)
  · rw [factorEquiv_other τ l b c hc]
    change (⟨c,cast (congrArg (Factor (τ c)) (growLength_other l b c hc).symm) (Sum.inl f)⟩ : ProductFactor τ (growLength l b))=_
    exact congrArg (fun f : Factor (τ c) (growLength l b c) => (⟨c,f⟩ : ProductFactor τ (growLength l b)))
      (numericFactorCast_source (τ c) (growLength_other l b c hc).symm f)

 theorem factorEquiv_old_literal (τ : B → FramedShape) (l : B → ℕ) (b c : B)
    (p : Fin (l b+1)) (e : Fin (l c)) (u : Fin 4) :
    factorEquiv τ l b p (Sum.inl ⟨c,Sum.inr (e,u)⟩)=⟨c,Sum.inr (retainedEdge l b p c e,u)⟩ := by
  by_cases hc:c=b
  · subst c
    rw [factorEquiv_same]
    change (⟨b,cast (congrArg (Factor (τ b)) (growLength_same l b).symm) (localFactorEquiv (τ b) p (Sum.inl (Sum.inr (e,u))))⟩ : ProductFactor τ (growLength l b))=_
    rw [localFactorEquiv_old,numericFactorCast_gram (τ b) (growLength_same l b).symm]
    apply congrArg (fun e : Fin (growLength l b b) => (⟨b,Sum.inr (e,u)⟩ : ProductFactor τ (growLength l b)))
    apply Fin.ext
    change (if e.val< p.val then e.val else e.val+2)=(if b=b ∧ p.val≤ e.val then e.val+2 else e.val)
    simp only [true_and]
    split_ifs <;> omega
  · rw [factorEquiv_other τ l b c hc]
    change (⟨c,cast (congrArg (Factor (τ c)) (growLength_other l b c hc).symm) (Sum.inr (e,u))⟩ : ProductFactor τ (growLength l b))=_
    rw [numericFactorCast_gram (τ c) (growLength_other l b c hc).symm]
    apply congrArg (fun e : Fin (growLength l b c) => (⟨c,Sum.inr (e,u)⟩ : ProductFactor τ (growLength l b)))
    apply Fin.ext
    change e.val=(if c=b ∧ p.val≤ e.val then e.val+2 else e.val)
    simp only [hc,false_and,ite_false]

 theorem factorEquiv_old_coordinate {d m : ℕ} (τ : B → FramedShape) (l : B → ℕ)
    (b : B) (p : Fin (l b+1))
    (S : ∀ c, Fin ((τ c).squares+1) ↪ Fin m) (C : ∀ c, Fin ((τ c).interior+4) ↪ Fin d)
    (A : ∀ c, Fin (growLength l b c+1) → Fin m) (D : ∀ c, Fin (growLength l b c) → Fin d × Fin d)
    (i j : B → Fin d) (hjoin : A b (bubblePosition l b p 0)=A b (bubblePosition l b p 2))
    (f : ProductFactor τ l) :
    productCoordinate τ (growLength l b) S C (walkOutput (growLength l b) A) i j
      (fun c => pathLabels (A c) (D c)) (factorEquiv τ l b p (Sum.inl f))=
    productCoordinate τ l S C (walkOutput l (retainedWalkRows l b p A)) i j
      (fun c => pathLabels (retainedWalkRows l b p A c) (retainedGramCircles l b p D c)) f := by
  rcases f with ⟨c,f⟩
  cases f with
  | inl f =>
    rw [factorEquiv_source_literal]
    cases f with
    | inl x => rfl
    | inr u =>
      fin_cases u <;> simp [productCoordinate,coordinate,movingRootCoordinate,movingExtraCoordinate,
        walkOutput,retainedWalkRows,retainedPosition_zero]
  | inr x =>
    rcases x with ⟨e,u⟩
    rw [factorEquiv_old_literal]
    have hl:=retainedPosition_left_label l b p A hjoin c e
    have hr:=congrArg (A c) (retainedPosition_succ l b p c e)
    fin_cases u <;> simp [productCoordinate,coordinate,gramTraceCoordinate,pathLabels,
      retainedWalkRows,retainedGramCircles,hl,hr]

end FreeBubble
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `bubble_raw` -/

section

/-! # Genuine raw two-edge free-bubble insertion

The new eight original factors have the actual two-edge leading matching.
One Fin2 orientation and the proper lower original pairing determine the
entire grown raw word, and are recovered jointly from it. No assertion
about numerical labels or full free-leading family fibers occurs here.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeBubble

/-- The orientation is outgoing(second) -> incoming(first). -/
noncomputable def localRaw (π : Equiv.Perm (Fin 2)) : GramRawPairing 2 :=
  gramFreshInsert 0 π.symm gramOneLoopRawPairing

theorem localRaw_middle (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    (localRaw π).val (gramOutgoingSlot (1 : Fin 2) u) = gramIncomingSlot (0 : Fin 2) (π u) := by
  have h:=gramFreshInsert_new 0 π.symm gramOneLoopRawPairing (gramOutgoingSlot (0 : Fin 1) (π u))
  rw [gramFreshNewSlot_outgoing,gramOneLoopRawPairing_outgoing,gramFreshNewSlot_incoming,
    Equiv.symm_apply_apply] at h
  have hlast : Fin.last (0+1) = (1 : Fin 2) := by decide
  have hfirst : (Fin.last 0).castSucc = (0 : Fin 2) := by decide
  rw [hlast,hfirst] at h
  exact h

theorem localRaw_other (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    (localRaw π).val (gramIncomingSlot (1 : Fin 2) u) = gramOutgoingSlot (0 : Fin 2) (π u) := by
  have h:=gramFreshInsert_old 0 π.symm gramOneLoopRawPairing (gramIncomingSlot (Fin.last 0) (π u))
  rw [gramFreshOldSlot_incoming_last] at h
  have hzero : Fin.last 0 = (0 : Fin 1) := by decide
  rw [hzero,gramOneLoopRawPairing_incoming,gramFreshOldSlot_outgoing,Equiv.symm_apply_apply] at h
  have hlast : Fin.last (0+1) = (1 : Fin 2) := by decide
  have hfirst : (0 : Fin 1).castSucc = (0 : Fin 2) := by decide
  rw [hlast,hfirst] at h
  exact h

theorem localRaw_injective : Function.Injective localRaw := by
  intro π χ h
  apply Equiv.ext
  intro u
  have hm:=congrArg (fun P : GramRawPairing 2 => P.val (gramOutgoingSlot (1 : Fin 2) u)) h
  rw [localRaw_middle,localRaw_middle] at hm
  have hv:=congrArg (fun z : GramWickSlot 2 => gramFactorCoordinate z.1) hm
  rw [gramIncomingSlot_coordinate,gramIncomingSlot_coordinate] at hv
  exact congrArg Prod.snd hv

noncomputable def insertedPerm (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) :
    Equiv.Perm (GlobalSlots (productDegree τ k (growLength l b))) :=
  (slotEquiv τ k l b p).symm.trans
    ((Equiv.sumCongr P.val (localRaw π).val).trans (slotEquiv τ k l b p))

theorem insertedPerm_old (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
    (z : GlobalSlots (productDegree τ k l)) :
    insertedPerm τ k l b p π P (slotEquiv τ k l b p (Sum.inl z)) =
      slotEquiv τ k l b p (Sum.inl (P.val z)) := by
  simp only [insertedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl]

theorem insertedPerm_new (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
    (z : GramWickSlot 2) :
    insertedPerm τ k l b p π P (slotEquiv τ k l b p (Sum.inr z)) =
      slotEquiv τ k l b p (Sum.inr ((localRaw π).val z)) := by
  simp only [insertedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr]

/-- The full raw constructor retains the actual original factor colors. -/
noncomputable def rawInsert (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) :
    RawPairing τ k (growLength l b) := by
  refine ⟨insertedPerm τ k l b p π P,?_,?_⟩
  · intro z
    obtain ⟨x,rfl⟩:=(slotEquiv τ k l b p).surjective z
    cases x with
    | inl z => rw [insertedPerm_old,insertedPerm_old,P.property.1]
    | inr z => rw [insertedPerm_new,insertedPerm_new,(localRaw π).property.1]
  · intro z h
    obtain ⟨x,rfl⟩:=(slotEquiv τ k l b p).surjective z
    cases x with
    | inl z =>
      rw [insertedPerm_old] at h
      have he := (slotEquiv_old_factor τ k l b p (P.val z)).symm.trans
        (h.trans (slotEquiv_old_factor τ k l b p z))
      exact P.property.2 z (Sum.inl.inj ((factorEquiv τ l b p).injective he))
    | inr z =>
      rw [insertedPerm_new] at h
      have he := (slotEquiv_new_factor τ k l b p ((localRaw π).val z)).symm.trans
        (h.trans (slotEquiv_new_factor τ k l b p z))
      exact (localRaw π).property.2 z (Sum.inr.inj ((factorEquiv τ l b p).injective he))

theorem rawInsert_old (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
    (z : GlobalSlots (productDegree τ k l)) :
    (rawInsert τ k l b p π P).val (slotEquiv τ k l b p (Sum.inl z)) =
      slotEquiv τ k l b p (Sum.inl (P.val z)) := insertedPerm_old τ k l b p π P z

theorem rawInsert_new (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
    (z : GramWickSlot 2) :
    (rawInsert τ k l b p π P).val (slotEquiv τ k l b p (Sum.inr z)) =
      slotEquiv τ k l b p (Sum.inr ((localRaw π).val z)) := insertedPerm_new τ k l b p π P z

/-- Equal grown words recover both the orientation and the complete lower
raw word. The insertion gap is the fixed literal boundary of this family. -/
theorem rawInsert_injective (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) :
    Function.Injective (fun x : Equiv.Perm (Fin 2) × RawPairing τ k l =>
      rawInsert τ k l b p x.1 x.2) := by
  intro x y h
  have hp : x.2=y.2 := by
    apply Wick.Pairing.ext
    intro z
    have hm:=congrArg (fun Q : RawPairing τ k (growLength l b) =>
      Q.val (slotEquiv τ k l b p (Sum.inl z))) h
    rw [rawInsert_old,rawInsert_old] at hm
    exact Sum.inl.inj ((slotEquiv τ k l b p).injective hm)
  have hπ : localRaw x.1=localRaw y.1 := by
    apply Wick.Pairing.ext
    intro z
    have hm:=congrArg (fun Q : RawPairing τ k (growLength l b) =>
      Q.val (slotEquiv τ k l b p (Sum.inr z))) h
    rw [rawInsert_new,rawInsert_new] at hm
    exact Sum.inr.inj ((slotEquiv τ k l b p).injective hm)
  exact Prod.ext (localRaw_injective hπ) hp

end FreeBubble
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
