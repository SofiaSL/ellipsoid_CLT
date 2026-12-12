import graph.vertical.root.pair.free.loop_identification
import graph.vertical.root.pair.generated.continuation_ledger
import graph.vertical.root.pair.free.bubble_raw
import graph.offdiag.gram.one_edge_loop

/-!
# Loop raw

This module collects the following parts, each in its own section:

- `leading_label_factor`: The real regular free bubble has its exact finite label factor
- `loop_label_factor`: The actual one-edge free loop has its exact coordinate label factor
- `loop_slots`: Literal one-edge loop insertion in a mixed original word
- `loop_numeric_chart`: Literal retained numeric chronology after a one-edge free loop
- `loop_raw`: Actual one-edge free-loop raw insertion
-/

/-! ## `leading_label_factor` -/

section

/-! # The real regular free bubble has its exact finite label factor

The actual mate/physical-support hypotheses construct the source-disjoint
pair cut. Every remaining source and coordinate label stays fixed, while
this bubble contributes exactly one arbitrary sample and one unequal
coordinate pair. No lower-word kernel or counting estimate is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B] {d m : ℕ}

section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (S : ∀ b, Fin ((τ b).squares+1) ↪ Fin m)
  (C : ∀ b, Fin ((τ b).interior+4) ↪ Fin d)
  (A : ∀ b, Fin (l b+1) → Fin m) (D : ∀ b, Fin (l b) → Fin d × Fin d)
  (i j : B → Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b => pathLabels (A b) (D b))))
  (b : B) (q : Fin (l b)) (hq : 0< q.val)
  (hsingle : ∀ x : PhysicalRow τ l,
    (generatedRowSetoid τ k l W.val).r x (Sum.inr ⟨b,q.castSucc⟩) → x=Sum.inr ⟨b,q.castSucc⟩)
  (hD : (D b q).1≠(D b q).2)
  (hcircle : ∀ u : Fin 2, Nat.card {x : PhysicalCircle τ l //
    (generatedCircleSetoid τ k l next W.val).r x (Sum.inr (Sum.inr ⟨b,q,u⟩))}=2)

include hsingle hD hcircle

 theorem free_regular_gram_class_edge (b' : B) (e : Fin (l b')) (u v : Fin 2)
    (heq : generatedGramClass τ k l next W.val b' e u=generatedGramClass τ k l next W.val b q v) :
    (⟨b',e⟩ : Σ a : B, Fin (l a))=⟨b,q⟩ ∨
      (⟨b',e⟩ : Σ a : B, Fin (l a))=⟨b,freePrecedingEdge l b q hq⟩ := by
  have hs:=free_singleton_regular_circle_support τ k l next S C A D i j W b q hq
    hsingle hD hcircle v (Sum.inr (Sum.inr ⟨b',e,u⟩)) (Quotient.exact heq)
  rcases hs with hs|hs
  · exact Or.inl (congrArg (fun x : GramCircles l => (⟨x.1,x.2.1⟩ : Σ a : B, Fin (l a)))
      (Sum.inr.inj (Sum.inr.inj hs)))
  · exact Or.inr (congrArg (fun x : GramCircles l => (⟨x.1,x.2.1⟩ : Σ a : B, Fin (l a)))
      (Sum.inr.inj (Sum.inr.inj hs)))

 theorem free_regular_preceding_circle_class (u : Fin 2) :
    generatedGramClass τ k l next W.val b (freePrecedingEdge l b q hq) u=
      generatedGramClass τ k l next W.val b q
        ((freeSingletonPortEquiv τ k l S C A D i j W b q hsingle hD).symm u) := by
  let E:=freeSingletonPortEquiv τ k l S C A D i j W b q hsingle hD
  have hm:=freeSingletonPortMap_mate τ k l S C A D i j W b q hsingle hD (E.symm u)
  change W.val.val (freeOutgoingSlot τ k l b q (E.symm u))=freeIncomingSlot τ k l b q (E (E.symm u)) at hm
  rw [E.apply_symm_apply,freeIncomingSlot_eq_preceding τ k l b q hq] at hm
  have hr:=generatedCircleSetoid_mate τ k l next W.val (freeOutgoingSlot τ k l b q (E.symm u))
  rw [hm,gramEdgeRightSlot_circle,freeOutgoingSlot_circle] at hr
  exact Quotient.sound hr

 theorem free_regular_edge_classes_inside (b' : B) (e : Fin (l b'))
    (he : (⟨b',e⟩ : Σ a : B, Fin (l a))=⟨b,q⟩ ∨
      (⟨b',e⟩ : Σ a : B, Fin (l a))=⟨b,freePrecedingEdge l b q hq⟩) (u : Fin 2) :
    ∃ v : Fin 2, generatedGramClass τ k l next W.val b' e u=generatedGramClass τ k l next W.val b q v := by
  rcases he with he|he
  · have hb:=congrArg Sigma.fst he
    change b'=b at hb
    subst b'
    have hv:=congrArg (fun x : Σ a : B, Fin (l a) => x.2.val) he
    have he':e=q:=Fin.ext hv
    subst e
    exact ⟨u,rfl⟩
  · have hb:=congrArg Sigma.fst he
    change b'=b at hb
    subst b'
    have hv:=congrArg (fun x : Σ a : B, Fin (l a) => x.2.val) he
    have he':e=freePrecedingEdge l b q hq:=Fin.ext hv
    subst e
    exact ⟨_,free_regular_preceding_circle_class τ k l next S C A D i j W b q hq hsingle hD hcircle u⟩

noncomputable def freeSingletonRegularLabelCut (htrace : ∀ a, j a=i (next a)) :
    GeneratedLabelPairCut τ k l next W.val where
  row := Quotient.mk _ (Sum.inr ⟨b,q.castSucc⟩)
  circle := {
    toFun := generatedGramClass τ k l next W.val b q
    inj' := by
      have hn:=generatedGramCircle_ports_ne τ k l S C A D i j W next htrace b q hD
      intro u v h
      fin_cases u <;> fin_cases v
      · rfl
      · exact False.elim (hn h)
      · exact False.elim (hn h.symm)
      · rfl }
  sourceRow_ne := by
    intro b' a he
    apply free_singleton_row_not_protected τ k l S C A D i j W b q hsingle
    rw [←he]
    exact generatedSourceRowClass_mem_protected τ k l W.val b' a
  sourceCircle_ne := by
    intro b' a u he
    change generatedSourceCircleClass τ k l next W.val b' a=generatedGramClass τ k l next W.val b q u at he
    apply free_singleton_regular_circle_not_protected τ k l next S C A D i j W b q hq hsingle hD hcircle u
    change generatedGramClass τ k l next W.val b q u∈protectedGeneratedCircles τ k l next W.val
    rw [←he]
    exact generatedSourceCircleClass_mem_protected τ k l next W.val b' a
  outer_ne := by
    intro b' s u he
    change Quotient.mk (generatedCircleSetoid τ k l next W.val) (Sum.inr (Sum.inl (b',s)))=
      generatedGramClass τ k l next W.val b q u at he
    apply free_singleton_regular_circle_not_protected τ k l next S C A D i j W b q hq hsingle hD hcircle u
    change generatedGramClass τ k l next W.val b q u∈protectedGeneratedCircles τ k l next W.val
    rw [←he]
    exact generatedOuterCircleClass_mem_protected τ k l next W.val (b',s)
  gram_anchor := ⟨b,q,rfl,rfl⟩
  gram_pair_closed := by
    intro b' e
    constructor
    · rintro ⟨u,hu⟩
      exact free_regular_edge_classes_inside τ k l next S C A D i j W b q hq hsingle hD hcircle b' e
        (free_regular_gram_class_edge τ k l next S C A D i j W b q hq hsingle hD hcircle b' e 0 u hu) 1
    · rintro ⟨u,hu⟩
      exact free_regular_edge_classes_inside τ k l next S C A D i j W b q hq hsingle hD hcircle b' e
        (free_regular_gram_class_edge τ k l next S C A D i j W b q hq hsingle hD hcircle b' e 1 u hu) 0

 theorem free_regular_bubble_labels_card (htrace : ∀ a, j a=i (next a))
    (ref : GeneratedClassLabels τ k l next W.val d m) :
    Nat.card ((freeSingletonRegularLabelCut τ k l next S C A D i j W b q hq hsingle hD hcircle htrace).Fiber ref)=
      m*d.descFactorial 2 :=
  (freeSingletonRegularLabelCut τ k l next S C A D i j W b q hq hsingle hD hcircle htrace).fiber_card ref
end Actual

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `loop_label_factor` -/

section

/-! # The actual one-edge free loop has its exact coordinate label factor

The genuine singleton physical-circle supports construct a coordinate-only
cut. Every sample label and every other generated coordinate label stays
fixed. The two surviving colors contribute exactly d*(d-1); the sample
class may be protected or numerically coincide with any retained sample.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]

section Fixed
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (P : RawPairing τ k l) (b : B) (e : Fin (l b))
  (hs : ∀ u : Fin 2, ∀ x : PhysicalCircle τ l,
    (generatedCircleSetoid τ k l next P).r x (Sum.inr (Sum.inr ⟨b,e,u⟩)) →
      x=Sum.inr (Sum.inr ⟨b,e,u⟩))

include hs

omit [Fintype B] in
 theorem free_loop_gram_class_edge_iff (c : B) (f : Fin (l c)) (v : Fin 2) :
    (∃ u : Fin 2, generatedGramClass τ k l next P c f v=
      generatedGramClass τ k l next P b e u) ↔
        (⟨c,f⟩ : Σ a : B, Fin (l a))=⟨b,e⟩ := by
  constructor
  · rintro ⟨u,hu⟩
    have hh:=hs u (Sum.inr (Sum.inr ⟨c,f,v⟩)) (Quotient.exact hu)
    exact congrArg (fun x : GramCircles l => (⟨x.1,x.2.1⟩ : Σ a : B, Fin (l a)))
      (Sum.inr.inj (Sum.inr.inj hh))
  · intro h
    have hh:=congrArg (fun x : Σ a : B, Fin (l a) =>
      fun u : Fin 2 => generatedGramClass τ k l next P x.1 x.2 u) h
    exact ⟨v,congrFun hh v⟩

noncomputable def freeSingletonLoopLabelCut : GeneratedCirclePairCut τ k l next P where
  circle := {
    toFun := generatedGramClass τ k l next P b e
    inj' := by
      intro u v h
      have hh:=hs v (Sum.inr (Sum.inr ⟨b,e,u⟩)) (Quotient.exact h)
      exact congrArg (fun x : GramCircles l => x.2.2)
        (Sum.inr.inj (Sum.inr.inj hh)) }
  sourceCircle_ne := by
    intro c a u h
    change generatedSourceCircleClass τ k l next P c a=generatedGramClass τ k l next P b e u at h
    apply free_loop_circle_not_protected τ k l next P b e hs u
    change generatedGramClass τ k l next P b e u∈protectedGeneratedCircles τ k l next P
    rw [←h]
    exact generatedSourceCircleClass_mem_protected τ k l next P c a
  outer_ne := by
    intro c s u h
    change Quotient.mk (generatedCircleSetoid τ k l next P)
      (Sum.inr (Sum.inl (c,s)))=generatedGramClass τ k l next P b e u at h
    apply free_loop_circle_not_protected τ k l next P b e hs u
    change generatedGramClass τ k l next P b e u∈protectedGeneratedCircles τ k l next P
    rw [←h]
    exact generatedOuterCircleClass_mem_protected τ k l next P (c,s)
  gram_anchor := ⟨b,e,rfl,rfl⟩
  gram_pair_closed := by
    intro c f
    exact (free_loop_gram_class_edge_iff τ k l next P b e hs c f 0).trans
      (free_loop_gram_class_edge_iff τ k l next P b e hs c f 1).symm

 theorem free_loop_labels_card {d m : ℕ} (ref : GeneratedClassLabels τ k l next P d m) :
    Nat.card ((freeSingletonLoopLabelCut τ k l next P b e hs).Fiber ref)=d.descFactorial 2 :=
  (freeSingletonLoopLabelCut τ k l next P b e hs).fiber_card ref
end Fixed

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `loop_slots` -/

section

/-! # Literal one-edge loop insertion in a mixed original word

A chosen linear gap receives one new four-factor Gram edge. All old
original factor colors and every source/retained mark remain literal.
The endpoint sample join is proved from the local loop in later files.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}

namespace FreeLoop

def oldEdge {n : ℕ} (p : Fin (n+1)) (e : Fin n) : Fin (n+1) :=
  ⟨if e.val < p.val then e.val else e.val+1,by have he:=e.isLt;split_ifs <;> omega⟩

def newEdge {n : ℕ} (p : Fin (n+1)) (e : Fin 1) : Fin (n+1) :=
  ⟨p.val+e.val,by have hp:=p.isLt;have he:=e.isLt;omega⟩

def edgeMap {n : ℕ} (p : Fin (n+1)) : Fin n ⊕ Fin 1 → Fin (n+1)
  | Sum.inl e => oldEdge p e
  | Sum.inr e => newEdge p e

theorem edgeMap_injective {n : ℕ} (p : Fin (n+1)) : Function.Injective (edgeMap p) := by
  intro x y h
  cases x with
  | inl e =>
    cases y with
    | inl f =>
      have hv:=congrArg Fin.val h
      change (if e.val < p.val then e.val else e.val+1) =
        (if f.val < p.val then f.val else f.val+1) at hv
      have he : e=f := by apply Fin.ext;split_ifs at hv <;> omega
      exact congrArg Sum.inl he
    | inr f =>
      have hv:=congrArg Fin.val h
      change (if e.val < p.val then e.val else e.val+1) = p.val+f.val at hv
      have hf:=f.isLt
      split_ifs at hv <;> omega
  | inr e =>
    cases y with
    | inl f =>
      have hv:=congrArg Fin.val h
      change p.val+e.val = (if f.val < p.val then f.val else f.val+1) at hv
      have he:=e.isLt
      split_ifs at hv <;> omega
    | inr f =>
      have hv:=congrArg Fin.val h
      change p.val+e.val = p.val+f.val at hv
      exact congrArg Sum.inr (Fin.ext (by omega))

noncomputable def edgeEquiv {n : ℕ} (p : Fin (n+1)) : Fin n ⊕ Fin 1 ≃ Fin (n+1) :=
  Equiv.ofBijective (edgeMap p) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨edgeMap_injective p,by simp⟩)

noncomputable def gramFactorEquiv {n : ℕ} (p : Fin (n+1)) :
    GramTraceFactor n ⊕ GramTraceFactor 1 ≃ GramTraceFactor (n+1) :=
  (Equiv.sumProdDistrib (Fin n) (Fin 1) (Fin 4)).symm.trans
    (Equiv.prodCongr (edgeEquiv p) (Equiv.refl _))

noncomputable def localFactorEquiv (τ : FramedShape) {n : ℕ} (p : Fin (n+1)) :
    Factor τ n ⊕ GramTraceFactor 1 ≃ Factor τ (n+1) :=
  (Equiv.sumAssoc (VerticalRootPairWick.Factor τ) (GramTraceFactor n) (GramTraceFactor 1)).trans
    (Equiv.sumCongr (Equiv.refl _) (gramFactorEquiv p))

theorem localFactorEquiv_source (τ : FramedShape) {n : ℕ} (p : Fin (n+1))
    (f : VerticalRootPairWick.Factor τ) :
    localFactorEquiv τ p (Sum.inl (Sum.inl f)) = Sum.inl f := rfl

theorem localFactorEquiv_old (τ : FramedShape) {n : ℕ} (p : Fin (n+1))
    (e : Fin n) (u : Fin 4) :
    localFactorEquiv τ p (Sum.inl (Sum.inr (e,u))) = Sum.inr (oldEdge p e,u) := rfl

theorem localFactorEquiv_new (τ : FramedShape) {n : ℕ} (p : Fin (n+1))
    (e : Fin 1) (u : Fin 4) :
    localFactorEquiv τ p (Sum.inr (e,u)) = Sum.inr (newEdge p e,u) := rfl

theorem localFactorEquiv_degree (τ : FramedShape) (k : Fin 3) {n : ℕ} (p : Fin (n+1))
    (f : Factor τ n ⊕ GramTraceFactor 1) :
    degree τ k (n+1) (localFactorEquiv τ p f) = Sum.elim (degree τ k n) (fun _ => 1) f := by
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

noncomputable def growLength (l : B → ℕ) (b : B) (c : B) : ℕ := if c=b then l b+1 else l c

@[simp] theorem growLength_same (l : B → ℕ) (b : B) : growLength l b b = l b+1 := by simp [growLength]
@[simp] theorem growLength_other (l : B → ℕ) (b c : B) (hc : c ≠ b) :
    growLength l b c = l c := by simp [growLength,hc]

private noncomputable def selectedFactorEquiv (τ : B → FramedShape) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) :
    Factor (τ b) (l b) ⊕ GramTraceFactor 1 ≃ Factor (τ b) (growLength l b b) :=
  (localFactorEquiv (τ b) p).trans (Equiv.cast (by rw [growLength_same]))

private noncomputable def otherFactorEquiv (τ : B → FramedShape) (l : B → ℕ)
    (b : B) (c : {c : B // c ≠ b}) : Factor (τ c.val) (l c.val) ≃
      Factor (τ c.val) (growLength l b c.val) :=
  Equiv.cast (by rw [growLength_other l b c.val c.property])

noncomputable def factorEquiv (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) : ProductFactor τ l ⊕ GramTraceFactor 1 ≃ ProductFactor τ (growLength l b) :=
  sigmaSplice (fun c => Factor (τ c) (l c)) (fun c => Factor (τ c) (growLength l b c)) b
    (GramTraceFactor 1) (selectedFactorEquiv τ l b p) (otherFactorEquiv τ l b)

theorem factorEquiv_same (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (f : Factor (τ b) (l b)) :
    factorEquiv τ l b p (Sum.inl ⟨b,f⟩) = ⟨b,selectedFactorEquiv τ l b p (Sum.inl f)⟩ :=
  sigmaSplice_same (fun c => Factor (τ c) (l c)) (fun c => Factor (τ c) (growLength l b c)) b
    (GramTraceFactor 1) (selectedFactorEquiv τ l b p) (otherFactorEquiv τ l b) f

theorem factorEquiv_other (τ : B → FramedShape) (l : B → ℕ) (b c : B) (hc : c ≠ b)
    (p : Fin (l b+1)) (f : Factor (τ c) (l c)) :
    factorEquiv τ l b p (Sum.inl ⟨c,f⟩) = ⟨c,otherFactorEquiv τ l b ⟨c,hc⟩ f⟩ :=
  sigmaSplice_other (fun c => Factor (τ c) (l c)) (fun c => Factor (τ c) (growLength l b c)) b c hc
    (GramTraceFactor 1) (selectedFactorEquiv τ l b p) (otherFactorEquiv τ l b) f

theorem factorEquiv_new (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (f : GramTraceFactor 1) :
    factorEquiv τ l b p (Sum.inr f) = ⟨b,selectedFactorEquiv τ l b p (Sum.inr f)⟩ :=
  sigmaSplice_new (fun c => Factor (τ c) (l c)) (fun c => Factor (τ c) (growLength l b c)) b
    (GramTraceFactor 1) (selectedFactorEquiv τ l b p) (otherFactorEquiv τ l b) f

private theorem factorCast_degree (τ : FramedShape) (k : Fin 3) {n r : ℕ}
    (h : n=r) (f : Factor τ n) :
    degree τ k r (cast (congrArg (Factor τ) h) f) = degree τ k n f := by
  cases h
  rfl

theorem factorEquiv_degree (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (f : ProductFactor τ l ⊕ GramTraceFactor 1) :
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
    GlobalSlots (productDegree τ k l) ⊕ GramWickSlot 1 ≃
      GlobalSlots (productDegree τ k (growLength l b)) :=
  (Equiv.sumSigmaDistrib (fun f : ProductFactor τ l ⊕ GramTraceFactor 1 =>
    Fin (Sum.elim (productDegree τ k l) (fun _ => 1) f))).symm.trans
      (Equiv.sigmaCongr (factorEquiv τ l b p)
        (fun f => finCongr (factorEquiv_degree τ k l b p f).symm))

theorem slotEquiv_old_factor (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (z : GlobalSlots (productDegree τ k l)) :
    (slotEquiv τ k l b p (Sum.inl z)).1 = factorEquiv τ l b p (Sum.inl z.1) := rfl

theorem slotEquiv_new_factor (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (z : GramWickSlot 1) :
    (slotEquiv τ k l b p (Sum.inr z)).1 = factorEquiv τ l b p (Sum.inr z.1) := rfl

end FreeLoop
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `loop_numeric_chart` -/

section

/-! # Literal retained numeric chronology after a one-edge free loop

The incoming retained representative of the joined sample is selected.
The outgoing representative may differ at the one cut position; its true
numeric equality is the sole local join used here. Source labels and
outer coordinate labels remain the original ones.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeLoop

noncomputable def retainedEdge (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (c : B) (e : Fin (l c)) : Fin (growLength l b c) :=
  ⟨if c=b ∧ p.val≤ e.val then e.val+1 else e.val,by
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
  ⟨if c=b ∧ p.val< a.val then a.val+1 else a.val,by
    by_cases hc:c=b
    · subst c
      rw [growLength_same]
      have h:=a.isLt
      split_ifs <;> omega
    · rw [growLength_other l b c hc]
      simp only [hc,false_and,ite_false]
      exact a.isLt⟩

noncomputable def loopPosition (l : B → ℕ) (b : B) (p : Fin (l b+1)) (t : Fin 2) :
    Fin (growLength l b b+1) :=
  ⟨p.val+t.val,by rw [growLength_same];have hp:=p.isLt;have ht:=t.isLt;omega⟩

 theorem retainedPosition_zero (l : B → ℕ) (b : B) (p : Fin (l b+1)) (c : B) :
    retainedPosition l b p c 0=0 := by
  apply Fin.ext
  change (if c=b ∧ p.val<0 then 0+1 else 0)=0
  simp only [Nat.not_lt_zero,and_false,ite_false]

 theorem retainedPosition_succ (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (c : B) (e : Fin (l c)) :
    retainedPosition l b p c e.succ=(retainedEdge l b p c e).succ := by
  apply Fin.ext
  change (if c=b ∧ p.val< e.val+1 then e.val+1+1 else e.val+1)=
    (if c=b ∧ p.val≤ e.val then e.val+1 else e.val)+1
  by_cases hc:c=b <;> simp only [hc,true_and,false_and,ite_false]
  split_ifs <;> omega

section Numeric
variable {m : ℕ} (l : B → ℕ) (b : B) (p : Fin (l b+1))
  (A : ∀ c, Fin (growLength l b c+1) → Fin m)
  (hjoin : A b (loopPosition l b p 0)=A b (loopPosition l b p 1))

include hjoin

 theorem retainedPosition_left_label (c : B) (e : Fin (l c)) :
    A c (retainedPosition l b p c e.castSucc)=A c (retainedEdge l b p c e).castSucc := by
  by_cases hc:c=b
  · subst c
    by_cases he:e.val=p.val
    · have h0 : retainedPosition l b p b e.castSucc=loopPosition l b p 0 := by
        apply Fin.ext
        change (if b=b ∧ p.val< e.val then e.val+1 else e.val)=p.val+0
        simp only [he,lt_self_iff_false,and_false,ite_false,Nat.add_zero]
      have h2 : (retainedEdge l b p b e).castSucc=loopPosition l b p 1 := by
        apply Fin.ext
        change (if b=b ∧ p.val≤ e.val then e.val+1 else e.val)=p.val+1
        simp only [he,le_refl,and_self,ite_true]
      rw [h0,h2]
      exact hjoin
    · apply congrArg (A b)
      apply Fin.ext
      change (if b=b ∧ p.val< e.val then e.val+1 else e.val)=
        (if b=b ∧ p.val≤ e.val then e.val+1 else e.val)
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
    · have h0 : retainedPosition l b p b (Fin.last (l b))=loopPosition l b p 0 := by
        apply Fin.ext
        change (if b=b ∧ p.val< l b then l b+1 else l b)=p.val+0
        simp only [hp,lt_self_iff_false,and_false,ite_false,Nat.add_zero]
      have h2 : (Fin.last (growLength l b b))=loopPosition l b p 1 := by
        apply Fin.ext
        change growLength l b b=p.val+1
        rw [growLength_same,hp]
      rw [h0,h2]
      exact hjoin
    · apply congrArg (A b)
      apply Fin.ext
      change (if b=b ∧ p.val< l b then l b+1 else l b)=growLength l b b
      rw [growLength_same]
      have hp':=p.isLt
      simp only [true_and]
      split_ifs <;> omega
  · apply congrArg (A c)
    apply Fin.ext
    change (if c=b ∧ p.val< l c then l c+1 else l c)=growLength l b c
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
    change (if e.val< p.val then e.val else e.val+1)=(if b=b ∧ p.val≤ e.val then e.val+1 else e.val)
    simp only [true_and]
    split_ifs <;> omega
  · rw [factorEquiv_other τ l b c hc]
    change (⟨c,cast (congrArg (Factor (τ c)) (growLength_other l b c hc).symm) (Sum.inr (e,u))⟩ : ProductFactor τ (growLength l b))=_
    rw [numericFactorCast_gram (τ c) (growLength_other l b c hc).symm]
    apply congrArg (fun e : Fin (growLength l b c) => (⟨c,Sum.inr (e,u)⟩ : ProductFactor τ (growLength l b)))
    apply Fin.ext
    change e.val=(if c=b ∧ p.val≤ e.val then e.val+1 else e.val)
    simp only [hc,false_and,ite_false]

 theorem factorEquiv_old_coordinate {d m : ℕ} (τ : B → FramedShape) (l : B → ℕ)
    (b : B) (p : Fin (l b+1))
    (S : ∀ c, Fin ((τ c).squares+1) ↪ Fin m) (C : ∀ c, Fin ((τ c).interior+4) ↪ Fin d)
    (A : ∀ c, Fin (growLength l b c+1) → Fin m) (D : ∀ c, Fin (growLength l b c) → Fin d × Fin d)
    (i j : B → Fin d) (hjoin : A b (loopPosition l b p 0)=A b (loopPosition l b p 1))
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

end FreeLoop
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `loop_raw` -/

section

/-! # Actual one-edge free-loop raw insertion

The four new degree-one factors use the genuine one-edge matching. The
complete original raw word is reconstructed from its shorter pairing at
a fixed literal gap, and the shorter word is recovered injectively.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*}
namespace FreeLoop

noncomputable def insertedPerm (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (P : RawPairing τ k l) :
    Equiv.Perm (GlobalSlots (productDegree τ k (growLength l b))) :=
  (slotEquiv τ k l b p).symm.trans
    ((Equiv.sumCongr P.val gramOneLoopRawPairing.val).trans (slotEquiv τ k l b p))

theorem insertedPerm_old (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (P : RawPairing τ k l)
    (z : GlobalSlots (productDegree τ k l)) :
    insertedPerm τ k l b p P (slotEquiv τ k l b p (Sum.inl z)) =
      slotEquiv τ k l b p (Sum.inl (P.val z)) := by
  simp only [insertedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl]

theorem insertedPerm_new (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (P : RawPairing τ k l)
    (z : GramWickSlot 1) :
    insertedPerm τ k l b p P (slotEquiv τ k l b p (Sum.inr z)) =
      slotEquiv τ k l b p (Sum.inr (gramOneLoopRawPairing.val z)) := by
  simp only [insertedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr]

/-- The full raw constructor retains the actual original factor colors. -/
noncomputable def rawInsert (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (P : RawPairing τ k l) :
    RawPairing τ k (growLength l b) := by
  refine ⟨insertedPerm τ k l b p P,?_,?_⟩
  · intro z
    obtain ⟨x,rfl⟩:=(slotEquiv τ k l b p).surjective z
    cases x with
    | inl z => rw [insertedPerm_old,insertedPerm_old,P.property.1]
    | inr z => rw [insertedPerm_new,insertedPerm_new,gramOneLoopRawPairing.property.1]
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
      have he := (slotEquiv_new_factor τ k l b p (gramOneLoopRawPairing.val z)).symm.trans
        (h.trans (slotEquiv_new_factor τ k l b p z))
      exact gramOneLoopRawPairing.property.2 z (Sum.inr.inj ((factorEquiv τ l b p).injective he))

theorem rawInsert_old (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (P : RawPairing τ k l)
    (z : GlobalSlots (productDegree τ k l)) :
    (rawInsert τ k l b p P).val (slotEquiv τ k l b p (Sum.inl z)) =
      slotEquiv τ k l b p (Sum.inl (P.val z)) := insertedPerm_old τ k l b p P z

theorem rawInsert_new (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (P : RawPairing τ k l)
    (z : GramWickSlot 1) :
    (rawInsert τ k l b p P).val (slotEquiv τ k l b p (Sum.inr z)) =
      slotEquiv τ k l b p (Sum.inr (gramOneLoopRawPairing.val z)) := insertedPerm_new τ k l b p P z

theorem rawInsert_injective (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) : Function.Injective (rawInsert τ k l b p) := by
  intro P Q h
  apply Wick.Pairing.ext
  intro z
  have hm:=congrArg (fun R : RawPairing τ k (growLength l b) =>
    R.val (slotEquiv τ k l b p (Sum.inl z))) h
  rw [rawInsert_old,rawInsert_old] at hm
  exact Sum.inl.inj ((slotEquiv τ k l b p).injective hm)

end FreeLoop
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
