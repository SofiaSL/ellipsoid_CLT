import graph.vertical.root.pair.gram.normal_trace_circles

/-!
# Generated kernels

This module collects the following parts, each in its own section:

- `free_row_slots`: The four actual first-Hermite slots of every free Gram position
- `generated_kernels`: Generated physical kernels of the actual source-plus-Gram word
-/

/-! ## `free_row_slots` -/

section

/-! # The four actual first-Hermite slots of every free Gram position

Incoming ports are the original outer i/j factors at position zero, or the
previous Gram edge's right ports. Outgoing ports are the current Gram edge's
left ports. All retain their original distinct factor colors. The chart
covers the full physical row, even when numerical labels coincide.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite

variable {B : Type*}

def freeRowFactor (τ : B→ FramedShape) (l : B→ℕ) (b : B) (q : Fin (l b)) (u : Fin 4) :
    ProductFactor τ l:=
  if hu : u.val<2 then
    if hq : q.val=0 then ⟨b,Sum.inl (Sum.inr ⟨u.val,by omega⟩)⟩
    else ⟨b,Sum.inr (⟨q.val-1,by have h:=q.isLt;omega⟩,⟨u.val+2,by omega⟩)⟩
  else ⟨b,Sum.inr (q,⟨u.val-2,by have h:=u.isLt;omega⟩)⟩

theorem freeRowFactor_degree (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (q : Fin (l b)) (u : Fin 4) : productDegree τ k l (freeRowFactor τ l b q u)=1 := by
  unfold freeRowFactor
  split_ifs with hu hq
  · change VerticalRootPairWick.extraDegree (k b) ⟨u.val,by omega⟩=1
    simp [VerticalRootPairWick.extraDegree,show u.val≠2 by omega,show u.val≠3 by omega]
  · rfl
  · rfl

def freeRowSlot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (q : Fin (l b)) (u : Fin 4) : GlobalSlots (productDegree τ k l):=
  ⟨freeRowFactor τ l b q u,⟨0,by rw [freeRowFactor_degree];omega⟩⟩

theorem freeRowSlot_row (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (q : Fin (l b)) (u : Fin 4) :
    factorRow τ l (freeRowSlot τ k l b q u).1=Sum.inr ⟨b,q.castSucc⟩ := by
  change factorRow τ l (freeRowFactor τ l b q u)=_
  unfold freeRowFactor
  split_ifs with hu hq
  · simp only [factorRow,hu,ite_true]
    apply congrArg (fun t : Fin (l b+1)=>(Sum.inr (⟨b,t⟩ : WalkRows l) : PhysicalRow τ l))
    apply Fin.ext
    change 0=q.val
    exact hq.symm
  · simp only [factorRow,show ¬u.val+2<2 by omega,ite_false]
    apply congrArg (fun t : Fin (l b+1)=>(Sum.inr (⟨b,t⟩ : WalkRows l) : PhysicalRow τ l))
    apply Fin.ext
    change q.val-1+1=q.val
    omega
  · have hv : u.val-2<2:=by have h:=u.isLt;omega
    simp only [factorRow,hv,ite_true]

private def freeRowFactorCode (τ : B→ FramedShape) (l : B→ℕ) (b : B) (q : Fin (l b)) :
    ProductFactor τ l→ℕ:=
  fun f=>match f.2 with
    | Sum.inl (Sum.inr u)=>u.val
    | Sum.inr x=>if x.1.val=q.val then x.2.val+2 else x.2.val-2
    | _=>0

private theorem freeRowFactorCode_apply (τ : B→ FramedShape) (l : B→ℕ)
    (b : B) (q : Fin (l b)) (u : Fin 4) :
    freeRowFactorCode τ l b q (freeRowFactor τ l b q u)=u.val := by
  unfold freeRowFactor
  split_ifs with hu hq
  · rfl
  · have he : q.val-1≠q.val:=by omega
    simp only [freeRowFactorCode,he,ite_false]
    omega
  · simp only [freeRowFactorCode,ite_true]
    have h:=u.isLt
    omega

theorem freeRowSlot_injective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (q : Fin (l b)) : Function.Injective (freeRowSlot τ k l b q) := by
  intro u v h
  have hf:=congrArg (fun z : GlobalSlots (productDegree τ k l)=>freeRowFactorCode τ l b q z.1) h
  simp only [freeRowSlot,freeRowFactorCode_apply] at hf
  exact Fin.ext hf

private theorem freeRow_globalSlot_ext {τ : B→ FramedShape} {k : B→ Fin 3} {l : B→ℕ}
    (x y : GlobalSlots (productDegree τ k l)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨x,r⟩
  rcases y with ⟨y,s⟩
  change x=y at hf
  subst y
  have he : r=s:=Fin.ext hv
  subst s
  rfl

/-- Every original factor over this physical position is in the four-port chart. -/
theorem freeRowFactor_covers (τ : B→ FramedShape) (l : B→ℕ)
    (b : B) (q : Fin (l b)) (f : ProductFactor τ l)
    (hr : factorRow τ l f=Sum.inr ⟨b,q.castSucc⟩) :
    ∃u : Fin 4,freeRowFactor τ l b q u=f := by
  have hb:=congrArg (physicalRowCopy τ l) hr
  rw [physicalRowCopy_factorRow] at hb
  rcases f with ⟨b',f⟩
  change b'=b at hb
  subst b'
  cases f with
  | inl f=>
    cases f with
    | inl x=>
      change (Sum.inl _ : PhysicalRow τ l)=Sum.inr _ at hr
      cases hr
    | inr u=>
      change (Sum.inr (⟨b,if u.val<2 then 0 else Fin.last (l b)⟩ : WalkRows l) :
        PhysicalRow τ l)=Sum.inr ⟨b,q.castSucc⟩ at hr
      have hv:=congrArg (fun x : WalkRows l=>x.2.val) (Sum.inr.inj hr)
      by_cases hu : u.val<2
      · have hq : q.val=0:=by simp only [hu,ite_true] at hv;exact hv.symm
        refine ⟨⟨u.val,by omega⟩,?_⟩
        simp only [freeRowFactor,dite_eq_left hu,dite_eq_left hq]
      · simp only [hu,ite_false] at hv
        have h:=q.isLt
        change l b=q.val at hv
        omega
  | inr x=>
    rcases x with ⟨e,u⟩
    change (Sum.inr (⟨b,if u.val<2 then e.castSucc else e.succ⟩ : WalkRows l) :
      PhysicalRow τ l)=Sum.inr ⟨b,q.castSucc⟩ at hr
    have hv:=congrArg (fun x : WalkRows l=>x.2.val) (Sum.inr.inj hr)
    by_cases hu : u.val<2
    · simp only [hu,ite_true] at hv
      change e.val=q.val at hv
      have he : e=q:=Fin.ext hv
      subst e
      refine ⟨⟨u.val+2,by omega⟩,?_⟩
      simp only [freeRowFactor,dite_eq_right (show ¬u.val+2<2 by omega)]
      apply congrArg (fun z : Fin (l b)×Fin 4=>(⟨b,Sum.inr z⟩ : ProductFactor τ l))
      apply Prod.ext
      · rfl
      · apply Fin.ext;dsimp;omega
    · simp only [hu,ite_false] at hv
      change e.val+1=q.val at hv
      have hq : q.val≠0:=by omega
      let v : Fin 4:=⟨u.val-2,by have h:=u.isLt;omega⟩
      have hvl : v.val<2:=by dsimp [v];have h:=u.isLt;omega
      refine ⟨v,?_⟩
      simp only [freeRowFactor,dite_eq_left hvl,dite_eq_right hq]
      apply congrArg (fun z : Fin (l b)×Fin 4=>(⟨b,Sum.inr z⟩ : ProductFactor τ l))
      apply Prod.ext <;> apply Fin.ext
      · dsimp;omega
      · dsimp [v];omega

theorem freeRowSlot_covers (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (q : Fin (l b)) (z : GlobalSlots (productDegree τ k l))
    (hz : factorRow τ l z.1=Sum.inr ⟨b,q.castSucc⟩) :
    ∃u : Fin 4,freeRowSlot τ k l b q u=z := by
  obtain ⟨u,hu⟩:=freeRowFactor_covers τ l b q z.1 hz
  refine ⟨u,freeRow_globalSlot_ext _ _ hu ?_⟩
  have hd:=congrArg (productDegree τ k l) hu
  rw [freeRowFactor_degree] at hd
  have h:=lt_of_lt_of_eq z.2.isLt hd.symm
  change 0=z.2.val
  omega

noncomputable def freeRowSlotsEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (q : Fin (l b)) :
    Fin 4≃{z : GlobalSlots (productDegree τ k l) // factorRow τ l z.1=Sum.inr ⟨b,q.castSucc⟩}:=
  Equiv.ofBijective (fun u=>⟨freeRowSlot τ k l b q u,freeRowSlot_row τ k l b q u⟩) (by
    constructor
    · intro u v h
      exact freeRowSlot_injective τ k l b q (congrArg Subtype.val h)
    · intro z
      obtain ⟨u,hu⟩:=freeRowSlot_covers τ k l b q z.val z.property
      exact ⟨u,Subtype.ext hu⟩)

/-- Numerical sample/coordinate collisions do not change physical row degree. -/
theorem freeRowSlots_card (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (q : Fin (l b)) :
    Nat.card {z : GlobalSlots (productDegree τ k l) // factorRow τ l z.1=Sum.inr ⟨b,q.castSucc⟩}=4 := by
  rw [←Nat.card_congr (freeRowSlotsEquiv τ k l b q)]
  exact Nat.card_fin 4

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `generated_kernels` -/

section

/-! # Generated physical kernels of the actual source-plus-Gram word

These are closures of the ORIGINAL Wick mate edges. The circle closure
also includes the literal outer trace joins. Numerical labels may coalesce
generated classes; source injectivity nevertheless holds on the genuine
minimum and no free walk injectivity is imposed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} {d m : ℕ}

abbrev RawPairing (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) :=
  Wick.Pairing (fun z : GlobalSlots (productDegree τ k l) => z.1)

inductive GeneratedRowStep (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (P : RawPairing τ k l) : PhysicalRow τ l → PhysicalRow τ l → Prop
  | mate (z : GlobalSlots (productDegree τ k l)) : GeneratedRowStep τ k l P
      (factorRow τ l (P.val z).1) (factorRow τ l z.1)

inductive GeneratedCircleStep (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (P : RawPairing τ k l) : PhysicalCircle τ l → PhysicalCircle τ l → Prop
  | mate (z : GlobalSlots (productDegree τ k l)) : GeneratedCircleStep τ k l next P
      (factorCircle τ l (P.val z).1) (factorCircle τ l z.1)
  | trace (b : B) : GeneratedCircleStep τ k l next P
      (Sum.inr (Sum.inl (b,1))) (Sum.inr (Sum.inl (next b,0)))

def generatedRowSetoid (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (P : RawPairing τ k l) : Setoid (PhysicalRow τ l) :=
  Relation.EqvGen.setoid (GeneratedRowStep τ k l P)

def generatedCircleSetoid (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (P : RawPairing τ k l) : Setoid (PhysicalCircle τ l) :=
  Relation.EqvGen.setoid (GeneratedCircleStep τ k l next P)

 theorem generatedRowSetoid_mate (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (P : RawPairing τ k l) (z : GlobalSlots (productDegree τ k l)) :
    (generatedRowSetoid τ k l P).r (factorRow τ l (P.val z).1) (factorRow τ l z.1) :=
  Relation.EqvGen.rel _ _ (GeneratedRowStep.mate z)

 theorem generatedCircleSetoid_mate (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (P : RawPairing τ k l) (z : GlobalSlots (productDegree τ k l)) :
    (generatedCircleSetoid τ k l next P).r
      (factorCircle τ l (P.val z).1) (factorCircle τ l z.1) :=
  Relation.EqvGen.rel _ _ (GeneratedCircleStep.mate z)

 theorem generatedCircleSetoid_trace (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (P : RawPairing τ k l) (b : B) :
    (generatedCircleSetoid τ k l next P).r
      (Sum.inr (Sum.inl (b,1))) (Sum.inr (Sum.inl (next b,0))) :=
  Relation.EqvGen.rel _ _ (GeneratedCircleStep.trace b)

section Numeric
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
  (S : ∀ b, Fin ((τ b).squares+1) ↪ Fin m)
  (C : ∀ b, Fin ((τ b).interior+4) ↪ Fin d)
  (A : ∀ b, Fin (l b+1) → Fin m) (D : ∀ b, Fin (l b) → Fin d × Fin d)
  (i j : B → Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b => pathLabels (A b) (D b))))

 theorem generatedRowSetoid_le_numeric
    (hanchor : ∀ b, A b (Fin.last (l b))=S b 0) :
    generatedRowSetoid τ k l W.val ≤ Setoid.ker (rowLabel τ l S A) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z =>
    change rowLabel τ l S A (factorRow τ l (W.val.val z).1)=rowLabel τ l S A (factorRow τ l z.1)
    exact (rowLabel_factorRow τ l S C A D i j hanchor _).trans
      ((congrArg Prod.fst (W.property z)).trans
        (rowLabel_factorRow τ l S C A D i j hanchor _).symm)

 theorem generatedCircleSetoid_le_numeric (next : B → B)
    (htrace : ∀ b, j b=i (next b)) :
    generatedCircleSetoid τ k l next W.val ≤ Setoid.ker (circleLabel τ l C D i j) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z =>
    change circleLabel τ l C D i j (factorCircle τ l (W.val.val z).1)=
      circleLabel τ l C D i j (factorCircle τ l z.1)
    exact (circleLabel_factorCircle τ l S C A D i j _).trans
      ((congrArg Prod.snd (W.property z)).trans
        (circleLabel_factorCircle τ l S C A D i j _).symm)
  | trace b =>
    change j b=i (next b)
    exact htrace b
end Numeric

def protectedSourcePhysicalRow (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (a : Fin ((τ b).squares+1)) : PhysicalRow τ l :=
  Fin.cases (Sum.inr ⟨b,Fin.last (l b)⟩) (fun q => Sum.inl ⟨b,q⟩) a

 theorem protectedSourcePhysicalRow_label (τ : B → FramedShape) (l : B → ℕ)
    (S : ∀ b, Fin ((τ b).squares+1) ↪ Fin m) (A : ∀ b, Fin (l b+1) → Fin m)
    (hanchor : ∀ b, A b (Fin.last (l b))=S b 0) (b : B) (a : Fin ((τ b).squares+1)) :
    rowLabel τ l S A (protectedSourcePhysicalRow τ l b a)=S b a := by
  refine Fin.cases ?_ (fun q => ?_) a
  · exact hanchor b
  · rfl

def generatedSourceRowClass (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (P : RawPairing τ k l) (b : B) (a : Fin ((τ b).squares+1)) :
    Quotient (generatedRowSetoid τ k l P) :=
  Quotient.mk _ (protectedSourcePhysicalRow τ l b a)

def generatedSourceCircleClass (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (next : B → B) (P : RawPairing τ k l) (b : B) (a : Fin ((τ b).interior+4)) :
    Quotient (generatedCircleSetoid τ k l next P) :=
  Quotient.mk _ (Sum.inl ⟨b,a⟩)

section NumericInjectivity
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
  (S : ∀ b, Fin ((τ b).squares+1) ↪ Fin m)
  (C : ∀ b, Fin ((τ b).interior+4) ↪ Fin d)
  (A : ∀ b, Fin (l b+1) → Fin m) (D : ∀ b, Fin (l b) → Fin d × Fin d)
  (i j : B → Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b => pathLabels (A b) (D b))))

 theorem generatedSourceRowClass_injective
    (hanchor : ∀ b, A b (Fin.last (l b))=S b 0) (b : B) :
    Function.Injective (generatedSourceRowClass τ k l W.val b) := by
  intro a c h
  have hr := generatedRowSetoid_le_numeric τ k l S C A D i j W hanchor (Quotient.exact h)
  change rowLabel τ l S A (protectedSourcePhysicalRow τ l b a)=
    rowLabel τ l S A (protectedSourcePhysicalRow τ l b c) at hr
  rw [protectedSourcePhysicalRow_label τ l S A hanchor,
    protectedSourcePhysicalRow_label τ l S A hanchor] at hr
  exact (S b).injective hr

 theorem generatedSourceCircleClass_injective (next : B → B)
    (htrace : ∀ b, j b=i (next b)) (b : B) :
    Function.Injective (generatedSourceCircleClass τ k l next W.val b) := by
  intro a c h
  have hr := generatedCircleSetoid_le_numeric τ k l S C A D i j W next htrace (Quotient.exact h)
  change C b a=C b c at hr
  exact (C b).injective hr

 theorem generatedGramCircle_ports_ne (next : B → B)
    (htrace : ∀ b, j b=i (next b)) (b : B) (e : Fin (l b))
    (hne : (D b e).1 ≠ (D b e).2) :
    (Quotient.mk (generatedCircleSetoid τ k l next W.val)
      (Sum.inr (Sum.inr ⟨b,e,0⟩))) ≠
        Quotient.mk (generatedCircleSetoid τ k l next W.val) (Sum.inr (Sum.inr ⟨b,e,1⟩)) := by
  intro h
  have hr := generatedCircleSetoid_le_numeric τ k l S C A D i j W next htrace (Quotient.exact h)
  change (D b e).1=(D b e).2 at hr
  exact hne hr

 theorem generatedOuterCircle_ports_ne (next : B → B)
    (htrace : ∀ b, j b=i (next b)) (b : B) (hne : i b ≠ j b) :
    (Quotient.mk (generatedCircleSetoid τ k l next W.val)
      (Sum.inr (Sum.inl (b,0)))) ≠
        Quotient.mk (generatedCircleSetoid τ k l next W.val) (Sum.inr (Sum.inl (b,1))) := by
  intro h
  have hr := generatedCircleSetoid_le_numeric τ k l S C A D i j W next htrace (Quotient.exact h)
  change i b=j b at hr
  exact hne hr
end NumericInjectivity

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
