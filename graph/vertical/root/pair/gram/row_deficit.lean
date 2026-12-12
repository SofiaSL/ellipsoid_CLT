import graph.vertical.root.pair.gram.root_survival

/-! # Weighted sample-row loss in the genuine source-plus-Gram domain

Original source rows and the marked root need a second physical occurrence.
Free walk positions may be singleton leaves and receive weight two. Thus the
Gaussian sample-label budget is proved without imposing walk injectivity.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite

variable {B : Type*} {d m : ℕ}

abbrev ConstrainedRows (τ : B→ FramedShape):=SourceRows τ ⊕ B
abbrev FreeRows (l : B→ℕ):=Σb : B,Fin (l b)
abbrev SplitRows (τ : B→ FramedShape) (l : B→ℕ):=ConstrainedRows τ ⊕ FreeRows l

def splitPhysicalRows (τ : B→ FramedShape) (l : B→ℕ) : SplitRows τ l ≃ PhysicalRow τ l where
  toFun x:=match x with
    | Sum.inl (Sum.inl x)=>Sum.inl x
    | Sum.inl (Sum.inr b)=>Sum.inr ⟨b,Fin.last (l b)⟩
    | Sum.inr x=>Sum.inr ⟨x.1,x.2.castSucc⟩
  invFun x:=match x with
    | Sum.inl x=>Sum.inl (Sum.inl x)
    | Sum.inr x=>Fin.lastCases (Sum.inl (Sum.inr x.1))
        (fun q=>Sum.inr ⟨x.1,q⟩) x.2
  left_inv:=by
    intro x
    cases x with
    | inl x=>cases x <;> simp only [Fin.lastCases_last]
    | inr x=>rcases x with ⟨b,q⟩;simp
  right_inv:=by
    intro x
    cases x with
    | inl x=>rfl
    | inr x=>
      rcases x with ⟨b,q⟩
      induction q using Fin.lastCases <;> simp

def constrainedRowLabel (τ : B→ FramedShape)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) : ConstrainedRows τ→ Fin m:=
  Sum.elim (fun x=>(S x.1) x.2.succ) (fun b=>(S b) 0)

def freeRowLabel (l : B→ℕ) (A : ∀b,Fin (l b+1)→ Fin m) : FreeRows l→ Fin m:=
  fun x=>A x.1 x.2.castSucc

def splitRowLabel (τ : B→ FramedShape) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (A : ∀b,Fin (l b+1)→ Fin m) :
    SplitRows τ l→ Fin m:=Sum.elim (constrainedRowLabel τ S) (freeRowLabel l A)

theorem splitRowLabel_eq (τ : B→ FramedShape) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (A : ∀b,Fin (l b+1)→ Fin m)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0) (x : SplitRows τ l) :
    splitRowLabel τ l S A x=rowLabel τ l S A (splitPhysicalRows τ l x) := by
  cases x with
  | inr x=>rfl
  | inl x=>
    cases x with
    | inl x=>rfl
    | inr b=>exact (hanchor b).symm

private theorem constrained_row_has_other_split (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (hrows : ∀b (q : Fin (τ b).squares),0<∑c : Fin ((τ b).interior+2),(τ b).edge q c)
    (hij : ∀b,i b≠j b) (hD : ∀b e,(D b e).1≠(D b e).2) (x : ConstrainedRows τ) :
    ∃z : SplitRows τ l,splitRowLabel τ l S A z=splitRowLabel τ l S A (Sum.inl x) ∧ z≠Sum.inl x := by
  have hw : ∃z : PhysicalRow τ l,
      rowLabel τ l S A z=rowLabel τ l S A (splitPhysicalRows τ l (Sum.inl x)) ∧
        z≠splitPhysicalRows τ l (Sum.inl x) := by
    cases x with
    | inl x=>
      rcases x with ⟨b,q⟩
      exact source_row_has_other_sample τ k l S C A D i j hanchor W b q (hrows b q)
    | inr b=>
      obtain ⟨z,hz,hne⟩:=marked_root_has_other_sample τ k l S C A D i j hanchor W b (hij b) (hD b)
      refine ⟨z,?_,hne⟩
      change rowLabel τ l S A z=A b (Fin.last (l b))
      exact hz.trans (hanchor b).symm
  obtain ⟨z,hz,hne⟩:=hw
  refine ⟨(splitPhysicalRows τ l).symm z,?_,?_⟩
  · rw [splitRowLabel_eq τ l S A hanchor,Equiv.apply_symm_apply,
      splitRowLabel_eq τ l S A hanchor]
    exact hz
  · intro he
    apply hne
    simpa only [Equiv.apply_symm_apply] using congrArg (splitPhysicalRows τ l) he

abbrev ConstrainedSampleFiber [Fintype B] (τ : B→ FramedShape)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (y : Fin m):=
  {x : ConstrainedRows τ // constrainedRowLabel τ S x=y}

abbrev FreeSampleFiber [Fintype B] (l : B→ℕ)
    (A : ∀b,Fin (l b+1)→ Fin m) (y : Fin m):=
  {x : FreeRows l // freeRowLabel l A x=y}

noncomputable def usedAugmentedSamples [Fintype B] (τ : B→ FramedShape) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (A : ∀b,Fin (l b+1)→ Fin m) : Finset (Fin m):=
  Finset.univ.filter (fun y=>0< Fintype.card (ConstrainedSampleFiber τ S y)+Fintype.card (FreeSampleFiber l A y))

/-- The observable used labels are exactly the actual physical-row image. -/
theorem mem_usedAugmentedSamples_iff [Fintype B] (τ : B→ FramedShape) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (A : ∀b,Fin (l b+1)→ Fin m)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0) (y : Fin m) :
    y∈usedAugmentedSamples τ l S A ↔ ∃x : PhysicalRow τ l,rowLabel τ l S A x=y := by
  simp only [usedAugmentedSamples,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hy
    have hc : 0< Fintype.card (ConstrainedSampleFiber τ S y) ∨
        0< Fintype.card (FreeSampleFiber l A y) := by omega
    rcases hc with hc|hc
    · obtain ⟨x⟩:=Fintype.card_pos_iff.mp hc
      refine ⟨splitPhysicalRows τ l (Sum.inl x.val),?_⟩
      exact (splitRowLabel_eq τ l S A hanchor _).symm.trans x.property
    · obtain ⟨x⟩:=Fintype.card_pos_iff.mp hc
      refine ⟨splitPhysicalRows τ l (Sum.inr x.val),?_⟩
      exact (splitRowLabel_eq τ l S A hanchor _).symm.trans x.property
  · rintro ⟨x,hx⟩
    have hh : splitRowLabel τ l S A ((splitPhysicalRows τ l).symm x)=y := by
      rw [splitRowLabel_eq τ l S A hanchor,Equiv.apply_symm_apply]
      exact hx
    cases he : (splitPhysicalRows τ l).symm x with
    | inl a=>
      have ha : constrainedRowLabel τ S a=y := by simpa only [he,splitRowLabel,Sum.elim_inl] using hh
      have hp:=Fintype.card_pos_iff.mpr (show Nonempty (ConstrainedSampleFiber τ S y) from ⟨⟨a,ha⟩⟩)
      omega
    | inr a=>
      have ha : freeRowLabel l A a=y := by simpa only [he,splitRowLabel,Sum.elim_inr] using hh
      have hp:=Fintype.card_pos_iff.mpr (show Nonempty (FreeSampleFiber l A y) from ⟨⟨a,ha⟩⟩)
      omega

/-- Free walk leaves pay weight two; source rows pay weight one because
actual Wick mates force a second physical occurrence. -/
theorem twice_usedAugmentedSamples_le [Fintype B] (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (hrows : ∀b (q : Fin (τ b).squares),0<∑c : Fin ((τ b).interior+2),(τ b).edge q c)
    (hij : ∀b,i b≠j b) (hD : ∀b e,(D b e).1≠(D b e).2) :
    2*(usedAugmentedSamples τ l S A).card≤
      (∑b : B,(τ b).squares)+Fintype.card B+2*(∑b : B,l b) := by
  have hfiber (y : Fin m) :
      (if 0< Fintype.card (ConstrainedSampleFiber τ S y)+Fintype.card (FreeSampleFiber l A y) then 2 else 0)≤
      Fintype.card (ConstrainedSampleFiber τ S y)+2*Fintype.card (FreeSampleFiber l A y) := by
    by_cases hu : 0< Fintype.card (ConstrainedSampleFiber τ S y)+Fintype.card (FreeSampleFiber l A y)
    · simp only [hu,ite_true]
      by_cases hf : 0< Fintype.card (FreeSampleFiber l A y)
      · omega
      · have hc : 0< Fintype.card (ConstrainedSampleFiber τ S y) := by omega
        obtain ⟨x⟩:=Fintype.card_pos_iff.mp hc
        obtain ⟨z,hz,hne⟩:=constrained_row_has_other_split τ k l S C A D i j hanchor W hrows hij hD x.val
        have hzy : splitRowLabel τ l S A z=y:=hz.trans x.property
        cases z with
        | inr z=>
          have hp:=Fintype.card_pos_iff.mpr (show Nonempty (FreeSampleFiber l A y) from ⟨⟨z,hzy⟩⟩)
          omega
        | inl z=>
          let z' : ConstrainedSampleFiber τ S y:=⟨z,hzy⟩
          have hxz : x≠z' := by
            intro he
            apply hne
            exact congrArg Sum.inl (congrArg Subtype.val he).symm
          have hp:=Finset.one_lt_card.mpr ⟨x,Finset.mem_univ _,z',Finset.mem_univ _,hxz⟩
          simp only [Finset.card_univ] at hp
          omega
    · simp only [hu,ite_false]
      omega
  have hsum:=Finset.sum_le_sum (fun y (_ : y∈(Finset.univ : Finset (Fin m)))=>hfiber y)
  have hs : (∑y : Fin m,Fintype.card (ConstrainedSampleFiber τ S y))=Fintype.card (ConstrainedRows τ) := by
    simpa only [Fintype.card_sigma,ConstrainedSampleFiber] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv (constrainedRowLabel τ S))
  have hf : (∑y : Fin m,Fintype.card (FreeSampleFiber l A y))=Fintype.card (FreeRows l) := by
    simpa only [Fintype.card_sigma,FreeSampleFiber] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv (freeRowLabel l A))
  have hu : (∑y : Fin m,if 0< Fintype.card (ConstrainedSampleFiber τ S y)+Fintype.card (FreeSampleFiber l A y) then 2 else 0)=
      2*(usedAugmentedSamples τ l S A).card := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    simp only [Nat.cast_id]
    conv_rhs=>rw [Nat.mul_comm]
    congr 1
  rw [hu,Finset.sum_add_distrib,←Finset.mul_sum,hs,hf] at hsum
  simpa only [ConstrainedRows,SourceRows,FreeRows,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin] using hsum

/-- The marked root saves one formal sample row per original copy, while
all actual added Gram positions remain in the normalization budget. -/
theorem root_pair_gram_sample_class_deficit [Fintype B] (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (hrows : ∀b (q : Fin (τ b).squares),0<∑c : Fin ((τ b).interior+2),(τ b).edge q c)
    (hij : ∀b,i b≠j b) (hD : ∀b e,(D b e).1≠(D b e).2) :
    2*(usedAugmentedSamples τ l S A).card+Fintype.card B≤
      ∑b : B,((τ b).squares+2+2*l b) := by
  have hh:=twice_usedAugmentedSamples_le τ k l S C A D i j hanchor W hrows hij hD
  have hs : (∑b : B,((τ b).squares+2+2*l b))=
      (∑b : B,(τ b).squares)+2*Fintype.card B+2*(∑b : B,l b) := by
    simp only [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_univ]
    omega
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick
