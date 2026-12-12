import graph.vertical.root.pair.single.h2_protected_rows

/-!
# Abnormal ghost row charge

This module collects the following parts, each in its own section:

- `three_uncut_ghost_marks`: Three actual uncut ghost marks force their own circle continuation
- `ghost_three_row_budget`: Exceptional actual three-ghost rows use distinct uncut continuation
- `abnormal_ghost_row_charge`: Exact abnormal ghost-row charge with a retained normal remainder
-/

/-! ## `three_uncut_ghost_marks` -/

section

/-! # Three actual uncut ghost marks force their own circle continuation

Each nonzero-sector copy has exactly one active marked H₂ factor at its
anchored root. If three such distinct physical roots saturate a generated
row class of cardinality three, original Wick mates force the three active
marks into one uncut circle class of cardinality at least three.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]

 omit [Fintype B] in
 theorem activeMarkedFactor_degree_two (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3) (b : B) :
    productDegree τ k l (NormalMarkedGram.markFactor τ l b (activeMarkedPort k b))=2 := by
  unfold activeMarkedPort
  split_ifs with hk
  · change VerticalRootPairWick.extraDegree (k b) (3 : Fin 6)=2
    simp [VerticalRootPairWick.extraDegree,hk]
  · change VerticalRootPairWick.extraDegree (k b) (2 : Fin 6)=2
    simp [VerticalRootPairWick.extraDegree,hk]

 omit [Fintype B] in
 theorem activeMarkedFactor_row (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3) (b : B) :
    factorRow τ l (NormalMarkedGram.markFactor τ l b (activeMarkedPort k b))=
      Sum.inr ⟨b,Fin.last (l b)⟩ := by
  generalize activeMarkedPort k b=v
  fin_cases v <;> rfl

 omit [Fintype B] in
 theorem activeMarkedFactor_circle (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3) (b : B) :
    factorCircle τ l (NormalMarkedGram.markFactor τ l b (activeMarkedPort k b))=
      activeMarkedPhysicalCircle τ l k b := by
  unfold activeMarkedPhysicalCircle
  generalize activeMarkedPort k b=v
  fin_cases v <;> rfl

 theorem three_uncut_ghost_marks_force_circle_continuation
    {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (R : Quotient (generatedRowSetoid τ k l W.val))
    (hcard : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l W.val) r=R}=3)
    (ρ : Fin 3→ B) (hρ : Function.Injective ρ) (hk : ∀a,k (ρ a)≠0)
    (hR : ∀a,Quotient.mk (generatedRowSetoid τ k l W.val)
      (Sum.inr ⟨ρ a,Fin.last (l (ρ a))⟩)=R)
    (huncut : ∀a,¬HasCircleRowCut τ l k W.val
      (Quotient.mk (pretraceCircleSetoid τ k l W.val) (activeMarkedPhysicalCircle τ l k (ρ a)))) :
    ∃K : Quotient (pretraceCircleSetoid τ k l W.val),¬HasCircleRowCut τ l k W.val K ∧
      3≤(quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val) K).card ∧
      ∀a,Quotient.mk (pretraceCircleSetoid τ k l W.val) (activeMarkedPhysicalCircle τ l k (ρ a))=K := by
  let f (a : Fin 3):=NormalMarkedGram.markFactor τ l (ρ a) (activeMarkedPort k (ρ a))
  have hf (a : Fin 3) : productDegree τ k l (f a)=2:=activeMarkedFactor_degree_two τ l k (ρ a)
  have hrows : Function.Injective (fun a=>factorRow τ l (f a)) := by
    intro a b h
    dsimp only [f] at h
    rw [activeMarkedFactor_row,activeMarkedFactor_row] at h
    exact hρ (congrArg (physicalRowCopy τ l) h)
  have hR' (a : Fin 3) : Quotient.mk (generatedRowSetoid τ k l W.val) (factorRow τ l (f a))=R:=by
    rw [activeMarkedFactor_row]
    exact hR a
  have hp (a : Fin 3) : IsProtectedPhysicalRow τ l (factorRow τ l (f a)) := by
    refine ⟨ρ a,0,?_⟩
    rw [activeMarkedFactor_row]
    rfl
  have hs (a : Fin 3) : HasSingleH2FactorAtRow τ l k (factorRow τ l (f a)) := by
    rw [activeMarkedFactor_row]
    exact nonzeroRoot_hasSingleH2Factor τ l k (ρ a) (hk a)
  have hu (a : Fin 3) : ¬HasCircleRowCut τ l k W.val
      (Quotient.mk (pretraceCircleSetoid τ k l W.val) (factorCircle τ l (f a))):=by
    rw [activeMarkedFactor_circle]
    exact huncut a
  obtain ⟨K,hK,hsize,hall⟩:=three_uncut_h2_rows_circle_continuation τ k l S C A D i j W hshape hanchor
    R hcard f hf hrows hR' hp hs hu
  refine ⟨K,hK,hsize,?_⟩
  intro a
  simpa only [f,activeMarkedFactor_circle] using hall a

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `ghost_three_row_budget` -/

section

/-! # Exceptional actual three-ghost rows use distinct uncut continuation

The exceptional classes are computed from the true generated kernels and
literal ghost marks. Each is saturated by three distinct protected roots.
Their genuine three-mark lemma supplies a large uncut circle class; uncut
row propagation makes the choices for distinct row classes distinct.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]

noncomputable local instance ghostThreeRowQuotientFintype {X : Type*} [Finite X]
    (r : Setoid X) : Fintype (Quotient r):=Fintype.ofFinite _

 def ghostRootClass (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (P : RawPairing τ k l) (b : B) : Quotient (generatedRowSetoid τ k l P):=
  Quotient.mk _ (Sum.inr ⟨b,Fin.last (l b)⟩)

noncomputable def uncutGhostCopiesAtRow (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (P : RawPairing τ k l) (R : Quotient (generatedRowSetoid τ k l P)) : Finset B:=
  (uncutGhostCopies τ l k P).filter (fun b=>ghostRootClass τ l k P b=R)

 def FullThreeUncutGhostRowClass (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (P : RawPairing τ k l) (R : Quotient (generatedRowSetoid τ k l P)) : Prop:=
  Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l P) r=R}=3 ∧
    (uncutGhostCopiesAtRow τ l k P R).card=3

section Actual
variable {d m : ℕ}
  (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
  (hshape : ∀b,ProperHorizontalShape (τ b))
  (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
include hshape hanchor

 theorem fullThreeUncutGhostRowClass_witness
    (R : Quotient (generatedRowSetoid τ k l W.val)) (hR : FullThreeUncutGhostRowClass τ l k W.val R) :
    ∃b : B,ghostRootClass τ l k W.val b=R ∧
      ¬HasCircleRowCut τ l k W.val
        (Quotient.mk (pretraceCircleSetoid τ k l W.val) (activeMarkedPhysicalCircle τ l k b)) ∧
      3≤(quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val)
        (Quotient.mk (pretraceCircleSetoid τ k l W.val) (activeMarkedPhysicalCircle τ l k b))).card := by
  let F:={b : B // b∈uncutGhostCopiesAtRow τ l k W.val R}
  have hF : Fintype.card F=3:=by simpa only [F,Fintype.card_coe] using hR.2
  let e : Fin 3≃F:=(Fintype.equivFinOfCardEq hF).symm
  let ρ (a : Fin 3):=(e a).val
  have hρ : Function.Injective ρ:=by
    intro a b h
    exact e.injective (Subtype.ext h)
  have hmem (a : Fin 3) : ρ a∈uncutGhostCopies τ l k W.val ∧ghostRootClass τ l k W.val (ρ a)=R:=
    Finset.mem_filter.mp (e a).property
  have hk (a : Fin 3) : k (ρ a)≠0:=(Finset.mem_filter.mp (hmem a).1).2.1
  have hu (a : Fin 3) : ¬HasCircleRowCut τ l k W.val
      (Quotient.mk (pretraceCircleSetoid τ k l W.val) (activeMarkedPhysicalCircle τ l k (ρ a))) := by
    intro hh
    have hnot:=(Finset.mem_filter.mp (hmem a).1).2.2
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,activeMarkedPhysicalCircle_isH2 τ l k (ρ a),hh⟩)
  obtain ⟨K,hK,hsize,hall⟩:=three_uncut_ghost_marks_force_circle_continuation τ k l S C A D i j W hshape hanchor
    R hR.1 ρ hρ hk (fun a=>(hmem a).2) hu
  exact ⟨ρ 0,(hmem 0).2,hu 0,by rw [hall 0];exact hsize⟩

 theorem fullThreeUncutGhostRowClasses_le_uncutContinuation :
    Nat.card {R : Quotient (generatedRowSetoid τ k l W.val) //FullThreeUncutGhostRowClass τ l k W.val R}≤
      uncutCircleContinuationCost τ l k W.val := by
  let E:={R : Quotient (generatedRowSetoid τ k l W.val) //FullThreeUncutGhostRowClass τ l k W.val R}
  let b (R : E):=Classical.choose (fullThreeUncutGhostRowClass_witness τ k l S C A D i j W hshape hanchor R.val R.property)
  have hb (R : E):=Classical.choose_spec (fullThreeUncutGhostRowClass_witness τ k l S C A D i j W hshape hanchor R.val R.property)
  let K (R : E):=Quotient.mk (pretraceCircleSetoid τ k l W.val) (activeMarkedPhysicalCircle τ l k (b R))
  have hKuncut (R : E) : ¬HasCircleRowCut τ l k W.val (K R):=(hb R).2.1
  have hKcard (R : E) : 3≤(quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val) (K R)).card:=(hb R).2.2
  have hKinj : Function.Injective K:=by
    intro R T he
    let zR:=NormalMarkedGram.markSlot τ k l (b R) (activeMarkedPort k (b R))
      (activeMarkedFactor_degree_two τ l k (b R)) 0
    let zT:=NormalMarkedGram.markSlot τ k l (b T) (activeMarkedPort k (b T))
      (activeMarkedFactor_degree_two τ l k (b T)) 0
    have hzR : factorCircle τ l zR.1=activeMarkedPhysicalCircle τ l k (b R):=
      activeMarkedFactor_circle τ l k (b R)
    have hzT : factorCircle τ l zT.1=activeMarkedPhysicalCircle τ l k (b T):=
      activeMarkedFactor_circle τ l k (b T)
    have hh:=uncutCircleClass_original_slot_row_eq τ l k hshape W.val (K R) (hKuncut R) zR zT
      (congrArg (Quotient.mk (pretraceCircleSetoid τ k l W.val)) hzR)
      ((congrArg (Quotient.mk (pretraceCircleSetoid τ k l W.val)) hzT).trans he.symm)
    have hrows : ghostRootClass τ l k W.val (b R)=ghostRootClass τ l k W.val (b T):=by
      simpa only [zR,zT,NormalMarkedGram.markSlot_row,ghostRootClass] using hh
    exact Subtype.ext ((hb R).1.symm.trans (hrows.trans (hb T).1))
  let f : E→{K : Quotient (pretraceCircleSetoid τ k l W.val) //
      ¬HasCircleRowCut τ l k W.val K ∧3≤(quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val) K).card}:=
    fun R=>⟨K R,hKuncut R,hKcard R⟩
  have hf : Function.Injective f:=by intro R T h;exact hKinj (congrArg Subtype.val h)
  have hbound:=Nat.card_le_card_of_injective f hf
  have hcost : Nat.card {K : Quotient (pretraceCircleSetoid τ k l W.val) //
      ¬HasCircleRowCut τ l k W.val K ∧3≤(quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val) K).card}≤
      uncutCircleContinuationCost τ l k W.val:=by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
    unfold uncutCircleContinuationCost
    apply Finset.sum_le_sum
    intro K _
    by_cases hc : HasCircleRowCut τ l k W.val K
    · simp only [hc,not_true_eq_false,false_and,ite_true,ite_false]
      omega
    · by_cases h3 : 3≤(quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val) K).card
      · simp only [hc,not_false_eq_true,true_and,h3,ite_true,ite_false]
        omega
      · simp only [hc,not_false_eq_true,true_and,h3,ite_false]
        exact Nat.zero_le _
  exact hbound.trans hcost
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `abnormal_ghost_row_charge` -/

section

/-! # Exact abnormal ghost-row charge with a retained normal remainder

Every actual ghost mark in a row class of size at least four is paid by
2*(row support-2). A full three-ghost row uses one additional, distinct
UNCUT circle continuation unit. Actual cut mark classes use only CUT
continuation. Thus the only unpaid copies have an uncut active mark and a
true generated-row support of exactly two; no source or outer-component
conclusion is assumed about this retained remainder.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]
noncomputable local instance abnormalGhostQuotientFintype {X : Type*} [Finite X]
    (r : Setoid X) : Fintype (Quotient r):=Fintype.ofFinite _

noncomputable def normalUncutGhostCopies (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (P : RawPairing τ k l) : Finset B:=
  (uncutGhostCopies τ l k P).filter (fun b=>
    (quotientPhysicalSupport (generatedRowSetoid τ k l P) (ghostRootClass τ l k P b)).card=2)

 theorem uncutGhostCopiesAtRow_card_le_support
    (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3) (P : RawPairing τ k l)
    (R : Quotient (generatedRowSetoid τ k l P)) :
    (uncutGhostCopiesAtRow τ l k P R).card≤
      (quotientPhysicalSupport (generatedRowSetoid τ k l P) R).card := by
  let f : {b : B //b∈uncutGhostCopiesAtRow τ l k P R}→
      {r : PhysicalRow τ l //r∈quotientPhysicalSupport (generatedRowSetoid τ k l P) R}:=
    fun b=>⟨Sum.inr ⟨b.val,Fin.last (l b.val)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp b.property).2⟩⟩
  have hf : Function.Injective f:=by
    intro a b h
    exact Subtype.ext (congrArg (physicalRowCopy τ l) (congrArg Subtype.val h))
  have hh:=Nat.card_le_card_of_injective f hf
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hh

section Actual
variable {d m : ℕ}
  (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
  (hshape : ∀b,ProperHorizontalShape (τ b))
  (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
include hshape hanchor

 theorem uncutGhostCopies_card_le_row_circle_charge_add_normal
    (hmin : ∀R : Quotient (generatedRowSetoid τ k l W.val),
      2≤(quotientPhysicalSupport (generatedRowSetoid τ k l W.val) R).card) :
    (uncutGhostCopies τ l k W.val).card≤
      (normalUncutGhostCopies τ l k W.val).card+2*generatedRowContinuationCost τ k l W.val+
        uncutCircleContinuationCost τ l k W.val := by
  let r:=generatedRowSetoid τ k l W.val
  let G:=uncutGhostCopies τ l k W.val
  let N:=normalUncutGhostCopies τ l k W.val
  let F:=ghostRootClass τ l k W.val
  have hNfiber (R : Quotient r) : N.filter (fun b=>F b=R)=
      if (quotientPhysicalSupport r R).card=2 then G.filter (fun b=>F b=R) else ∅ := by
    ext b
    by_cases hR : (quotientPhysicalSupport r R).card=2
    · simp only [hR,ite_true,Finset.mem_filter,normalUncutGhostCopies,N,G,F]
      constructor
      · rintro ⟨⟨hb,hc⟩,he⟩;exact ⟨hb,he⟩
      · rintro ⟨hb,he⟩;exact ⟨⟨hb,by rw [he];exact hR⟩,he⟩
    · simp only [hR,ite_false,Finset.mem_filter,Finset.notMem_empty,normalUncutGhostCopies,N,G,F]
      constructor
      · rintro ⟨⟨hb,hc⟩,he⟩
        exact hR (by rw [←he];exact hc)
      · intro hf
        exact hf.elim
  have hsupp (R : Quotient r) : Nat.card {x : PhysicalRow τ l //Quotient.mk r x=R}=
      (quotientPhysicalSupport r R).card := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,quotientPhysicalSupport,Finset.card_filter]
  have hpoint (R : Quotient r) : (G.filter (fun b=>F b=R)).card≤
      (N.filter (fun b=>F b=R)).card+2*((quotientPhysicalSupport r R).card-2)+
        if FullThreeUncutGhostRowClass τ l k W.val R then 1 else 0 := by
    have hlo:=hmin R
    change 2≤(quotientPhysicalSupport r R).card at hlo
    have hhi:=uncutGhostCopiesAtRow_card_le_support τ l k W.val R
    change (G.filter (fun b=>F b=R)).card≤(quotientPhysicalSupport r R).card at hhi
    rw [hNfiber]
    by_cases h2 : (quotientPhysicalSupport r R).card=2
    · simp only [h2,ite_true]
      omega
    · simp only [h2,ite_false,Finset.card_empty,zero_add]
      by_cases h3 : (quotientPhysicalSupport r R).card=3
      · by_cases hg3 : (G.filter (fun b=>F b=R)).card=3
        · have he : FullThreeUncutGhostRowClass τ l k W.val R:=⟨(hsupp R).trans h3,hg3⟩
          rw [ite_eq_left he]
          omega
        · omega
      · omega
  have hs:=Finset.sum_le_sum (fun R (_ : R∈(Finset.univ : Finset (Quotient r)))=>hpoint R)
  have hG:=Finset.sum_card_fiberwise_eq_card_filter G (Finset.univ : Finset (Quotient r)) F
  have hN:=Finset.sum_card_fiberwise_eq_card_filter N (Finset.univ : Finset (Quotient r)) F
  simp only [Finset.mem_univ,Finset.filter_true] at hG hN
  have hE : (∑R : Quotient r,if FullThreeUncutGhostRowClass τ l k W.val R then 1 else 0)=
      Nat.card {R : Quotient r //FullThreeUncutGhostRowClass τ l k W.val R}:=by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
  have hc:=fullThreeUncutGhostRowClasses_le_uncutContinuation τ k l S C A D i j W hshape hanchor
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,hG,hN,hE] at hs
  change G.card≤ N.card+2*generatedRowContinuationCost τ k l W.val+_ at hs
  exact hs.trans (Nat.add_le_add_left hc _)

 theorem ghostCopies_card_le_full_charge_add_normal
    (hmin : ∀R : Quotient (generatedRowSetoid τ k l W.val),
      2≤(quotientPhysicalSupport (generatedRowSetoid τ k l W.val) R).card) :
    (Finset.univ.filter (fun b : B=>k b≠0)).card≤
      (normalUncutGhostCopies τ l k W.val).card+2*generatedRowContinuationCost τ k l W.val+
        pretraceCircleContinuationCost τ k l W.val := by
  have hcut:=ghostCopies_card_le_cutContinuation_add_uncut τ l k hshape W.val
  have hrow:=uncutGhostCopies_card_le_row_circle_charge_add_normal τ k l S C A D i j W hshape hanchor hmin
  have heq:=cut_add_uncutCircleContinuationCost τ l k W.val
  omega
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
