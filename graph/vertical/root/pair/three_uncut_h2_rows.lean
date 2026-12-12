import graph.vertical.root.pair.joint_free_euler
import graph.vertical.root.pair.uncut.protected_row_classes

/-!
# Three uncut h2 rows

This module collects the following parts, each in its own section:

- `all_gram_circle_anchor`: Every nonouter original Gram-covered circle, including protected source circles, consumes a non-discovery coordinate. The maximal forest target is a free sample class, so its real mate cannot be an or
- `three_uncut_h2_rows`: A saturated three-row H₂ class has genuine uncut circle continuation
-/

/-! ## `all_gram_circle_anchor` -/

section

/-! Every nonouter original Gram-covered circle, including protected source circles,
consumes a non-discovery coordinate. The maximal forest target is a free
sample class, so its real mate cannot be an original source factor. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]

 theorem source_factor_row_protected_or_outer (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (_next : B→ B) (P : RawPairing τ k l) (b : B) (x : VerticalRootPairWick.Factor (τ b)) :
    Quotient.mk (generatedRowSetoid τ k l P)
      (factorRow τ l ⟨b,Sum.inl x⟩)∈protectedGeneratedRows τ k l P ∨
    ∃u : Fin 2, factorCircle τ l ⟨b,Sum.inl x⟩=Sum.inr (Sum.inl (b,u)):=by
  cases x with
  | inl x=>exact Or.inl (generatedSourceRowClass_mem_protected τ k l P b x.1.succ)
  | inr u=>
    by_cases hu:u.val<2
    · exact Or.inr ⟨⟨u.val,hu⟩,by simp only [factorCircle,hu,dite_eq_left]⟩
    · left
      have h:=generatedSourceRowClass_mem_protected τ k l P b 0
      change Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨b,Fin.last (l b)⟩)∈_ at h
      simpa only [factorRow,hu,ite_false] using h

 theorem discovery_target_not_protected (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) (e : GlobalGramEdge l)
    (he : e∈(generatedAnchoredWalkSystem τ k l P).discoveryEdges) :
    (generatedAnchoredWalkSystem τ k l P).target e∉protectedGeneratedRows τ k l P:=by
  classical
  change e∈Finset.univ.image (generatedAnchoredWalkSystem τ k l P).incoming at he
  obtain ⟨r,_,rfl⟩:=Finset.mem_image.mp he
  rw [AnchoredWalkSystem.incoming_target]
  exact r.property

 theorem exists_globalGramFactor_of_free_row_nonouter (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (C : Quotient (generatedCircleSetoid τ k l next P))
    (houter : ∀x : B×Fin 2,Quotient.mk (generatedCircleSetoid τ k l next P) (Sum.inr (Sum.inl x))≠C)
    (f : ProductFactor τ l)
    (hf : Quotient.mk (generatedRowSetoid τ k l P) (factorRow τ l f)∉protectedGeneratedRows τ k l P)
    (hc : Quotient.mk (generatedCircleSetoid τ k l next P) (factorCircle τ l f)=C) :
    ∃x : GlobalGramFactor l,globalGramFactorOriginal τ l x=f:=by
  rcases f with ⟨b,f⟩
  cases f with
  | inr x=>exact ⟨⟨b,x⟩,rfl⟩
  | inl x=>
    rcases source_factor_row_protected_or_outer τ k l next P b x with h|⟨u,hu⟩
    · exact False.elim (hf h)
    · rw [hu] at hc
      exact False.elim (houter (b,u) hc)

 theorem gram_circle_has_nonDiscovery_occurrence (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l)
    (hports : ∀e : GlobalGramEdge l,
      globalGramCircleClass τ k l next P ⟨e.1,e.2,0⟩≠
        globalGramCircleClass τ k l next P ⟨e.1,e.2,1⟩)
    (C : Quotient (generatedCircleSetoid τ k l next P))
    (hC : ∃a : GramCircles l,globalGramCircleClass τ k l next P a=C)
    (houter : ∀x : B×Fin 2,Quotient.mk (generatedCircleSetoid τ k l next P) (Sum.inr (Sum.inl x))≠C) :
    ∃a : GramCircles l,globalGramCircleClass τ k l next P a=C ∧
      (⟨a.1,a.2.1⟩ : GlobalGramEdge l)∉(generatedAnchoredWalkSystem τ k l P).discoveryEdges:=by
  classical
  by_contra hn
  have hall (x : GlobalGramFactor l) (hx : globalGramFactorCircleClass τ k l next P x=C) :
      globalGramFactorEdge l x∈(generatedAnchoredWalkSystem τ k l P).discoveryEdges:=by
    by_contra he
    exact hn ⟨globalGramFactorCoordinate l x,(globalGramFactorCircleClass_eq τ k l next P x).symm.trans hx,he⟩
  let F : Finset (GlobalGramFactor l):=Finset.univ.filter
    (fun x=>globalGramFactorCircleClass τ k l next P x=C)
  have hF : F.Nonempty:=by
    obtain ⟨a,ha⟩:=hC
    refine ⟨globalGramCoordinateLeftFactor l a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    rw [globalGramCoordinateLeftFactor_class]
    exact ha
  obtain ⟨x,hx,hmax⟩:=F.exists_max_image (globalGramFactorRank τ k l P) hF
  have hxc : globalGramFactorCircleClass τ k l next P x=C:=(Finset.mem_filter.mp hx).2
  have hmax' (z : GlobalGramFactor l) (hz : globalGramFactorCircleClass τ k l next P z=C) :
      globalGramFactorRank τ k l P z≤ globalGramFactorRank τ k l P x:=
    hmax z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
  have hxt:=maximal_discovery_gram_factor_is_target τ k l next P C x (hall x hxc) hxc hmax'
  let a:=globalGramFactorSlot τ k l x
  have hmc : Quotient.mk (generatedCircleSetoid τ k l next P) (factorCircle τ l (P.val a).1)=C:=
    (Quotient.sound (generatedCircleSetoid_mate τ k l next P a)).trans hxc
  have hxrow : Quotient.mk (generatedRowSetoid τ k l P)
      (factorRow τ l (globalGramFactorOriginal τ l x))∉protectedGeneratedRows τ k l P:=by
    rw [globalGramFactor_row_target τ k l P x hxt]
    exact discovery_target_not_protected τ k l P _ (hall x hxc)
  have hmrow : Quotient.mk (generatedRowSetoid τ k l P)
      (factorRow τ l (P.val a).1)∉protectedGeneratedRows τ k l P:=by
    rw [Quotient.sound (generatedRowSetoid_mate τ k l P a)]
    exact hxrow
  obtain ⟨y,hy⟩:=exists_globalGramFactor_of_free_row_nonouter τ k l next P C houter (P.val a).1 hmrow hmc
  have hyc : globalGramFactorCircleClass τ k l next P y=C:=by
    change Quotient.mk _ (factorCircle τ l (globalGramFactorOriginal τ l y))=C
    rw [hy]
    exact hmc
  have hys : Quotient.mk (generatedRowSetoid τ k l P) (factorRow τ l (globalGramFactorOriginal τ l y))=
      Quotient.mk (generatedRowSetoid τ k l P) (factorRow τ l (globalGramFactorOriginal τ l x)):=by
    rw [hy]
    exact Quotient.sound (generatedRowSetoid_mate τ k l P a)
  have hyrank : globalGramFactorRank τ k l P y=globalGramFactorRank τ k l P x:=
    congrArg (generatedAnchoredWalkSystem τ k l P).rank hys
  have hyt:=maximal_discovery_gram_factor_is_target τ k l next P C y (hall y hyc) hyc
    (fun z hz=>(hmax' z hz).trans_eq hyrank.symm)
  have ht : (generatedAnchoredWalkSystem τ k l P).target (globalGramFactorEdge l y)=
      (generatedAnchoredWalkSystem τ k l P).target (globalGramFactorEdge l x):=by
    rw [←globalGramFactor_row_target τ k l P y hyt,←globalGramFactor_row_target τ k l P x hxt]
    exact hys
  have he:=(generatedAnchoredWalkSystem τ k l P).discovery_target_injective _ _ (hall y hyc) (hall x hxc) ht
  have hyx:=globalGramTargetFactors_eq τ k l next P hports y x hyt hxt he (hyc.trans hxc.symm)
  apply P.property.2 a
  exact hy.symm.trans (congrArg (globalGramFactorOriginal τ l) hyx)


end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `three_uncut_h2_rows` -/

section

/-! # A saturated three-row H₂ class has genuine uncut circle continuation

Three protected physical rows with one H₂ factor apiece cannot be paired
into disjoint two-circle classes. Every original receiver is derived to be
one of the three actual H₂ factors. The original involution forbids a
same-factor receiver, forcing all three into a single uncut class. This
supplies the one unit missing from the row continuation cost 2*(3-2).
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]

 def HasSingleH2FactorAtRow (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (r : PhysicalRow τ l) : Prop :=
  ∀f g : ProductFactor τ l,productDegree τ k l f=2→ productDegree τ k l g=2→
    factorRow τ l f=r→ factorRow τ l g=r→ f=g

private theorem three_labels_eq_of_other {X : Type*} (F : Fin 3→ X)
    (h : ∀a,∃b,b≠a ∧F b=F a) : ∀a,F a=F 0 := by
  obtain ⟨a,ha,hea⟩:=h 0
  obtain ⟨b,hb,heb⟩:=h 1
  obtain ⟨c,hc,hec⟩:=h 2
  fin_cases a <;> fin_cases b <;> fin_cases c <;> intro x <;> fin_cases x <;> simp_all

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

 theorem three_uncut_h2_rows_circle_continuation
    (R : Quotient (generatedRowSetoid τ k l W.val))
    (hcard : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l W.val) r=R}=3)
    (f : Fin 3→ ProductFactor τ l) (hf : ∀a,productDegree τ k l (f a)=2)
    (hrows : Function.Injective (fun a=>factorRow τ l (f a)))
    (hR : ∀a,Quotient.mk (generatedRowSetoid τ k l W.val) (factorRow τ l (f a))=R)
    (hp : ∀a,IsProtectedPhysicalRow τ l (factorRow τ l (f a)))
    (hsingle : ∀a,HasSingleH2FactorAtRow τ l k (factorRow τ l (f a)))
    (huncut : ∀a,¬HasCircleRowCut τ l k W.val
      (Quotient.mk (pretraceCircleSetoid τ k l W.val) (factorCircle τ l (f a)))) :
    ∃K : Quotient (pretraceCircleSetoid τ k l W.val),¬HasCircleRowCut τ l k W.val K ∧
      3≤(quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val) K).card ∧
      ∀a,Quotient.mk (pretraceCircleSetoid τ k l W.val) (factorCircle τ l (f a))=K := by
  let RF:={r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l W.val) r=R}
  let g : Fin 3→ RF:=fun a=>⟨factorRow τ l (f a),hR a⟩
  have hg : Function.Injective g:=by intro a b h;exact hrows (congrArg Subtype.val h)
  have himage : (Finset.univ.image g : Finset RF)=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ hg,Finset.card_univ,Finset.card_univ,
      ←Nat.card_eq_fintype_card,hcard]
    simp only [Fintype.card_fin]
    omega
  have hcover (r : PhysicalRow τ l) (hr : Quotient.mk (generatedRowSetoid τ k l W.val) r=R) :
      ∃a,r=factorRow τ l (f a) := by
    have hh : (⟨r,hr⟩ : RF)∈Finset.univ.image g:=by rw [himage];exact Finset.mem_univ _
    obtain ⟨a,ha,he⟩:=Finset.mem_image.mp hh
    exact ⟨a,(congrArg Subtype.val he).symm⟩
  have hprotected (r : PhysicalRow τ l) (hr : Quotient.mk (generatedRowSetoid τ k l W.val) r=R) :
      IsProtectedPhysicalRow τ l r := by
    obtain ⟨a,rfl⟩:=hcover r hr
    exact hp a
  let z (a : Fin 3) : GlobalSlots (productDegree τ k l):=⟨f a,Fin.cast (hf a).symm 0⟩
  let F (a : Fin 3):=Quotient.mk (pretraceCircleSetoid τ k l W.val) (factorCircle τ l (f a))
  have hother (a : Fin 3) : ∃b,b≠a ∧F b=F a := by
    let y:=W.val.val (z a)
    have hyR : Quotient.mk (generatedRowSetoid τ k l W.val) (factorRow τ l y.1)=R:=
      (Quotient.sound (generatedRowSetoid_mate τ k l W.val (z a))).trans (hR a)
    have hyF : Quotient.mk (pretraceCircleSetoid τ k l W.val) (factorCircle τ l y.1)=F a:=
      Quotient.sound (pretraceCircleSetoid_mate τ k l W.val (z a))
    have hyuncut : ¬HasCircleRowCut τ l k W.val
        (Quotient.mk (pretraceCircleSetoid τ k l W.val) (factorCircle τ l y.1)):=by
      rw [hyF]
      exact huncut a
    have hy2:=uncut_slot_degree_two_of_protected_row_class τ k l S C A D i j W hshape hanchor
      R hprotected y hyR hyuncut
    obtain ⟨b,hb⟩:=hcover (factorRow τ l y.1) hyR
    have hfac : y.1=f b:=hsingle b y.1 (f b) hy2 (hf b) hb rfl
    refine ⟨b,?_,?_⟩
    · intro h
      subst b
      exact W.val.property.2 (z a) hfac
    · exact (congrArg (fun f : ProductFactor τ l=>Quotient.mk (pretraceCircleSetoid τ k l W.val)
        (factorCircle τ l f)) hfac).symm.trans hyF
  have hall:=three_labels_eq_of_other F hother
  refine ⟨F 0,huncut 0,?_,hall⟩
  have hci : Function.Injective (fun a=>factorCircle τ l (f a)) := by
    intro a b h
    have hfactors : f a=f b:=degree_two_factor_circle_port_factor τ l k hshape (f b) (hf b) (z a) h
    exact hrows (congrArg (factorRow τ l) hfactors)
  have hsub : (Finset.univ.image (fun a=>factorCircle τ l (f a)))⊆
      quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val) (F 0) := by
    intro c hc
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hall a⟩
  have hh:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hci,Finset.card_univ,Fintype.card_fin] at hh
  exact hh
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
