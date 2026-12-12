import graph.offdiag.schur.free.discovery_forest

/-!
# Nonboundary gram anchor

This module collects the following parts, each in its own section:

- `joint_free_euler`: The actual joint free Euler bound for the diagonal Schur source
- `nonboundary_gram_anchor`: Genuine nonforest anchors away from the two boundary H₁ circles
-/

/-! ## `joint_free_euler` -/

section

/-! # The actual joint free Euler bound for the diagonal Schur source

A maximum-discovery-rank original Gram factor in a free coordinate class
cannot lie entirely on discovery edges. Its genuine mate would be the
same original target-side factor. Thus every free circle uses a distinct
nonforest two-port occurrence, jointly with the free row discovery forest.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type*} [Fintype I]

noncomputable local instance schurEulerQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

def globalGramFactorCoordinate (l : I→ℕ) (a : GlobalGramFactor l) : VerticalRootPairGramWick.GramCircles l:=
  ⟨a.1,gramFactorCoordinate a.2⟩

def globalGramCoordinateLeftFactor (l : I→ℕ) (a : VerticalRootPairGramWick.GramCircles l) : GlobalGramFactor l:=
  ⟨a.1,gramCoordinateLeftFactor a.2⟩

def globalGramCircleClass (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (a : VerticalRootPairGramWick.GramCircles l) : Quotient (circleSetoid τ l s P):=
  Quotient.mk _ (.inr (.inl a))

def globalGramFactorCircleClass (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (a : GlobalGramFactor l) : Quotient (circleSetoid τ l s P):=
  Quotient.mk _ (factorCircle τ l (globalGramFactorOriginal τ l a))

omit [Fintype I] in
theorem globalGramFactorCircleClass_eq (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (a : GlobalGramFactor l) :
    globalGramFactorCircleClass τ l s P a=globalGramCircleClass τ l s P (globalGramFactorCoordinate l a):=by
  rcases a with ⟨b,e,u⟩
  fin_cases u <;> simp [globalGramFactorCircleClass,globalGramCircleClass,globalGramFactorCoordinate,
    globalGramFactorOriginal,factorCircle,gramFactorCoordinate]

omit [Fintype I] in
theorem globalGramCoordinateLeftFactor_class (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (a : VerticalRootPairGramWick.GramCircles l) :
    globalGramFactorCircleClass τ l s P (globalGramCoordinateLeftFactor l a)=
      globalGramCircleClass τ l s P a:=by
  rcases a with ⟨b,e,u⟩
  fin_cases u <;> rfl

noncomputable def globalGramFactorRank (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (a : GlobalGramFactor l) : ℕ:=
  (generatedAnchoredWalkSystem τ l s P).rank
    (Quotient.mk _ (factorRow τ l (globalGramFactorOriginal τ l a)))

omit [Fintype I] in
theorem globalGramTargetFactors_eq (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s)
    (hports : ∀(b : I)(e : Fin (l b)),
      globalGramCircleClass τ l s P ⟨b,(e,0)⟩≠globalGramCircleClass τ l s P ⟨b,(e,1)⟩)
    (a a' : GlobalGramFactor l) (ha : ¬a.2.2.val<2) (ha' : ¬a'.2.2.val<2)
    (he : globalGramFactorEdge l a=globalGramFactorEdge l a')
    (hc : globalGramFactorCircleClass τ l s P a=globalGramFactorCircleClass τ l s P a') : a=a':=by
  rcases a with ⟨b,e,u⟩
  rcases a' with ⟨b',e',v⟩
  have hb:=congrArg Sigma.fst he
  change b=b' at hb
  subst b'
  have hee : e=e':=by
    have hh:=congrArg (fun a : VerticalRootPairGramWick.GlobalGramEdge l=>a.2.val) he
    change e.rev.val=e'.rev.val at hh
    exact Fin.rev_injective (Fin.ext hh)
  subst e'
  fin_cases u <;> fin_cases v
  all_goals norm_num at ha
  all_goals norm_num at ha'
  all_goals first
    | rfl
    | exact False.elim (hports b e (by simpa [globalGramFactorCircleClass,globalGramCircleClass,
        globalGramFactorOriginal,factorCircle] using hc))
    | exact False.elim (hports b e (by simpa [globalGramFactorCircleClass,globalGramCircleClass,
        globalGramFactorOriginal,factorCircle] using hc.symm))

theorem maximal_discovery_gram_factor_is_target (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (C : Quotient (circleSetoid τ l s P)) (a : GlobalGramFactor l)
    (he : globalGramFactorEdge l a∈(generatedAnchoredWalkSystem τ l s P).discoveryEdges)
    (hc : globalGramFactorCircleClass τ l s P a=C)
    (hmax : ∀a',globalGramFactorCircleClass τ l s P a'=C→
      globalGramFactorRank τ l s P a'≤ globalGramFactorRank τ l s P a) : ¬a.2.2.val<2:=by
  intro hsource
  have hflip : globalGramFactorCircleClass τ l s P (globalGramFlipFactor l a)=C:=by
    rw [globalGramFactorCircleClass,globalGramFlipFactor_circle]
    exact hc
  have hb:=hmax (globalGramFlipFactor l a) hflip
  have ht:=(generatedAnchoredWalkSystem τ l s P).discovery_edge_rank_lt _ he
  dsimp only [globalGramFactorRank] at hb
  rw [globalGramFlipFactor_row_of_source τ l s P a hsource,
    globalGramFactor_row_source τ l s P a hsource] at hb
  omega

theorem free_circle_has_nonDiscovery_occurrence (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s)
    (hports : ∀(b : I)(e : Fin (l b)),
      globalGramCircleClass τ l s P ⟨b,(e,0)⟩≠globalGramCircleClass τ l s P ⟨b,(e,1)⟩)
    (C : Quotient (circleSetoid τ l s P)) (hC : C∉protectedGeneratedCircles τ l s P) :
    ∃a : VerticalRootPairGramWick.GramCircles l,globalGramCircleClass τ l s P a=C ∧
      (⟨a.1,a.2.1.rev⟩ : VerticalRootPairGramWick.GlobalGramEdge l)∉(generatedAnchoredWalkSystem τ l s P).discoveryEdges:=by
  by_contra hn
  have hall (a : GlobalGramFactor l) (ha : globalGramFactorCircleClass τ l s P a=C) :
      globalGramFactorEdge l a∈(generatedAnchoredWalkSystem τ l s P).discoveryEdges:=by
    by_contra he
    exact hn ⟨globalGramFactorCoordinate l a,(globalGramFactorCircleClass_eq τ l s P a).symm.trans ha,he⟩
  let F : Finset (GlobalGramFactor l):=Finset.univ.filter (fun a=>globalGramFactorCircleClass τ l s P a=C)
  have hF : F.Nonempty:=by
    obtain ⟨a,ha⟩:=unprotectedGeneratedCircle_gram τ l s P C hC
    exact ⟨globalGramCoordinateLeftFactor l a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (globalGramCoordinateLeftFactor_class τ l s P a).trans ha⟩⟩
  obtain ⟨a,ha,hmax⟩:=F.exists_max_image (globalGramFactorRank τ l s P) hF
  have hac : globalGramFactorCircleClass τ l s P a=C:=(Finset.mem_filter.mp ha).2
  have hmax' (a' : GlobalGramFactor l) (ha' : globalGramFactorCircleClass τ l s P a'=C) :
      globalGramFactorRank τ l s P a'≤ globalGramFactorRank τ l s P a:=
    hmax a' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha'⟩)
  have hat:=maximal_discovery_gram_factor_is_target τ l s P C a (hall a hac) hac hmax'
  let z:=globalGramFactorSlot τ l s a
  have hmc : Quotient.mk (circleSetoid τ l s P) (factorCircle τ l (P.val z).1)=C:=
    (Quotient.sound (circleSetoid_mate τ l s P z)).trans hac
  obtain ⟨a',ha'⟩:=exists_globalGramFactor_of_free_circle τ l s P C hC (P.val z).1 hmc
  have ha'c : globalGramFactorCircleClass τ l s P a'=C:=by
    change Quotient.mk _ (factorCircle τ l (globalGramFactorOriginal τ l a'))=C
    rw [ha']
    exact hmc
  have hrs : Quotient.mk (rowSetoid τ l s P) (factorRow τ l (globalGramFactorOriginal τ l a'))=
      Quotient.mk (rowSetoid τ l s P) (factorRow τ l (globalGramFactorOriginal τ l a)):=by
    rw [ha']
    exact Quotient.sound (rowSetoid_mate τ l s P z)
  have hrank : globalGramFactorRank τ l s P a'=globalGramFactorRank τ l s P a:=
    congrArg (generatedAnchoredWalkSystem τ l s P).rank hrs
  have ha't:=maximal_discovery_gram_factor_is_target τ l s P C a' (hall a' ha'c) ha'c
    (fun y hy=>(hmax' y hy).trans_eq hrank.symm)
  have ht : (generatedAnchoredWalkSystem τ l s P).target (globalGramFactorEdge l a')=
      (generatedAnchoredWalkSystem τ l s P).target (globalGramFactorEdge l a):=by
    rw [←globalGramFactor_row_target τ l s P a' ha't,←globalGramFactor_row_target τ l s P a hat]
    exact hrs
  have he:=(generatedAnchoredWalkSystem τ l s P).discovery_target_injective _ _ (hall a' ha'c) (hall a hac) ht
  have hea:=globalGramTargetFactors_eq τ l s P hports a' a ha't hat he (ha'c.trans hac.symm)
  apply P.property.2 z
  exact ha'.symm.trans (congrArg (globalGramFactorOriginal τ l) hea)

noncomputable def freeCircleNonDiscoveryAnchor (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s)
    (hports : ∀(b : I)(e : Fin (l b)),
      globalGramCircleClass τ l s P ⟨b,(e,0)⟩≠globalGramCircleClass τ l s P ⟨b,(e,1)⟩)
    (C : {C : Quotient (circleSetoid τ l s P) // C∉protectedGeneratedCircles τ l s P}) :
    {a : VerticalRootPairGramWick.GramCircles l // (⟨a.1,a.2.1.rev⟩ : VerticalRootPairGramWick.GlobalGramEdge l)∉
      (generatedAnchoredWalkSystem τ l s P).discoveryEdges}:=
  ⟨Classical.choose (free_circle_has_nonDiscovery_occurrence τ l s P hports C.val C.property),
    (Classical.choose_spec (free_circle_has_nonDiscovery_occurrence τ l s P hports C.val C.property)).2⟩

theorem freeCircleNonDiscoveryAnchor_class (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s)
    (hports : ∀(b : I)(e : Fin (l b)),
      globalGramCircleClass τ l s P ⟨b,(e,0)⟩≠globalGramCircleClass τ l s P ⟨b,(e,1)⟩)
    (C : {C : Quotient (circleSetoid τ l s P) // C∉protectedGeneratedCircles τ l s P}) :
    globalGramCircleClass τ l s P (freeCircleNonDiscoveryAnchor τ l s P hports C).val=C.val:=
  (Classical.choose_spec (free_circle_has_nonDiscovery_occurrence τ l s P hports C.val C.property)).1

theorem freeCircleNonDiscoveryAnchor_injective (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s)
    (hports : ∀(b : I)(e : Fin (l b)),
      globalGramCircleClass τ l s P ⟨b,(e,0)⟩≠globalGramCircleClass τ l s P ⟨b,(e,1)⟩) : Function.Injective (freeCircleNonDiscoveryAnchor τ l s P hports):=by
  intro C D h
  apply Subtype.ext
  have hh:=congrArg (fun a=>globalGramCircleClass τ l s P a.val) h
  simpa only [freeCircleNonDiscoveryAnchor_class] using hh

noncomputable def nonDiscoveryGramCoordinateEquiv (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (P : RawPairing τ l s) :
    {a : VerticalRootPairGramWick.GramCircles l // (⟨a.1,a.2.1.rev⟩ : VerticalRootPairGramWick.GlobalGramEdge l)∉
      (generatedAnchoredWalkSystem τ l s P).discoveryEdges} ≃
    {e : VerticalRootPairGramWick.GlobalGramEdge l // e∉(generatedAnchoredWalkSystem τ l s P).discoveryEdges}×Fin 2 where
  toFun a:=(⟨⟨a.val.1,a.val.2.1.rev⟩,a.property⟩,a.val.2.2)
  invFun a:=⟨⟨a.1.val.1,(a.1.val.2.rev,a.2)⟩,by simpa only [Fin.rev_rev] using a.1.property⟩
  left_inv a:=by apply Subtype.ext;rcases a with ⟨⟨b,e,u⟩,ha⟩;simp only [Fin.rev_rev]
  right_inv a:=by rcases a with ⟨⟨⟨b,e⟩,ha⟩,u⟩;simp only [Fin.rev_rev]

theorem freeCircleCount_le_nonDiscovery_budget (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s)
    (hports : ∀(b : I)(e : Fin (l b)),
      globalGramCircleClass τ l s P ⟨b,(e,0)⟩≠globalGramCircleClass τ l s P ⟨b,(e,1)⟩) :
    Nat.card {C : Quotient (circleSetoid τ l s P) // C∉protectedGeneratedCircles τ l s P}≤
      2*((∑b : I,l b)-(generatedAnchoredWalkSystem τ l s P).discoveryEdges.card):=by
  have hc : Nat.card {e : VerticalRootPairGramWick.GlobalGramEdge l // e∉(generatedAnchoredWalkSystem τ l s P).discoveryEdges}=
      (∑b : I,l b)-(generatedAnchoredWalkSystem τ l s P).discoveryEdges.card:=by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl
      (fun e : VerticalRootPairGramWick.GlobalGramEdge l=>e∈(generatedAnchoredWalkSystem τ l s P).discoveryEdges)]
    simp only [VerticalRootPairGramWick.GlobalGramEdge,Fintype.card_sigma,Fintype.card_fin]
    congr 1
    exact @Fintype.card_coe _ _
      (@Subtype.fintype (VerticalRootPairGramWick.GlobalGramEdge l)
        (fun e=>e∈(generatedAnchoredWalkSystem τ l s P).discoveryEdges)
        (fun e=>Classical.propDecidable _) inferInstance)
  calc
    _≤ Nat.card {a : VerticalRootPairGramWick.GramCircles l // (⟨a.1,a.2.1.rev⟩ : VerticalRootPairGramWick.GlobalGramEdge l)∉
        (generatedAnchoredWalkSystem τ l s P).discoveryEdges}:=
      Nat.card_le_card_of_injective _ (freeCircleNonDiscoveryAnchor_injective τ l s P hports)
    _=Nat.card ({e : VerticalRootPairGramWick.GlobalGramEdge l // e∉(generatedAnchoredWalkSystem τ l s P).discoveryEdges}×Fin 2):=
      Nat.card_congr (nonDiscoveryGramCoordinateEquiv τ l s P)
    _=_:=by rw [Nat.card_prod,hc,Nat.card_fin];omega

theorem generated_joint_free_euler (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s)
    (hports : ∀(b : I)(e : Fin (l b)),
      globalGramCircleClass τ l s P ⟨b,(e,0)⟩≠globalGramCircleClass τ l s P ⟨b,(e,1)⟩) :
    2*Nat.card {R : Quotient (rowSetoid τ l s P) // R∉protectedGeneratedRows τ l s P}+
      Nat.card {C : Quotient (circleSetoid τ l s P) // C∉protectedGeneratedCircles τ l s P}≤2*(∑b : I,l b):=by
  have hc:=freeCircleCount_le_nonDiscovery_budget τ l s P hports
  have ht:=generatedFreeDiscoveryEdges_card τ l s P
  have hEdge : Fintype.card ((generatedAnchoredWalkSystem τ l s P).Edge)=∑b : I,l b:=by
    change Fintype.card (Σb : I,Fin (l b))=_
    simp only [Fintype.card_sigma,Fintype.card_fin]
  have hb : (generatedAnchoredWalkSystem τ l s P).discoveryEdges.card≤∑b : I,l b:=
    (Finset.card_le_univ _).trans_eq hEdge
  omega

theorem actual_generated_joint_free_euler {d m : ℕ} (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing τ l S C A D x) (hD : ∀b e,(D b e).1≠(D b e).2) :
    2*Nat.card {R : Quotient (rowSetoid τ l (fun b=>(x b).1) W.val) //
        R∉protectedGeneratedRows τ l (fun b=>(x b).1) W.val}+
      Nat.card {C : Quotient (circleSetoid τ l (fun b=>(x b).1) W.val) //
        C∉protectedGeneratedCircles τ l (fun b=>(x b).1) W.val}≤2*(∑b : I,l b):=by
  apply generated_joint_free_euler τ l (fun b=>(x b).1) W.val
  intro b e
  exact gramCircleClass_ports_ne τ l S C A D x W b e (hD b e)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `nonboundary_gram_anchor` -/

section

/-! # Genuine nonforest anchors away from the two boundary H₁ circles

In the diagonal model all original source factors and the actual H₂
output have protected sample rank zero. The only other non-Gram colors
are the two boundary H₁ factors at Al. Excluding their literal coordinate
classes therefore extends the original maximal-rank contradiction to
protected as well as free Gram-covered circle classes.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type*} [Fintype I]

noncomputable local instance schurBoundaryAnchorQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

def boundaryCircleClass (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (b : I) (u : Fin 2) : Quotient (circleSetoid τ l s P):=
  Quotient.mk _ (.inl ⟨b,⟨u.val,by have hu:=u.isLt;omega⟩⟩)

theorem protectedGeneratedRow_rank_zero (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (R : Quotient (rowSetoid τ l s P))
    (hR : R∈protectedGeneratedRows τ l s P) :
    (generatedAnchoredWalkSystem τ l s P).rank R=0:=by
  have hR' : R∈(generatedAnchoredWalkSystem τ l s P).roots:=hR
  unfold AnchoredWalkSystem.rank
  rw [dite_eq_left hR']

/-- Positive-rank original factors away from the genuine boundary circles
are actual Gram factors; no type of H₂ output factor is silently dropped. -/
theorem exists_globalGramFactor_of_positive_rank_nonboundary
    (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (C : Quotient (circleSetoid τ l s P))
    (hboundary : ∀(b : I)(u : Fin 2),boundaryCircleClass τ l s P b u≠C)
    (f : Factor τ l) (hf : Quotient.mk (circleSetoid τ l s P) (factorCircle τ l f)=C)
    (hrank : 0<(generatedAnchoredWalkSystem τ l s P).rank
      (Quotient.mk (rowSetoid τ l s P) (factorRow τ l f))) :
    ∃a : GlobalGramFactor l,globalGramFactorOriginal τ l a=f:=by
  cases f with
  | inr b=>
    have hz:=protectedGeneratedRow_rank_zero τ l s P _ (outputRowClass_mem_protected τ l s P b)
    change 0<(generatedAnchoredWalkSystem τ l s P).rank
      (Quotient.mk (rowSetoid τ l s P) (.inr ⟨b,0⟩)) at hrank
    rw [hz] at hrank
    omega
  | inl f=>
    rcases f with ⟨b,f⟩
    cases f with
    | inr a=>exact ⟨⟨b,a⟩,rfl⟩
    | inl f=>
      cases f with
      | inl f=>
        have hz:=protectedGeneratedRow_rank_zero τ l s P _ (sourceRowClass_mem_protected τ l s P ⟨b,f.1⟩)
        change 0<(generatedAnchoredWalkSystem τ l s P).rank
          (Quotient.mk (rowSetoid τ l s P) (.inl ⟨b,f.1⟩)) at hrank
        rw [hz] at hrank
        omega
      | inr u=>exact False.elim (hboundary b u hf)

/-- The same original nonforest occurrence pays for a protected class too,
provided it is not one of the two actual source-boundary coordinate classes. -/
theorem nonboundary_gram_circle_has_nonDiscovery_occurrence
    (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (hports : ∀(b : I)(e : Fin (l b)),
      globalGramCircleClass τ l s P ⟨b,(e,0)⟩≠globalGramCircleClass τ l s P ⟨b,(e,1)⟩)
    (C : Quotient (circleSetoid τ l s P))
    (hGram : ∃a : VerticalRootPairGramWick.GramCircles l,globalGramCircleClass τ l s P a=C)
    (hboundary : ∀(b : I)(u : Fin 2),boundaryCircleClass τ l s P b u≠C) :
    ∃a : VerticalRootPairGramWick.GramCircles l,globalGramCircleClass τ l s P a=C ∧
      (⟨a.1,a.2.1.rev⟩ : VerticalRootPairGramWick.GlobalGramEdge l)∉(generatedAnchoredWalkSystem τ l s P).discoveryEdges:=by
  by_contra hn
  have hall (a : GlobalGramFactor l) (ha : globalGramFactorCircleClass τ l s P a=C) :
      globalGramFactorEdge l a∈(generatedAnchoredWalkSystem τ l s P).discoveryEdges:=by
    by_contra he
    exact hn ⟨globalGramFactorCoordinate l a,(globalGramFactorCircleClass_eq τ l s P a).symm.trans ha,he⟩
  let F : Finset (GlobalGramFactor l):=Finset.univ.filter (fun a=>globalGramFactorCircleClass τ l s P a=C)
  have hF : F.Nonempty:=by
    obtain ⟨a,ha⟩:=hGram
    exact ⟨globalGramCoordinateLeftFactor l a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (globalGramCoordinateLeftFactor_class τ l s P a).trans ha⟩⟩
  obtain ⟨a,ha,hmax⟩:=F.exists_max_image (globalGramFactorRank τ l s P) hF
  have hac : globalGramFactorCircleClass τ l s P a=C:=(Finset.mem_filter.mp ha).2
  have hmax' (a' : GlobalGramFactor l) (ha' : globalGramFactorCircleClass τ l s P a'=C) :
      globalGramFactorRank τ l s P a'≤ globalGramFactorRank τ l s P a:=
    hmax a' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha'⟩)
  have hat:=maximal_discovery_gram_factor_is_target τ l s P C a (hall a hac) hac hmax'
  have hRank : 0< globalGramFactorRank τ l s P a:=by
    have hlt:=(generatedAnchoredWalkSystem τ l s P).discovery_edge_rank_lt _ (hall a hac)
    unfold globalGramFactorRank
    rw [globalGramFactor_row_target τ l s P a hat]
    omega
  let z:=globalGramFactorSlot τ l s a
  have hmc : Quotient.mk (circleSetoid τ l s P) (factorCircle τ l (P.val z).1)=C:=
    (Quotient.sound (circleSetoid_mate τ l s P z)).trans hac
  have hmr : (generatedAnchoredWalkSystem τ l s P).rank
      (Quotient.mk (rowSetoid τ l s P) (factorRow τ l (P.val z).1))=
      globalGramFactorRank τ l s P a:=
    congrArg (generatedAnchoredWalkSystem τ l s P).rank (Quotient.sound (rowSetoid_mate τ l s P z))
  obtain ⟨a',ha'⟩:=exists_globalGramFactor_of_positive_rank_nonboundary τ l s P C hboundary
    (P.val z).1 hmc (lt_of_lt_of_eq hRank hmr.symm)
  have ha'c : globalGramFactorCircleClass τ l s P a'=C:=by
    change Quotient.mk _ (factorCircle τ l (globalGramFactorOriginal τ l a'))=C
    rw [ha']
    exact hmc
  have hrs : Quotient.mk (rowSetoid τ l s P) (factorRow τ l (globalGramFactorOriginal τ l a'))=
      Quotient.mk (rowSetoid τ l s P) (factorRow τ l (globalGramFactorOriginal τ l a)):=by
    rw [ha']
    exact Quotient.sound (rowSetoid_mate τ l s P z)
  have hrank : globalGramFactorRank τ l s P a'=globalGramFactorRank τ l s P a:=
    congrArg (generatedAnchoredWalkSystem τ l s P).rank hrs
  have ha't:=maximal_discovery_gram_factor_is_target τ l s P C a' (hall a' ha'c) ha'c
    (fun y hy=>(hmax' y hy).trans_eq hrank.symm)
  have ht : (generatedAnchoredWalkSystem τ l s P).target (globalGramFactorEdge l a')=
      (generatedAnchoredWalkSystem τ l s P).target (globalGramFactorEdge l a):=by
    rw [←globalGramFactor_row_target τ l s P a' ha't,←globalGramFactor_row_target τ l s P a hat]
    exact hrs
  have he:=(generatedAnchoredWalkSystem τ l s P).discovery_target_injective _ _ (hall a' ha'c) (hall a hac) ht
  have hea:=globalGramTargetFactors_eq τ l s P hports a' a ha't hat he (ha'c.trans hac.symm)
  apply P.property.2 z
  exact ha'.symm.trans (congrArg (globalGramFactorOriginal τ l) hea)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
