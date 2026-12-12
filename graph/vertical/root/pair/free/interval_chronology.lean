import graph.anchored_walk_discovery_forest
import graph.vertical.root.pair.gram.root_survival
import graph.offdiag.gram.coordinate.ports
import graph.vertical.root.pair.free.bubble_raw
import graph.vertical.root.pair.free.loop_identification

/-!
# Interval chronology

This module collects the following parts, each in its own section:

- `discovery_forest`: The protected discovery forest of the actual mixed Gram walks
- `circle_anchor`: Every genuine free coordinate class consumes a nonforest occurrence
- `interval_slots`: A literal arbitrary-length Gram interval in one mixed copy
- `interval_chronology`: Literal chronology of an arbitrary inserted Gram interval
-/

/-! ## `discovery_forest` -/

section

/-! # The protected discovery forest of the actual mixed Gram walks

All original source rows and marked roots are genuine anchors. Every other
generated sample class has an actual free walk representative. The forest
therefore has exactly one incoming original Gram edge per unprotected class.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]

noncomputable def generatedAnchoredWalkSystem (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (P : RawPairing τ k l) :
    AnchoredWalkSystem B (Quotient (generatedRowSetoid τ k l P)) where
  length:=l
  row:=fun b q=>Quotient.mk _ (Sum.inr ⟨b,q⟩)
  roots:={R | R∈protectedGeneratedRows τ k l P}
  anchor:=fun b=>generatedSourceRowClass_mem_protected τ k l P b 0
  cover:=by
    intro R hR
    obtain ⟨b,q,hq⟩:=unprotectedGeneratedRow_free τ k l P R hR
    exact ⟨b,q.castSucc,hq⟩

abbrev GlobalGramFactor (l : B→ℕ):=Σb : B,GramTraceFactor (l b)
abbrev GlobalGramEdge (l : B→ℕ):=Σb : B,Fin (l b)

def globalGramFactorOriginal (τ : B→ FramedShape) (l : B→ℕ) (x : GlobalGramFactor l) :
    ProductFactor τ l:=⟨x.1,Sum.inr x.2⟩

def globalGramFactorEdge (l : B→ℕ) (x : GlobalGramFactor l) : GlobalGramEdge l:=⟨x.1,x.2.1⟩

def globalGramFactorSlot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (x : GlobalGramFactor l) : GlobalSlots (productDegree τ k l):=
  ⟨globalGramFactorOriginal τ l x,⟨0,by change 0 < 1;omega⟩⟩

omit [Fintype B] in
def globalGramFlipFactor (l : B→ℕ) (x : GlobalGramFactor l) : GlobalGramFactor l:=
  ⟨x.1,gramCoordinateFlipFactor x.2⟩

 omit [Fintype B] in
 theorem globalGramFlipFactor_edge (l : B→ℕ) (x : GlobalGramFactor l) :
    globalGramFactorEdge l (globalGramFlipFactor l x)=globalGramFactorEdge l x:=rfl

 omit [Fintype B] in
 theorem globalGramFlipFactor_circle (τ : B→ FramedShape) (l : B→ℕ) (x : GlobalGramFactor l) :
    factorCircle τ l (globalGramFactorOriginal τ l (globalGramFlipFactor l x))=
      factorCircle τ l (globalGramFactorOriginal τ l x):=by
  rcases x with ⟨b,e,u⟩
  fin_cases u <;> simp [globalGramFlipFactor,globalGramFactorOriginal,gramCoordinateFlipFactor,factorCircle]

 theorem globalGramFactor_row_target (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) (x : GlobalGramFactor l) (hx : x.2.2.val < 2) :
    Quotient.mk (generatedRowSetoid τ k l P) (factorRow τ l (globalGramFactorOriginal τ l x))=
      (generatedAnchoredWalkSystem τ k l P).target (globalGramFactorEdge l x):=by
  rcases x with ⟨b,e,u⟩
  simp only [globalGramFactorOriginal,factorRow,hx,ite_true]
  rfl

 theorem globalGramFactor_row_source (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) (x : GlobalGramFactor l) (hx : ¬x.2.2.val < 2) :
    Quotient.mk (generatedRowSetoid τ k l P) (factorRow τ l (globalGramFactorOriginal τ l x))=
      (generatedAnchoredWalkSystem τ k l P).source (globalGramFactorEdge l x):=by
  rcases x with ⟨b,e,u⟩
  simp only [globalGramFactorOriginal,factorRow,hx,ite_false]
  rfl

 theorem globalGramFlipFactor_row_of_source (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) (x : GlobalGramFactor l) (hx : ¬x.2.2.val < 2) :
    Quotient.mk (generatedRowSetoid τ k l P)
      (factorRow τ l (globalGramFactorOriginal τ l (globalGramFlipFactor l x)))=
      (generatedAnchoredWalkSystem τ k l P).target (globalGramFactorEdge l x):=by
  rcases x with ⟨b,e,u⟩
  fin_cases u <;> norm_num at hx <;> rfl

 theorem source_factor_circle_mem_protected (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (b : B) (x : VerticalRootPairWick.Factor (τ b)) :
    Quotient.mk (generatedCircleSetoid τ k l next P)
      (factorCircle τ l ⟨b,Sum.inl x⟩)∈protectedGeneratedCircles τ k l next P:=by
  cases x with
  | inl x=>exact generatedSourceCircleClass_mem_protected τ k l next P b x.2.succ.succ
  | inr u=>
    dsimp only [factorCircle]
    split_ifs with hu
    · exact generatedOuterCircleClass_mem_protected τ k l next P (b,⟨u.val,hu⟩)
    · exact generatedSourceCircleClass_mem_protected τ k l next P b ⟨u.val-2,by have h:=u.isLt;omega⟩

 theorem exists_globalGramFactor_of_free_circle (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (C : Quotient (generatedCircleSetoid τ k l next P))
    (hC : C∉protectedGeneratedCircles τ k l next P) (f : ProductFactor τ l)
    (hf : Quotient.mk (generatedCircleSetoid τ k l next P) (factorCircle τ l f)=C) :
    ∃x : GlobalGramFactor l,globalGramFactorOriginal τ l x=f:=by
  rcases f with ⟨b,f⟩
  cases f with
  | inr x=>exact ⟨⟨b,x⟩,rfl⟩
  | inl x=>
    apply False.elim
    apply hC
    rw [←hf]
    exact source_factor_circle_mem_protected τ k l next P b x

 theorem generatedFreeDiscoveryEdges_card (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) :
    (generatedAnchoredWalkSystem τ k l P).discoveryEdges.card=
      Nat.card {R : Quotient (generatedRowSetoid τ k l P) // R∉protectedGeneratedRows τ k l P}:=
  (generatedAnchoredWalkSystem τ k l P).discoveryEdges_card

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `circle_anchor` -/

section

/-! # Every genuine free coordinate class consumes a nonforest occurrence

Choose its original Gram factor of maximum discovered sample rank. If all
its occurrences were forest edges, that factor and its genuine original mate
would both be on the unique incoming edge at the maximum-rank sample.
Literal Gram-port distinctness then gives the SAME original Hermite factor,
contradicting the actual Wick coloring.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]

def globalGramFactorCoordinate (l : B→ℕ) (x : GlobalGramFactor l) : GramCircles l:=
  ⟨x.1,gramFactorCoordinate x.2⟩

def globalGramCoordinateLeftFactor (l : B→ℕ) (a : GramCircles l) : GlobalGramFactor l:=
  ⟨a.1,gramCoordinateLeftFactor a.2⟩

def globalGramCircleClass (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (P : RawPairing τ k l) (a : GramCircles l) : Quotient (generatedCircleSetoid τ k l next P):=
  Quotient.mk _ (Sum.inr (Sum.inr a))

omit [Fintype B] in
def globalGramFactorCircleClass (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (P : RawPairing τ k l) (x : GlobalGramFactor l) : Quotient (generatedCircleSetoid τ k l next P):=
  Quotient.mk _ (factorCircle τ l (globalGramFactorOriginal τ l x))

 omit [Fintype B] in
 theorem globalGramFactorCircleClass_eq (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (x : GlobalGramFactor l) :
    globalGramFactorCircleClass τ k l next P x=
      globalGramCircleClass τ k l next P (globalGramFactorCoordinate l x):=by
  rcases x with ⟨b,e,u⟩
  fin_cases u <;> simp [globalGramFactorCircleClass,globalGramCircleClass,globalGramFactorCoordinate,
    globalGramFactorOriginal,factorCircle,gramFactorCoordinate]

 omit [Fintype B] in
 theorem globalGramCoordinateLeftFactor_class (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (a : GramCircles l) :
    globalGramFactorCircleClass τ k l next P (globalGramCoordinateLeftFactor l a)=
      globalGramCircleClass τ k l next P a:=by
  rcases a with ⟨b,e,u⟩
  fin_cases u <;> rfl

omit [Fintype B] in
noncomputable def globalGramFactorRank (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) (x : GlobalGramFactor l) : ℕ:=
  (generatedAnchoredWalkSystem τ k l P).rank
    (Quotient.mk _ (factorRow τ l (globalGramFactorOriginal τ l x)))

 omit [Fintype B] in
 theorem globalGramTargetFactors_eq (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l)
    (hports : ∀e : GlobalGramEdge l,
      globalGramCircleClass τ k l next P ⟨e.1,e.2,0⟩≠
        globalGramCircleClass τ k l next P ⟨e.1,e.2,1⟩)
    (x y : GlobalGramFactor l) (hx : x.2.2.val < 2) (hy : y.2.2.val < 2)
    (he : globalGramFactorEdge l x=globalGramFactorEdge l y)
    (hc : globalGramFactorCircleClass τ k l next P x=globalGramFactorCircleClass τ k l next P y) :
    x=y:=by
  rcases x with ⟨b,e,u⟩
  rcases y with ⟨c,f,v⟩
  have hb:=congrArg Sigma.fst he
  change b=c at hb
  subst c
  have hef : e=f:=by
    simpa only [globalGramFactorEdge,Sigma.mk.inj_iff,heq_eq_eq,true_and] using he
  subst f
  fin_cases u <;> fin_cases v
  all_goals norm_num at hx
  all_goals norm_num at hy
  all_goals first
    | rfl
    | exact False.elim (hports ⟨b,e⟩ hc)
    | exact False.elim (hports ⟨b,e⟩ hc.symm)

 theorem maximal_discovery_gram_factor_is_target (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l) (C : Quotient (generatedCircleSetoid τ k l next P))
    (x : GlobalGramFactor l)
    (he : globalGramFactorEdge l x∈(generatedAnchoredWalkSystem τ k l P).discoveryEdges)
    (hc : globalGramFactorCircleClass τ k l next P x=C)
    (hmax : ∀z : GlobalGramFactor l,globalGramFactorCircleClass τ k l next P z=C→
      globalGramFactorRank τ k l P z≤ globalGramFactorRank τ k l P x) : x.2.2.val < 2:=by
  by_contra hx
  have hflip : globalGramFactorCircleClass τ k l next P (globalGramFlipFactor l x)=C:=by
    rw [globalGramFactorCircleClass,globalGramFlipFactor_circle]
    exact hc
  have hb:=hmax (globalGramFlipFactor l x) hflip
  have ht:=(generatedAnchoredWalkSystem τ k l P).discovery_edge_rank_lt _ he
  dsimp only [globalGramFactorRank] at hb
  rw [globalGramFlipFactor_row_of_source τ k l P x hx,
    globalGramFactor_row_source τ k l P x hx] at hb
  omega

 theorem free_circle_has_nonDiscovery_occurrence (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (P : RawPairing τ k l)
    (hports : ∀e : GlobalGramEdge l,
      globalGramCircleClass τ k l next P ⟨e.1,e.2,0⟩≠
        globalGramCircleClass τ k l next P ⟨e.1,e.2,1⟩)
    (C : Quotient (generatedCircleSetoid τ k l next P))
    (hC : C∉protectedGeneratedCircles τ k l next P) :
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
    obtain ⟨b,e,u,hu⟩:=unprotectedGeneratedCircle_free τ k l next P C hC
    refine ⟨globalGramCoordinateLeftFactor l ⟨b,e,u⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    rw [globalGramCoordinateLeftFactor_class]
    exact hu
  obtain ⟨x,hx,hmax⟩:=F.exists_max_image (globalGramFactorRank τ k l P) hF
  have hxc : globalGramFactorCircleClass τ k l next P x=C:=(Finset.mem_filter.mp hx).2
  have hmax' (z : GlobalGramFactor l) (hz : globalGramFactorCircleClass τ k l next P z=C) :
      globalGramFactorRank τ k l P z≤ globalGramFactorRank τ k l P x:=
    hmax z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
  have hxt:=maximal_discovery_gram_factor_is_target τ k l next P C x (hall x hxc) hxc hmax'
  let a:=globalGramFactorSlot τ k l x
  have hmc : Quotient.mk (generatedCircleSetoid τ k l next P) (factorCircle τ l (P.val a).1)=C:=
    (Quotient.sound (generatedCircleSetoid_mate τ k l next P a)).trans hxc
  obtain ⟨y,hy⟩:=exists_globalGramFactor_of_free_circle τ k l next P C hC (P.val a).1 hmc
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

/-! ## `interval_slots` -/

section

/-! # A literal arbitrary-length Gram interval in one mixed copy

A fixed copy and linear gap receive t new Gram edges. The exact original
factor/slot equivalences preserve every retained source factor and mark.
No local pairing, root-closure, or leading-count premise is used here.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} {t : ℕ}

namespace FreeInterval

def oldEdge {n : ℕ} (p : Fin (n+1)) (e : Fin n) : Fin (n+t) :=
  ⟨if e.val < p.val then e.val else e.val+t,by have he:=e.isLt;split_ifs <;> omega⟩

def newEdge {n : ℕ} (p : Fin (n+1)) (e : Fin t) : Fin (n+t) :=
  ⟨p.val+e.val,by have hp:=p.isLt;have he:=e.isLt;omega⟩

def edgeMap {n : ℕ} (p : Fin (n+1)) : Fin n ⊕ Fin t → Fin (n+t)
  | Sum.inl e => oldEdge (t:=t) p e
  | Sum.inr e => newEdge (t:=t) p e

theorem edgeMap_injective {n : ℕ} (p : Fin (n+1)) : Function.Injective (edgeMap (t:=t) p) := by
  intro x y h
  cases x with
  | inl e =>
    cases y with
    | inl f =>
      have hv:=congrArg Fin.val h
      change (if e.val < p.val then e.val else e.val+t) =
        (if f.val < p.val then f.val else f.val+t) at hv
      have he : e=f := by apply Fin.ext;split_ifs at hv <;> omega
      exact congrArg Sum.inl he
    | inr f =>
      have hv:=congrArg Fin.val h
      change (if e.val < p.val then e.val else e.val+t) = p.val+f.val at hv
      have hf:=f.isLt
      split_ifs at hv <;> omega
  | inr e =>
    cases y with
    | inl f =>
      have hv:=congrArg Fin.val h
      change p.val+e.val = (if f.val < p.val then f.val else f.val+t) at hv
      have he:=e.isLt
      split_ifs at hv <;> omega
    | inr f =>
      have hv:=congrArg Fin.val h
      change p.val+e.val = p.val+f.val at hv
      exact congrArg Sum.inr (Fin.ext (by omega))

noncomputable def edgeEquiv {n : ℕ} (p : Fin (n+1)) : Fin n ⊕ Fin t ≃ Fin (n+t) :=
  Equiv.ofBijective (edgeMap (t:=t) p) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨edgeMap_injective (t:=t) p,by simp⟩)

noncomputable def gramFactorEquiv {n : ℕ} (p : Fin (n+1)) :
    GramTraceFactor n ⊕ GramTraceFactor t ≃ GramTraceFactor (n+t) :=
  (Equiv.sumProdDistrib (Fin n) (Fin t) (Fin 4)).symm.trans
    (Equiv.prodCongr (edgeEquiv (t:=t) p) (Equiv.refl _))

noncomputable def localFactorEquiv (τ : FramedShape) {n : ℕ} (p : Fin (n+1)) :
    Factor τ n ⊕ GramTraceFactor t ≃ Factor τ (n+t) :=
  (Equiv.sumAssoc (VerticalRootPairWick.Factor τ) (GramTraceFactor n) (GramTraceFactor t)).trans
    (Equiv.sumCongr (Equiv.refl _) (gramFactorEquiv (t:=t) p))

theorem localFactorEquiv_source (τ : FramedShape) {n : ℕ} (p : Fin (n+1))
    (f : VerticalRootPairWick.Factor τ) :
    localFactorEquiv (t:=t) τ p (Sum.inl (Sum.inl f)) = Sum.inl f := rfl

theorem localFactorEquiv_old (τ : FramedShape) {n : ℕ} (p : Fin (n+1))
    (e : Fin n) (u : Fin 4) :
    localFactorEquiv (t:=t) τ p (Sum.inl (Sum.inr (e,u))) = Sum.inr (oldEdge (t:=t) p e,u) := rfl

theorem localFactorEquiv_new (τ : FramedShape) {n : ℕ} (p : Fin (n+1))
    (e : Fin t) (u : Fin 4) :
    localFactorEquiv (t:=t) τ p (Sum.inr (e,u)) = Sum.inr (newEdge (t:=t) p e,u) := rfl

theorem localFactorEquiv_degree (τ : FramedShape) (k : Fin 3) {n : ℕ} (p : Fin (n+1))
    (f : Factor τ n ⊕ GramTraceFactor t) :
    degree τ k (n+t) (localFactorEquiv (t:=t) τ p f) = Sum.elim (degree τ k n) (fun _ => 1) f := by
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

noncomputable def growLength (l : B → ℕ) (b : B) (t : ℕ) (c : B) : ℕ := if c=b then l b+t else l c

@[simp] theorem growLength_same (l : B → ℕ) (b : B) : growLength l b t b = l b+t := by simp [growLength]
@[simp] theorem growLength_other (l : B → ℕ) (b c : B) (hc : c ≠ b) :
    growLength l b t c = l c := by simp [growLength,hc]

private noncomputable def selectedFactorEquiv (τ : B → FramedShape) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) :
    Factor (τ b) (l b) ⊕ GramTraceFactor t ≃ Factor (τ b) (growLength l b t b) :=
  (localFactorEquiv (t:=t) (τ b) p).trans (Equiv.cast (by rw [growLength_same (t:=t)]))

private noncomputable def otherFactorEquiv (τ : B → FramedShape) (l : B → ℕ)
    (b : B) (c : {c : B // c ≠ b}) : Factor (τ c.val) (l c.val) ≃
      Factor (τ c.val) (growLength l b t c.val) :=
  Equiv.cast (by rw [growLength_other (t:=t) l b c.val c.property])

noncomputable def factorEquiv (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) : ProductFactor τ l ⊕ GramTraceFactor t ≃ ProductFactor τ (growLength l b t) :=
  sigmaSplice (fun c => Factor (τ c) (l c)) (fun c => Factor (τ c) (growLength l b t c)) b
    (GramTraceFactor t) (selectedFactorEquiv (t:=t) τ l b p) (otherFactorEquiv (t:=t) τ l b)

theorem factorEquiv_same (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (f : Factor (τ b) (l b)) :
    factorEquiv (t:=t) τ l b p (Sum.inl ⟨b,f⟩) = ⟨b,selectedFactorEquiv (t:=t) τ l b p (Sum.inl f)⟩ :=
  sigmaSplice_same (fun c => Factor (τ c) (l c)) (fun c => Factor (τ c) (growLength l b t c)) b
    (GramTraceFactor t) (selectedFactorEquiv (t:=t) τ l b p) (otherFactorEquiv (t:=t) τ l b) f

theorem factorEquiv_other (τ : B → FramedShape) (l : B → ℕ) (b c : B) (hc : c ≠ b)
    (p : Fin (l b+1)) (f : Factor (τ c) (l c)) :
    factorEquiv (t:=t) τ l b p (Sum.inl ⟨c,f⟩) = ⟨c,otherFactorEquiv (t:=t) τ l b ⟨c,hc⟩ f⟩ :=
  sigmaSplice_other (fun c => Factor (τ c) (l c)) (fun c => Factor (τ c) (growLength l b t c)) b c hc
    (GramTraceFactor t) (selectedFactorEquiv (t:=t) τ l b p) (otherFactorEquiv (t:=t) τ l b) f

theorem factorEquiv_new (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (f : GramTraceFactor t) :
    factorEquiv (t:=t) τ l b p (Sum.inr f) = ⟨b,selectedFactorEquiv (t:=t) τ l b p (Sum.inr f)⟩ :=
  sigmaSplice_new (fun c => Factor (τ c) (l c)) (fun c => Factor (τ c) (growLength l b t c)) b
    (GramTraceFactor t) (selectedFactorEquiv (t:=t) τ l b p) (otherFactorEquiv (t:=t) τ l b) f

private theorem factorCast_degree (τ : FramedShape) (k : Fin 3) {n r : ℕ}
    (h : n=r) (f : Factor τ n) :
    degree τ k r (cast (congrArg (Factor τ) h) f) = degree τ k n f := by
  cases h
  rfl

theorem factorEquiv_degree (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (f : ProductFactor τ l ⊕ GramTraceFactor t) :
    productDegree τ k (growLength l b t) (factorEquiv (t:=t) τ l b p f) =
      Sum.elim (productDegree τ k l) (fun _ => 1) f := by
  cases f with
  | inl f =>
    rcases f with ⟨c,f⟩
    by_cases hc : c=b
    · subst c
      rw [factorEquiv_same (t:=t)]
      change degree (τ b) (k b) (growLength l b t b)
        (cast _ (localFactorEquiv (t:=t) (τ b) p (Sum.inl f))) = degree (τ b) (k b) (l b) f
      exact (factorCast_degree (τ b) (k b) (growLength_same (t:=t) l b).symm _).trans
        (localFactorEquiv_degree (t:=t) (τ b) (k b) p (Sum.inl f))
    · rw [factorEquiv_other (t:=t) τ l b c hc]
      change degree (τ c) (k c) (growLength l b t c) (cast _ f) = degree (τ c) (k c) (l c) f
      exact factorCast_degree (τ c) (k c) (growLength_other (t:=t) l b c hc).symm f
  | inr f =>
    rw [factorEquiv_new (t:=t)]
    change degree (τ b) (k b) (growLength l b t b)
      (cast _ (localFactorEquiv (t:=t) (τ b) p (Sum.inr f))) = 1
    exact (factorCast_degree (τ b) (k b) (growLength_same (t:=t) l b).symm _).trans
      (localFactorEquiv_degree (t:=t) (τ b) (k b) p (Sum.inr f))

noncomputable def slotEquiv (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) :
    GlobalSlots (productDegree τ k l) ⊕ GramWickSlot t ≃
      GlobalSlots (productDegree τ k (growLength l b t)) :=
  (Equiv.sumSigmaDistrib (fun f : ProductFactor τ l ⊕ GramTraceFactor t =>
    Fin (Sum.elim (productDegree τ k l) (fun _ => 1) f))).symm.trans
      (Equiv.sigmaCongr (factorEquiv (t:=t) τ l b p)
        (fun f => finCongr (factorEquiv_degree (t:=t) τ k l b p f).symm))

theorem slotEquiv_old_factor (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (z : GlobalSlots (productDegree τ k l)) :
    (slotEquiv (t:=t) τ k l b p (Sum.inl z)).1 = factorEquiv (t:=t) τ l b p (Sum.inl z.1) := rfl

theorem slotEquiv_new_factor (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (z : GramWickSlot t) :
    (slotEquiv (t:=t) τ k l b p (Sum.inr z)).1 = factorEquiv (t:=t) τ l b p (Sum.inr z.1) := rfl

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_chronology` -/

section

/-! # Literal chronology of an arbitrary inserted Gram interval

Retained numeric factors are inherited exactly once the actual local
endpoint samples agree. This auxiliary transport separates the literal
linear layout from the later proved leading root connection.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} {t : ℕ}
namespace FreeInterval

noncomputable def retainedEdge (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (c : B) (e : Fin (l c)) : Fin (growLength l b t c) :=
  ⟨if c=b ∧ p.val≤ e.val then e.val+t else e.val,by
    by_cases hc:c=b
    · subst c
      rw [growLength_same]
      have h:=e.isLt
      split_ifs <;> omega
    · rw [growLength_other l b c hc]
      simp only [hc,false_and,ite_false]
      exact e.isLt⟩

noncomputable def retainedPosition (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (c : B) (a : Fin (l c+1)) : Fin (growLength l b t c+1) :=
  ⟨if c=b ∧ p.val< a.val then a.val+t else a.val,by
    by_cases hc:c=b
    · subst c
      rw [growLength_same]
      have h:=a.isLt
      split_ifs <;> omega
    · rw [growLength_other l b c hc]
      simp only [hc,false_and,ite_false]
      exact a.isLt⟩

noncomputable def intervalPosition (l : B → ℕ) (b : B) (p : Fin (l b+1)) (a : Fin (t+1)) :
    Fin (growLength l b t b+1) :=
  ⟨p.val+a.val,by rw [growLength_same];have hp:=p.isLt;have ht:=a.isLt;omega⟩

 theorem retainedPosition_zero (l : B → ℕ) (b : B) (p : Fin (l b+1)) (c : B) :
    retainedPosition (t:=t) l b p c 0=0 := by
  apply Fin.ext
  change (if c=b ∧ p.val<0 then 0+t else 0)=0
  simp only [Nat.not_lt_zero,and_false,ite_false]

 theorem retainedPosition_succ (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (c : B) (e : Fin (l c)) :
    retainedPosition (t:=t) l b p c e.succ=(retainedEdge (t:=t) l b p c e).succ := by
  apply Fin.ext
  change (if c=b ∧ p.val< e.val+1 then e.val+1+t else e.val+1)=
    (if c=b ∧ p.val≤ e.val then e.val+t else e.val)+1
  by_cases hc:c=b <;> simp only [hc,true_and,false_and,ite_false]
  split_ifs <;> omega

section Numeric
variable {m : ℕ} (l : B → ℕ) (b : B) (p : Fin (l b+1))
  (A : ∀ c, Fin (growLength l b t c+1) → Fin m)
  (hjoin : A b (intervalPosition (t:=t) l b p 0)=A b (intervalPosition (t:=t) l b p (Fin.last t)))

include hjoin

 theorem retainedPosition_left_label (c : B) (e : Fin (l c)) :
    A c (retainedPosition (t:=t) l b p c e.castSucc)=A c (retainedEdge (t:=t) l b p c e).castSucc := by
  by_cases hc:c=b
  · subst c
    by_cases he:e.val=p.val
    · have h0 : retainedPosition (t:=t) l b p b e.castSucc=intervalPosition (t:=t) l b p 0 := by
        apply Fin.ext
        change (if b=b ∧ p.val< e.val then e.val+t else e.val)=p.val+0
        simp only [he,lt_self_iff_false,and_false,ite_false,Nat.add_zero]
      have h2 : (retainedEdge (t:=t) l b p b e).castSucc=intervalPosition (t:=t) l b p (Fin.last t) := by
        apply Fin.ext
        change (if b=b ∧ p.val≤ e.val then e.val+t else e.val)=p.val+t
        simp only [he,le_refl,and_self,ite_true]
      rw [h0,h2]
      exact hjoin
    · apply congrArg (A b)
      apply Fin.ext
      change (if b=b ∧ p.val< e.val then e.val+t else e.val)=
        (if b=b ∧ p.val≤ e.val then e.val+t else e.val)
      simp only [true_and]
      split_ifs <;> omega
  · apply congrArg (A c)
    apply Fin.ext
    simp only [retainedPosition,retainedEdge,hc,false_and,ite_false,Fin.val_castSucc]

 theorem retainedPosition_last_label (c : B) :
    A c (retainedPosition (t:=t) l b p c (Fin.last (l c)))=A c (Fin.last (growLength l b t c)) := by
  by_cases hc:c=b
  · subst c
    by_cases hp:p.val=l b
    · have h0 : retainedPosition (t:=t) l b p b (Fin.last (l b))=intervalPosition (t:=t) l b p 0 := by
        apply Fin.ext
        change (if b=b ∧ p.val< l b then l b+t else l b)=p.val+0
        simp only [hp,lt_self_iff_false,and_false,ite_false,Nat.add_zero]
      have h2 : (Fin.last (growLength l b t b))=intervalPosition (t:=t) l b p (Fin.last t) := by
        apply Fin.ext
        change growLength l b t b=p.val+t
        rw [growLength_same,hp]
      rw [h0,h2]
      exact hjoin
    · apply congrArg (A b)
      apply Fin.ext
      change (if b=b ∧ p.val< l b then l b+t else l b)=growLength l b t b
      rw [growLength_same]
      have hp':=p.isLt
      simp only [true_and]
      split_ifs <;> omega
  · apply congrArg (A c)
    apply Fin.ext
    change (if c=b ∧ p.val< l c then l c+t else l c)=growLength l b t c
    simp only [hc,false_and,ite_false,growLength_other l b c hc]
end Numeric

noncomputable def retainedWalkRows {m : ℕ} (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (A : ∀ c, Fin (growLength l b t c+1) → Fin m) (c : B) (a : Fin (l c+1)) : Fin m :=
  A c (retainedPosition (t:=t) l b p c a)

noncomputable def retainedGramCircles {d : ℕ} (l : B → ℕ) (b : B) (p : Fin (l b+1))
    (D : ∀ c, Fin (growLength l b t c) → Fin d × Fin d) (c : B) (e : Fin (l c)) : Fin d × Fin d :=
  D c (retainedEdge (t:=t) l b p c e)

private theorem numericFactorCast_source (τ : FramedShape) {n r : ℕ} (h : n=r)
    (f : VerticalRootPairWick.Factor τ) :
    cast (congrArg (Factor τ) h) (Sum.inl f)=Sum.inl f := by cases h;rfl

private theorem numericFactorCast_gram (τ : FramedShape) {n r : ℕ} (h : n=r)
    (e : Fin n) (u : Fin 4) :
    cast (congrArg (Factor τ) h) (Sum.inr (e,u))=Sum.inr (Fin.cast h e,u) := by cases h;rfl

 theorem factorEquiv_source_literal (τ : B → FramedShape) (l : B → ℕ) (b c : B)
    (p : Fin (l b+1)) (f : VerticalRootPairWick.Factor (τ c)) :
    factorEquiv (t:=t) τ l b p (Sum.inl ⟨c,Sum.inl f⟩)=⟨c,Sum.inl f⟩ := by
  by_cases hc:c=b
  · subst c
    rw [factorEquiv_same]
    change (⟨b,cast (congrArg (Factor (τ b)) (growLength_same (t:=t) l b).symm) (localFactorEquiv (t:=t) (τ b) p (Sum.inl (Sum.inl f)))⟩ : ProductFactor τ (growLength l b t))=_
    rw [localFactorEquiv_source]
    exact congrArg (fun f : Factor (τ b) (growLength l b t b) => (⟨b,f⟩ : ProductFactor τ (growLength l b t)))
      (numericFactorCast_source (τ b) (growLength_same (t:=t) l b).symm f)
  · rw [factorEquiv_other τ l b c hc]
    change (⟨c,cast (congrArg (Factor (τ c)) (growLength_other (t:=t) l b c hc).symm) (Sum.inl f)⟩ : ProductFactor τ (growLength l b t))=_
    exact congrArg (fun f : Factor (τ c) (growLength l b t c) => (⟨c,f⟩ : ProductFactor τ (growLength l b t)))
      (numericFactorCast_source (τ c) (growLength_other (t:=t) l b c hc).symm f)

 theorem factorEquiv_old_literal (τ : B → FramedShape) (l : B → ℕ) (b c : B)
    (p : Fin (l b+1)) (e : Fin (l c)) (u : Fin 4) :
    factorEquiv (t:=t) τ l b p (Sum.inl ⟨c,Sum.inr (e,u)⟩)=⟨c,Sum.inr (retainedEdge (t:=t) l b p c e,u)⟩ := by
  by_cases hc:c=b
  · subst c
    rw [factorEquiv_same]
    change (⟨b,cast (congrArg (Factor (τ b)) (growLength_same (t:=t) l b).symm) (localFactorEquiv (t:=t) (τ b) p (Sum.inl (Sum.inr (e,u))))⟩ : ProductFactor τ (growLength l b t))=_
    rw [localFactorEquiv_old,numericFactorCast_gram (τ b) (growLength_same (t:=t) l b).symm]
    apply congrArg (fun e : Fin (growLength l b t b) => (⟨b,Sum.inr (e,u)⟩ : ProductFactor τ (growLength l b t)))
    apply Fin.ext
    change (if e.val< p.val then e.val else e.val+t)=(if b=b ∧ p.val≤ e.val then e.val+t else e.val)
    simp only [true_and]
    split_ifs <;> omega
  · rw [factorEquiv_other τ l b c hc]
    change (⟨c,cast (congrArg (Factor (τ c)) (growLength_other (t:=t) l b c hc).symm) (Sum.inr (e,u))⟩ : ProductFactor τ (growLength l b t))=_
    rw [numericFactorCast_gram (τ c) (growLength_other (t:=t) l b c hc).symm]
    apply congrArg (fun e : Fin (growLength l b t c) => (⟨c,Sum.inr (e,u)⟩ : ProductFactor τ (growLength l b t)))
    apply Fin.ext
    change e.val=(if c=b ∧ p.val≤ e.val then e.val+t else e.val)
    simp only [hc,false_and,ite_false]

 theorem factorEquiv_old_coordinate {d m : ℕ} (τ : B → FramedShape) (l : B → ℕ)
    (b : B) (p : Fin (l b+1))
    (S : ∀ c, Fin ((τ c).squares+1) ↪ Fin m) (C : ∀ c, Fin ((τ c).interior+4) ↪ Fin d)
    (A : ∀ c, Fin (growLength l b t c+1) → Fin m) (D : ∀ c, Fin (growLength l b t c) → Fin d × Fin d)
    (i j : B → Fin d) (hjoin : A b (intervalPosition (t:=t) l b p 0)=A b (intervalPosition (t:=t) l b p (Fin.last t)))
    (f : ProductFactor τ l) :
    productCoordinate τ (growLength l b t) S C (walkOutput (growLength l b t) A) i j
      (fun c => pathLabels (A c) (D c)) (factorEquiv (t:=t) τ l b p (Sum.inl f))=
    productCoordinate τ l S C (walkOutput l (retainedWalkRows (t:=t) l b p A)) i j
      (fun c => pathLabels (retainedWalkRows (t:=t) l b p A c) (retainedGramCircles (t:=t) l b p D c)) f := by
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
    have hl:=retainedPosition_left_label (t:=t) l b p A hjoin c e
    have hr:=congrArg (A c) (retainedPosition_succ (t:=t) l b p c e)
    fin_cases u <;> simp [productCoordinate,coordinate,gramTraceCoordinate,pathLabels,
      retainedWalkRows,retainedGramCircles,hl,hr]

noncomputable def upperEdge (l : B → ℕ) (b : B) (p : Fin (l b+1)) (e : Fin t) :
    Fin (growLength l b t b) := Fin.cast (growLength_same (t:=t) l b).symm (newEdge (t:=t) p e)

@[simp] theorem upperEdge_val (l : B → ℕ) (b : B) (p : Fin (l b+1)) (e : Fin t) :
    (upperEdge (t:=t) l b p e).val = p.val+e.val := rfl

private theorem factorCast_gram (τ : FramedShape) {n r : ℕ} (h : n=r)
    (e : Fin n) (u : Fin 4) :
    cast (congrArg (Factor τ) h) (Sum.inr (e,u)) = Sum.inr (Fin.cast h e,u) := by
  cases h
  rfl

theorem factorEquiv_new_literal (τ : B → FramedShape) (l : B → ℕ) (b : B)
    (p : Fin (l b+1)) (e : Fin t) (u : Fin 4) :
    factorEquiv (t:=t) τ l b p (Sum.inr (e,u)) = ⟨b,Sum.inr (upperEdge (t:=t) l b p e,u)⟩ := by
  rw [factorEquiv_new]
  change (⟨b,cast _ (localFactorEquiv (t:=t) (τ b) p (Sum.inr (e,u)))⟩ : ProductFactor τ (growLength l b t)) = _
  rw [localFactorEquiv_new]
  exact congrArg (fun f : Factor (τ b) (growLength l b t b) =>
    (⟨b,f⟩ : ProductFactor τ (growLength l b t)))
      (factorCast_gram (τ b) (growLength_same (t:=t) l b).symm (newEdge (t:=t) p e) u)

theorem slotEquiv_new_ordinal (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (z : GramWickSlot t) :
    (slotEquiv (t:=t) τ k l b p (Sum.inr z)).2.val = z.2.val := rfl

theorem intervalSlot_ext {τ : B → FramedShape} {k : B → Fin 3} {l : B → ℕ}
    (x y : GlobalSlots (productDegree τ k l)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨x,r⟩
  rcases y with ⟨y,s⟩
  change x=y at hf
  subst y
  have he : r=s := Fin.ext hv
  subst s
  rfl

theorem slotEquiv_new_outgoing (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (e : Fin t) (u : Fin 2) :
    slotEquiv (t:=t) τ k l b p (Sum.inr (gramOutgoingSlot e u)) =
      freeOutgoingSlot τ k (growLength l b t) b (upperEdge (t:=t) l b p e) u := by
  apply intervalSlot_ext
  · rw [slotEquiv_new_factor]
    fin_cases u <;> exact factorEquiv_new_literal (t:=t) τ l b p e _
  · rw [slotEquiv_new_ordinal]
    rfl

theorem slotEquiv_new_incoming (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ)
    (b : B) (p : Fin (l b+1)) (e : Fin t) (u : Fin 2) :
    slotEquiv (t:=t) τ k l b p (Sum.inr (gramIncomingSlot e u)) =
      gramEdgeRightSlot τ k (growLength l b t) b (upperEdge (t:=t) l b p e) u := by
  apply intervalSlot_ext
  · rw [slotEquiv_new_factor]
    fin_cases u <;> exact factorEquiv_new_literal (t:=t) τ l b p e _
  · rw [slotEquiv_new_ordinal]
    rfl

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
