import graph.offdiag.schur.tracefree_sector_sum
import graph.offdiag.schur.root.circle
import graph.offdiag.schur.row.constraint_network
import graph.offdiag.schur.mixed.singleton_h2_receiver
import graph.offdiag.schur.mixed.row_join_euler
import graph.two.slot_row_mate_recovery

/-!
# Copy slot fibers

This module collects the following parts, each in its own section:

- `output_row_survival`: Actual output sample survival for the diagonal Schur response
- `generated_row_budget`: The actual weighted row budget for diagonal source responses
- `copy_slot_fibers`: Literal original-copy slot fibers and their true angular restrictions. The scalar output correction is counted at its original factor degree: active copies have 4N slots, inactive copies have 4N−2 slo
-/

/-! ## `output_row_survival` -/

section

/-! # Actual output sample survival for the diagonal Schur response

The two slots of one original H₂ root cannot both be absorbed by its own
row: that row has only two other original H₁ colors with distinct numerical
coordinates. No unequal tested diagonal coordinates are assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type*} {d m : ℕ}

/-- At least one actual H₂ mate crosses the output physical row. This is
proved from original slots even when every free numerical label repeats. -/
theorem output_root_has_cross_row_mate
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing τ l S C A D x)
    (hD : ∀b e,(D b e).1≠(D b e).2) (b : I) (hb : (x b).1=0) :
    ∃u : Fin (VerticalDiagonalMixedRootWick.rootDegree (x b).1),
      factorRow τ l (W.val.val (rootCircleSlot τ l (fun b=>(x b).1) b u)).1≠.inr ⟨b,0⟩:=by
  let u0 : Fin (VerticalDiagonalMixedRootWick.rootDegree (x b).1):=⟨0,by
    simp only [VerticalDiagonalMixedRootWick.rootDegree,hb,ite_true];omega⟩
  let u1 : Fin (VerticalDiagonalMixedRootWick.rootDegree (x b).1):=⟨1,by
    simp only [VerticalDiagonalMixedRootWick.rootDegree,hb,ite_true];omega⟩
  let z0:=rootCircleSlot τ l (fun b=>(x b).1) b u0
  let z1:=rootCircleSlot τ l (fun b=>(x b).1) b u1
  by_cases h0 : factorRow τ l (W.val.val z0).1=.inr ⟨b,0⟩
  · by_cases h1 : factorRow τ l (W.val.val z1).1=.inr ⟨b,0⟩
    · exfalso
      have hc0 : (W.val.val z0).1≠.inr b:=W.val.property.2 z0
      have hc1 : (W.val.val z1).1≠.inr b:=W.val.property.2 z1
      obtain ⟨u,hu⟩:=outputNeighborFactor_covers τ l b (W.val.val z0).1 h0 hc0
      obtain ⟨v,hv⟩:=outputNeighborFactor_covers τ l b (W.val.val z1).1 h1 hc1
      have he : (VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
          (fun b=>A b 0) x (outputNeighborFactor τ l b u)).2=
        (VerticalDiagonalMixedRootWick.coordinate (schurSourceProductCoordinate τ l S C A D)
          (fun b=>A b 0) x (outputNeighborFactor τ l b v)).2:=by
        rw [hu,hv]
        exact (congrArg Prod.snd (W.property z0)).trans
          (congrArg Prod.snd (W.property z1)).symm
      have huv:=outputNeighborFactor_coordinate_injective τ l S C A D x hD b he
      subst v
      have hf : (W.val.val z0).1=(W.val.val z1).1:=hu.symm.trans hv
      have hd0 : sectorDegree τ l (fun b=>(x b).1) (W.val.val z0).1=1:=by
        rw [←hu,outputNeighborFactor_degree]
      have hd1 : sectorDegree τ l (fun b=>(x b).1) (W.val.val z1).1=1:=by
        rw [←hv,outputNeighborFactor_degree]
      have hs0:= (W.val.val z0).2.isLt
      have hs1:= (W.val.val z1).2.isLt
      change (W.val.val z0).2.val< sectorDegree τ l (fun b=>(x b).1) (W.val.val z0).1 at hs0
      change (W.val.val z1).2.val< sectorDegree τ l (fun b=>(x b).1) (W.val.val z1).1 at hs1
      rw [hd0] at hs0
      rw [hd1] at hs1
      have hm : W.val.val z0=W.val.val z1:=rowEndpointSlot_ext _ _ hf (by omega)
      have hz : z0=z1:=(W.val.val).injective hm
      have hh:=congrArg (fun z : GlobalSlots (sectorDegree τ l (fun b=>(x b).1))=>z.2.val) hz
      change (0 : ℕ)=1 at hh
      omega
    · exact ⟨u1,h1⟩
  · exact ⟨u0,h0⟩

/-- Output A0 is a genuinely constrained sample position in the weighted
row ledger; all later free walk positions remain unrestricted. -/
theorem output_row_has_other_sample
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing τ l S C A D x)
    (hD : ∀b e,(D b e).1≠(D b e).2) (b : I) (hb : (x b).1=0) :
    ∃r : Row τ l,rowLabel τ l S A r=A b 0 ∧ r≠.inr ⟨b,0⟩:=by
  obtain ⟨u,hu⟩:=output_root_has_cross_row_mate τ l S C A D x W hD b hb
  refine ⟨factorRow τ l (W.val.val (rootCircleSlot τ l (fun b=>(x b).1) b u)).1,?_,hu⟩
  exact (congrArg Prod.fst (labels_factor τ l S C A D x _)).trans
    (congrArg Prod.fst (W.property (rootCircleSlot τ l (fun b=>(x b).1) b u)))

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `generated_row_budget` -/

section

/-! # The actual weighted row budget for diagonal source responses

Original source rows and the H₂ output position require second physical
occurrences. Every later walk position is genuinely free and receives
weight two. This statement concerns the true generated matching quotient.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type*} [Fintype I] {d m : ℕ}

noncomputable local instance schurRowBudgetQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

private theorem constrained_class_card_budget {α β J : Type*} [Fintype α] [Fintype β] [Fintype J]
    (f : α→β) (hf : Function.Surjective f) (r : J→α) (hr : Function.Injective r)
    (hother : ∀j,∃a,a≠r j ∧ f a=f (r j)) :
    2*Fintype.card β+Fintype.card J≤2*Fintype.card α:=by
  classical
  have hlocal (b : β) :
      2+Fintype.card {j : J // f (r j)=b}≤2*Fintype.card {a : α // f a=b}:=by
    have hi : Fintype.card {j : J // f (r j)=b}≤ Fintype.card {a : α // f a=b}:=
      Fintype.card_le_of_injective
        (fun j : {j : J // f (r j)=b}=>(⟨r j.val,j.property⟩ : {a : α // f a=b})) (by
          intro i j h
          exact Subtype.ext (hr (congrArg Subtype.val h)))
    by_cases h0 : Fintype.card {j : J // f (r j)=b}=0
    · obtain ⟨a,ha⟩:=hf b
      have hn : 0< Fintype.card {a : α // f a=b}:=Fintype.card_pos_iff.mpr ⟨⟨a,ha⟩⟩
      omega
    · obtain ⟨j,hj⟩:=Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h0)
      obtain ⟨a,hne,ha⟩:=hother j
      have hn : 1< Fintype.card {a : α // f a=b}:=Fintype.one_lt_card_iff.mpr
        ⟨⟨a,ha.trans hj⟩,⟨r j,hj⟩,fun h=>hne (congrArg Subtype.val h)⟩
      omega
  have hα : (∑b : β,Fintype.card {a : α // f a=b})=Fintype.card α:=by
    simpa only [Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  have hJ : (∑b : β,Fintype.card {j : J // f (r j)=b})=Fintype.card J:=by
    simpa only [Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv (fun j=>f (r j)))
  have hh:=Finset.sum_le_sum (fun b (_ : b∈(Finset.univ : Finset β))=>hlocal b)
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Nat.cast_id,←Finset.mul_sum,hα,hJ,Nat.mul_comm] using hh

def constrainedPhysicalRow (τ : I→ FramedShape) (l : I→ℕ) : VerticalRootPairGramWick.SourceRows τ ⊕ I→ Row τ l:=
  Sum.elim Sum.inl (fun b=>.inr ⟨b,0⟩)

omit [Fintype I] in
private theorem constrainedPhysicalRow_injective (τ : I→ FramedShape) (l : I→ℕ) :
    Function.Injective (constrainedPhysicalRow τ l):=by
  intro c e h
  cases c with
  | inl c=>cases e with
    | inl e=>exact congrArg Sum.inl (Sum.inl.inj h)
    | inr e=>cases h
  | inr c=>cases e with
    | inl e=>cases h
    | inr e=>exact congrArg Sum.inr (congrArg Sigma.fst (Sum.inr.inj h))

/-- The true generated sample classes obey the constrained/free ledger.
In particular no free-walk injectivity or mixed-deficit claim is supplied. -/
theorem generated_row_class_budget
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d)
    (W : SchurSourceProductPairing τ l S C A D x)
    (hrows : ∀b (q : Fin (τ b).squares),0<∑c : Fin ((τ b).interior+2),(τ b).edge q c)
    (hD : ∀b e,(D b e).1≠(D b e).2) (hx : ∀b,(x b).1=0) :
    2*Nat.card (Quotient (rowSetoid τ l (fun b=>(x b).1) W.val))≤
      (∑b : I,(τ b).squares)+Nat.card I+2*(∑b : I,l b):=by
  have hh:=constrained_class_card_budget (Quotient.mk (rowSetoid τ l (fun b=>(x b).1) W.val))
    (fun Q=>Quotient.exists_rep Q) (constrainedPhysicalRow τ l) (constrainedPhysicalRow_injective τ l) (by
      intro c
      cases c with
      | inl c=>
        rcases c with ⟨b,q⟩
        have hp : 0< Fintype.card (VerticalRootPairGramWick.SourceRowSlots (τ b) q):=by
          simpa only [VerticalRootPairGramWick.SourceRowSlots,Fintype.card_sigma,Fintype.card_fin] using hrows b q
        obtain ⟨u⟩:=Fintype.card_pos_iff.mp hp
        exact ⟨factorRow τ l (W.val.val (sourceSlot τ l x b q u)).1,
          source_slot_mate_row_ne τ l S C A D x W b q u,
            Quotient.sound (rowSetoid_mate τ l (fun b=>(x b).1) W.val _)⟩
      | inr b=>
        obtain ⟨u,hu⟩:=output_root_has_cross_row_mate τ l S C A D x W hD b (hx b)
        exact ⟨factorRow τ l (W.val.val (rootCircleSlot τ l (fun b=>(x b).1) b u)).1,
          hu,Quotient.sound (rowSetoid_mate τ l (fun b=>(x b).1) W.val _)⟩)
  simp only [Row,VerticalRootPairGramWick.SourceRows,VerticalRootPairGramWick.WalkRows,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
      Nat.card_eq_fintype_card] at hh ⊢
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `copy_slot_fibers` -/

section

/-! Literal original-copy slot fibers and their true angular restrictions.
The scalar output correction is counted at its original factor degree:
active copies have 4N slots, inactive copies have 4N−2 slots. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type} [Fintype I]

abbrev LiteralCopySlots (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I):=
  {z : GlobalSlots (sectorDegree τ l s) //factorCopy τ l z.1=b}

noncomputable def copyFactorEquiv (τ : I→ FramedShape) (l : I→ℕ) (b : I) :
    (SchurSourceFactor (τ b) (l b) ⊕ Unit)≃{f : Factor τ l //factorCopy τ l f=b}:=
  Equiv.ofBijective (Sum.elim (fun f=>⟨Sum.inl ⟨b,f⟩,rfl⟩) (fun _=>⟨Sum.inr b,rfl⟩)) (by
    constructor
    · intro u v h
      cases u with
      | inl u=>cases v with
        | inl v=>
          have hv : (⟨b,u⟩ : SchurSourceProductFactor τ l)=⟨b,v⟩:=Sum.inl.inj (congrArg Subtype.val h)
          exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj_iff.mp hv).2)
        | inr v=>cases congrArg Subtype.val h
      | inr u=>cases v with
        | inl v=>cases congrArg Subtype.val h
        | inr v=>rfl
    · intro f
      rcases f with ⟨f,hf⟩
      cases f with
      | inl f=>
        rcases f with ⟨a,f⟩
        change a=b at hf
        subst a
        exact ⟨Sum.inl f,rfl⟩
      | inr a=>
        change a=b at hf
        subst a
        exact ⟨Sum.inr (),rfl⟩)

 theorem literalCopySlots_card (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I) :
    Nat.card (LiteralCopySlots τ l s b)=4*(τ b).squares+2+4*l b+
      VerticalDiagonalMixedRootWick.rootDegree (s b):=by
  have hc:=Nat.card_congr (Equiv.subtypeSigmaEquiv
    (fun f : Factor τ l=>Fin (sectorDegree τ l s f)) (fun f=>factorCopy τ l f=b))
  rw [Nat.card_sigma] at hc
  simp only [Nat.card_fin] at hc
  have hs:=Equiv.sum_comp (copyFactorEquiv τ l b)
    (fun f : {f : Factor τ l //factorCopy τ l f=b}=>sectorDegree τ l s f.val)
  have hsum : (∑f : {f : Factor τ l //factorCopy τ l f=b},sectorDegree τ l s f.val)=
      (∑f : SchurSourceFactor (τ b) (l b),schurSourceDegree (τ b) (l b) f)+
        VerticalDiagonalMixedRootWick.rootDegree (s b):=by
    rw [←hs,Fintype.sum_sum_type]
    change (∑f : SchurSourceFactor (τ b) (l b),schurSourceDegree (τ b) (l b) f)+
      (∑_u : Unit,VerticalDiagonalMixedRootWick.rootDegree (s b))=_
    simp only [Fintype.sum_unique]
  have hrows (q : Fin (τ b).squares) : ∑c : Fin ((τ b).interior+2),(τ b).edge q c=4:=
    degreeFourRows_of_horizontalShape (hshape b) q q.isLt
  rw [hsum,schurSourceDegree_sum (τ b) hrows (l b)] at hc
  exact hc

 theorem literalCopySlots_card_add_inactive (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I) :
    Nat.card (LiteralCopySlots τ l s b)+(if s b=0 then 0 else 2)=4*((τ b).squares+l b+1):=by
  rw [literalCopySlots_card τ l s hshape b]
  by_cases hb : s b=0 <;> simp only [VerticalDiagonalMixedRootWick.rootDegree,hb,ite_true,ite_false] <;> omega

def originalSlotCopyClass (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (z : GlobalSlots (sectorDegree τ l s)) : Quotient (originalCopySetoid τ l s P):=
  Quotient.mk _ (factorCopy τ l z.1)

 omit [Fintype I] in
 theorem originalSlotCopyClass_mate (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (z : GlobalSlots (sectorDegree τ l s)) :
    originalSlotCopyClass τ l s P (P.val z)=originalSlotCopyClass τ l s P z:=
  Quotient.sound (originalCopySetoid_mate τ l s P z)

 omit [Fintype I] in
 theorem originalSlotCopyClass_angular (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (z : GlobalSlots (sectorDegree τ l s)) :
    originalSlotCopyClass τ l s P ((mixedAngularMatching τ l s hshape).val z)=
      originalSlotCopyClass τ l s P z:=by
  apply congrArg (Quotient.mk (originalCopySetoid τ l s P))
  exact (rowCopy_factorRow τ l _).symm.trans
    ((congrArg (rowCopy τ l) (mixedAngularMatching_row τ l s hshape z)).trans (rowCopy_factorRow τ l z.1))

abbrev OriginalComponentSlots (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (C : Quotient (originalCopySetoid τ l s P)):=
  {z : GlobalSlots (sectorDegree τ l s) //originalSlotCopyClass τ l s P z=C}

noncomputable def originalComponentP (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (C : Quotient (originalCopySetoid τ l s P)):=
  closedFiberMatching (rawSlotMatching τ l s P) (originalSlotCopyClass τ l s P)
    (originalSlotCopyClass_mate τ l s P) C

noncomputable def originalComponentT (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)
    (C : Quotient (originalCopySetoid τ l s P)):=
  closedFiberMatching (mixedAngularMatching τ l s hshape) (originalSlotCopyClass τ l s P)
    (originalSlotCopyClass_angular τ l s hshape P) C

noncomputable def originalSingletonSlotEquiv (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (b : I) (hcard : Nat.card (OriginalCopyFiber τ l s P b)=1) :
    OriginalComponentSlots τ l s P (Quotient.mk (originalCopySetoid τ l s P) b)≃LiteralCopySlots τ l s b:=
  Equiv.subtypeEquivRight (fun z=>by
    constructor
    · intro hz
      have hsub : Subsingleton (OriginalCopyFiber τ l s P b):=(Nat.card_eq_one_iff_unique.mp hcard).1
      exact congrArg Subtype.val (hsub.allEq
        (⟨factorCopy τ l z.1,hz⟩ : OriginalCopyFiber τ l s P b) ⟨b,rfl⟩)
    · intro hz
      exact congrArg (Quotient.mk (originalCopySetoid τ l s P)) hz)

 theorem originalSingletonSlots_card_add_inactive (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) (b : I)
    (hcard : Nat.card (OriginalCopyFiber τ l s P b)=1) :
    Nat.card (OriginalComponentSlots τ l s P (Quotient.mk (originalCopySetoid τ l s P) b))+
      (if s b=0 then 0 else 2)=4*((τ b).squares+l b+1):=by
  rw [Nat.card_congr (originalSingletonSlotEquiv τ l s P b hcard)]
  exact literalCopySlots_card_add_inactive τ l s hshape b

 theorem originalComponent_no_common {d m : ℕ} (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d) (W : SchurSourceProductPairing τ l S C A D x)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hD : ∀b e,(D b e).1≠(D b e).2)
    (K : Quotient (originalCopySetoid τ l (fun b=>(x b).1) W.val))
    (z : OriginalComponentSlots τ l (fun b=>(x b).1) W.val K) :
    (originalComponentP τ l (fun b=>(x b).1) W.val K).val z≠
      (originalComponentT τ l (fun b=>(x b).1) hshape W.val K).val z:=by
  intro he
  exact mixedAngular_no_common_mate τ l S C A D x W hshape hD z.val (congrArg Subtype.val he)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
