import graph.offdiag.schur.generated_circle_commutation
import graph.offdiag.schur.surviving
import graph.offdiag.schur.source.boundary_angular_pair
import graph.vertical.initial.source.row_pruning

/-!
# Copy connectivity

This module collects the following parts, each in its own section:

- `physical_circle_matching`: Actual physical-circle matching with inactive scalar outputs
- `copy_connectivity`: Original mixed-sector copies are genuinely row/circle connected
-/

/-! ## `physical_circle_matching` -/

section

/-! # Actual physical-circle matching with inactive scalar outputs

Every OCCUPIED physical circle has two literal original slots, for every
actual Hermite-sector vector. The absent physical fibers are exactly the
inactive output circles, retained as real empty generated classes. Thus
the full generated-circle count is PQ components plus the true number of
inactive outputs; no surjectivity or normalization premise is supplied.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
open VerticalRootPairGramWick (normalFiberPartner normalFiberPartner_spec normalFiberPartner_involutive)
variable {I : Type*} [Fintype I]

section Actual
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
  (hshape : ∀b,ProperHorizontalShape (τ b))

include hshape in
 omit [Fintype I] in
 theorem physicalCircleFiber_card_two_mixed_at_slot
    (z : GlobalSlots (sectorDegree τ l s)) :
    Nat.card {w : GlobalSlots (sectorDegree τ l s) //
      factorCircle τ l w.1=factorCircle τ l z.1}=2:=by
  cases hc : factorCircle τ l z.1 with
  | inl c=>exact sourcePhysicalCircleFiber_card τ l s c.1 c.2 (hshape c.1)
  | inr c=>cases c with
    | inl c=>exact gramCircleSlots_card τ l s c.1 c.2.1 c.2.2
    | inr b=>
      have hf:=factor_eq_root_of_circle τ l z.1 b hc
      have hp : 0< VerticalDiagonalMixedRootWick.rootDegree (s b):=
        (Nat.zero_lt_of_lt z.2.isLt).trans_eq (congrArg (sectorDegree τ l s) hf)
      have hb : s b=0:=by
        by_contra hn
        simp only [VerticalDiagonalMixedRootWick.rootDegree,ite_eq_right hn] at hp
        omega
      simpa only [VerticalDiagonalMixedRootWick.rootDegree,hb,ite_true] using
        rootCircleSlots_card τ l s b

noncomputable def mixedPhysicalCircleMate :
    GlobalSlots (sectorDegree τ l s)→ GlobalSlots (sectorDegree τ l s):=
  normalFiberPartner (fun z : GlobalSlots (sectorDegree τ l s)=>factorCircle τ l z.1)

include hshape in
 theorem mixedPhysicalCircleMate_spec (z : GlobalSlots (sectorDegree τ l s)) :
    factorCircle τ l (mixedPhysicalCircleMate τ l s z).1=factorCircle τ l z.1 ∧
      mixedPhysicalCircleMate τ l s z≠z ∧
      ∀w : GlobalSlots (sectorDegree τ l s),factorCircle τ l w.1=factorCircle τ l z.1→
        w=z ∨ w=mixedPhysicalCircleMate τ l s z:=
  normalFiberPartner_spec _ z (physicalCircleFiber_card_two_mixed_at_slot τ l s hshape z)

 theorem mixedPhysicalCircleMate_involutive :
    Function.Involutive (mixedPhysicalCircleMate τ l s):=normalFiberPartner_involutive _

include hshape in
noncomputable def mixedPhysicalCircleMatching :
    Wick.Pairing (id : GlobalSlots (sectorDegree τ l s)→_):=
  ⟨(mixedPhysicalCircleMate_involutive τ l s).toPerm _,
    ⟨mixedPhysicalCircleMate_involutive τ l s,fun z=>(mixedPhysicalCircleMate_spec τ l s hshape z).2.1⟩⟩

 theorem mixedPhysicalCircleMatching_setoid_eq :
    matchingSetoid (mixedPhysicalCircleMatching τ l s hshape)=
      Setoid.ker (fun z : GlobalSlots (sectorDegree τ l s)=>factorCircle τ l z.1):=by
  apply Setoid.ext
  intro x y
  have h:=mixedPhysicalCircleMate_spec τ l s hshape y
  constructor
  · rintro (rfl|he)
    · rfl
    · exact (congrArg (fun z : GlobalSlots (sectorDegree τ l s)=>factorCircle τ l z.1) he).trans h.1
  · exact h.2.2 x

omit [Fintype I] in
abbrev EmptyPhysicalCircle:=
  {c : Circle τ l //c∉Set.range (fun z : GlobalSlots (sectorDegree τ l s)=>factorCircle τ l z.1)}

 omit [Fintype I] in
 theorem inactiveOutputCircle_not_mem_range (b : I) (hb : s b≠0) :
    (Sum.inr (Sum.inr b) : Circle τ l)∉
      Set.range (fun z : GlobalSlots (sectorDegree τ l s)=>factorCircle τ l z.1):=by
  rintro ⟨z,hz⟩
  have hf:=factor_eq_root_of_circle τ l z.1 b hz
  have hp : 0< sectorDegree τ l s z.1:=Nat.zero_lt_of_lt z.2.isLt
  have he : sectorDegree τ l s z.1=0:=by
    rw [hf]
    exact ite_eq_right hb
  exact (Nat.lt_irrefl 0) (hp.trans_eq he)

include hshape in
 omit [Fintype I] in
 theorem emptyPhysicalCircle_classification (c : Circle τ l)
    (hc : c∉Set.range (fun z : GlobalSlots (sectorDegree τ l s)=>factorCircle τ l z.1)) :
    ∃b : I,s b≠0 ∧ c=Sum.inr (Sum.inr b):=by
  cases c with
  | inl c=>
    have hcard:=sourcePhysicalCircleFiber_card τ l s c.1 c.2 (hshape c.1)
    have hn : Nonempty {z : GlobalSlots (sectorDegree τ l s) //
        factorCircle τ l z.1=Sum.inl c}:=
      (Nat.card_pos_iff.mp (by rw [hcard];omega)).1
    obtain ⟨z⟩:=hn
    exact False.elim (hc ⟨z.val,z.property⟩)
  | inr c=>cases c with
    | inl c=>
      have hcard:=gramCircleSlots_card τ l s c.1 c.2.1 c.2.2
      have hn : Nonempty {z : GlobalSlots (sectorDegree τ l s) //
          factorCircle τ l z.1=Sum.inr (Sum.inl c)}:=
        (Nat.card_pos_iff.mp (by rw [hcard];omega)).1
      obtain ⟨z⟩:=hn
      exact False.elim (hc ⟨z.val,z.property⟩)
    | inr b=>
      refine ⟨b,?_,rfl⟩
      intro hb
      let u : Fin (VerticalDiagonalMixedRootWick.rootDegree (s b)):=
        ⟨0,by simp only [VerticalDiagonalMixedRootWick.rootDegree,hb,ite_true];omega⟩
      exact hc ⟨rootCircleSlot τ l s b u,rfl⟩

include hshape in
noncomputable def inactiveOutputEmptyCircleEquiv :
    {b : I //s b≠0} ≃ EmptyPhysicalCircle τ l s:=
  Equiv.ofBijective (fun b=>⟨Sum.inr (Sum.inr b.val),
    inactiveOutputCircle_not_mem_range τ l s b.val b.property⟩) (by
    constructor
    · intro b c he
      have hb : b.val=c.val:=Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val he))
      exact Subtype.ext hb
    · intro c
      obtain ⟨b,hb,hc⟩:=emptyPhysicalCircle_classification τ l s hshape c.val c.property
      exact ⟨⟨b,hb⟩,Subtype.ext hc.symm⟩)

 theorem mixedPhysicalCircle_matching_join_card (P : RawPairing τ l s) :
    Nat.card (Quotient (circleSetoid τ l s P))=
      Nat.card (Quotient (matchingSetoid (rawSlotMatching τ l s P) ⊔
        matchingSetoid (mixedPhysicalCircleMatching τ l s hshape)))+
          Nat.card {b : I //s b≠0}:=by
  let f : GlobalSlots (sectorDegree τ l s)→ Circle τ l:=fun z=>factorCircle τ l z.1
  have hf (x y : GlobalSlots (sectorDegree τ l s)) :
      f x=f y ↔ (matchingSetoid (mixedPhysicalCircleMatching τ l s hshape)).r x y:=by
    have he:=congrArg (fun r : Setoid (GlobalSlots (sectorDegree τ l s))=>r.r x y)
      (mixedPhysicalCircleMatching_setoid_eq τ l s hshape)
    exact Iff.of_eq he.symm
  have h:=imageQuotient_card (rawSlotMatching τ l s P)
    (mixedPhysicalCircleMatching τ l s hshape) f hf
  have hempty : Nat.card (EmptyPhysicalCircle τ l s)=Nat.card {b : I //s b≠0}:=
    (Nat.card_congr (inactiveOutputEmptyCircleEquiv τ l s hshape)).symm
  change Nat.card (Quotient (imageSetoid (rawSlotMatching τ l s P)
    (fun z : GlobalSlots (sectorDegree τ l s)=>factorCircle τ l z.1)))=
      Nat.card (Quotient (matchingSetoid (rawSlotMatching τ l s P) ⊔
        matchingSetoid (mixedPhysicalCircleMatching τ l s hshape)))+
          Nat.card (EmptyPhysicalCircle τ l s) at h
  rw [rawSlotMatching_imageSetoid,hempty] at h
  exact h

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `copy_connectivity` -/

section

/-! # Original mixed-sector copies are genuinely row/circle connected

Every literal source and walk slot reaches its own source-boundary H₁
anchor through physical row and circle joins. This anchor is always
present, including an inactive scalar output. Actual original Wick edges
then give a surjection from the genuine copy quotient to the full
row/circle component quotient. Empty output circles do not enter this
occupied-slot relation.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport InitialRootedWick MatchingEdges
variable {I : Type*} [Fintype I]

section Literal
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)

omit [Fintype I] in
def copyBoundaryAnchor (b : I) : GlobalSlots (sectorDegree τ l s):=
  ⟨Sum.inl ⟨b,Sum.inl (Sum.inr 0)⟩,⟨0,by change 0<1;omega⟩⟩

 omit [Fintype I] in
 theorem copyBoundaryAnchor_row (b : I) :
    factorRow τ l (copyBoundaryAnchor τ l s b).1=Sum.inr ⟨b,Fin.last (l b)⟩:=rfl

 omit [Fintype I] in
 theorem copyBoundaryAnchor_circle (b : I) :
    factorCircle τ l (copyBoundaryAnchor τ l s b).1=Sum.inl ⟨b,0⟩:=rfl

omit [Fintype I] in
noncomputable def mixedWalkRowAnchor (b : I) :
    Fin (l b+1)→ GlobalSlots (sectorDegree τ l s):=
  Fin.cases ⟨outputNeighborFactor τ l b 0,⟨0,by rw [outputNeighborFactor_degree];omega⟩⟩
    (fun e=>freeRowSlot τ l s b e 0)

 omit [Fintype I] in
 theorem mixedWalkRowAnchor_row (b : I) (q : Fin (l b+1)) :
    factorRow τ l (mixedWalkRowAnchor τ l s b q).1=Sum.inr ⟨b,q⟩:=by
  induction q using Fin.cases with
  | zero=>exact outputNeighborFactor_row τ l b 0
  | succ e=>exact freeRowSlot_row τ l s b e 0

end Literal

section Connected
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
  (hshape : ∀b,ProperHorizontalShape (τ b))
  (K : Setoid (GlobalSlots (sectorDegree τ l s)))
  (hR : Setoid.ker (fun z : GlobalSlots (sectorDegree τ l s)=>factorRow τ l z.1)≤ K)
  (hC : Setoid.ker (fun z : GlobalSlots (sectorDegree τ l s)=>factorCircle τ l z.1)≤ K)

include hshape in
omit [Fintype I] in
private theorem mixedSourceCircle_has_slot (b : I) (c : Fin ((τ b).interior+2)) :
    ∃z : GlobalSlots (sectorDegree τ l s),factorCircle τ l z.1=Sum.inl ⟨b,c⟩:=by
  obtain ⟨x,_,_,_⟩:=(Nat.card_eq_two_iff).mp
    (sourcePhysicalCircleFiber_card τ l s b c (hshape b))
  exact ⟨x.val,x.property⟩

noncomputable def mixedSourceCircleSlot (b : I) (c : Fin ((τ b).interior+2)) :
    GlobalSlots (sectorDegree τ l s):=
  Classical.choose (mixedSourceCircle_has_slot τ l s hshape b c)

 omit [Fintype I] in
 theorem mixedSourceCircleSlot_circle (b : I) (c : Fin ((τ b).interior+2)) :
    factorCircle τ l (mixedSourceCircleSlot τ l s hshape b c).1=Sum.inl ⟨b,c⟩:=
  Classical.choose_spec (mixedSourceCircle_has_slot τ l s hshape b c)

noncomputable def mixedSourceCircleClass (b : I) (c : Fin ((τ b).interior+2)) : Quotient K:=
  Quotient.mk K (mixedSourceCircleSlot τ l s hshape b c)

include hR hC in
 theorem mixedSourceCircleClass_slot (b : I) (c : Fin ((τ b).interior+2))
    (z : GlobalSlots (sectorDegree τ l s)) (hz : factorCircle τ l z.1=Sum.inl ⟨b,c⟩) :
    mixedSourceCircleClass τ l s hshape K b c=Quotient.mk K z:=
  Quotient.sound (hC ((mixedSourceCircleSlot_circle τ l s hshape b c).trans hz.symm))

noncomputable def mixedSourceVertexClass (b : I) : (τ b).toShape.Vertex→ Quotient K
  | .inl q=>Quotient.mk K (sourceRawSlot τ l s b q
      (sourceParentSlotsEquiv (hshape b) q 0).val)
  | .inr c=>mixedSourceCircleClass τ l s hshape K b c

include hR hC in
 theorem mixedSourceVertexClass_incident (b : I) (q : Fin (τ b).squares)
    (c : Fin ((τ b).interior+2)) (hc : 0<(τ b).edge q c) :
    mixedSourceVertexClass τ l s hshape K b (Sum.inl q)=
      mixedSourceVertexClass τ l s hshape K b (Sum.inr c):=by
  let z:=sourceRawSlot τ l s b q ⟨c,⟨0,hc⟩⟩
  exact (Quotient.sound (hR (show factorRow τ l
    (sourceRawSlot τ l s b q (sourceParentSlotsEquiv (hshape b) q 0).val).1=
      factorRow τ l z.1 from rfl))).trans
        (mixedSourceCircleClass_slot τ l s hshape K hR hC b c z rfl).symm

include hR hC in
 theorem mixedSourceVertexClass_adjacent (b : I) (x y : (τ b).toShape.Vertex)
    (hxy : (τ b).toShape.Adjacent x y) :
    mixedSourceVertexClass τ l s hshape K b x=mixedSourceVertexClass τ l s hshape K b y:=by
  cases x with
  | inl q=>cases y with
    | inl r=>exact hxy.elim
    | inr c=>exact mixedSourceVertexClass_incident τ l s hshape K hR hC b q c (Nat.pos_of_ne_zero hxy)
  | inr c=>cases y with
    | inr d=>exact hxy.elim
    | inl q=>exact (mixedSourceVertexClass_incident τ l s hshape K hR hC b q c (Nat.pos_of_ne_zero hxy)).symm

include hR hC in
 theorem mixedSourceVertexClass_constant (b : I) (x y : (τ b).toShape.Vertex) :
    mixedSourceVertexClass τ l s hshape K b x=mixedSourceVertexClass τ l s hshape K b y:=by
  have hr (z : (τ b).toShape.Vertex)
      (hz : Relation.ReflTransGen (τ b).toShape.Adjacent (Sum.inr (τ b).toShape.left) z) :
      mixedSourceVertexClass τ l s hshape K b (Sum.inr (τ b).toShape.left)=
        mixedSourceVertexClass τ l s hshape K b z:=by
    induction hz with
    | refl=>rfl
    | tail _ h ih=>exact ih.trans (mixedSourceVertexClass_adjacent τ l s hshape K hR hC b _ _ h)
  exact (hr x (horizontal_source_connected (hshape b) x)).symm.trans
    (hr y (horizontal_source_connected (hshape b) y))

include hshape hR hC in
 theorem mixedWalkRowAnchor_class_eq_zero (b : I) (q : Fin (l b+1)) :
    Quotient.mk K (mixedWalkRowAnchor τ l s b q)=
      Quotient.mk K (mixedWalkRowAnchor τ l s b 0):=by
  refine Fin.induction ?_ (fun e ih=>?_) q
  · rfl
  · have hgl : factorRow τ l (gramCircleSlot τ l s b e 0 0).1=Sum.inr ⟨b,e.castSucc⟩:=by
      simp only [gramCircleSlot_row,ite_true]
    have hgr : factorRow τ l (gramCircleSlot τ l s b e 0 1).1=Sum.inr ⟨b,e.succ⟩:=by
      simp only [gramCircleSlot_row,one_ne_zero,ite_false]
    calc
      _=Quotient.mk K (gramCircleSlot τ l s b e 0 1):=
        Quotient.sound (hR ((mixedWalkRowAnchor_row τ l s b e.succ).trans hgr.symm))
      _=Quotient.mk K (gramCircleSlot τ l s b e 0 0):=
        Quotient.sound (hC ((gramCircleSlot_circle τ l s b e 0 1).trans
          (gramCircleSlot_circle τ l s b e 0 0).symm))
      _=Quotient.mk K (mixedWalkRowAnchor τ l s b e.castSucc):=
        Quotient.sound (hR (hgl.trans (mixedWalkRowAnchor_row τ l s b e.castSucc).symm))
      _=Quotient.mk K (mixedWalkRowAnchor τ l s b 0):=ih

include hshape hR hC in
 theorem mixedOriginalSlot_class_eq_anchor (z : GlobalSlots (sectorDegree τ l s)) :
    Quotient.mk K z=Quotient.mk K (copyBoundaryAnchor τ l s (factorCopy τ l z.1)):=by
  cases hr : factorRow τ l z.1 with
  | inl r=>
    rcases r with ⟨b,q⟩
    have hb : factorCopy τ l z.1=b:=
      (rowCopy_factorRow τ l z.1).symm.trans (congrArg (rowCopy τ l) hr)
    rw [hb]
    calc
      _=mixedSourceVertexClass τ l s hshape K b (Sum.inl q):=Quotient.sound (hR hr)
      _=mixedSourceVertexClass τ l s hshape K b (Sum.inr (0 : Fin ((τ b).interior+2))):=
        mixedSourceVertexClass_constant τ l s hshape K hR hC b _ _
      _=Quotient.mk K (copyBoundaryAnchor τ l s b):=
        mixedSourceCircleClass_slot τ l s hshape K hR hC b 0 (copyBoundaryAnchor τ l s b) rfl
  | inr r=>
    rcases r with ⟨b,q⟩
    have hb : factorCopy τ l z.1=b:=
      (rowCopy_factorRow τ l z.1).symm.trans (congrArg (rowCopy τ l) hr)
    rw [hb]
    calc
      _=Quotient.mk K (mixedWalkRowAnchor τ l s b q):=
        Quotient.sound (hR (hr.trans (mixedWalkRowAnchor_row τ l s b q).symm))
      _=Quotient.mk K (mixedWalkRowAnchor τ l s b 0):=
        mixedWalkRowAnchor_class_eq_zero τ l s hshape K hR hC b q
      _=Quotient.mk K (mixedWalkRowAnchor τ l s b (Fin.last (l b))):=
        (mixedWalkRowAnchor_class_eq_zero τ l s hshape K hR hC b _).symm
      _=Quotient.mk K (copyBoundaryAnchor τ l s b):=
        Quotient.sound (hR ((mixedWalkRowAnchor_row τ l s b _).trans
          (copyBoundaryAnchor_row τ l s b).symm))

end Connected

section Quotient
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
  (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s)

noncomputable def mixedRowCircleSetoid : Setoid (GlobalSlots (sectorDegree τ l s)):=
  (matchingSetoid (rawSlotMatching τ l s P) ⊔ matchingSetoid (mixedPhysicalCircleMatching τ l s hshape)) ⊔
    Setoid.ker (fun z : GlobalSlots (sectorDegree τ l s)=>factorRow τ l z.1)

 theorem mixedRowCircle_ker_row_le :
    Setoid.ker (fun z : GlobalSlots (sectorDegree τ l s)=>factorRow τ l z.1) ≤
      mixedRowCircleSetoid τ l s hshape P:=le_sup_right

 theorem mixedRowCircle_ker_circle_le :
    Setoid.ker (fun z : GlobalSlots (sectorDegree τ l s)=>factorCircle τ l z.1) ≤
      mixedRowCircleSetoid τ l s hshape P:=by
  rw [←mixedPhysicalCircleMatching_setoid_eq τ l s hshape]
  exact le_trans le_sup_right le_sup_left

 theorem originalCopySetoid_le_anchor_kernel : originalCopySetoid τ l s P ≤
    Setoid.ker (fun b=>Quotient.mk (mixedRowCircleSetoid τ l s hshape P) (copyBoundaryAnchor τ l s b)):=by
  let K:=mixedRowCircleSetoid τ l s hshape P
  have hR:=mixedRowCircle_ker_row_le τ l s hshape P
  have hC:=mixedRowCircle_ker_circle_le τ l s hshape P
  have hP : matchingSetoid (rawSlotMatching τ l s P)≤ K:=le_trans le_sup_left le_sup_left
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>
    exact (mixedOriginalSlot_class_eq_anchor τ l s hshape K hR hC (P.val z)).symm.trans
      ((Quotient.sound (hP (Or.inr rfl))).trans
        (mixedOriginalSlot_class_eq_anchor τ l s hshape K hR hC z))

noncomputable def mixedCopyComponentMap : Quotient (originalCopySetoid τ l s P)→
    Quotient (mixedRowCircleSetoid τ l s hshape P):=
  Quotient.lift (fun b=>Quotient.mk _ (copyBoundaryAnchor τ l s b))
    (fun _ _ h=>originalCopySetoid_le_anchor_kernel τ l s hshape P h)

 theorem mixedCopyComponentMap_surjective : Function.Surjective (mixedCopyComponentMap τ l s hshape P):=by
  intro C
  induction C using Quotient.inductionOn with
  | _ z=>
    refine ⟨Quotient.mk (originalCopySetoid τ l s P) (factorCopy τ l z.1),?_⟩
    exact (mixedOriginalSlot_class_eq_anchor τ l s hshape _
      (mixedRowCircle_ker_row_le τ l s hshape P)
      (mixedRowCircle_ker_circle_le τ l s hshape P) z).symm

 theorem mixedRowCircle_components_le_originalCopyClasses :
    Nat.card (Quotient (mixedRowCircleSetoid τ l s hshape P)) ≤
      Nat.card (Quotient (originalCopySetoid τ l s P)):=
  Nat.card_le_card_of_surjective _ (mixedCopyComponentMap_surjective τ l s hshape P)

end Quotient

abbrev OriginalCopyFiber (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (b : I):=
  {c : I //Quotient.mk (originalCopySetoid τ l s P) c=Quotient.mk (originalCopySetoid τ l s P) b}

 omit [Fintype I] in
 theorem originalSingletonCopy_mate_closed (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (b : I) (hcard : Nat.card (OriginalCopyFiber τ l s P b)=1)
    (z : GlobalSlots (sectorDegree τ l s)) (hz : factorCopy τ l z.1=b) :
    factorCopy τ l (P.val z).1=b:=by
  have hsub : Subsingleton (OriginalCopyFiber τ l s P b):=(Nat.card_eq_one_iff_unique.mp hcard).1
  have hm : Quotient.mk (originalCopySetoid τ l s P) (factorCopy τ l (P.val z).1)=
      Quotient.mk (originalCopySetoid τ l s P) b:=
    (Quotient.sound (originalCopySetoid_mate τ l s P z)).trans
      (congrArg (Quotient.mk (originalCopySetoid τ l s P)) hz)
  exact congrArg Subtype.val (hsub.allEq
    (⟨factorCopy τ l (P.val z).1,hm⟩ : OriginalCopyFiber τ l s P b) ⟨b,rfl⟩)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
