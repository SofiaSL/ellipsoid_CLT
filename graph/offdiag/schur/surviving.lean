import graph.offdiag.schur.cut_h2_circle_budget
import graph.offdiag.schur.source.wick_regroup
import graph.offdiag.schur.gram.neighbor_transport

/-!
# Surviving

This module collects the following parts, each in its own section:

- `root_components`: The true signed source sum discards every one-root component
- `copy_components`: Surviving original copy components consume at least two roots
- `copy_exit`: Every surviving literal source copy has an actual exiting Wick edge
-/

/-! ## `root_components` -/

section

/-! # The true signed source sum discards every one-root component

The restriction is made on the actual raw matching after its COMPLETE
numerical label sum. Surviving computed root components each contain at
least two original roots, so their number is at mostK/2. No dimension-gap
inequality or absolute partial Wick sum is assumed.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open GramRankOne
variable {I : Type*} [Fintype I]

noncomputable local instance schurSurvivalQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _
noncomputable local instance schurSurvivalRawFintype
    (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) : Fintype (RawPairing τ l s):=Fintype.ofFinite _

def HasSingleRootConstraintComponent (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : Prop:=
  ∃(K : Quotient (coordinateConstraintSetoid τ l s P))(b0 : I),
    ∀b,rootConstraintClass τ l s P b=K ↔b=b0

noncomputable def rootConstraintComponents (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : Finset (Quotient (coordinateConstraintSetoid τ l s P)):=
  Finset.univ.image (rootConstraintClass τ l s P)

noncomputable def rootConstraintFiber (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (K : Quotient (coordinateConstraintSetoid τ l s P)) : Finset I:=
  Finset.univ.filter (fun b=>rootConstraintClass τ l s P b=K)

theorem rootConstraintFiber_card_ne_one (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (hP : ¬HasSingleRootConstraintComponent τ l s P)
    (K : Quotient (coordinateConstraintSetoid τ l s P)) : (rootConstraintFiber τ l s P K).card≠1:=by
  intro h
  obtain ⟨b0,hb0⟩:=Finset.card_eq_one.mp h
  apply hP
  refine ⟨K,b0,?_⟩
  intro b
  have hm : b∈rootConstraintFiber τ l s P K ↔b=b0:=by rw [hb0];simp only [Finset.mem_singleton]
  simpa only [rootConstraintFiber,Finset.mem_filter,Finset.mem_univ,true_and] using hm

theorem rootConstraintComponents_card_le_half (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (hP : ¬HasSingleRootConstraintComponent τ l s P) :
    2*(rootConstraintComponents τ l s P).card≤ Fintype.card I:=by
  have hm : ((Finset.univ : Finset I) : Set I).MapsTo (rootConstraintClass τ l s P)
      (rootConstraintComponents τ l s P):=by
    intro b _
    exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩
  have hs:=Finset.card_eq_sum_card_fiberwise (f:=rootConstraintClass τ l s P)
    (s:=(Finset.univ : Finset I)) (t:=rootConstraintComponents τ l s P) hm
  have hsum : (∑K∈rootConstraintComponents τ l s P,(rootConstraintFiber τ l s P K).card)=Fintype.card I:=by
    simpa only [rootConstraintFiber,Finset.card_univ] using hs.symm
  calc
    _=∑_K∈rootConstraintComponents τ l s P,2:=by simp only [Finset.sum_const,smul_eq_mul];omega
    _≤∑K∈rootConstraintComponents τ l s P,(rootConstraintFiber τ l s P K).card:=by
      apply Finset.sum_le_sum
      intro K hK
      obtain ⟨b,hb,hbk⟩:=Finset.mem_image.mp hK
      have hp : 0<(rootConstraintFiber τ l s P K).card:=
        Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbk⟩⟩
      have hn:=rootConstraintFiber_card_ne_one τ l s P hP K
      omega
    _=_:=hsum

theorem no_single_root_component_of_sameRaw_sum_ne_zero {d m : ℕ}
    (hd : d≠0) (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (a : Fin d)
    (hn : (∑X : SameRawLabels τ l s P d m,∏b : I,traceFreeDiagonalWeight a (X.rootCircle b))≠0) :
    ¬HasSingleRootConstraintComponent τ l s P:=by
  rintro ⟨K,b0,hSingle⟩
  exact hn (sameRaw_root_label_sum_eq_zero_of_single_root_component hd τ l s P K b0 hSingle a)

noncomputable def survivingRootRawPairings (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) :
    Finset (RawPairing τ l s):=
  Finset.univ.filter (fun P=>¬HasSingleRootConstraintComponent τ l s P)

/-- One-root fibers are eliminated before applying any absolute bound. -/
theorem sameRaw_root_sum_eq_surviving {d m : ℕ} (hd : d≠0)
    (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (a : Fin d) :
    (∑P : RawPairing τ l s,∑X : SameRawLabels τ l s P d m,
      ∏b : I,traceFreeDiagonalWeight a (X.rootCircle b))=
    ∑P∈survivingRootRawPairings τ l s,∑X : SameRawLabels τ l s P d m,
      ∏b : I,traceFreeDiagonalWeight a (X.rootCircle b):=by
  rw [survivingRootRawPairings,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro P _
  by_cases hP : HasSingleRootConstraintComponent τ l s P
  · obtain ⟨K,b0,hSingle⟩:=hP
    have hz:=sameRaw_root_label_sum_eq_zero_of_single_root_component (m:=m) hd τ l s P K b0 hSingle a
    simp only [hz,ite_self]
  · simp only [hP,not_false_eq_true,ite_true]

/-- The actual projected source-Wick sum has this exact restricted raw
index set; source embeddings and all numerical collisions are retained. -/
theorem numericalWord_projected_sum_eq_surviving {d m : ℕ} (hd : d≠0)
    (τ : I→ FramedShape) (l : I→ℕ) (a : Fin d) :
    (∑X : NumericalWord τ l (fun _=>0) d m,
      schurSourceProjectedCoefficient (fun _ : I=>some a) (fun b=>(0,X.rootCircle b)))=
    ∑P∈survivingRootRawPairings τ l (fun _=>0),∑X : SameRawLabels τ l (fun _=>0) P d m,
      ∏b : I,traceFreeDiagonalWeight a (X.rootCircle b):=by
  rw [numericalWord_signed_sum_eq_sameRaw]
  simpa only [schurSourceProjectedCoefficient,schurSourceProjectedRootWeight,ite_true] using
    sameRaw_root_sum_eq_surviving (m:=m) hd τ l (fun _=>0) a

/-- This is an actual global signed label bound with no singleton-root
patterns, rather than a pointwise dimension-gap assumption. -/
theorem abs_numericalWord_projected_sum_le_surviving_class_powers {d m : ℕ} (hd : d≠0)
    (τ : I→ FramedShape) (l : I→ℕ) (a : Fin d) :
    |∑X : NumericalWord τ l (fun _=>0) d m,
      schurSourceProjectedCoefficient (fun _ : I=>some a) (fun b=>(0,X.rootCircle b))|≤
    ∑P∈survivingRootRawPairings τ l (fun _=>0),
      (m : ℝ)^(Nat.card (Quotient (rowSetoid τ l (fun _=>0) P)))*
        (d : ℝ)^(Nat.card (ExternalCircleClass τ l (fun _=>0) P)):=by
  rw [numericalWord_projected_sum_eq_surviving hd]
  calc
    _≤∑P∈survivingRootRawPairings τ l (fun _=>0),
        |∑X : SameRawLabels τ l (fun _=>0) P d m,∏b : I,traceFreeDiagonalWeight a (X.rootCircle b)|:=
      Finset.abs_sum_le_sum_abs _ _
    _≤_:=by
      apply Finset.sum_le_sum
      intro P _
      simpa only [schurSourceProjectedCoefficient,schurSourceProjectedRootWeight,ite_true] using
        (abs_sameRaw_projectedCoefficient_sum_le_class_powers (τ:=τ) (l:=l) (s:=fun _=>0) (P:=P) hd a)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `copy_components` -/

section

/-! # Surviving original copy components consume at least two roots

The copy relation is generated by genuine original Wick edges. Actual
coordinate-constraint components map to that quotient, since their source
and Gram generators stay in one literal copy. Root components surject
onto every copy class. Thus the signed surviving index set has at most
K/2 original copy components, without a supplied dimension-gap inequality.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite
variable {I : Type*} [Fintype I]

noncomputable local instance schurCopyQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

inductive OriginalCopyStep (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : I→ I→ Prop
  | mate (z : GlobalSlots (sectorDegree τ l s)) : OriginalCopyStep τ l s P
      (factorCopy τ l (P.val z).1) (factorCopy τ l z.1)

def originalCopySetoid (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : Setoid I:=Relation.EqvGen.setoid (OriginalCopyStep τ l s P)

omit [Fintype I] in
theorem originalCopySetoid_mate (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (z : GlobalSlots (sectorDegree τ l s)) :
    (originalCopySetoid τ l s P).r (factorCopy τ l (P.val z).1) (factorCopy τ l z.1):=
  Relation.EqvGen.rel _ _ (OriginalCopyStep.mate z)

omit [Fintype I] in
theorem circleSetoid_le_originalCopy_ker (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : circleSetoid τ l s P≤
      Setoid.ker (fun c=>Quotient.mk (originalCopySetoid τ l s P) (circleCopy τ l c)):=by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate z=>
    change Quotient.mk _ (circleCopy τ l (factorCircle τ l (P.val z).1))=
      Quotient.mk _ (circleCopy τ l (factorCircle τ l z.1))
    rw [circleCopy_factorCircle,circleCopy_factorCircle]
    exact Quotient.sound (originalCopySetoid_mate τ l s P z)

def generatedCircleCopyClass (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : Quotient (circleSetoid τ l s P)→ Quotient (originalCopySetoid τ l s P):=
  Quotient.lift (fun c=>Quotient.mk _ (circleCopy τ l c))
    (fun _ _ h=>circleSetoid_le_originalCopy_ker τ l s P h)

omit [Fintype I] in
theorem coordinateConstraintSetoid_le_originalCopy_ker (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : coordinateConstraintSetoid τ l s P≤ Setoid.ker (generatedCircleCopyClass τ l s P):=by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | source b c c'=>rfl
  | gram b e=>rfl

def coordinateComponentCopyClass (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) :
    Quotient (coordinateConstraintSetoid τ l s P)→ Quotient (originalCopySetoid τ l s P):=
  Quotient.lift (generatedCircleCopyClass τ l s P)
    (fun _ _ h=>coordinateConstraintSetoid_le_originalCopy_ker τ l s P h)

omit [Fintype I] in
@[simp] theorem coordinateComponentCopyClass_root (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (b : I) :
    coordinateComponentCopyClass τ l s P (rootConstraintClass τ l s P b)=
      Quotient.mk (originalCopySetoid τ l s P) b:=rfl

/-- Every copy class has an actual original projected root, not an extra
unlabeled component supplied by a decoding hypothesis. -/
theorem rootComponentCopyClass_surjective (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : Function.Surjective
      (fun K : rootConstraintComponents τ l s P=>coordinateComponentCopyClass τ l s P K.val):=by
  intro C
  obtain ⟨b,rfl⟩:=Quotient.exists_rep C
  exact ⟨⟨rootConstraintClass τ l s P b,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩⟩,rfl⟩

theorem originalCopyClasses_card_le_rootComponents (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) :
    Nat.card (Quotient (originalCopySetoid τ l s P))≤(rootConstraintComponents τ l s P).card:=by
  calc
    _≤ Nat.card (rootConstraintComponents τ l s P):=
      Nat.card_le_card_of_surjective _ (rootComponentCopyClass_surjective τ l s P)
    _=_:=by rw [Nat.card_eq_fintype_card,Fintype.card_coe]

theorem originalCopyClasses_card_le_half_of_surviving (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (hP : ¬HasSingleRootConstraintComponent τ l s P) :
    2*Nat.card (Quotient (originalCopySetoid τ l s P))≤ Fintype.card I:=
  (Nat.mul_le_mul_left 2 (originalCopyClasses_card_le_rootComponents τ l s P)).trans
    (rootConstraintComponents_card_le_half τ l s P hP)

/-- A nonzero complete SAME-P signed label fiber has this genuine copy
component bound; no desired moment or source-count theorem is assumed. -/
theorem originalCopyClasses_card_le_half_of_signed_mass_ne_zero {d m : ℕ}
    (hd : d≠0) (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (a : Fin d)
    (hn : (∑X : SameRawLabels τ l s P d m,∏b : I,GramRankOne.traceFreeDiagonalWeight a (X.rootCircle b))≠0) :
    2*Nat.card (Quotient (originalCopySetoid τ l s P))≤ Fintype.card I:=
  originalCopyClasses_card_le_half_of_surviving τ l s P
    (no_single_root_component_of_sameRaw_sum_ne_zero hd τ l s P a hn)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `copy_exit` -/

section

/-! # Every surviving literal source copy has an actual exiting Wick edge

The witness is an original slot, not an extra address supplied to a count.
A copy invariant under all actual mates gives an invariant coordinate cut;
its projected-root constraint component would contain only its own root
and hence have zero complete signed numerical-label fiber.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite GramRankOne
variable {I : Type*} [Fintype I]

noncomputable local instance schurCopyExitQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

omit [Fintype I] in
/-- A literal copy cut closed under the actual involutive original mates
is invariant under the entire generated copy relation. -/
theorem originalCopySetoid_preserves_closed_copy
    (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s) (b : I)
    (hclosed : ∀z : GlobalSlots (sectorDegree τ l s),
      factorCopy τ l z.1=b→ factorCopy τ l (P.val z).1=b) :
    originalCopySetoid τ l s P≤ Setoid.ker (fun i : I=>i=b):=by
  apply Setoid.eqvGen_le
  intro i j h
  cases h with
  | mate z=>
    apply propext
    constructor
    · intro hz
      have hr:=hclosed (P.val z) hz
      rw [P.property.1] at hr
      exact hr
    · exact hclosed z

/-- Every actual root in a surviving component has another ORIGINAL copy's
root in the same computed constraint component. -/
theorem surviving_root_has_other_root
    (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (hP : ¬HasSingleRootConstraintComponent τ l s P) (b : I) :
    ∃b' : I,b'≠b ∧rootConstraintClass τ l s P b'=rootConstraintClass τ l s P b:=by
  let K:=rootConstraintClass τ l s P b
  have hb : b∈rootConstraintFiber τ l s P K:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hn:=rootConstraintFiber_card_ne_one τ l s P hP K
  have hp:=Finset.card_pos.mpr ⟨b,hb⟩
  have hh : 1<(rootConstraintFiber τ l s P K).card:=by omega
  obtain ⟨b',hb',hne⟩:=Finset.exists_mem_ne hh b
  exact ⟨b',hne,(Finset.mem_filter.mp hb').2⟩

/-- A true nonzero signed source family cannot keep any literal copy
isolated under all original Wick mates. No source-deficit estimate is a
premise of this concrete exiting-edge witness. -/
theorem surviving_copy_has_cross_copy_mate
    (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (hP : ¬HasSingleRootConstraintComponent τ l s P) (b : I) :
    ∃z : GlobalSlots (sectorDegree τ l s),
      factorCopy τ l z.1=b ∧factorCopy τ l (P.val z).1≠b:=by
  by_contra hn
  have hclosed : ∀z : GlobalSlots (sectorDegree τ l s),
      factorCopy τ l z.1=b→ factorCopy τ l (P.val z).1=b:=by
    intro z hz
    by_contra hm
    exact hn ⟨z,hz,hm⟩
  obtain ⟨b',hne,hr⟩:=surviving_root_has_other_root τ l s P hP b
  have hc:=congrArg (coordinateComponentCopyClass τ l s P) hr
  rw [coordinateComponentCopyClass_root,coordinateComponentCopyClass_root] at hc
  have he:=originalCopySetoid_preserves_closed_copy τ l s P b hclosed (Quotient.exact hc)
  exact hne ((Iff.of_eq he).mpr rfl)

theorem signed_mass_ne_zero_copy_has_cross_copy_mate {d m : ℕ}
    (hd : d≠0) (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (a : Fin d)
    (hn : (∑X : SameRawLabels τ l s P d m,∏b : I,traceFreeDiagonalWeight a (X.rootCircle b))≠0)
    (b : I) : ∃z : GlobalSlots (sectorDegree τ l s),
      factorCopy τ l z.1=b ∧factorCopy τ l (P.val z).1≠b:=
  surviving_copy_has_cross_copy_mate τ l s P
    (no_single_root_component_of_sameRaw_sum_ne_zero hd τ l s P a hn) b

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
