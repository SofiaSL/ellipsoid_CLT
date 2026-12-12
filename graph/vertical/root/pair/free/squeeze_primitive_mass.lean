import graph.offdiag.gram.rooted.local_word_family
import graph.vertical.root.pair.free.interval_label_coordinates
import graph.vertical.root.pair.free.pruning
import graph.vertical.root.pair.free.interval_image_mass
import graph.vertical.root.pair.free.squeeze_word
import graph.vertical.root.pair.free.boundary_primitive_mass

/-!
# Squeeze primitive mass

This module collects the following parts, each in its own section:

- `interval_ears`: A genuine positive leading graft cannot survive free-core pruning
- `pruning_closed_interval_defect`: Every actual closed interval in the true residual core has positive defect
- `interval_sites`: Literal positive consecutive interval sites in any actual mixed word. The lower length and insertion position are computed from its two original walk positions. Site erasure uses the genuine closed-in
- `squeeze_primitive_equiv`: Full independent primitive for an actual interior singleton
- `squeeze_primitive_mass`: Literal metadata and finite mass of the full singleton primitive
-/

/-! ## `interval_ears` -/

section

/-! # A genuine positive leading graft cannot survive free-core pruning

The actual protected local root is excluded from the singleton branch.
Its nonroot singleton lifts to one genuine free physical row in the mixed
word. On the loop branch both generated coordinate classes remain local
singletons. Thus the actual terminal condition forbids every such graft;
no maximal-interval decomposition or global family theorem is presumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram FinitePartitionCycles
variable {B : Type*} [Fintype B] {t d m : ℕ}
namespace FreeInterval
section Ears
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) (p : Fin (l b+1)) (g : GramWickPattern t) (W : GramPatternPairing g)
  (ht : 0 < t) (P : RawPairing τ k l)

theorem local_nonroot_singleton_lifts (i : Fin t)
    (hne : Quotient.mk g.sample i ≠ localRowRoot g ht)
    (hs : ∀j : Fin t,g.sample.r i j → j=i) :
    GeneratedFreeSingleton τ k (growLength l b t) (rawInsert τ k l b p W.val P)
      b (intervalEdge (t:=t) l b p i) := by
  have hrow : (Sum.inr ⟨b,(intervalEdge (t:=t) l b p i).castSucc⟩ : PhysicalRow τ (growLength l b t))=
      intervalRow τ l b p i.castSucc := by
    apply congrArg Sum.inr
    apply congrArg (fun q : Fin (growLength l b t b+1) => (⟨b,q⟩ : WalkRows (growLength l b t)))
    apply Fin.ext
    rfl
  have hposition (a : Fin (t+1)) (ha : openedIndexFold ht a=i) : a=i.castSucc := by
    induction a using Fin.lastCases with
    | last =>
      rw [openedIndexFold_last] at ha
      exact False.elim (hne (congrArg (Quotient.mk g.sample) ha.symm))
    | cast a =>
      rw [openedIndexFold_castSucc] at ha
      exact congrArg Fin.castSucc ha
  intro x hx
  rw [hrow] at hx ⊢
  have h:=rowSetoid_le_label τ k l b p g ht P W hx
  change rowLabel τ k l b p g ht P x=rowLabel τ k l b p g ht P (intervalRow τ l b p i.castSucc) at h
  rw [rowLabel_interval,openedIndexFold_castSucc] at h
  obtain ⟨a,rfl⟩:=(rowEquiv (t:=t) τ l b p).surjective x
  cases a with
  | inl a =>
    rw [rowLabel_old] at h
    change Sum.inl (Quotient.mk _ a)=sharedRootRight (oldRowRoot τ k l b p P) (localRowRoot g ht)
      (Quotient.mk g.sample i) at h
    exact False.elim (hne ((sharedRoot_inl_eq_right _ _ _ _).mp h).2)
  | inr j =>
    rw [rowLabel_new] at h
    change sharedRootRight (oldRowRoot τ k l b p P) (localRowRoot g ht)
      (Quotient.mk g.sample (openedIndexFold ht j.succ))=
      sharedRootRight (oldRowRoot τ k l b p P) (localRowRoot g ht) (Quotient.mk g.sample i) at h
    have hec:=(sharedRootRight_injective (oldRowRoot τ k l b p P) (localRowRoot g ht)) h
    have hi:=hs (openedIndexFold ht j.succ) (g.sample.symm (Quotient.exact hec))
    rw [rowEquiv_new_literal,hposition j.succ hi]

include ht in
omit [Fintype B] in
theorem local_leading_loop_lifts (hδ : gramDimensionDeficit g=0) (e : Fin t)
    (he : Quotient.mk g.sample e=Quotient.mk g.sample (OriginalEstimatesProof.nextIndex e))
    (u : Fin 2) (x : PhysicalCircle τ (growLength l b t))
    (hx : (generatedCircleSetoid τ k (growLength l b t) next (rawInsert τ k l b p W.val P)).r x
      (Sum.inr (Sum.inr ⟨b,intervalEdge (t:=t) l b p e,u⟩))) :
    x=Sum.inr (Sum.inr ⟨b,intervalEdge (t:=t) l b p e,u⟩) := by
  have h : circleLabel (t:=t) τ k l next b p W.val P x=
      Sum.inr (Quotient.mk (gramCoordinateSetoid W.val) (e,u)) :=
    (congrArg (circleQuotientEquiv τ k l next b p W.val P) (Quotient.sound hx)).trans
      (circleQuotient_interval τ k l next b p g W P e u)
  obtain ⟨y,rfl⟩:=(circleEquiv (t:=t) τ l b p).surjective x
  cases y with
  | inl y => rw [circleLabel_old] at h;cases h
  | inr y =>
    rw [circleLabel_new] at h
    have hc:=Quotient.exact (Sum.inr.inj h)
    have hm : gramCoordinateSetoid W.val=g.coordinate:=
      congrArg GramWickPattern.coordinate (gramMinimalPattern_eq_of_zero_deficit g W ht hδ)
    rw [hm] at hc
    have hy:=gram_zero_deficit_loop_coordinate_singleton g W ht hδ e he u y hc
    subst y
    exact circleEquiv_gram_interval τ l b p e u

include ht in
theorem leading_graft_not_reduced (hδ : gramDimensionDeficit g=0)
    (Y : SameRawNumericLabels τ k (growLength l b t) next (rawInsert τ k l b p W.val P) d m) :
    ¬ProtectedFreePruning.Reduced τ k next
      (⟨rawInsert τ k l b p W.val P,Y⟩ : ProtectedFreeEar.Word τ k next d m (growLength l b t)) := by
  intro hr
  rcases gram_zero_deficit_rooted_ear_alternative g W ht hδ (localRowRoot g ht) with ⟨e,he⟩|⟨i,hi,hs⟩
  · apply hr.1 b (intervalEdge (t:=t) l b p e)
    intro u x hx
    exact local_leading_loop_lifts τ k l next b p g W ht P hδ e he u x hx
  · exact hr.2 b (intervalEdge (t:=t) l b p i) (local_nonroot_singleton_lifts τ k l b p g W ht P i hi hs)
end Ears
end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `pruning_closed_interval_defect` -/

section

/-! # Every actual closed interval in the true residual core has positive defect

This is tested on the actual original interval mates and their computed
proper generated minimum. A zero-defect interval would lift a genuine
free singleton or two-coordinate loop, contradicting the real terminal
condition. No global independent-forest decomposition is inferred.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {t d m : ℕ}
namespace ProtectedFreePruning
open ProtectedFreeEar

omit [Fintype B] in
theorem reduced_iff_of_raw_eq (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {l : B → ℕ} {X Y : Word τ k next d m l} (h : X.1=Y.1) :
    Reduced τ k next X ↔ Reduced τ k next Y := by
  unfold Reduced loopAt GeneratedFreeSingleton
  rw [h]

end ProtectedFreePruning
namespace FreeInterval
section Terminal
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) (p : Fin (l b+1)) (Q : RawPairing τ k (growLength l b t))
  (X : SameRawNumericLabels τ k (growLength l b t) next Q d m)
  (hclosed : IntervalMateClosed τ k l b p Q) (ht : 0 < t)
  (hr : ProtectedFreePruning.Reduced τ k next
    (⟨Q,X⟩ : ProtectedFreeEar.Word τ k next d m (growLength l b t)))

include ht hr in
theorem terminal_closedInterval_not_zero_deficit :
    gramDimensionDeficit (closedIntervalLocalConfiguration τ k l next b p Q X hclosed).1 ≠ 0 := by
  intro hδ
  obtain ⟨C,P,hraw⟩:=closedInterval_leading_image τ k l next b p Q X hclosed hδ
  let X' : SameRawNumericLabels τ k (growLength l b t) next
      (rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) P) d m:=hraw.symm ▸ X
  have hred : ProtectedFreePruning.Reduced τ k next
      (⟨rawInsert τ k l b p (gramMinimalConfigurationRaw C.val) P,X'⟩ :
        ProtectedFreeEar.Word τ k next d m (growLength l b t)) :=
    (ProtectedFreePruning.reduced_iff_of_raw_eq τ k next hraw).mpr hr
  exact leading_graft_not_reduced τ k l next b p C.val.1 C.val.2.val ht P C.property X' hred

include ht hr in
theorem terminal_closedInterval_deficit_pos :
    0 < gramDimensionDeficit (closedIntervalLocalConfiguration τ k l next b p Q X hclosed).1 := by
  have h0:=gram_dimension_deficit_nonneg
    (closedIntervalLocalConfiguration τ k l next b p Q X hclosed).1
    (closedIntervalLocalConfiguration τ k l next b p Q X hclosed).2.val ht
  have hn:=terminal_closedInterval_not_zero_deficit τ k l next b p Q X hclosed ht hr
  omega
end Terminal
end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `interval_sites` -/

section

/-! Literal positive consecutive interval sites in any actual mixed word.
The lower length and insertion position are computed from its two original
walk positions. Site erasure uses the genuine closed-interval decoder,
retaining only a shorter proper word and an actual leading decoration. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeInterval
open ProtectedFreeEar

abbrev LinearSite (l : B → ℕ) :=
  Σ b : B,{az : Fin (l b+1) × Fin (l b+1) // az.1.val < az.2.val}

namespace LinearSite
variable {l : B → ℕ}

def start (I : LinearSite l) : ℕ := I.2.val.1.val
def stop (I : LinearSite l) : ℕ := I.2.val.2.val
def length (I : LinearSite l) : ℕ := I.stop-I.start

omit [Fintype B] in
theorem length_pos (I : LinearSite l) : 0 < I.length := by
  have h := I.2.property
  dsimp [length,start,stop]
  omega

omit [Fintype B] in
theorem length_le (I : LinearSite l) : I.length ≤ l I.1 := by
  have h := I.2.val.2.isLt
  dsimp [length,start,stop]
  omega

noncomputable def lowerLength (I : LinearSite l) (c : B) : ℕ :=
  if c=I.1 then l c-I.length else l c

noncomputable def position (I : LinearSite l) : Fin (I.lowerLength I.1+1) :=
  ⟨I.start,by
    have h := I.2.property
    have hstop := I.2.val.2.isLt
    simp only [lowerLength,ite_true,length,start,stop]
    omega⟩

omit [Fintype B] in
theorem grow_eq (I : LinearSite l) : growLength I.lowerLength I.1 I.length=l := by
  funext c
  by_cases hc : c=I.1
  · subst c
    simp only [growLength,lowerLength,ite_true]
    exact Nat.sub_add_cancel I.length_le
  · simp [growLength,lowerLength,hc]

noncomputable def upperWord (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (I : LinearSite l) (X : Word τ k next d m l) :
    Word τ k next d m (growLength I.lowerLength I.1 I.length) :=
  wordCast τ k next I.grow_eq.symm X

def Closed (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (I : LinearSite l) (X : Word τ k next d m l) : Prop :=
  IntervalMateClosed τ k I.lowerLength I.1 I.position (I.upperWord τ k next X).1

noncomputable def decoration (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (I : LinearSite l) (X : Word τ k next d m l) (h : I.Closed τ k next X) :
    GramMinimalConfiguration I.length :=
  closedIntervalLocalConfiguration τ k I.lowerLength next I.1 I.position
    (I.upperWord τ k next X).1 (I.upperWord τ k next X).2 h

def Leading (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (I : LinearSite l) (X : Word τ k next d m l) : Prop :=
  ∃ h : I.Closed τ k next X,gramDimensionDeficit (I.decoration τ k next X h).1=0

noncomputable def erasedData (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (I : LinearSite l) (X : Word τ k next d m l) (h : I.Closed τ k next X)
    (hδ : gramDimensionDeficit (I.decoration τ k next X h).1=0) :
    LeadingGraftInput τ k I.lowerLength next I.length_pos (d:=d) (m:=m) :=
  eraseClosedLeadingInterval τ k I.lowerLength next I.1 I.position
    (I.upperWord τ k next X).1 (I.upperWord τ k next X).2 h I.length_pos hδ

noncomputable def erasedWord (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (I : LinearSite l) (X : Word τ k next d m l) (h : I.Closed τ k next X)
    (hδ : gramDimensionDeficit (I.decoration τ k next X h).1=0) :
    Word τ k next d m I.lowerLength :=
  ⟨(I.erasedData τ k next X h hδ).2.1,(I.erasedData τ k next X h hδ).2.2.1⟩

 theorem erasedData_rebuild (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (I : LinearSite l) (X : Word τ k next d m l) (h : I.Closed τ k next X)
    (hδ : gramDimensionDeficit (I.decoration τ k next X h).1=0) :
    leadingGraftWord τ k I.lowerLength next I.1 I.position I.length_pos
      (I.erasedData τ k next X h hδ)=I.upperWord τ k next X :=
  eraseClosedLeadingInterval_rebuild τ k I.lowerLength next I.1 I.position
    (I.upperWord τ k next X).1 (I.upperWord τ k next X).2 h I.length_pos hδ

 theorem erasedWord_deficit (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (I : LinearSite l) (X : Word τ k next d m l) (h : I.Closed τ k next X)
    (hδ : gramDimensionDeficit (I.decoration τ k next X h).1=0) :
    generatedClassDeficit τ k I.lowerLength next (I.erasedWord τ k next X h hδ).1=
      generatedClassDeficit τ k l next X.1 := by
  exact (eraseClosedLeadingInterval_deficit τ k I.lowerLength next I.1 I.position
    (I.upperWord τ k next X).1 (I.upperWord τ k next X).2 h I.length_pos hδ).trans
      (wordCast_deficit τ k next I.grow_eq.symm X)

 theorem erasedWord_size_lt (I : LinearSite l) : (∑ c,I.lowerLength c) < ∑ c,l c := by
  have hs := sum_growLength (t:=I.length) I.lowerLength I.1
  rw [I.grow_eq] at hs
  have hp := I.length_pos
  omega
end LinearSite

abbrev LeadingSite (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) :=
  {I : LinearSite l // I.Leading τ k next X}

noncomputable instance leadingSiteFintype (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} {l : B → ℕ} (X : Word τ k next d m l) : Fintype (LeadingSite τ k next X) :=
  Fintype.ofFinite _

end FreeInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `squeeze_primitive_equiv` -/

section

/-! # Full independent primitive for an actual interior singleton

At a fixed literal insertion edge the complete upper singleton family
is equivalent to an arbitrary proper shorter word, one port permutation,
and one arbitrary sample label. Both directions use the actual original
raw matching. No structural circle-support condition or reconstruction
premise is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {d m : ℕ}
namespace FreeSqueeze
open ProtectedFreeEar
section Primitive
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) (i : Fin (l b))

abbrev SingletonOutput := {Y : Word τ k next d m (growLength l b) //
  GeneratedFreeSingleton τ k (growLength l b) Y.1 b (newSplitEdge l b i)}

noncomputable def primitiveWord (x : FreeBoundary.PrimitiveInput τ k l next (d:=d) (m:=m)) :
    Word τ k next d m (growLength l b) :=
  ⟨rawInsert τ k l b i x.1 x.2.1.1,
    insertNumericLabels τ k l next b i x.1 x.2.1.1 x.2.1.2 x.2.2⟩

noncomputable def primitiveOutput (x : FreeBoundary.PrimitiveInput τ k l next (d:=d) (m:=m)) :
    SingletonOutput τ k l next b i (d:=d) (m:=m) :=
  ⟨primitiveWord τ k l next b i x,rawInsert_singleton τ k l b i x.1 x.2.1.1⟩

omit [Fintype B] in
theorem primitiveOutput_injective : Function.Injective (primitiveOutput τ k l next b i (d:=d) (m:=m)) := by
  rintro ⟨π,⟨⟨P,X⟩,x⟩⟩ ⟨σ,⟨⟨Q,Y⟩,y⟩⟩ h
  have hw:=congrArg Subtype.val h
  have hp:=congrArg (fun Z : Word τ k next d m (growLength l b) => Z.1) hw
  change rawInsert τ k l b i π P=rawInsert τ k l b i σ Q at hp
  have he : (π,P)=(σ,Q):=rawInsert_joint_injective τ k l b i hp
  have hπ:=congrArg Prod.fst he
  have hP:=congrArg Prod.snd he
  dsimp only at hπ hP
  subst σ
  subst Q
  have hL:=eq_of_heq (Sigma.mk.inj_iff.mp hw).2
  change insertNumericLabels τ k l next b i π P X x=insertNumericLabels τ k l next b i π P Y y at hL
  have hf:=congrArg (numericLabelFamilyEquiv τ k l next b i π P) hL
  rw [numericLabelFamilyEquiv_insert,numericLabelFamilyEquiv_insert] at hf
  cases hf
  rfl

omit [Fintype B] in
private theorem numericWord_cast_eq {P Q : RawPairing τ k (growLength l b)} (h : P=Q)
    (Y : SameRawNumericLabels τ k (growLength l b) next Q d m) :
    (⟨P,h.symm ▸ Y⟩ : Word τ k next d m (growLength l b))=⟨Q,Y⟩ := by
  cases h
  rfl

omit [Fintype B] in
theorem primitiveOutput_surjective : Function.Surjective (primitiveOutput τ k l next b i (d:=d) (m:=m)) := by
  rintro ⟨⟨Q,Y⟩,hs⟩
  let hD:=Y.gram_distinct b (newSplitEdge l b i)
  let π:=singletonOrientation τ k l b i Y.sourceRows Y.sourceCircles Y.walkRows Y.gramCircles
    Y.outerLeft Y.outerRight Y.pairing hs hD
  let P:=erasedRaw τ k l b i Y.sourceRows Y.sourceCircles Y.walkRows Y.gramCircles
    Y.outerLeft Y.outerRight Y.pairing hs hD
  have hr : rawInsert τ k l b i π P=Q:=erasedRaw_rebuild τ k l b i Y.sourceRows Y.sourceCircles
    Y.walkRows Y.gramCircles Y.outerLeft Y.outerRight Y.pairing hs hD
  let Y' : SameRawNumericLabels τ k (growLength l b) next (rawInsert τ k l b i π P) d m:=hr.symm ▸ Y
  let Z:=numericLabelFamilyEquiv τ k l next b i π P Y'
  refine ⟨(π,(⟨P,Z.1⟩,Z.2)),?_⟩
  apply Subtype.ext
  change (⟨rawInsert τ k l b i π P,insertNumericLabels τ k l next b i π P Z.1 Z.2⟩ :
    Word τ k next d m (growLength l b))=⟨Q,Y⟩
  have hz:=insertNumericLabels_familyEquiv τ k l next b i π P Y'
  change insertNumericLabels τ k l next b i π P Z.1 Z.2=Y' at hz
  rw [hz]
  exact numericWord_cast_eq τ k l next b hr Y

noncomputable def primitiveEquiv : FreeBoundary.PrimitiveInput τ k l next (d:=d) (m:=m) ≃
    SingletonOutput τ k l next b i (d:=d) (m:=m) :=
  Equiv.ofBijective (primitiveOutput τ k l next b i)
    ⟨primitiveOutput_injective τ k l next b i,primitiveOutput_surjective τ k l next b i⟩

end Primitive
end FreeSqueeze
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `squeeze_primitive_mass` -/

section

/-! # Literal metadata and finite mass of the full singleton primitive

The two actual port permutations and arbitrary sample label account for
exactly 2m choices. Combined with the genuine extra Gram edge, this is
the normalized factor 2m/d², with original source data fixed throughout.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B] {d m : ℕ}
namespace FreeSqueeze
open ProtectedFreeEar
section Primitive
variable (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
  (b : B) (i : Fin (l b))

omit [Fintype B] in
theorem primitiveWord_originalData (x : FreeBoundary.PrimitiveInput τ k l next (d:=d) (m:=m)) :
    originalData τ k next (primitiveWord τ k l next b i x)=originalData τ k next x.2.1 := by
  change ((insertNumericLabels τ k l next b i x.1 x.2.1.1 x.2.1.2 x.2.2).sourceRows,
    (insertNumericLabels τ k l next b i x.1 x.2.1.1 x.2.1.2 x.2.2).sourceCircles,
    (insertNumericLabels τ k l next b i x.1 x.2.1.1 x.2.1.2 x.2.2).outerLeft,
    (insertNumericLabels τ k l next b i x.1 x.2.1.1 x.2.1.2 x.2.2).outerRight)=_
  rw [insertNumericLabels_sourceRows,insertNumericLabels_sourceCircles,
    insertNumericLabels_outerLeft,insertNumericLabels_outerRight]
  rfl

theorem primitiveWord_deficit (x : FreeBoundary.PrimitiveInput τ k l next (d:=d) (m:=m)) :
    generatedClassDeficit τ k (growLength l b) next (primitiveWord τ k l next b i x).1=
      generatedClassDeficit τ k l next x.2.1.1 :=
  rawInsert_deficit τ k l next b i x.1 x.2.1.1

omit [Fintype B] in
theorem singletonOutput_card :
    Nat.card (SingletonOutput τ k l next b i (d:=d) (m:=m))=
      2*m*Nat.card (Word τ k next d m l) := by
  have hp : Nat.card (Equiv.Perm (Fin 2))=2 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
    norm_num
  rw [Nat.card_congr (primitiveEquiv τ k l next b i).symm,Nat.card_prod,Nat.card_prod,hp,Nat.card_fin]
  ring

theorem singletonOutput_normalized_mass :
    (Nat.card (SingletonOutput τ k l next b i (d:=d) (m:=m)) : ℝ)*
        ((d : ℝ)⁻¹)^(2*generatedClassEdgeCount τ (growLength l b))=
      (2*(m : ℝ)*((d : ℝ)⁻¹)^2)*
        ((Nat.card (Word τ k next d m l) : ℝ)*((d : ℝ)⁻¹)^(2*generatedClassEdgeCount τ l)) := by
  rw [singletonOutput_card,ProtectedFreeEar.loop_edgeCount]
  push_cast
  rw [Nat.mul_add,pow_add]
  norm_num
  ring

end Primitive
end FreeSqueeze
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
