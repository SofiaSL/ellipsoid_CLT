import graph.finite.partition.opened_kernel
import graph.offdiag.gram.singleton_sample_mates
import graph.finite.partition.sparse_encoding
import graph.finite.noncrossing.root
import graph.finite.permutation
import graph.offdiag.gram.sample.noncrossing

/-!
# Noncrossing euler

This module collects the following parts, each in its own section:

- `sample_pairing`: A genuine Gram Wick pairing with any prescribed sample kernel
- `coordinate_cycles`: The canonical coordinate quotient is two copies of the edge cycles
- `root_gap_transport`: Literal theta transport on anchored noncrossing root gaps
- `root_gap_cycles`: Actual theta cycles split into anchored root-gap cycles
- `noncrossing_euler`: Exact canonical Euler identity for every noncrossing sample partition
-/

/-! ## `sample_pairing` -/

section

/-! # A genuine Gram Wick pairing with any prescribed sample kernel

Within each sample class use its literal sorted cyclic successor sigma.
The outgoing factor at i is paired with the same coordinate port on the
incoming edge prev(sigma i). Source and target sides have different
original factor colors, even for fixed points of the edge permutation.
No noncrossing or leading-dimension assertion is assumed here.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof FinitePartitionCycles

noncomputable def gramCanonicalEdgePerm {k : ℕ} (r : Setoid (Fin k)) :
    Equiv.Perm (Fin k) :=
  (classSuccessor r).trans (gramSuccessorEquiv k).symm

@[simp] theorem gramCanonicalEdgePerm_next {k : ℕ} (r : Setoid (Fin k)) (i : Fin k) :
    nextIndex (gramCanonicalEdgePerm r i)=classSuccessor r i :=
  gram_next_prev _

noncomputable def gramCanonicalFactorMate {k : ℕ} (r : Setoid (Fin k))
    (x : GramTraceFactor k) : GramTraceFactor k :=
  (if x.2.val<2 then gramCanonicalEdgePerm r x.1 else (gramCanonicalEdgePerm r).symm x.1,
    ![2,3,0,1] x.2)

theorem gramCanonicalFactorMate_involutive {k : ℕ} (r : Setoid (Fin k)) :
    Function.Involutive (gramCanonicalFactorMate r) := by
  rintro ⟨i,u⟩
  fin_cases u <;> simp [gramCanonicalFactorMate]

theorem gramCanonicalFactorMate_ne {k : ℕ} (r : Setoid (Fin k)) (x : GramTraceFactor k) :
    gramCanonicalFactorMate r x≠x := by
  intro h
  have hv := congrArg (fun y : GramTraceFactor k => y.2.val) h
  rcases x with ⟨i,u⟩
  fin_cases u <;> norm_num [gramCanonicalFactorMate] at hv

noncomputable def gramCanonicalSlotPerm {k : ℕ} (r : Setoid (Fin k)) :
    Equiv.Perm (GramWickSlot k) where
  toFun x := gramFactorSlot (gramCanonicalFactorMate r x.1)
  invFun x := gramFactorSlot (gramCanonicalFactorMate r x.1)
  left_inv x := by
    change gramFactorSlot (gramCanonicalFactorMate r (gramCanonicalFactorMate r x.1))=x
    rw [gramCanonicalFactorMate_involutive r x.1]
    rcases x with ⟨f,j⟩
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    rfl
  right_inv x := by
    change gramFactorSlot (gramCanonicalFactorMate r (gramCanonicalFactorMate r x.1))=x
    rw [gramCanonicalFactorMate_involutive r x.1]
    rcases x with ⟨f,j⟩
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    rfl

noncomputable def gramCanonicalRawPairing {k : ℕ} (r : Setoid (Fin k)) : GramRawPairing k := by
  refine ⟨gramCanonicalSlotPerm r,?_,?_⟩
  · intro x
    exact (gramCanonicalSlotPerm r).left_inv x
  · intro x
    exact gramCanonicalFactorMate_ne r x.1

@[simp] theorem gramCanonicalRawPairing_outgoing {k : ℕ} (r : Setoid (Fin k))
    (i : Fin k) (u : Fin 2) :
    (gramCanonicalRawPairing r).val (gramOutgoingSlot i u)=
      gramIncomingSlot (gramCanonicalEdgePerm r i) u := by
  fin_cases u <;> rfl

@[simp] theorem gramCanonicalRawPairing_incoming {k : ℕ} (r : Setoid (Fin k))
    (i : Fin k) (u : Fin 2) :
    (gramCanonicalRawPairing r).val (gramIncomingSlot i u)=
      gramOutgoingSlot ((gramCanonicalEdgePerm r).symm i) u := by
  fin_cases u <;> rfl

private theorem gramCanonical_incoming_sample_rel {k : ℕ}
    (r : Setoid (Fin k)) (i : Fin k) :
    r.r ((gramCanonicalEdgePerm r).symm i) (nextIndex i) := by
  have he : classSuccessor r ((gramCanonicalEdgePerm r).symm i)=nextIndex i := by
    have hh := congrArg nextIndex ((gramCanonicalEdgePerm r).apply_symm_apply i)
    simpa only [gramCanonicalEdgePerm_next] using hh
  exact Quotient.exact ((classSuccessor_class r _).symm.trans
    (congrArg (Quotient.mk r) he))

theorem gramCanonicalRawPairing_sample_rel {k : ℕ}
    (r : Setoid (Fin k)) (x : GramWickSlot k) :
    r.r (gramFactorSample ((gramCanonicalRawPairing r).val x).1) (gramFactorSample x.1) := by
  rcases x with ⟨⟨i,u⟩,j⟩
  have hj : j=0 := Subsingleton.elim _ _
  subst j
  fin_cases u
  · change r.r (nextIndex (gramCanonicalEdgePerm r i)) i
    rw [gramCanonicalEdgePerm_next]
    exact Quotient.exact (classSuccessor_class r i)
  · change r.r (nextIndex (gramCanonicalEdgePerm r i)) i
    rw [gramCanonicalEdgePerm_next]
    exact Quotient.exact (classSuccessor_class r i)
  · exact gramCanonical_incoming_sample_rel r i
  · exact gramCanonical_incoming_sample_rel r i

/-- The original sample equivalence generated by this actual colored
Wick involution is exactly the prescribed sample partition. -/
theorem gramSampleSetoid_canonical_eq {k : ℕ} (r : Setoid (Fin k)) :
    gramSampleSetoid (gramCanonicalRawPairing r)=r := by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | mate x => exact gramCanonicalRawPairing_sample_rel r x
  · have hle : classSuccessorSetoid r≤ gramSampleSetoid (gramCanonicalRawPairing r) := by
      apply Setoid.eqvGen_le
      intro a b h
      subst a
      change Relation.EqvGen (GramSampleStep (gramCanonicalRawPairing r)) (classSuccessor r b) b
      have hh := Relation.EqvGen.rel _ _
        (GramSampleStep.mate (P := gramCanonicalRawPairing r) (gramOutgoingSlot b 0))
      simpa only [gramSampleSetoid,gramCanonicalRawPairing_outgoing,gramIncomingSlot_sample,
        gramOutgoingSlot_sample,gramCanonicalEdgePerm_next] using hh
    simpa only [classSuccessorSetoid_eq] using hle

theorem gramCanonicalRawPairing_coordinate_port {k : ℕ} (r : Setoid (Fin k))
    (x : GramWickSlot k) :
    (gramFactorCoordinate ((gramCanonicalRawPairing r).val x).1).2=
      (gramFactorCoordinate x.1).2 := by
  rcases x with ⟨⟨i,u⟩,j⟩
  fin_cases u <;> rfl

/-- The coordinate relation also remains the genuine generated one. Its
two literal ports never coalesce because the original mate preserves them. -/
noncomputable def gramCanonicalPattern {k : ℕ} (r : Setoid (Fin k)) : GramWickPattern k where
  sample := r
  coordinate := gramCoordinateSetoid (gramCanonicalRawPairing r)
  coordinate_distinct b h := by
    have hle : gramCoordinateSetoid (gramCanonicalRawPairing r)≤
        Setoid.ker (fun a : GramCoordinateOccurrence k => a.2) := by
      apply Setoid.eqvGen_le
      intro a b h
      cases h with
      | mate x => exact gramCanonicalRawPairing_coordinate_port r x
    have hh : (0 : Fin 2)=1 := hle h
    norm_num at hh

noncomputable def gramCanonicalPairing {k : ℕ} (r : Setoid (Fin k)) :
    GramPatternPairing (gramCanonicalPattern r) := by
  refine ⟨gramCanonicalRawPairing r,?_⟩
  intro x
  apply Prod.ext
  · exact Quotient.sound (gramCanonicalRawPairing_sample_rel r x)
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (GramCoordinateStep.mate x))

theorem gramMinimalPattern_canonical_eq {k : ℕ} (r : Setoid (Fin k)) :
    gramMinimalPattern (gramCanonicalPairing r)=gramCanonicalPattern r := by
  apply GramWickPattern.ext
  · exact gramSampleSetoid_canonical_eq r
  · rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `coordinate_cycles` -/

section

/-! # The canonical coordinate quotient is two copies of the edge cycles

The canonical outgoing mate moves an edge by theta=prev composed with
its within-class sample successor and leaves the literal coordinate port
unchanged. Thus the full generated coordinate quotient is exactly the
edge-orbit quotient times Fin 2. No noncrossing or Euler equality is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

noncomputable def gramCanonicalEdgeSetoid {k : ℕ} (r : Setoid (Fin k)) : Setoid (Fin k) :=
  Relation.EqvGen.setoid (fun a b => a=gramCanonicalEdgePerm r b)

noncomputable def gramCanonicalCoordinateLabel {k : ℕ} (r : Setoid (Fin k))
    (a : GramCoordinateOccurrence k) : Quotient (gramCanonicalEdgeSetoid r) × Fin 2 :=
  (Quotient.mk (gramCanonicalEdgeSetoid r) a.1,a.2)

theorem gramCanonicalRawPairing_edge_rel {k : ℕ} (r : Setoid (Fin k)) (x : GramWickSlot k) :
    (gramCanonicalEdgeSetoid r).r
      (gramFactorCoordinate ((gramCanonicalRawPairing r).val x).1).1
      (gramFactorCoordinate x.1).1 := by
  change (gramCanonicalEdgeSetoid r).r
    (if x.1.2.val<2 then gramCanonicalEdgePerm r x.1.1 else
      (gramCanonicalEdgePerm r).symm x.1.1) x.1.1
  split_ifs with h
  · exact Relation.EqvGen.rel _ _ rfl
  · have hh : (gramCanonicalEdgeSetoid r).r
        (gramCanonicalEdgePerm r ((gramCanonicalEdgePerm r).symm x.1.1))
        ((gramCanonicalEdgePerm r).symm x.1.1) := Relation.EqvGen.rel _ _ rfl
    rw [Equiv.apply_symm_apply] at hh
    exact (gramCanonicalEdgeSetoid r).symm hh

/-- The actual generated coordinate relation contains precisely the
edge-cycle relation at a fixed literal coordinate port. -/
theorem gramCanonicalCoordinateSetoid_eq {k : ℕ} (r : Setoid (Fin k)) :
    gramCoordinateSetoid (gramCanonicalRawPairing r)=Setoid.ker (gramCanonicalCoordinateLabel r) := by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | mate x =>
      apply Prod.ext
      · exact Quotient.sound (gramCanonicalRawPairing_edge_rel r x)
      · exact gramCanonicalRawPairing_coordinate_port r x
  · rintro ⟨a,u⟩ ⟨b,v⟩ h
    have he : (gramCanonicalEdgeSetoid r).r a b :=
      Quotient.exact (congrArg Prod.fst h)
    have hu : u=v := congrArg Prod.snd h
    subst v
    have hle : gramCanonicalEdgeSetoid r≤ Setoid.comap (fun e => (e,u))
        (gramCoordinateSetoid (gramCanonicalRawPairing r)) := by
      apply Setoid.eqvGen_le
      intro a b h
      subst a
      change Relation.EqvGen (GramCoordinateStep (gramCanonicalRawPairing r))
        (gramCanonicalEdgePerm r b,u) (b,u)
      have hh := Relation.EqvGen.rel _ _
        (GramCoordinateStep.mate (P := gramCanonicalRawPairing r) (gramOutgoingSlot b u))
      simpa only [Setoid.comap_rel,gramCoordinateSetoid,gramCanonicalRawPairing_outgoing,
        gramIncomingSlot_coordinate,gramOutgoingSlot_coordinate] using hh
    exact hle he

theorem gramCanonicalCoordinateLabel_surjective {k : ℕ} (r : Setoid (Fin k)) :
    Function.Surjective (gramCanonicalCoordinateLabel r) := by
  rintro ⟨C,u⟩
  induction C using Quotient.inductionOn with
  | h e => exact ⟨(e,u),rfl⟩

noncomputable def gramCanonicalCoordinateQuotientEquiv {k : ℕ} (r : Setoid (Fin k)) :
    Quotient (gramCanonicalPattern r).coordinate ≃ Quotient (gramCanonicalEdgeSetoid r) × Fin 2 :=
  (Quotient.congrRight (Setoid.ext_iff.mp (gramCanonicalCoordinateSetoid_eq r))).trans
    (Setoid.quotientKerEquivOfSurjective (gramCanonicalCoordinateLabel r)
      (gramCanonicalCoordinateLabel_surjective r))

/-- Every edge cycle supplies two distinct coordinate classes. -/
theorem gramCanonicalPattern_coordinate_card {k : ℕ} (r : Setoid (Fin k)) :
    Nat.card (Quotient (gramCanonicalPattern r).coordinate)=
      2*Nat.card (Quotient (gramCanonicalEdgeSetoid r)) := by
  rw [Nat.card_congr (gramCanonicalCoordinateQuotientEquiv r),Nat.card_prod,Nat.card_fin]
  omega

theorem gramCanonicalDimensionDeficit_eq {k : ℕ} (r : Setoid (Fin k)) :
    gramDimensionDeficit (gramCanonicalPattern r)=
      2*((k : ℤ)+1-(Nat.card (Quotient r) : ℤ)-
        (Nat.card (Quotient (gramCanonicalEdgeSetoid r)) : ℤ)) := by
  unfold gramDimensionDeficit
  change 2*(k : ℤ)+2-(2*(Nat.card (Quotient r) : ℤ)+
    (Nat.card (Quotient (gramCanonicalPattern r).coordinate) : ℤ))=_
  rw [gramCanonicalPattern_coordinate_card]
  push_cast
  ring

/-- The exact remaining leading-constructor obligation is an Euler
identity for the two permutation cycle counts. -/
theorem gramCanonical_zero_deficit_iff_cycles {k : ℕ} (r : Setoid (Fin k)) :
    gramDimensionDeficit (gramCanonicalPattern r)=0 ↔
      Nat.card (Quotient r)+Nat.card (Quotient (gramCanonicalEdgeSetoid r))=k+1 := by
  rw [gramCanonicalDimensionDeficit_eq]
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `root_gap_transport` -/

section

/-! # Literal theta transport on anchored noncrossing root gaps

The root class rotates through its actual sorted members. Each nonroot
class stays in its genuine root gap, so increasing whole-class transport
identifies its successor with the restricted local successor. Taking the
literal trace predecessor gives explicit formulas for every theta image.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof FinitePartitionCycles FiniteNoncrossing

theorem finRotate_eq_traceNextIndex {n : ℕ} (i : Fin n) : finRotate n i=nextIndex i := by
  let := i.neZero
  apply Fin.ext
  have hh := congrArg Fin.val (finRotate_apply i)
  change (finRotate n i).val=(i.val+1)%n
  simpa only [Fin.val_add,Fin.val_one',Nat.add_mod_mod] using hh

theorem classSuccessor_rootMember {k : ℕ} (r : Setoid (Fin k)) (hk : 0< k)
    (i : Fin (rootMemberCount r hk)) :
    classSuccessor r (rootMember r hk i)=rootMember r hk (nextIndex i) := by
  let C := Quotient.mk r (rootIndex hk)
  have hset : classSet r C=rootMembers r hk := by
    apply Finset.ext
    intro x
    rw [mem_classSet,mem_rootMembers]
    exact ⟨fun h => r.symm (Quotient.exact h),fun h => Quotient.sound (r.symm h)⟩
  have hc : (classSet r C).card=rootMemberCount r hk := by rw [hset];rfl
  have he : rootMember r hk=(classSet r C).orderEmbOfFin hc := by
    apply Finset.orderEmbOfFin_unique' hc
    intro j
    rw [hset]
    exact (mem_rootMembers r hk _).mpr (rootMember_rel r hk j)
  rw [he,classSuccessor_orderEmbOfFin,finRotate_eq_traceNextIndex]

theorem classSuccessor_rootGap {k : ℕ} (r : Setoid (Fin k)) (hNC : Noncrossing r)
    (hk : 0< k) (i : Fin (rootMemberCount r hk)) (j : Fin (rootGapLength r hk i)) :
    classSuccessor r (rootGapEmbedding r hk i j)=
      rootGapEmbedding r hk i (classSuccessor (rootGapSetoid r hk i) j) := by
  apply classSuccessor_orderEmbedding r (rootGapEmbedding r hk i) ?_ j
  intro a b hab
  have hb := rootGap_closed r hNC hk _ _ _ (rootGapEmbedding_mem r hk i a) hab
  let c := (rootGapPositionEquiv r hk i).symm ⟨b,hb⟩
  exact ⟨c,congrArg Subtype.val ((rootGapPositionEquiv r hk i).apply_symm_apply ⟨b,hb⟩)⟩

theorem gramPrevIndex_val_of_pos {k : ℕ} (a : Fin k) (ha : 0< a.val) :
    (gramPrevIndex a).val+1=a.val := by
  have hh := congrArg Fin.val (gram_next_prev a)
  change ((gramPrevIndex a).val+1)%k=a.val at hh
  have hp := (gramPrevIndex a).isLt
  by_cases he : (gramPrevIndex a).val+1=k
  · rw [he,Nat.mod_self] at hh
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hh
    exact hh

theorem gramPrevIndex_zero_val {k : ℕ} (hk : 0< k) :
    (gramPrevIndex (rootIndex hk)).val=k-1 := by
  have hh := congrArg Fin.val (gram_next_prev (rootIndex hk))
  change ((gramPrevIndex (rootIndex hk)).val+1)%k=0 at hh
  have hp := (gramPrevIndex (rootIndex hk)).isLt
  by_cases he : (gramPrevIndex (rootIndex hk)).val+1=k
  · omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hh
    omega

/-- The root member moves to the last position of its following anchored
piece, including the fixed-point case of an empty gap. -/
theorem gramCanonicalEdgePerm_rootMember_val {k : ℕ} (r : Setoid (Fin k)) (hk : 0< k)
    (i : Fin (rootMemberCount r hk)) :
    (gramCanonicalEdgePerm r (rootMember r hk i)).val=
      (rootMember r hk i).val+rootGapLength r hk i := by
  have hend : (gramCanonicalEdgePerm r (rootMember r hk i)).val=rootGapEnd r hk i-1 := by
    change (gramPrevIndex (classSuccessor r (rootMember r hk i))).val=_
    rw [classSuccessor_rootMember]
    by_cases hnext : i.val+1< rootMemberCount r hk
    · have hi : nextIndex i=(⟨i.val+1,hnext⟩ : Fin (rootMemberCount r hk)) := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hnext
      rw [hi]
      have hlt := (rootMember r hk).strictMono
        (show i<(⟨i.val+1,hnext⟩ : Fin (rootMemberCount r hk)) from by change i.val< i.val+1;omega)
      have hpos : 0<(rootMember r hk ⟨i.val+1,hnext⟩).val := by
        change (rootMember r hk i).val<(rootMember r hk ⟨i.val+1,hnext⟩).val at hlt
        omega
      have hp := gramPrevIndex_val_of_pos _ hpos
      rw [rootGapEnd,dite_eq_left hnext]
      omega
    · have he : i.val+1=rootMemberCount r hk := by have hi := i.isLt;omega
      have hi : nextIndex i=(⟨0,rootMemberCount_pos r hk⟩ : Fin (rootMemberCount r hk)) := by
        apply Fin.ext
        change (i.val+1)%rootMemberCount r hk=0
        rw [he,Nat.mod_self]
      rw [hi,rootMember_zero,rootGapEnd,dite_eq_right hnext]
      exact gramPrevIndex_zero_val hk
  have hs := rootGap_start_le_end r hk i
  unfold rootGapLength
  omega

/-- Within a nonroot gap, theta is the linear predecessor of the local
class successor, with the missing zero predecessor supplied by its anchor. -/
theorem gramCanonicalEdgePerm_rootGap_val {k : ℕ} (r : Setoid (Fin k)) (hNC : Noncrossing r)
    (hk : 0< k) (i : Fin (rootMemberCount r hk)) (j : Fin (rootGapLength r hk i)) :
    (gramCanonicalEdgePerm r (rootGapEmbedding r hk i j)).val=
      (rootMember r hk i).val+(classSuccessor (rootGapSetoid r hk i) j).val := by
  change (gramPrevIndex (classSuccessor r (rootGapEmbedding r hk i j))).val=_
  rw [classSuccessor_rootGap r hNC hk]
  have hpos : 0<(rootGapEmbedding r hk i (classSuccessor (rootGapSetoid r hk i) j)).val := by
    rw [rootGapEmbedding_val]
    omega
  have hp := gramPrevIndex_val_of_pos _ hpos
  rw [rootGapEmbedding_val] at hp
  omega

noncomputable def rootAnchoredLayoutEquiv {k : ℕ} (r : Setoid (Fin k)) (hk : 0< k) :
    (Σ i : Fin (rootMemberCount r hk),Option (Fin (rootGapLength r hk i))) ≃ Fin k := by
  let e : (Σ i : Fin (rootMemberCount r hk),Option (Fin (rootGapLength r hk i))) ≃
      (Fin (rootMemberCount r hk) ⊕ (Σ i : Fin (rootMemberCount r hk),Fin (rootGapLength r hk i))) := {
    toFun := fun x => match x with
      | ⟨i,none⟩ => Sum.inl i
      | ⟨i,some j⟩ => Sum.inr ⟨i,j⟩
    invFun := fun x => match x with
      | Sum.inl i => ⟨i,none⟩
      | Sum.inr ⟨i,j⟩ => ⟨i,some j⟩
    left_inv := by rintro ⟨i,x⟩;cases x <;> rfl
    right_inv := by rintro (i|⟨i,j⟩) <;> rfl }
  exact e.trans (rootLayoutEquiv r hk)

@[simp] theorem rootAnchoredLayoutEquiv_none {k : ℕ} (r : Setoid (Fin k)) (hk : 0< k)
    (i : Fin (rootMemberCount r hk)) :
    rootAnchoredLayoutEquiv r hk ⟨i,none⟩=rootMember r hk i := rfl

@[simp] theorem rootAnchoredLayoutEquiv_some {k : ℕ} (r : Setoid (Fin k)) (hk : 0< k)
    (i : Fin (rootMemberCount r hk)) (j : Fin (rootGapLength r hk i)) :
    rootAnchoredLayoutEquiv r hk ⟨i,some j⟩=rootGapEmbedding r hk i j := rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `root_gap_cycles` -/

section

/-! # Actual theta cycles split into anchored root-gap cycles

A nonempty gap piece is the local theta permutation with its root anchor
inserted before the last local position. An empty gap is one fixed cycle.
The literal anchored layout intertwines their disjoint sum with global
theta, so the resulting cycle-cardinality decomposition is exact.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof FinitePartitionCycles FiniteNoncrossing
open FinitePermutationCycles

noncomputable def anchoredGapPerm {n : ℕ} (s : Setoid (Fin n)) : Equiv.Perm (Option (Fin n)) :=
  if hn : 0< n then insertTargetPermutation (gramCanonicalEdgePerm s) ⟨n-1,by omega⟩
  else Equiv.refl _

theorem anchoredGapPerm_cycle_card {n : ℕ} (s : Setoid (Fin n)) :
    Nat.card (Quotient (orbitSetoid (anchoredGapPerm s)))=
      if n=0 then 1 else Nat.card (Quotient (gramCanonicalEdgeSetoid s)) := by
  by_cases hn : 0< n
  · simp only [anchoredGapPerm,dite_eq_left hn,ite_eq_right (Nat.ne_of_gt hn)]
    exact insertTarget_cycle_card _ _
  · have hz : n=0 := by omega
    subst n
    rw [anchoredGapPerm,dite_eq_right (by omega),ite_eq_left rfl]
    have hle : Nat.card (Quotient (orbitSetoid (Equiv.refl (Option (Fin 0)))))≤1 :=
      Finite.card_le_one_iff_subsingleton.mpr inferInstance
    have hpos : 0< Nat.card (Quotient (orbitSetoid (Equiv.refl (Option (Fin 0))))) :=
      Finite.card_pos_iff.mpr ⟨Quotient.mk _ none⟩
    omega

theorem gramCanonicalEdgePerm_eq_last_iff {n : ℕ} (s : Setoid (Fin n)) (hn : 0< n)
    (j : Fin n) :
    gramCanonicalEdgePerm s j=(⟨n-1,by omega⟩ : Fin n) ↔ (classSuccessor s j).val=0 := by
  constructor
  · intro h
    have hh := congrArg Fin.val (gramCanonicalEdgePerm_next s j)
    rw [h] at hh
    change (n-1+1)%n=(classSuccessor s j).val at hh
    rw [show n-1+1=n by omega,Nat.mod_self] at hh
    exact hh.symm
  · intro h
    have hs : classSuccessor s j=rootIndex hn := Fin.ext h
    change gramPrevIndex (classSuccessor s j)=_
    rw [hs]
    apply Fin.ext
    exact gramPrevIndex_zero_val hn

/-- This is the actual pointwise conjugacy, proved from the literal
root/gap theta formulas rather than a proposed invariant-piece premise. -/
theorem rootAnchoredLayout_intertwines_at {k : ℕ} (r : Setoid (Fin k))
    (hNC : Noncrossing r) (hk : 0< k) (i : Fin (rootMemberCount r hk))
    (x : Option (Fin (rootGapLength r hk i))) :
    rootAnchoredLayoutEquiv r hk ⟨i,anchoredGapPerm (rootGapSetoid r hk i) x⟩=
      gramCanonicalEdgePerm r (rootAnchoredLayoutEquiv r hk ⟨i,x⟩) := by
  cases x with
  | none =>
    by_cases hn : 0< rootGapLength r hk i
    · rw [anchoredGapPerm,dite_eq_left hn,insertTargetPermutation_none]
      apply Fin.ext
      simp only [rootAnchoredLayoutEquiv_some,rootGapEmbedding_val,
        rootAnchoredLayoutEquiv_none,gramCanonicalEdgePerm_rootMember_val]
      omega
    · have hz : rootGapLength r hk i=0 := by omega
      rw [anchoredGapPerm,dite_eq_right hn]
      apply Fin.ext
      simp only [Equiv.refl_apply,rootAnchoredLayoutEquiv_none,
        gramCanonicalEdgePerm_rootMember_val,hz,Nat.add_zero]
  | some j =>
    have hn : 0< rootGapLength r hk i := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    rw [anchoredGapPerm,dite_eq_left hn,insertTargetPermutation_some]
    by_cases hs : (classSuccessor (rootGapSetoid r hk i) j).val=0
    · have ht := (gramCanonicalEdgePerm_eq_last_iff (rootGapSetoid r hk i) hn j).mpr hs
      rw [ite_eq_left ht]
      apply Fin.ext
      simp only [rootAnchoredLayoutEquiv_none,rootAnchoredLayoutEquiv_some,
        gramCanonicalEdgePerm_rootGap_val r hNC hk,hs,Nat.add_zero]
    · have ht : gramCanonicalEdgePerm (rootGapSetoid r hk i) j≠
          (⟨rootGapLength r hk i-1,by omega⟩ : Fin (rootGapLength r hk i)) :=
        fun h => hs ((gramCanonicalEdgePerm_eq_last_iff (rootGapSetoid r hk i) hn j).mp h)
      rw [ite_eq_right ht]
      have hp := gramPrevIndex_val_of_pos (classSuccessor (rootGapSetoid r hk i) j)
        (by omega : 0<(classSuccessor (rootGapSetoid r hk i) j).val)
      change (gramCanonicalEdgePerm (rootGapSetoid r hk i) j).val+1=
        (classSuccessor (rootGapSetoid r hk i) j).val at hp
      apply Fin.ext
      simp only [rootAnchoredLayoutEquiv_some,rootGapEmbedding_val,
        gramCanonicalEdgePerm_rootGap_val r hNC hk]
      omega

theorem rootAnchoredLayout_intertwines {k : ℕ} (r : Setoid (Fin k))
    (hNC : Noncrossing r) (hk : 0< k)
    (x : Σ i : Fin (rootMemberCount r hk),Option (Fin (rootGapLength r hk i))) :
    rootAnchoredLayoutEquiv r hk
        (Equiv.sigmaCongrRight (fun i => anchoredGapPerm (rootGapSetoid r hk i)) x)=
      gramCanonicalEdgePerm r (rootAnchoredLayoutEquiv r hk x) := by
  rcases x with ⟨i,x⟩
  exact rootAnchoredLayout_intertwines_at r hNC hk i x

/-- Every global theta cycle lies in exactly one actual anchored root gap.
Empty gaps contribute one fixed cycle and nonempty gaps retain their local
cycle count under the proved edge insertion. -/
theorem gramCanonical_cycles_eq_sum_gaps {k : ℕ} (r : Setoid (Fin k))
    (hNC : Noncrossing r) (hk : 0< k) :
    Nat.card (Quotient (gramCanonicalEdgeSetoid r))=
      ∑ i : Fin (rootMemberCount r hk),if rootGapLength r hk i=0 then 1 else
        Nat.card (Quotient (gramCanonicalEdgeSetoid (rootGapSetoid r hk i))) := by
  calc
    _=∑ i : Fin (rootMemberCount r hk),
        Nat.card (Quotient (orbitSetoid (anchoredGapPerm (rootGapSetoid r hk i)))) :=
      orbit_card_sigma_of_intertwines (fun i => anchoredGapPerm (rootGapSetoid r hk i))
        (gramCanonicalEdgePerm r) (rootAnchoredLayoutEquiv r hk)
        (rootAnchoredLayout_intertwines r hNC hk)
    _=_ := Finset.sum_congr rfl (fun i _ => anchoredGapPerm_cycle_card (rootGapSetoid r hk i))

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `noncrossing_euler` -/

section

/-! # Exact canonical Euler identity for every noncrossing sample partition

Actual theta cycles split into anchored root gaps. Nonempty pieces retain
their local cycle counts under edge insertion; empty pieces contribute a
fixed cycle. Strong induction, the genuine class decomposition, and literal
gap lengths therefore give C+beta=k+1. The canonical actual pairing has
zero deficit exactly for noncrossing sample partitions at positive order.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof FiniteNoncrossing

private theorem canonical_cycles_euler_aux (n : ℕ) :
    ∀ r : Setoid (Fin n),Noncrossing r → 0< n →
      Nat.card (Quotient r)+Nat.card (Quotient (gramCanonicalEdgeSetoid r))=n+1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hNC hn
    have hlocal (i : Fin (rootMemberCount r hn)) :
        (if rootGapLength r hn i=0 then 1 else
          Nat.card (Quotient (gramCanonicalEdgeSetoid (rootGapSetoid r hn i))))+
          Nat.card (Quotient (rootGapSetoid r hn i))=rootGapLength r hn i+1 := by
      by_cases hz : rootGapLength r hn i=0
      · let : IsEmpty (Fin (rootGapLength r hn i)) := by rw [hz];infer_instance
        have hc : Nat.card (Quotient (rootGapSetoid r hn i))=0 :=
          Finite.card_eq_zero_iff.mpr inferInstance
        rw [ite_eq_left hz,hc,hz]
      · have hlt : rootGapLength r hn i< n := by
          have hs := rootGap_start_le_end r hn i
          have he := rootGapEnd_le r hn i
          unfold rootGapLength
          omega
        have hh := ih (rootGapLength r hn i) hlt (rootGapSetoid r hn i)
          (rootGapSetoid_noncrossing r hNC hn i) (by omega)
        rw [ite_eq_right hz]
        omega
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (rootMemberCount r hn))))
      rfl (fun i _ => hlocal i)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hsum
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,
      ] at hsum
    have hclasses := root_quotient_card_eq_one_add_gaps r hNC hn
    have hcycles := gramCanonical_cycles_eq_sum_gaps r hNC hn
    have hlengths := sum_rootGapLength r hn
    have hroot : rootMemberCount r hn≤ n := by
      have hh := Finset.card_le_univ (rootMembers r hn)
      simpa only [rootMemberCount,Fintype.card_fin] using hh
    omega

/-- The canonical sample and edge-cycle quotients satisfy the exact
noncrossing Euler equality, rather than an assumed leading-count premise. -/
theorem gramCanonical_cycles_euler_of_noncrossing {k : ℕ} (r : Setoid (Fin k))
    (hNC : Noncrossing r) (hk : 0< k) :
    Nat.card (Quotient r)+Nat.card (Quotient (gramCanonicalEdgeSetoid r))=k+1 :=
  canonical_cycles_euler_aux k r hNC hk

theorem gramCanonical_zero_deficit_of_noncrossing {k : ℕ} (r : Setoid (Fin k))
    (hNC : Noncrossing r) (hk : 0< k) : gramDimensionDeficit (gramCanonicalPattern r)=0 :=
  (gramCanonical_zero_deficit_iff_cycles r).mpr
    (gramCanonical_cycles_euler_of_noncrossing r hNC hk)

/-- This also records the genuine converse from the already proved actual
Gram Wick geometry. It does not impose a noncrossing condition on a random
pattern as an unproved hypothesis. -/
theorem gramCanonical_zero_deficit_iff_noncrossing {k : ℕ}
    (r : Setoid (Fin k)) (hk : 0< k) :
    gramDimensionDeficit (gramCanonicalPattern r)=0 ↔ Noncrossing r := by
  constructor
  · intro hz
    exact gram_sample_noncrossing_of_zero_deficit (gramCanonicalPattern r)
      (gramCanonicalPairing r) hk hz
  · intro hNC
    exact gramCanonical_zero_deficit_of_noncrossing r hNC hk

end EllipsoidFitting.Graph.CompressedLiftGram

end
