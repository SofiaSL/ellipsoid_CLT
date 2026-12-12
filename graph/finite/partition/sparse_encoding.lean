import graph.finite.partition.opened_kernel
import graph.finite.surjection_anchors

/-!
# Sparse encoding

This module collects the following parts, each in its own section:

- `successor_transport`: Sorted cyclic class successors transport along whole-class embeddings
- `sparse_encoding`: Sparse encoding of finite partitions with a bounded class loss
-/

/-! ## `successor_transport` -/

section

/-! # Sorted cyclic class successors transport along whole-class embeddings

An increasing embedding preserves the order of a represented class. When
its image contains that entire class, the sorted fiber enumerations agree,
including the wrap from the last member to the first. Thus their cyclic
successor permutations intertwine without a noncrossing assumption.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.FinitePartitionCycles

/-- The sorted class rotation can be expressed using any proved fiber
cardinality, rather than only its syntactic cardinal value. -/
theorem classSuccessor_orderEmbOfFin {k N : ℕ} (r : Setoid (Fin k)) (C : Quotient r)
    (h : (classSet r C).card=N) (i : Fin N) :
    classSuccessor r ((classSet r C).orderEmbOfFin h i)=
      (classSet r C).orderEmbOfFin h (finRotate N i) := by
  subst N
  exact classSuccessor_coordinates r C i

theorem classSet_map_orderEmbedding {n k : ℕ} (r : Setoid (Fin k))
    (e : Fin n ↪o Fin k)
    (hclosed : ∀ a : Fin n,∀ b : Fin k,r.r (e a) b → ∃ c : Fin n,e c=b)
    (a : Fin n) :
    (classSet (Setoid.comap e r) (Quotient.mk (Setoid.comap e r) a)).map e.toEmbedding=
      classSet r (Quotient.mk r (e a)) := by
  classical
  apply Finset.ext
  intro b
  simp only [Finset.mem_map,mem_classSet]
  constructor
  · rintro ⟨c,hc,rfl⟩
    have hs : (Setoid.comap e r).r c a := Quotient.exact hc
    exact Quotient.sound (show r.r (e c) (e a) from hs)
  · intro hb
    have hr : r.r (e a) b := r.symm (Quotient.exact hb)
    obtain ⟨c,hc⟩ := hclosed a b hr
    refine ⟨c,?_,hc⟩
    apply Quotient.sound
    change r.r (e c) (e a)
    rw [hc]
    exact r.symm hr

/-- Whole represented classes have exactly the same ordered successor
before and after the literal increasing embedding. -/
theorem classSuccessor_orderEmbedding {n k : ℕ} (r : Setoid (Fin k))
    (e : Fin n ↪o Fin k)
    (hclosed : ∀ a : Fin n,∀ b : Fin k,r.r (e a) b → ∃ c : Fin n,e c=b)
    (a : Fin n) :
    classSuccessor r (e a)=e (classSuccessor (Setoid.comap e r) a) := by
  classical
  let s := Setoid.comap e r
  let C := Quotient.mk s a
  let D := Quotient.mk r (e a)
  have himage : (classSet s C).map e.toEmbedding=classSet r D :=
    classSet_map_orderEmbedding r e hclosed a
  have hcard : (classSet r D).card=(classSet s C).card := by
    rw [←himage,Finset.card_map]
  have he : ((classSet s C).orderEmbOfFin rfl).trans e=
      (classSet r D).orderEmbOfFin hcard := by
    apply Finset.orderEmbOfFin_unique' hcard
    intro j
    rw [←himage]
    exact Finset.mem_map.mpr ⟨(classSet s C).orderEmbOfFin rfl j,
      (classSet s C).orderEmbOfFin_mem rfl j,rfl⟩
  have heval (j : Fin (classSet s C).card) :
      e ((classSet s C).orderEmbOfFin rfl j)=(classSet r D).orderEmbOfFin hcard j :=
    congrArg (fun f : Fin (classSet s C).card ↪o Fin k => f j) he
  have hamem : a∈classSet s C := (mem_classSet s C a).mpr rfl
  let i := ((classSet s C).orderIsoOfFin rfl).symm ⟨a,hamem⟩
  have ha : (classSet s C).orderEmbOfFin rfl i=a :=
    congrArg Subtype.val (((classSet s C).orderIsoOfFin rfl).apply_symm_apply ⟨a,hamem⟩)
  have hs := classSuccessor_orderEmbOfFin s C rfl i
  rw [ha] at hs
  calc
    _=classSuccessor r ((classSet r D).orderEmbOfFin hcard i) := by rw [←heval,ha]
    _=(classSet r D).orderEmbOfFin hcard (finRotate (classSet s C).card i) :=
      classSuccessor_orderEmbOfFin r D hcard i
    _=e ((classSet s C).orderEmbOfFin rfl (finRotate (classSet s C).card i)) := (heval _).symm
    _=e (classSuccessor s a) := congrArg e hs.symm

end EllipsoidFitting.Graph.FinitePartitionCycles

end

/-! ## `sparse_encoding` -/

section

/-! # Sparse encoding of finite partitions with a bounded class loss

A partition losing at most e classes from the discrete partition is
recovered from at most e actual anchor pointers. This costs polynomial
data per lost class and has a singleton alphabet when e=0.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.ExcessPartitions

private instance finitePartitionSetoid (α : Type*) [Finite α] : Finite (Setoid α) := by
  apply Finite.of_injective (fun s : Setoid α => s.r)
  intro s t h
  cases s
  cases t
  cases h
  rfl

noncomputable local instance partitionQuotientFintype
    {α : Type*} [Finite α] (r : Setoid α) : Fintype (Quotient r) := Fintype.ofFinite _

abbrev BoundedClassLoss (α : Type*) (e : ℕ) :=
  {r : Setoid α // Nat.card α-Nat.card (Quotient r)≤ e}

/-- The only stored sources are the nonrepresentatives of actual classes. -/
noncomputable def record {α : Type*} [Fintype α] (e : ℕ)
    (r : BoundedClassLoss α e) : SparseAnchorRecord α e :=
  ExcessAnchors.record (Quotient.mk r.val) (Quotient.mk_surjective (s := r.val))
    e r.property

theorem record_support_card {α : Type*} [Fintype α] (e : ℕ)
    (r : BoundedClassLoss α e) :
    (record e r).1.val.card=Nat.card α-Nat.card (Quotient r.val) := by
  change (ExcessAnchors.support (Quotient.mk r.val)
    (Quotient.mk_surjective (s := r.val))).card=_
  exact ExcessAnchors.support_card _ _

/-- Looking up both actual anchor pointers recovers every original relation. -/
theorem rel_iff_record {α : Type*} [Fintype α] (e : ℕ)
    (r : BoundedClassLoss α e) (a b : α) :
    r.val.r a b ↔ ExcessAnchors.lookup (record e r) a=ExcessAnchors.lookup (record e r) b := by
  have hh := ExcessAnchors.lookup_record_eq_iff (Quotient.mk r.val)
    (Quotient.mk_surjective (s := r.val)) e r.property a b
  simpa only [record,Quotient.eq] using hh.symm

theorem record_injective {α : Type*} [Fintype α] (e : ℕ) :
    Function.Injective (record (α := α) e) := by
  intro r s h
  apply Subtype.ext
  apply Setoid.ext
  intro a b
  rw [rel_iff_record e r,rel_iff_record e s,h]

/-- No factor exponential in the ambient size is introduced. -/
theorem boundedClassLoss_natCard_le_pool (α : Type*) [Fintype α]
    (e N : ℕ) (hN : Nat.card α≤ N) :
    Nat.card (BoundedClassLoss α e)≤(max 2 N)^(3*e) := by
  calc
    _≤ Nat.card (SparseAnchorRecord α e) :=
      Nat.card_le_card_of_injective (record e) (record_injective e)
    _≤_ := ExcessAnchors.sparseAnchorRecord_natCard_le_pool α e N hN

/-- The discrete partition is the only zero-loss relation, without a
separate zero-loss branch in the encoding or alphabet. -/
theorem boundedClassLoss_zero_natCard_le_one (α : Type*) [Fintype α] :
    Nat.card (BoundedClassLoss α 0)≤1 := by
  simpa only [mul_zero,pow_zero] using
    boundedClassLoss_natCard_le_pool α 0 (Nat.card α) le_rfl

end EllipsoidFitting.Graph.OriginalEstimatesProof.ExcessPartitions

end
