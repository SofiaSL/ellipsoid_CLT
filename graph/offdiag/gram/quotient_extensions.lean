import graph.offdiag.gram.wick.label_count
import graph.core.physical_circle
import graph.finite.noncrossing.root
import graph.finite.matching_sparse_count
import graph.marked.quotient_extension_encoding

/-!
# Quotient extensions

This module collects the following parts, each in its own section:

- `discovery_tree`: The actual chronological sample discovery tree of a Gram trace
- `matching_fibers`: Actual Gram Wick multiplicities split over numerical slot fibers
- `quotient_extensions`: Sparse weighted quotient extensions of actual Gram patterns
-/

/-! ## `discovery_tree` -/

section

/-! # The actual chronological sample discovery tree of a Gram trace

Every nonroot sample class has one first chronological occurrence. Its
literal incoming cyclic edge is selected. First ranks strictly increase
along selected edges. No connectedness or spanning-tree premise is used.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramSampleFirst {k : ℕ} (p : GramWickPattern k)
    (C : Quotient p.sample) : Fin k := firstAppearance p.sample id C

def gramRootSampleClass {k : ℕ} (p : GramWickPattern k) (hk : 0< k) : Quotient p.sample :=
  Quotient.mk p.sample (FiniteNoncrossing.rootIndex hk)

/-- The first physical occurrence is a genuine representative of its class. -/
theorem gramSampleFirst_class {k : ℕ} (p : GramWickPattern k) (C : Quotient p.sample) :
    Quotient.mk p.sample (gramSampleFirst p C)=C := by
  have hh := Finset.min'_mem (appearanceBlocks p.sample id C)
    (appearanceBlocks_nonempty p.sample id C)
  obtain ⟨a,ha,hc⟩ := (mem_appearanceBlocks_iff p.sample id C _).mp hh
  change a=gramSampleFirst p C at ha
  rw [←ha]
  exact hc

theorem gramSampleFirst_le {k : ℕ} (p : GramWickPattern k) (a : Fin k) :
    gramSampleFirst p (Quotient.mk p.sample a)≤ a := firstAppearance_le p.sample id a

theorem gramSampleFirst_root {k : ℕ} (p : GramWickPattern k) (hk : 0< k) :
    gramSampleFirst p (gramRootSampleClass p hk)=FiniteNoncrossing.rootIndex hk := by
  apply Fin.ext
  change (gramSampleFirst p (gramRootSampleClass p hk)).val=0
  have hh := gramSampleFirst_le p (FiniteNoncrossing.rootIndex hk)
  change (gramSampleFirst p (gramRootSampleClass p hk)).val≤0 at hh
  omega

theorem gramSampleFirst_ne_zero_iff {k : ℕ} (p : GramWickPattern k) (hk : 0< k)
    (C : Quotient p.sample) :
    (gramSampleFirst p C).val≠0 ↔ C≠gramRootSampleClass p hk := by
  constructor
  · intro hn he
    rw [he,gramSampleFirst_root] at hn
    exact hn rfl
  · intro hn hz
    have he : gramSampleFirst p C=FiniteNoncrossing.rootIndex hk := Fin.ext hz
    apply hn
    exact (gramSampleFirst_class p C).symm.trans (congrArg (Quotient.mk p.sample) he)

/-- The edge e enters the first occurrence of a nonroot sample class. The
cyclic last-to-zero edge is deliberately excluded by its literal target. -/
noncomputable def gramDiscoveryTreeEdges {k : ℕ} (p : GramWickPattern k) : Finset (Fin k) :=
  Finset.univ.filter (fun e =>
    gramSampleFirst p (Quotient.mk p.sample (nextIndex e))=nextIndex e ∧ (nextIndex e).val≠0)

theorem mem_gramDiscoveryTreeEdges {k : ℕ} (p : GramWickPattern k) (e : Fin k) :
    e∈gramDiscoveryTreeEdges p ↔
      gramSampleFirst p (Quotient.mk p.sample (nextIndex e))=nextIndex e ∧
        (nextIndex e).val≠0 := by simp only [gramDiscoveryTreeEdges,Finset.mem_filter,Finset.mem_univ,true_and]

/-- Chronological first rank strictly increases on each actual selected edge. -/
theorem gramDiscoveryTree_rank_lt {k : ℕ} (p : GramWickPattern k) (e : Fin k)
    (he : e∈gramDiscoveryTreeEdges p) :
    (gramSampleFirst p (Quotient.mk p.sample e)).val<
      (gramSampleFirst p (Quotient.mk p.sample (nextIndex e))).val := by
  have hh := (mem_gramDiscoveryTreeEdges p e).mp he
  have hf := gramSampleFirst_le p e
  have hs := traceNextIndex_successor_of_ne_zero e hh.2
  rw [hh.1]
  change (gramSampleFirst p (Quotient.mk p.sample e)).val≤ e.val at hf
  omega

/-- Two selected incoming edges with the same actual target sample class
are the same literal cyclic edge. -/
theorem gramDiscoveryTree_target_injective {k : ℕ} (p : GramWickPattern k)
    {e f : Fin k} (he : e∈gramDiscoveryTreeEdges p) (hf : f∈gramDiscoveryTreeEdges p)
    (htarget : Quotient.mk p.sample (nextIndex e)=Quotient.mk p.sample (nextIndex f)) : e=f := by
  have he' := ((mem_gramDiscoveryTreeEdges p e).mp he).1
  have hf' := ((mem_gramDiscoveryTreeEdges p f).mp hf).1
  exact traceNextIndex_injective (he'.symm.trans ((congrArg (gramSampleFirst p) htarget).trans hf'))

private theorem gramDiscoveryTree_target_ne_root {k : ℕ} (p : GramWickPattern k) (hk : 0< k)
    (e : gramDiscoveryTreeEdges p) :
    Quotient.mk p.sample (nextIndex e.val)≠gramRootSampleClass p hk := by
  apply (gramSampleFirst_ne_zero_iff p hk _).mp
  have hh := (mem_gramDiscoveryTreeEdges p e.val).mp e.property
  rw [hh.1]
  exact hh.2

/-- Actual incoming edges correspond exactly to all sample classes other
than the class of physical index zero. -/
noncomputable def gramDiscoveryTreeTargetEquiv {k : ℕ} (p : GramWickPattern k) (hk : 0< k) :
    (gramDiscoveryTreeEdges p)≃{C : Quotient p.sample // C≠gramRootSampleClass p hk} := by
  let target : gramDiscoveryTreeEdges p → {C : Quotient p.sample // C≠gramRootSampleClass p hk} :=
    fun e => ⟨Quotient.mk p.sample (nextIndex e.val),gramDiscoveryTree_target_ne_root p hk e⟩
  apply Equiv.ofBijective target
  constructor
  · intro e f h
    apply Subtype.ext
    exact gramDiscoveryTree_target_injective p e.property f.property (congrArg Subtype.val h)
  · intro C
    let j := gramSampleFirst p C.val
    have hj : j.val≠0 := (gramSampleFirst_ne_zero_iff p hk C.val).mpr C.property
    let e : Fin k := ⟨j.val-1,by have hh := j.isLt;omega⟩
    have hnext : nextIndex e=j := by
      apply Fin.ext
      change (j.val-1+1)%k=j.val
      rw [show j.val-1+1=j.val by omega,Nat.mod_eq_of_lt j.isLt]
    have he : e∈gramDiscoveryTreeEdges p := by
      apply (mem_gramDiscoveryTreeEdges p e).mpr
      rw [hnext]
      have hc : Quotient.mk p.sample j=C.val := gramSampleFirst_class p C.val
      rw [hc]
      exact ⟨rfl,hj⟩
    refine ⟨⟨e,he⟩,?_⟩
    apply Subtype.ext
    change Quotient.mk p.sample (nextIndex e)=C.val
    rw [hnext]
    exact gramSampleFirst_class p C.val

/-- There is exactly one selected incoming edge per nonroot sample class.
The count follows from actual chronology of the cyclic trace. -/
theorem gramDiscoveryTree_card {k : ℕ} (p : GramWickPattern k) (hk : 0< k) :
    (gramDiscoveryTreeEdges p).card+1=Nat.card (Quotient p.sample) := by
  let _ : Fintype (Quotient p.sample) := Fintype.ofFinite _
  have ht : (gramDiscoveryTreeEdges p).card=
      Fintype.card {C : Quotient p.sample // C≠gramRootSampleClass p hk} := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
      Nat.card_congr (gramDiscoveryTreeTargetEquiv p hk)
  have hc : Fintype.card {C : Quotient p.sample // C≠gramRootSampleClass p hk}=
      Fintype.card (Quotient p.sample)-1 := by
    rw [Fintype.card_subtype_compl (fun C : Quotient p.sample => C=gramRootSampleClass p hk)]
    simp
  have hp : 0< Fintype.card (Quotient p.sample) :=
    Fintype.card_pos_iff.mpr ⟨gramRootSampleClass p hk⟩
  rw [Nat.card_eq_fintype_card,ht,hc]
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `matching_fibers` -/

section

/-! # Actual Gram Wick multiplicities split over numerical slot fibers

The same original colored mate permutation is restricted to each genuine
sample/coordinate kernel fiber. Fixed-point-free involutions are counted
only by their excess beyond two slots, so ordinary fibers cost one.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.GramMatchingFibers
open InitialWrapHermite OriginalEstimatesProof FiniteMatchingCount

noncomputable local instance gramMatchingQuotientFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance matchingFintype {A : Type*} [Finite A] :
    Fintype (Matching A) := Fintype.ofFinite _
noncomputable local instance gramMatchingPatternPairingFintype {k : ℕ}
    (p : GramWickPattern k) : Fintype (GramPatternPairing p) := Fintype.ofFinite _

abbrev FiberIndex {k : ℕ} (p : GramWickPattern k) :=
  Quotient p.sample × Quotient p.coordinate
abbrev SlotFiber {k : ℕ} (p : GramWickPattern k) (z : FiberIndex p) :=
  {x : GramWickSlot k // gramPatternCoordinate p x.1=z}

noncomputable def fiberMatching {k : ℕ} {p : GramWickPattern k}
    (W : GramPatternPairing p) (z : FiberIndex p) : Matching (SlotFiber p z) := by
  let f : SlotFiber p z → SlotFiber p z := fun x =>
    ⟨W.val.val x.val,(W.property x.val).trans x.property⟩
  have hi : Function.Involutive f := by
    intro x
    apply Subtype.ext
    exact W.val.property.1 x.val
  refine ⟨hi.toPerm f,hi,?_⟩
  intro x hx
  have hh : W.val.val x.val=x.val := congrArg Subtype.val hx
  exact W.val.property.2 x.val (congrArg (fun y : GramWickSlot k => y.1) hh)

@[simp] theorem fiberMatching_apply_val {k : ℕ} {p : GramWickPattern k}
    (W : GramPatternPairing p) (z : FiberIndex p) (x : SlotFiber p z) :
    ((fiberMatching W z).val x).val=W.val.val x.val := rfl

noncomputable def matchingFiberCode {k : ℕ} {p : GramWickPattern k}
    (W : GramPatternPairing p) : ∀ z : FiberIndex p,Matching (SlotFiber p z) :=
  fiberMatching W

theorem matchingFiberCode_injective {k : ℕ} (p : GramWickPattern k) :
    Function.Injective (matchingFiberCode (p := p)) := by
  intro W V h
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro x
  let z := gramPatternCoordinate p x.1
  let a : SlotFiber p z := ⟨x,rfl⟩
  have he := congrArg (fun M : Matching (SlotFiber p z) => (M.val a).val) (congrFun h z)
  exact he

theorem slotFiber_card_le {k : ℕ} (p : GramWickPattern k) (z : FiberIndex p) :
    Nat.card (SlotFiber p z) ≤ 4*k := by
  have h := Nat.card_le_card_of_injective (fun x : SlotFiber p z => x.val) Subtype.val_injective
  have hc : Nat.card (GramWickSlot k)=4*k := by
    simp only [GramWickSlot,GlobalSlots,Nat.card_sigma,Nat.card_fin,GramTraceFactor,
      Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      smul_eq_mul,mul_one]
    ring
  exact h.trans_eq hc

/-- The only remaining matching cost is the actual slot-fiber excess. -/
theorem gramPatternPairing_card_le_fiber_excess {k : ℕ} (p : GramWickPattern k) :
    Nat.card (GramPatternPairing p) ≤
      (4*k)^(∑ z : FiberIndex p,(Nat.card (SlotFiber p z)-2)) := by
  classical
  by_cases hW : Nonempty (GramPatternPairing p)
  · let W := Classical.choice hW
    have hf (z : FiberIndex p) : Nat.card (Matching (SlotFiber p z)) ≤
        (4*k)^(Nat.card (SlotFiber p z)-2) := by
      cases isEmpty_or_nonempty (SlotFiber p z) with
      | inl hz =>
        let _ := hz
        have hc : Nat.card (SlotFiber p z)=0 := Nat.card_of_isEmpty
        rw [hc,Nat.zero_sub,pow_zero,Nat.card_eq_fintype_card]
        exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
      | inr hz =>
        let a := Classical.choice hz
        let b := (fiberMatching W z).val a
        have hab : a ≠ b := Ne.symm ((fiberMatching W z).property.2 a)
        exact matching_natCard_le_pool a b hab (4*k) (slotFiber_card_le p z)
    calc
      _ ≤ Nat.card (∀ z : FiberIndex p,Matching (SlotFiber p z)) :=
        Nat.card_le_card_of_injective _ (matchingFiberCode_injective p)
      _ = ∏ z : FiberIndex p,Nat.card (Matching (SlotFiber p z)) := Nat.card_pi
      _ ≤ ∏ z : FiberIndex p,(4*k)^(Nat.card (SlotFiber p z)-2) :=
        Finset.prod_le_prod (fun z _ => hf z)
      _ = _ := Finset.prod_pow_eq_pow_sum _ _ _
  · have hz : Nat.card (GramPatternPairing p)=0 := by
      rw [Nat.card_eq_zero]
      exact Or.inl (not_nonempty_iff.mp hW)
    rw [hz]
    exact Nat.zero_le _

end EllipsoidFitting.Graph.CompressedLiftGram.GramMatchingFibers

end

/-! ## `quotient_extensions` -/

section

/-! # Sparse weighted quotient extensions of actual Gram patterns

Each sample-class merge costs two dimension powers and each coordinate-class
merge costs one. A single sparse pooled anchor record recovers both genuine
kernel relations. Only additional identifications above the fixed minimum
are counted; no factor exponential in the original trace length is introduced.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.GramExtensions
open OriginalEstimatesProof

noncomputable local instance gramExtensionQuotientFintype
    {α : Type*} [Finite α] (r : Setoid α) : Fintype (Quotient r) := Fintype.ofFinite _

abbrev PooledClass {k : ℕ} (p : GramWickPattern k) :=
  Quotient p.sample ⊕ Quotient p.coordinate

noncomputable def weightedClassLoss {k : ℕ} (p0 p : GramWickPattern k) : ℕ :=
  2*(Nat.card (Quotient p0.sample)-Nat.card (Quotient p.sample))+
    (Nat.card (Quotient p0.coordinate)-Nat.card (Quotient p.coordinate))

noncomputable def extraClassLoss {k : ℕ}
    (p0 p : GramWickPattern k) : ℕ :=
  (Nat.card (Quotient p0.sample)-Nat.card (Quotient p.sample))+
    (Nat.card (Quotient p0.coordinate)-Nat.card (Quotient p.coordinate))

def pooledProjection {k : ℕ}
    (p0 p : GramWickPattern k) (hs : p0.sample ≤ p.sample) (hc : p0.coordinate ≤ p.coordinate) :
    PooledClass p0 → PooledClass p :=
  Sum.map (MinimalMarkedWick.quotientProjection hs) (MinimalMarkedWick.quotientProjection hc)

theorem pooledProjection_surjective {k : ℕ}
    (p0 p : GramWickPattern k) (hs : p0.sample ≤ p.sample) (hc : p0.coordinate ≤ p.coordinate) :
    Function.Surjective (pooledProjection p0 p hs hc) := by
  intro q
  cases q with
  | inl q =>
      obtain ⟨a,rfl⟩ := MinimalMarkedWick.quotientProjection_surjective hs q
      exact ⟨Sum.inl a,rfl⟩
  | inr q =>
      obtain ⟨a,rfl⟩ := MinimalMarkedWick.quotientProjection_surjective hc q
      exact ⟨Sum.inr a,rfl⟩

theorem pooled_class_loss_eq {k : ℕ}
    (p0 p : GramWickPattern k) (hs : p0.sample ≤ p.sample) (hc : p0.coordinate ≤ p.coordinate) :
    Nat.card (PooledClass p0)-Nat.card (PooledClass p)=extraClassLoss p0 p := by
  have hS := MinimalMarkedWick.quotient_card_antitone hs
  have hC := MinimalMarkedWick.quotient_card_antitone hc
  unfold extraClassLoss
  simp only [PooledClass,Nat.card_sum]
  omega

theorem extraClassLoss_le_weightedClassLoss {k : ℕ}
    (p0 p : GramWickPattern k) : extraClassLoss p0 p ≤ weightedClassLoss p0 p := by
  unfold extraClassLoss weightedClassLoss
  omega

abbrev BoundedPatternExtensions {k : ℕ}
    (p0 : GramWickPattern k) (e : ℕ) :=
  {p : GramWickPattern k //
    p0.sample ≤ p.sample ∧ p0.coordinate ≤ p.coordinate ∧ weightedClassLoss p0 p ≤ e}

theorem extension_projection_loss_le {k : ℕ}
    (p0 : GramWickPattern k) (e : ℕ) (P : BoundedPatternExtensions p0 e) :
    Nat.card (PooledClass p0)-Nat.card (PooledClass P.val) ≤ e :=
  (pooled_class_loss_eq p0 P.val P.property.1 P.property.2.1).le.trans
    ((extraClassLoss_le_weightedClassLoss p0 P.val).trans P.property.2.2)

/-- The support is stored once, together with its actual pooled class anchors. -/
noncomputable def extensionRecord {k : ℕ}
    (p0 : GramWickPattern k) (e : ℕ) (P : BoundedPatternExtensions p0 e) :
    SparseAnchorRecord (PooledClass p0) e :=
  ExcessAnchors.record (pooledProjection p0 P.val P.property.1 P.property.2.1)
    (pooledProjection_surjective p0 P.val P.property.1 P.property.2.1)
    e (extension_projection_loss_le p0 e P)

/-- The pointer support has exactly the extra unweighted class loss. -/
theorem extensionRecord_support_card {k : ℕ}
    (p0 : GramWickPattern k) (e : ℕ) (P : BoundedPatternExtensions p0 e) :
    (extensionRecord p0 e P).1.val.card=extraClassLoss p0 P.val := by
  change (ExcessAnchors.support
    (pooledProjection p0 P.val P.property.1 P.property.2.1)
    (pooledProjection_surjective p0 P.val P.property.1 P.property.2.1)).card = _
  rw [ExcessAnchors.support_card]
  exact pooled_class_loss_eq p0 P.val P.property.1 P.property.2.1

/-- All original sample relations are read from the sparse pooled record. -/
theorem sample_rel_iff_extensionRecord {k : ℕ}
    (p0 : GramWickPattern k) (e : ℕ) (P : BoundedPatternExtensions p0 e)
    (a b : Fin k) :
    P.val.sample.r a b ↔
      ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inl (Quotient.mk p0.sample a))=
        ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inl (Quotient.mk p0.sample b)) := by
  have hh := ExcessAnchors.lookup_record_eq_iff
    (pooledProjection p0 P.val P.property.1 P.property.2.1)
    (pooledProjection_surjective p0 P.val P.property.1 P.property.2.1)
    e (extension_projection_loss_le p0 e P)
    (Sum.inl (Quotient.mk p0.sample a)) (Sum.inl (Quotient.mk p0.sample b))
  change (ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inl (Quotient.mk p0.sample a))=
      ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inl (Quotient.mk p0.sample b))) ↔
    (Sum.inl (Quotient.mk P.val.sample a) : PooledClass P.val)=
      Sum.inl (Quotient.mk P.val.sample b) at hh
  simpa only [Sum.inl.injEq,Quotient.eq] using hh.symm

/-- All original coordinate relations are read from the same sparse record. -/
theorem coordinate_rel_iff_extensionRecord {k : ℕ}
    (p0 : GramWickPattern k) (e : ℕ) (P : BoundedPatternExtensions p0 e)
    (a b : GramCoordinateOccurrence k) :
    P.val.coordinate.r a b ↔
      ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inr (Quotient.mk p0.coordinate a))=
        ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inr (Quotient.mk p0.coordinate b)) := by
  have hh := ExcessAnchors.lookup_record_eq_iff
    (pooledProjection p0 P.val P.property.1 P.property.2.1)
    (pooledProjection_surjective p0 P.val P.property.1 P.property.2.1)
    e (extension_projection_loss_le p0 e P)
    (Sum.inr (Quotient.mk p0.coordinate a)) (Sum.inr (Quotient.mk p0.coordinate b))
  change (ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inr (Quotient.mk p0.coordinate a))=
      ExcessAnchors.lookup (extensionRecord p0 e P) (Sum.inr (Quotient.mk p0.coordinate b))) ↔
    (Sum.inr (Quotient.mk P.val.coordinate a) : PooledClass P.val)=
      Sum.inr (Quotient.mk P.val.coordinate b) at hh
  simpa only [Sum.inr.injEq,Quotient.eq] using hh.symm

theorem extensionRecord_injective {k : ℕ}
    (p0 : GramWickPattern k) (e : ℕ) : Function.Injective (extensionRecord p0 e) := by
  intro P Q hrecord
  apply Subtype.ext
  apply GramWickPattern.ext
  · apply Setoid.ext
    intro a b
    rw [sample_rel_iff_extensionRecord p0 e P,sample_rel_iff_extensionRecord p0 e Q,hrecord]
  · apply Setoid.ext
    intro a b
    rw [coordinate_rel_iff_extensionRecord p0 e P,coordinate_rel_iff_extensionRecord p0 e Q,hrecord]

/-- The exact count concerns only extensions of the fixed genuine p0. -/
theorem boundedPatternExtensions_natCard_le {k : ℕ}
    (p0 : GramWickPattern k) (e : ℕ) :
    Nat.card (BoundedPatternExtensions p0 e) ≤
      (e+1)*(max 1 (Nat.card (PooledClass p0)))^(2*e) := by
  calc
    _ ≤ Nat.card (SparseAnchorRecord (PooledClass p0) e) :=
      Nat.card_le_card_of_injective (extensionRecord p0 e) (extensionRecord_injective p0 e)
    _ ≤ _ := sparseAnchorRecord_natCard_le (PooledClass p0) e

noncomputable def occurrencePool (k : ℕ) : ℕ := 3*k

theorem pooledClass_card_le_occurrencePool {k : ℕ}
    (p0 : GramWickPattern k) : Nat.card (PooledClass p0) ≤ occurrencePool k := by
  have hS := Nat.card_le_card_of_surjective
    (Quotient.mk p0.sample) (Quotient.mk_surjective (s := p0.sample))
  have hC := Nat.card_le_card_of_surjective
    (Quotient.mk p0.coordinate) (Quotient.mk_surjective (s := p0.coordinate))
  have hh := Nat.add_le_add hS hC
  simp only [PooledClass,Nat.card_sum,Nat.card_fin,GramCoordinateOccurrence,Nat.card_prod] at hh ⊢
  dsimp only [occurrencePool]
  omega

/-- In the original occurrence pool, polynomial degree three per weighted
excess unit suffices, independently of the amount of baseline marked data. -/
theorem boundedPatternExtensions_natCard_le_pool {k : ℕ}
    (p0 : GramWickPattern k) (e : ℕ) :
    Nat.card (BoundedPatternExtensions p0 e) ≤ (max 2 (occurrencePool k))^(3*e) := by
  calc
    _ ≤ Nat.card (SparseAnchorRecord (PooledClass p0) e) :=
      Nat.card_le_card_of_injective (extensionRecord p0 e) (extensionRecord_injective p0 e)
    _ ≤ _ := ExcessAnchors.sparseAnchorRecord_natCard_le_pool (PooledClass p0) e
      (occurrencePool k) (pooledClass_card_le_occurrencePool p0)


/-- The signed Gram deficit increases by exactly the genuine weighted
class loss when a numerical kernel coarsens the fixed minimum. -/
theorem deficit_sub_eq_weightedClassLoss {k : ℕ} (p0 p : GramWickPattern k)
    (hs : p0.sample≤ p.sample) (hc : p0.coordinate≤ p.coordinate) :
    gramDimensionDeficit p-gramDimensionDeficit p0=(weightedClassLoss p0 p : ℤ) := by
  have hS := MinimalMarkedWick.quotient_card_antitone hs
  have hC := MinimalMarkedWick.quotient_card_antitone hc
  unfold gramDimensionDeficit weightedClassLoss
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.GramExtensions

end
