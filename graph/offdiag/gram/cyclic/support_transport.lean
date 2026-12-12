import graph.offdiag.gram.cyclic.permutation_uniqueness
import graph.offdiag.gram.coordinate.support_connected

/-!
# Support transport

This module collects the following parts, each in its own section:

- `root_count`: Exact weighted cyclic root counting for actual Gram configurations
- `port_multiplicity`: Cyclic root counting with literal port multiplicity
- `support_transport`: Actual support and sample-degree transport under cyclic reindexing
-/

/-! ## `root_count` -/

section

/-! # Exact weighted cyclic root counting for actual Gram configurations

Reindexing is a literal bijection on the original mate configurations.
Double counting retains the old root index and therefore applies also to
periodic configurations. Instantiation requires an actually equivariant
mark set; rooted discovery-tree marks do not automatically satisfy it.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- Rotate so that new position zero is the selected old position. -/
def gramMinimalRotate {k : ℕ} (s : Fin k) :
    GramMinimalConfiguration k ≃ GramMinimalConfiguration k :=
  gramMinimalConfigurationCyclicEquiv (finCycle s) (finCycle_nextIndex s)

/-- Equivariance is asserted on literal actual configurations, rather than
on an abstract unrooted scheme with potentially nontrivial stabilizers. -/
def GramCyclicMarks {k : ℕ} [NeZero k]
    (marks : GramMinimalConfiguration k → Finset (Fin k)) : Prop :=
  ∀ (A : GramMinimalConfiguration k) (s : Fin k),
    s∈marks A ↔ (0 : Fin k)∈marks (gramMinimalRotate s A)

theorem gramMinimalRotate_colorWeight {k : ℕ} (s : Fin k)
    (A : GramMinimalConfiguration k) (d m : ℕ) :
    gramMinimalColorWeight (gramMinimalRotate s A) d m=gramMinimalColorWeight A d m :=
  gramMinimalColorWeight_reindex A (finCycle s) (finCycle_nextIndex s) d m

/-- No free cyclic action hypothesis is used. Every selected old root
is counted once, including on a periodic original diagram. -/
theorem gram_actual_cyclic_weighted_root_count {k : ℕ} [NeZero k]
    (marks : GramMinimalConfiguration k → Finset (Fin k)) (hm : GramCyclicMarks marks)
    (d m : ℕ) :
    (∑ A : GramMinimalConfiguration k,(marks A).card*gramMinimalColorWeight A d m)=
      (k : ℝ)*∑ A : GramMinimalConfiguration k,
        if (0 : Fin k)∈marks A then gramMinimalColorWeight A d m else 0 := by
  classical
  have heach (s : Fin k) :
      (∑ A : GramMinimalConfiguration k,if s∈marks A then gramMinimalColorWeight A d m else 0)=
        ∑ A : GramMinimalConfiguration k,
          if (0 : Fin k)∈marks A then gramMinimalColorWeight A d m else 0 := by
    calc
      _=∑ A : GramMinimalConfiguration k,
          if (0 : Fin k)∈marks (gramMinimalRotate s A)
          then gramMinimalColorWeight (gramMinimalRotate s A) d m else 0 := by
        apply Finset.sum_congr rfl
        intro A _
        rw [gramMinimalRotate_colorWeight]
        simp only [←hm A s]
      _=_ := Equiv.sum_comp (gramMinimalRotate s)
        (fun A : GramMinimalConfiguration k =>
          if (0 : Fin k)∈marks A then gramMinimalColorWeight A d m else 0)
  calc
    _=∑ A : GramMinimalConfiguration k,∑ s : Fin k,
        if s∈marks A then gramMinimalColorWeight A d m else 0 := by
      apply Finset.sum_congr rfl
      intro A _
      rw [←Finset.sum_filter]
      simp
    _=∑ s : Fin k,∑ A : GramMinimalConfiguration k,
        if s∈marks A then gramMinimalColorWeight A d m else 0 := Finset.sum_comm
    _=∑ _s : Fin k,∑ A : GramMinimalConfiguration k,
        if (0 : Fin k)∈marks A then gramMinimalColorWeight A d m else 0 :=
      Finset.sum_congr rfl (fun s _ => heach s)
    _=_ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `port_multiplicity` -/

section

/-! # Cyclic root counting with literal port multiplicity

Several actual selected Gaussian endpoint ports may lie at the same
original edge position. Keeping their multiplicity preserves the exact
rooting factor when insertion separates such coincident marked positions.
No free cyclic action or arbitrary choice of a distinguished port is used.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- The total number of selected literal ports is counted, even when two
ports project to the same original cyclic position. -/
theorem gram_actual_cyclic_port_root_count {k : ℕ} [NeZero k]
    (ports : GramMinimalConfiguration k → Fin k → ℕ)
    (hp : ∀ (A : GramMinimalConfiguration k) (s : Fin k),
      ports A s=ports (gramMinimalRotate s A) 0) (d m : ℕ) :
    (∑ A : GramMinimalConfiguration k,(∑ s : Fin k,ports A s : ℕ)*gramMinimalColorWeight A d m)=
      (k : ℝ)*∑ A : GramMinimalConfiguration k,(ports A 0 : ℝ)*gramMinimalColorWeight A d m := by
  have heach (s : Fin k) :
      (∑ A : GramMinimalConfiguration k,(ports A s : ℝ)*gramMinimalColorWeight A d m)=
        ∑ A : GramMinimalConfiguration k,(ports A 0 : ℝ)*gramMinimalColorWeight A d m := by
    calc
      _=∑ A : GramMinimalConfiguration k,(ports (gramMinimalRotate s A) 0 : ℝ)*
          gramMinimalColorWeight (gramMinimalRotate s A) d m := by
        apply Finset.sum_congr rfl
        intro A _
        rw [gramMinimalRotate_colorWeight,←hp A s]
      _=_ := Equiv.sum_comp (gramMinimalRotate s)
        (fun A : GramMinimalConfiguration k => (ports A 0 : ℝ)*gramMinimalColorWeight A d m)
  calc
    _=∑ A : GramMinimalConfiguration k,∑ s : Fin k,
        (ports A s : ℝ)*gramMinimalColorWeight A d m := by
      simp only [Nat.cast_sum,Finset.sum_mul]
    _=∑ s : Fin k,∑ A : GramMinimalConfiguration k,
        (ports A s : ℝ)*gramMinimalColorWeight A d m := Finset.sum_comm
    _=∑ _s : Fin k,∑ A : GramMinimalConfiguration k,
        (ports A 0 : ℝ)*gramMinimalColorWeight A d m :=
      Finset.sum_congr rfl (fun s _ => heach s)
    _=_ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `support_transport` -/

section

/-! # Actual support and sample-degree transport under cyclic reindexing

The formulas retain literal original edges and the generated sample and
coordinate quotient equivalences. They apply to intrinsic support geometry
without selecting a chronological discovery tree.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramCyclicCoordinateSupport_mem {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (C : Quotient (p.cyclicReindex e).coordinate) (i : Fin k) :
    i∈coordinateEdgeSupport (p.cyclicReindex e) C ↔
      e i∈coordinateEdgeSupport p (p.cyclicCoordinateEquiv e C) := by
  rw [mem_coordinateEdgeSupport_iff_exists,mem_coordinateEdgeSupport_iff_exists]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,congrArg (p.cyclicCoordinateEquiv e) hu⟩
  · rintro ⟨u,hu⟩
    exact ⟨u,(p.cyclicCoordinateEquiv e).injective hu⟩

theorem gramCyclicSampleClass_eq_iff {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (S : Quotient (p.cyclicReindex e).sample) (i : Fin k) :
    Quotient.mk (p.cyclicReindex e).sample i=S ↔
      Quotient.mk p.sample (e i)=p.cyclicSampleEquiv e S :=
  (p.cyclicSampleEquiv e).injective.eq_iff.symm

/-- Incidences count sample loops twice on both sides. -/
theorem gramSampleDegree_cyclicReindex {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀i,e (nextIndex i)=nextIndex (e i))
    (F G : Finset (Fin k)) (hF : ∀i,i∈F ↔ e i∈G)
    (S : Quotient (p.cyclicReindex e).sample) :
    gramSampleDegree (p.cyclicReindex e) F S=
      gramSampleDegree p G (p.cyclicSampleEquiv e S) := by
  unfold gramSampleDegree
  calc
    _=∑ i : Fin k,if e i∈G then
        (if Quotient.mk p.sample (e i)=p.cyclicSampleEquiv e S then 1 else 0)+
        (if Quotient.mk p.sample (nextIndex (e i))=p.cyclicSampleEquiv e S then 1 else 0)
        else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [hF i,gramCyclicSampleClass_eq_iff,he i]
    _=_ := Equiv.sum_comp e (fun j : Fin k => if j∈G then
      (if Quotient.mk p.sample j=p.cyclicSampleEquiv e S then (1 : ℕ) else 0)+
      (if Quotient.mk p.sample (nextIndex j)=p.cyclicSampleEquiv e S then 1 else 0) else 0)

theorem gramCoordinateSampleDegree_cyclicReindex {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀i,e (nextIndex i)=nextIndex (e i))
    (C : Quotient (p.cyclicReindex e).coordinate) (S : Quotient (p.cyclicReindex e).sample) :
    gramSampleDegree (p.cyclicReindex e) (coordinateEdgeSupport (p.cyclicReindex e) C) S=
      gramSampleDegree p (coordinateEdgeSupport p (p.cyclicCoordinateEquiv e C))
        (p.cyclicSampleEquiv e S) :=
  gramSampleDegree_cyclicReindex p e he _ _ (gramCyclicCoordinateSupport_mem p e C) S

/-- Cyclic transport carries every generated support path, not merely its
individual endpoint incidences. -/
theorem gramSupportSampleSetoid_cyclic_forward {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀i,e (nextIndex i)=nextIndex (e i))
    (F G : Finset (Fin k)) (hF : ∀i,i∈F ↔ e i∈G) :
    gramSupportSampleSetoid (p.cyclicReindex e) F ≤
      Setoid.comap (p.cyclicSampleEquiv e) (gramSupportSampleSetoid p G) := by
  apply Setoid.eqvGen_le
  intro S T h
  cases h with
  | edge i hi =>
    change Relation.EqvGen (GramSupportSampleStep p G)
      (Quotient.mk p.sample (e i)) (Quotient.mk p.sample (e (nextIndex i)))
    rw [he i]
    exact Relation.EqvGen.rel _ _ (GramSupportSampleStep.edge (e i) ((hF i).mp hi))

theorem gramSupportSampleSetoid_cyclic_backward {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀i,e (nextIndex i)=nextIndex (e i))
    (F G : Finset (Fin k)) (hF : ∀i,i∈F ↔ e i∈G) :
    gramSupportSampleSetoid p G ≤
      Setoid.comap (p.cyclicSampleEquiv e).symm
        (gramSupportSampleSetoid (p.cyclicReindex e) F) := by
  apply Setoid.eqvGen_le
  intro S T h
  cases h with
  | edge i hi =>
    change Relation.EqvGen (GramSupportSampleStep (p.cyclicReindex e) F)
      (Quotient.mk (p.cyclicReindex e).sample (e.symm i))
      (Quotient.mk (p.cyclicReindex e).sample (e.symm (nextIndex i)))
    rw [gramReindex_symm_next e he i]
    have hh : e.symm i∈F := (hF (e.symm i)).mpr (by simpa only [Equiv.apply_symm_apply] using hi)
    exact Relation.EqvGen.rel _ _ (GramSupportSampleStep.edge (e.symm i) hh)

theorem gramSupportConnected_cyclicReindex {k : ℕ} (p : GramWickPattern k)
    (e : Equiv.Perm (Fin k)) (he : ∀i,e (nextIndex i)=nextIndex (e i))
    (F G : Finset (Fin k)) (hF : ∀i,i∈F ↔ e i∈G)
    (hG : GramSupportConnected p G) : GramSupportConnected (p.cyclicReindex e) F := by
  intro S hS T hT
  have hs : p.cyclicSampleEquiv e S∈gramActiveSamples p G := by
    apply (mem_gramActiveSamples p G _).mpr
    rw [←gramSampleDegree_cyclicReindex p e he F G hF S]
    exact (mem_gramActiveSamples _ F S).mp hS
  have ht : p.cyclicSampleEquiv e T∈gramActiveSamples p G := by
    apply (mem_gramActiveSamples p G _).mpr
    rw [←gramSampleDegree_cyclicReindex p e he F G hF T]
    exact (mem_gramActiveSamples _ F T).mp hT
  have hh := gramSupportSampleSetoid_cyclic_backward p e he F G hF (hG _ hs _ ht)
  change (gramSupportSampleSetoid (p.cyclicReindex e) F).r
    ((p.cyclicSampleEquiv e).symm (p.cyclicSampleEquiv e S))
    ((p.cyclicSampleEquiv e).symm (p.cyclicSampleEquiv e T)) at hh
  simpa only [Equiv.symm_apply_apply] using hh


end EllipsoidFitting.Graph.CompressedLiftGram

end
