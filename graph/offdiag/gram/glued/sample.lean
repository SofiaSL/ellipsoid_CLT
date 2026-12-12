import graph.offdiag.gram.glued.coordinate
import graph.pointed_label_gluing
import graph.offdiag.gram.opened

/-!
# Sample

This module collects the following parts, each in its own section:

- `sample_split`: Literal sample positions and the single shared interval root
- `sample_kernel`: The actual sample quotient after inserting a leading interval
- `sample_intersection`: The two actual sample images intersect only at the shared root
-/

/-! ## `sample_split` -/

section

/-! # Literal sample positions and the single shared interval root

The original edge positions split into the two intervals. On generated
sample classes the two interval roots are represented by one root. This
file constructs that concrete domain and its original factor labels.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

def gramClosedIntervalEdgeMap {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k) :
    Fin n ⊕ Fin (k-n) → Fin k :=
  Sum.elim (gramLocalCyclicEdge hk a hn)
    (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n))

theorem gramClosedIntervalEdgeMap_injective {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) : Function.Injective (gramClosedIntervalEdgeMap hk a hn) := by
  intro x y h
  let lift : Fin n ⊕ Fin (k-n) →
      GramCoordinateOccurrence n ⊕ GramCoordinateOccurrence (k-n) :=
    Sum.map (fun i => (i,0)) (fun i => (i,0))
  have hh : gramClosedIntervalCoordinateMap hk a hn (lift x)=
      gramClosedIntervalCoordinateMap hk a hn (lift y) := by
    cases x <;> cases y <;> exact Prod.ext h rfl
  have he := gramClosedIntervalCoordinateMap_injective hk a hn hh
  have hj := congrArg (Sum.map Prod.fst Prod.fst) he
  cases x <;> cases y <;> exact hj

theorem gramClosedIntervalEdgeMap_surjective {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) : Function.Surjective (gramClosedIntervalEdgeMap hk a hn) := by
  intro i
  obtain ⟨x,hx⟩ := gramClosedIntervalCoordinateMap_surjective hk a hn (i,0)
  cases x with
  | inl x => exact ⟨.inl x.1,congrArg Prod.fst hx⟩
  | inr x => exact ⟨.inr x.1,congrArg Prod.fst hx⟩

noncomputable def gramClosedIntervalEdgeEquiv {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) : Fin n ⊕ Fin (k-n) ≃ Fin k :=
  Equiv.ofBijective (gramClosedIntervalEdgeMap hk a hn)
    ⟨gramClosedIntervalEdgeMap_injective hk a hn,
      gramClosedIntervalEdgeMap_surjective hk a hn⟩

@[simp] theorem gramClosedIntervalEdgeEquiv_inl {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (i : Fin n) :
    gramClosedIntervalEdgeEquiv hk a hn (.inl i)=gramLocalCyclicEdge hk a hn i := rfl

@[simp] theorem gramClosedIntervalEdgeEquiv_inr {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (i : Fin (k-n)) :
    gramClosedIntervalEdgeEquiv hk a hn (.inr i)=
      gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) i := rfl

abbrev GramGluedSampleDomain {k n : ℕ} (hn0 : 0 < n) (hq0 : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :=
  SharedRootDomain (Quotient.mk (gramSampleSetoid P) (⟨0,hn0⟩ : Fin n))
    (Quotient.mk (gramSampleSetoid Q) (⟨0,hq0⟩ : Fin (k-n)))

noncomputable def gramGluedSampleLabel {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (hn0 : 0 < n) (hq0 : 0 < k-n) (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (i : Fin k) : GramGluedSampleDomain hn0 hq0 P Q :=
  match (gramClosedIntervalEdgeEquiv hk a hn).symm i with
  | .inl j => .inl (Quotient.mk (gramSampleSetoid P) j)
  | .inr j => sharedRootRight
      (Quotient.mk (gramSampleSetoid P) (⟨0,hn0⟩ : Fin n))
      (Quotient.mk (gramSampleSetoid Q) (⟨0,hq0⟩ : Fin (k-n)))
      (Quotient.mk (gramSampleSetoid Q) j)

@[simp] theorem gramGluedSampleLabel_local {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n)) (i : Fin n) :
    gramGluedSampleLabel hk a hn hn0 hq0 P Q (gramLocalCyclicEdge hk a hn i)=
      Sum.inl (Quotient.mk (gramSampleSetoid P) i) := by
  change gramGluedSampleLabel hk a hn hn0 hq0 P Q
    (gramClosedIntervalEdgeEquiv hk a hn (.inl i))=_
  simp only [gramGluedSampleLabel,Equiv.symm_apply_apply]

@[simp] theorem gramGluedSampleLabel_exterior {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n)) (i : Fin (k-n)) :
    gramGluedSampleLabel hk a hn hn0 hq0 P Q
      (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) i)=
      sharedRootRight (Quotient.mk (gramSampleSetoid P) (⟨0,hn0⟩ : Fin n))
        (Quotient.mk (gramSampleSetoid Q) (⟨0,hq0⟩ : Fin (k-n)))
        (Quotient.mk (gramSampleSetoid Q) i) := by
  change gramGluedSampleLabel hk a hn hn0 hq0 P Q
    (gramClosedIntervalEdgeEquiv hk a hn (.inr i))=_
  simp only [gramGluedSampleLabel,Equiv.symm_apply_apply]

@[simp] theorem gramGluedSampleLabel_start {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    gramGluedSampleLabel hk a hn hn0 hq0 P Q a=
      Sum.inl (Quotient.mk (gramSampleSetoid P) (⟨0,hn0⟩ : Fin n)) := by
  have hh := gramGluedSampleLabel_local hk a hn hn0 hq0 P Q (⟨0,hn0⟩ : Fin n)
  change gramGluedSampleLabel hk a hn hn0 hq0 P Q (gramChronologicalEdgeAt hk a 0)=_ at hh
  rw [gramChronologicalEdgeAt_zero] at hh
  exact hh

@[simp] theorem gramGluedSampleLabel_cut {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    gramGluedSampleLabel hk a hn hn0 hq0 P Q (gramChronologicalEdgeAt hk a n)=
      Sum.inl (Quotient.mk (gramSampleSetoid P) (⟨0,hn0⟩ : Fin n)) := by
  have hh := gramGluedSampleLabel_exterior hk a hn hn0 hq0 P Q (⟨0,hq0⟩ : Fin (k-n))
  change gramGluedSampleLabel hk a hn hn0 hq0 P Q
    (gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a n) 0)=_ at hh
  rw [gramChronologicalEdgeAt_zero,sharedRootRight_root] at hh
  exact hh

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `sample_kernel` -/

section

/-! # The actual sample quotient after inserting a leading interval

The local leading root chain joins the two literal interval boundaries.
The full generated sample quotient is then exactly the two generated
quotients with one root shared. All maps retain original edge positions.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramLocalCyclicEdge_next_setoid {k n : ℕ} (s : Setoid (Fin k))
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (hclose : s.r (gramChronologicalEdgeAt hk a n) a) (i : Fin n) :
    s.r (nextIndex (gramLocalCyclicEdge hk a hn i))
      (gramLocalCyclicEdge hk a hn (nextIndex i)) := by
  change s.r (nextIndex (gramChronologicalEdgeAt hk a i.val))
    (gramChronologicalEdgeAt hk a ((i.val+1)%n))
  rw [gramChronologicalEdgeAt_next]
  by_cases hi : i.val+1< n
  · rw [Nat.mod_eq_of_lt hi]
  · have he : i.val+1=n := by omega
    rw [he,Nat.mod_self,gramChronologicalEdgeAt_zero]
    exact hclose

theorem gramLocalCyclicFactor_sample_setoid {k n : ℕ} (s : Setoid (Fin k))
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (hclose : s.r (gramChronologicalEdgeAt hk a n) a) (x : GramTraceFactor n) :
    s.r (gramFactorSample (gramLocalCyclicFactor hk a hn x))
      (gramLocalCyclicEdge hk a hn (gramFactorSample x)) := by
  rcases x with ⟨i,u⟩
  fin_cases u
  · exact s.refl _
  · exact s.refl _
  · exact gramLocalCyclicEdge_next_setoid s hk a hn hclose i
  · exact gramLocalCyclicEdge_next_setoid s hk a hn hclose i

theorem gramGluedSampleLabel_local_next {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n)) (i : Fin n) :
    gramGluedSampleLabel hk a hn hn0 hq0 P Q
      (nextIndex (gramLocalCyclicEdge hk a hn i))=
      Sum.inl (Quotient.mk (gramSampleSetoid P) (nextIndex i)) := by
  by_cases hi : i.val+1< n
  · have he : nextIndex (gramLocalCyclicEdge hk a hn i)=
        gramLocalCyclicEdge hk a hn (nextIndex i) := by
      change nextIndex (gramChronologicalEdgeAt hk a i.val)=
        gramChronologicalEdgeAt hk a ((i.val+1)%n)
      rw [gramChronologicalEdgeAt_next,Nat.mod_eq_of_lt hi]
    rw [he,gramGluedSampleLabel_local]
  · have he : i.val+1=n := by omega
    have hz : nextIndex i=(⟨0,hn0⟩ : Fin n) := by
      apply Fin.ext
      change (i.val+1)%n=0
      rw [he,Nat.mod_self]
    change gramGluedSampleLabel hk a hn hn0 hq0 P Q
      (nextIndex (gramChronologicalEdgeAt hk a i.val))=_
    rw [gramChronologicalEdgeAt_next,he,gramGluedSampleLabel_cut,hz]

theorem gramGluedSampleLabel_exterior_next {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n)) (i : Fin (k-n)) :
    gramGluedSampleLabel hk a hn hn0 hq0 P Q
      (nextIndex (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n)
        (Nat.sub_le k n) i))=
      sharedRootRight (Quotient.mk (gramSampleSetoid P) (⟨0,hn0⟩ : Fin n))
        (Quotient.mk (gramSampleSetoid Q) (⟨0,hq0⟩ : Fin (k-n)))
        (Quotient.mk (gramSampleSetoid Q) (nextIndex i)) := by
  by_cases hi : i.val+1< k-n
  · have he : nextIndex (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n)
        (Nat.sub_le k n) i)=gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n)
          (Nat.sub_le k n) (nextIndex i) := by
      change nextIndex (gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a n) i.val)=
        gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a n) ((i.val+1)%(k-n))
      rw [gramChronologicalEdgeAt_next,Nat.mod_eq_of_lt hi]
    rw [he,gramGluedSampleLabel_exterior]
  · have he : i.val+1=k-n := by omega
    have hz : nextIndex i=(⟨0,hq0⟩ : Fin (k-n)) := by
      apply Fin.ext
      change (i.val+1)%(k-n)=0
      rw [he,Nat.mod_self]
    change gramGluedSampleLabel hk a hn hn0 hq0 P Q
      (nextIndex (gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a n) i.val))=_
    rw [gramChronologicalEdgeAt_next,he,gramChronologicalEdgeAt_add,
      Nat.add_sub_of_le hn,gramChronologicalEdgeAt_period,
      gramGluedSampleLabel_start,hz,sharedRootRight_root]

theorem gramGluedSampleLabel_local_factor {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n)) (x : GramTraceFactor n) :
    gramGluedSampleLabel hk a hn hn0 hq0 P Q
      (gramFactorSample (gramLocalCyclicFactor hk a hn x))=
      Sum.inl (Quotient.mk (gramSampleSetoid P) (gramFactorSample x)) := by
  rcases x with ⟨i,u⟩
  fin_cases u
  · exact gramGluedSampleLabel_local hk a hn hn0 hq0 P Q i
  · exact gramGluedSampleLabel_local hk a hn hn0 hq0 P Q i
  · exact gramGluedSampleLabel_local_next hk a hn hn0 hq0 P Q i
  · exact gramGluedSampleLabel_local_next hk a hn hn0 hq0 P Q i

theorem gramGluedSampleLabel_exterior_factor {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n)) (x : GramTraceFactor (k-n)) :
    gramGluedSampleLabel hk a hn hn0 hq0 P Q
      (gramFactorSample (gramLocalCyclicFactor hk (gramChronologicalEdgeAt hk a n)
        (Nat.sub_le k n) x))=
      sharedRootRight (Quotient.mk (gramSampleSetoid P) (⟨0,hn0⟩ : Fin n))
        (Quotient.mk (gramSampleSetoid Q) (⟨0,hq0⟩ : Fin (k-n)))
        (Quotient.mk (gramSampleSetoid Q) (gramFactorSample x)) := by
  rcases x with ⟨i,u⟩
  fin_cases u
  · exact gramGluedSampleLabel_exterior hk a hn hn0 hq0 P Q i
  · exact gramGluedSampleLabel_exterior hk a hn hn0 hq0 P Q i
  · exact gramGluedSampleLabel_exterior_next hk a hn hn0 hq0 P Q i
  · exact gramGluedSampleLabel_exterior_next hk a hn hn0 hq0 P Q i

theorem gramGluedSampleSetoid_le_label_kernel {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q) ≤
      Setoid.ker (gramGluedSampleLabel hk a hn hn0 hq0 P Q) := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate x =>
    obtain ⟨y,rfl⟩ := (gramClosedIntervalSlotEquiv hk a hn).surjective x
    cases y with
    | inl y =>
      change gramGluedSampleLabel hk a hn hn0 hq0 P Q
        (gramFactorSample (gramClosedIntervalGluedPerm hk a hn P Q
          (gramLocalCyclicSlot hk a hn y)).1)=_
      rw [gramClosedIntervalGluedPerm_local]
      change gramGluedSampleLabel hk a hn hn0 hq0 P Q
        (gramFactorSample (gramLocalCyclicFactor hk a hn (P.val y).1))=
        gramGluedSampleLabel hk a hn hn0 hq0 P Q
          (gramFactorSample (gramLocalCyclicFactor hk a hn y.1))
      rw [gramGluedSampleLabel_local_factor,gramGluedSampleLabel_local_factor]
      exact congrArg Sum.inl (Quotient.sound
        (Relation.EqvGen.rel _ _ (GramSampleStep.mate y)))
    | inr y =>
      change gramGluedSampleLabel hk a hn hn0 hq0 P Q
        (gramFactorSample (gramClosedIntervalGluedPerm hk a hn P Q
          (gramLocalCyclicSlot hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) y)).1)=_
      rw [gramClosedIntervalGluedPerm_exterior]
      change gramGluedSampleLabel hk a hn hn0 hq0 P Q
        (gramFactorSample (gramLocalCyclicFactor hk (gramChronologicalEdgeAt hk a n)
          (Nat.sub_le k n) (Q.val y).1))=
        gramGluedSampleLabel hk a hn hn0 hq0 P Q
          (gramFactorSample (gramLocalCyclicFactor hk (gramChronologicalEdgeAt hk a n)
            (Nat.sub_le k n) y.1))
      rw [gramGluedSampleLabel_exterior_factor,gramGluedSampleLabel_exterior_factor]
      exact congrArg (sharedRootRight
        (Quotient.mk (gramSampleSetoid P) (⟨0,hn0⟩ : Fin n))
        (Quotient.mk (gramSampleSetoid Q) (⟨0,hq0⟩ : Fin (k-n))))
        (Quotient.sound (Relation.EqvGen.rel _ _ (GramSampleStep.mate y)))

theorem gramGluedSampleSetoid_local_lift {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)).r
      (gramChronologicalEdgeAt hk a n) a) :
    gramSampleSetoid P ≤ Setoid.comap (gramLocalCyclicEdge hk a hn)
      (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)) := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate x =>
    let s := gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)
    have hg := Relation.EqvGen.rel _ _ (GramSampleStep.mate
      (P := gramClosedIntervalGlue hk a hn P Q) (gramLocalCyclicSlot hk a hn x))
    change s.r (gramFactorSample (gramClosedIntervalGluedPerm hk a hn P Q
      (gramLocalCyclicSlot hk a hn x)).1)
      (gramFactorSample (gramLocalCyclicSlot hk a hn x).1) at hg
    rw [gramClosedIntervalGluedPerm_local] at hg
    exact s.trans (s.symm (gramLocalCyclicFactor_sample_setoid s hk a hn hclose (P.val x).1))
      (s.trans hg (gramLocalCyclicFactor_sample_setoid s hk a hn hclose x.1))

theorem gramGluedSampleSetoid_exterior_lift {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)).r
      (gramChronologicalEdgeAt hk a n) a) :
    gramSampleSetoid Q ≤ Setoid.comap
      (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n))
      (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)) := by
  let s := gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)
  have hc : s.r (gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a n) (k-n))
      (gramChronologicalEdgeAt hk a n) := by
    rw [gramChronologicalEdgeAt_add,Nat.add_sub_of_le hn,gramChronologicalEdgeAt_period]
    exact s.symm hclose
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate x =>
    have hg := Relation.EqvGen.rel _ _ (GramSampleStep.mate
      (P := gramClosedIntervalGlue hk a hn P Q)
      (gramLocalCyclicSlot hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) x))
    change s.r (gramFactorSample (gramClosedIntervalGluedPerm hk a hn P Q
      (gramLocalCyclicSlot hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) x)).1)
      (gramFactorSample (gramLocalCyclicSlot hk (gramChronologicalEdgeAt hk a n)
        (Nat.sub_le k n) x).1) at hg
    rw [gramClosedIntervalGluedPerm_exterior] at hg
    exact s.trans (s.symm (gramLocalCyclicFactor_sample_setoid s hk _ _ hc (Q.val x).1))
      (s.trans hg (gramLocalCyclicFactor_sample_setoid s hk _ _ hc x.1))

theorem gramLocalCyclicFactor_opened_sample {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (x : GramTraceFactor n) :
    gramFactorSample (gramLocalCyclicFactor hk a hn x)=
      gramChronologicalEdgeAt hk a (gramFactorOpenedSample x).val := by
  rcases x with ⟨i,u⟩
  fin_cases u
  · rfl
  · rfl
  · exact gramChronologicalEdgeAt_next hk a i.val
  · exact gramChronologicalEdgeAt_next hk a i.val

theorem gramGluedOpenedSample_local_lift {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    gramOpenedSampleSetoid P ≤ Setoid.comap
      (fun i : Fin (n+1) => gramChronologicalEdgeAt hk a i.val)
      (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)) := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate x =>
    have hg := Relation.EqvGen.rel _ _ (GramSampleStep.mate
      (P := gramClosedIntervalGlue hk a hn P Q) (gramLocalCyclicSlot hk a hn x))
    change (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)).r
      (gramFactorSample (gramClosedIntervalGluedPerm hk a hn P Q
        (gramLocalCyclicSlot hk a hn x)).1)
      (gramFactorSample (gramLocalCyclicFactor hk a hn x.1)) at hg
    rw [gramClosedIntervalGluedPerm_local] at hg
    change (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)).r
      (gramFactorSample (gramLocalCyclicFactor hk a hn (P.val x).1))
      (gramFactorSample (gramLocalCyclicFactor hk a hn x.1)) at hg
    rw [gramLocalCyclicFactor_opened_sample,gramLocalCyclicFactor_opened_sample] at hg
    exact hg

/-- The shared sample root is forced by the actual inserted leading word;
the exterior is allowed to have arbitrary positive deficit. -/
theorem gramClosedIntervalGlue_root_connected_of_zero_deficit {k n : ℕ}
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n)
    (p : GramWickPattern n) (W : GramPatternPairing p)
    (hδ : gramDimensionDeficit p=0) (Q : GramRawPairing (k-n)) :
    (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val Q)).r
      (gramChronologicalEdgeAt hk a n) a := by
  have hh := gramGluedOpenedSample_local_lift hk a hn W.val Q
    (gramOpenedSample_root_connected_of_zero_deficit p W hn0 hδ)
  change (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val Q)).r
    (gramChronologicalEdgeAt hk a (0 : Fin (n+1)).val)
    (gramChronologicalEdgeAt hk a (Fin.last n).val) at hh
  simp only [Fin.val_zero,Fin.val_last,gramChronologicalEdgeAt_zero] at hh
  exact (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val Q)).symm hh

noncomputable def gramGluedSampleLocalClass {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)).r
      (gramChronologicalEdgeAt hk a n) a) :
    Quotient (gramSampleSetoid P) →
      Quotient (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)) :=
  Quotient.map (gramLocalCyclicEdge hk a hn)
    (fun _ _ h => gramGluedSampleSetoid_local_lift hk a hn P Q hclose h)

noncomputable def gramGluedSampleExteriorClass {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)).r
      (gramChronologicalEdgeAt hk a n) a) :
    Quotient (gramSampleSetoid Q) →
      Quotient (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)) :=
  Quotient.map (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n))
    (fun _ _ h => gramGluedSampleSetoid_exterior_lift hk a hn P Q hclose h)

noncomputable def gramGluedSampleClassEncode {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)).r
      (gramChronologicalEdgeAt hk a n) a) :
    GramGluedSampleDomain hn0 hq0 P Q →
      Quotient (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)) :=
  Sum.elim (gramGluedSampleLocalClass hk a hn P Q hclose)
    (fun C => gramGluedSampleExteriorClass hk a hn P Q hclose C.val)

theorem gramGluedSampleClassEncode_right {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)).r
      (gramChronologicalEdgeAt hk a n) a) (C : Quotient (gramSampleSetoid Q)) :
    gramGluedSampleClassEncode hk a hn hn0 hq0 P Q hclose
      (sharedRootRight (Quotient.mk (gramSampleSetoid P) (⟨0,hn0⟩ : Fin n))
        (Quotient.mk (gramSampleSetoid Q) (⟨0,hq0⟩ : Fin (k-n))) C)=
      gramGluedSampleExteriorClass hk a hn P Q hclose C := by
  by_cases hC : C=Quotient.mk (gramSampleSetoid Q) (⟨0,hq0⟩ : Fin (k-n))
  · subst C
    rw [sharedRootRight_root]
    change Quotient.mk _ (gramChronologicalEdgeAt hk a 0)=
      Quotient.mk _ (gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a n) 0)
    rw [gramChronologicalEdgeAt_zero,gramChronologicalEdgeAt_zero]
    exact Quotient.sound ((gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)).symm hclose)
  · simp only [sharedRootRight,dite_eq_right hC]
    rfl

theorem gramGluedSampleClassEncode_label {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)).r
      (gramChronologicalEdgeAt hk a n) a) (i : Fin k) :
    gramGluedSampleClassEncode hk a hn hn0 hq0 P Q hclose
      (gramGluedSampleLabel hk a hn hn0 hq0 P Q i)=
      Quotient.mk (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)) i := by
  obtain ⟨j,rfl⟩ := (gramClosedIntervalEdgeEquiv hk a hn).surjective i
  cases j with
  | inl j => rw [gramClosedIntervalEdgeEquiv_inl,gramGluedSampleLabel_local]; rfl
  | inr j =>
    rw [gramClosedIntervalEdgeEquiv_inr,gramGluedSampleLabel_exterior,
      gramGluedSampleClassEncode_right]
    rfl

theorem gramGluedSampleSetoid_eq_label_kernel {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)).r
      (gramChronologicalEdgeAt hk a n) a) :
    gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)=
      Setoid.ker (gramGluedSampleLabel hk a hn hn0 hq0 P Q) := by
  apply le_antisymm (gramGluedSampleSetoid_le_label_kernel hk a hn hn0 hq0 P Q)
  intro i j h
  apply Quotient.exact
  have hh := congrArg (gramGluedSampleClassEncode hk a hn hn0 hq0 P Q hclose) h
  simpa only [gramGluedSampleClassEncode_label] using hh

noncomputable def gramGluedSampleQuotientMap {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    Quotient (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)) →
      GramGluedSampleDomain hn0 hq0 P Q :=
  Quotient.lift (gramGluedSampleLabel hk a hn hn0 hq0 P Q)
    (fun _ _ h => gramGluedSampleSetoid_le_label_kernel hk a hn hn0 hq0 P Q h)

theorem gramGluedSampleQuotientMap_surjective {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    Function.Surjective (gramGluedSampleQuotientMap hk a hn hn0 hq0 P Q) := by
  intro C
  cases C with
  | inl C =>
    induction C using Quotient.inductionOn with
    | h i =>
      refine ⟨Quotient.mk _ (gramLocalCyclicEdge hk a hn i),?_⟩
      exact gramGluedSampleLabel_local hk a hn hn0 hq0 P Q i
  | inr C =>
    obtain ⟨i,hi⟩ := Quotient.exists_rep C.val
    refine ⟨Quotient.mk _ (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n)
      (Nat.sub_le k n) i),?_⟩
    change gramGluedSampleLabel hk a hn hn0 hq0 P Q
      (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) i)=_
    rw [gramGluedSampleLabel_exterior,hi]
    simp only [sharedRootRight,dite_eq_right C.property]

noncomputable def gramClosedIntervalSampleQuotientEquiv {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)).r
      (gramChronologicalEdgeAt hk a n) a) :
    Quotient (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)) ≃
      GramGluedSampleDomain hn0 hq0 P Q :=
  Equiv.ofBijective (gramGluedSampleQuotientMap hk a hn hn0 hq0 P Q) (by
    constructor
    · intro A B
      refine Quotient.inductionOn₂ A B ?_
      intro i j h
      apply Quotient.sound
      rw [gramGluedSampleSetoid_eq_label_kernel hk a hn hn0 hq0 P Q hclose]
      exact h
    · exact gramGluedSampleQuotientMap_surjective hk a hn hn0 hq0 P Q)

theorem gramClosedIntervalSampleClasses_card_of_zero_deficit {k n : ℕ}
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (p : GramWickPattern n) (W : GramPatternPairing p)
    (hδ : gramDimensionDeficit p=0) (Q : GramRawPairing (k-n)) :
    Nat.card (Quotient (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val Q)))=
      Nat.card (Quotient (gramSampleSetoid W.val))+
        Nat.card (Quotient (gramSampleSetoid Q))-1 := by
  rw [Nat.card_congr (gramClosedIntervalSampleQuotientEquiv hk a hn hn0 hq0 W.val Q
    (gramClosedIntervalGlue_root_connected_of_zero_deficit hk a hn hn0 p W hδ Q))]
  exact sharedRootDomain_card _ _

theorem gramGluedSampleLocalClass_injective {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)).r
      (gramChronologicalEdgeAt hk a n) a) :
    Function.Injective (gramGluedSampleLocalClass hk a hn P Q hclose) := by
  intro A B
  refine Quotient.inductionOn₂ A B ?_
  intro i j h
  have hh := gramGluedSampleSetoid_le_label_kernel hk a hn hn0 hq0 P Q (Quotient.exact h)
  change gramGluedSampleLabel hk a hn hn0 hq0 P Q (gramLocalCyclicEdge hk a hn i)=
    gramGluedSampleLabel hk a hn hn0 hq0 P Q (gramLocalCyclicEdge hk a hn j) at hh
  simpa only [gramGluedSampleLabel_local,Sum.inl.injEq] using hh

theorem gramGluedSampleExteriorClass_injective {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)).r
      (gramChronologicalEdgeAt hk a n) a) :
    Function.Injective (gramGluedSampleExteriorClass hk a hn P Q hclose) := by
  intro A B
  refine Quotient.inductionOn₂ A B ?_
  intro i j h
  have hh := gramGluedSampleSetoid_le_label_kernel hk a hn hn0 hq0 P Q (Quotient.exact h)
  change gramGluedSampleLabel hk a hn hn0 hq0 P Q
    (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) i)=
      gramGluedSampleLabel hk a hn hn0 hq0 P Q
        (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) j) at hh
  rw [gramGluedSampleLabel_exterior,gramGluedSampleLabel_exterior] at hh
  exact sharedRootRight_injective _ _ hh

noncomputable def gramClosedIntervalSampleLabelsEquiv_of_zero_deficit {k n m : ℕ}
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (p : GramWickPattern n) (W : GramPatternPairing p)
    (hδ : gramDimensionDeficit p=0) (Q : GramRawPairing (k-n)) :
    (Quotient (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val Q)) → Fin m) ≃
      SharedRootLabels (Quotient.mk (gramSampleSetoid W.val) (⟨0,hn0⟩ : Fin n))
        (Quotient.mk (gramSampleSetoid Q) (⟨0,hq0⟩ : Fin (k-n))) (Fin m) :=
  (Equiv.arrowCongr (gramClosedIntervalSampleQuotientEquiv hk a hn hn0 hq0 W.val Q
    (gramClosedIntervalGlue_root_connected_of_zero_deficit hk a hn hn0 p W hδ Q))
      (Equiv.refl (Fin m))).trans (sharedRootDomainLabelEquiv _ _)

/-- The exterior retains all its arbitrary sample labels. The local
contribution supplies only the nonroot classes, even when m=0. -/
theorem gramClosedIntervalSampleLabels_card_of_zero_deficit {k n m : ℕ}
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (p : GramWickPattern n) (W : GramPatternPairing p)
    (hδ : gramDimensionDeficit p=0) (Q : GramRawPairing (k-n)) :
    Nat.card (Quotient (gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val Q)) → Fin m)=
      m^(Nat.card (Quotient (gramSampleSetoid W.val))-1)*
        m^Nat.card (Quotient (gramSampleSetoid Q)) := by
  rw [Nat.card_congr (gramClosedIntervalSampleLabelsEquiv_of_zero_deficit
    (m := m) hk a hn hn0 hq0 p W hδ Q),sharedRootLabels_card,Nat.card_fin]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `sample_intersection` -/

section

/-! # The two actual sample images intersect only at the shared root -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem gramGluedSampleQuotientMap_localClass {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)).r
      (gramChronologicalEdgeAt hk a n) a) (C : Quotient (gramSampleSetoid P)) :
    gramGluedSampleQuotientMap hk a hn hn0 hq0 P Q
      (gramGluedSampleLocalClass hk a hn P Q hclose C)=Sum.inl C := by
  induction C using Quotient.inductionOn with
  | h i => exact gramGluedSampleLabel_local hk a hn hn0 hq0 P Q i

theorem gramGluedSampleQuotientMap_exteriorClass {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)).r
      (gramChronologicalEdgeAt hk a n) a) (C : Quotient (gramSampleSetoid Q)) :
    gramGluedSampleQuotientMap hk a hn hn0 hq0 P Q
      (gramGluedSampleExteriorClass hk a hn P Q hclose C)=
      sharedRootRight (Quotient.mk (gramSampleSetoid P) (⟨0,hn0⟩ : Fin n))
        (Quotient.mk (gramSampleSetoid Q) (⟨0,hq0⟩ : Fin (k-n))) C := by
  induction C using Quotient.inductionOn with
  | h i => exact gramGluedSampleLabel_exterior hk a hn hn0 hq0 P Q i

/-- No extra local/exterior sample coalescence is introduced by the
original mates. Both named roots refer to exactly one global class. -/
theorem gramGluedSampleLocalClass_eq_exteriorClass_iff {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (hclose : (gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)).r
      (gramChronologicalEdgeAt hk a n) a)
    (C : Quotient (gramSampleSetoid P)) (D : Quotient (gramSampleSetoid Q)) :
    gramGluedSampleLocalClass hk a hn P Q hclose C=
      gramGluedSampleExteriorClass hk a hn P Q hclose D ↔
      C=Quotient.mk (gramSampleSetoid P) (⟨0,hn0⟩ : Fin n) ∧
        D=Quotient.mk (gramSampleSetoid Q) (⟨0,hq0⟩ : Fin (k-n)) := by
  constructor
  · intro h
    have hh := congrArg (gramGluedSampleQuotientMap hk a hn hn0 hq0 P Q) h
    rw [gramGluedSampleQuotientMap_localClass,gramGluedSampleQuotientMap_exteriorClass] at hh
    exact (sharedRoot_inl_eq_right _ _ C D).mp hh
  · rintro ⟨rfl,rfl⟩
    change Quotient.mk _ (gramChronologicalEdgeAt hk a 0)=
      Quotient.mk _ (gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a n) 0)
    rw [gramChronologicalEdgeAt_zero,gramChronologicalEdgeAt_zero]
    exact Quotient.sound ((gramSampleSetoid (gramClosedIntervalGlue hk a hn P Q)).symm hclose)

end EllipsoidFitting.Graph.CompressedLiftGram

end
