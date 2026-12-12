import graph.offdiag.gram.closed.interval

/-!
# Coordinate

This module collects the following parts, each in its own section:

- `coordinate_split`: The literal coordinate split for closed interval gluing
- `coordinate_kernel`: Exact generated coordinate kernel of literal interval gluing
-/

/-! ## `coordinate_split` -/

section

/-! # The literal coordinate split for closed interval gluing

The original coordinate occurrences split into the two disjoint literal
edge intervals, with the same coordinate port on each original edge.
This includes empty local or exterior words.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

def gramLocalCyclicCoordinate {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n≤ k) :
    GramCoordinateOccurrence n ↪ GramCoordinateOccurrence k where
  toFun c := (gramLocalCyclicEdge hk a hn c.1,c.2)
  inj' := by
    intro c d h
    have he : gramLocalCyclicEdge hk a hn c.1=gramLocalCyclicEdge hk a hn d.1 :=
      congrArg (fun z : GramCoordinateOccurrence k => z.1) h
    have hu : c.2=d.2 := congrArg (fun z : GramCoordinateOccurrence k => z.2) h
    exact Prod.ext ((gramLocalCyclicEdge hk a hn).injective he) hu

theorem gramLocalCyclicCoordinate_range_iff {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) (c : GramCoordinateOccurrence k) :
    (∃x,gramLocalCyclicCoordinate hk a hn x=c) ↔ c.1∈gramLocalCyclicEdges hk a hn := by
  constructor
  · rintro ⟨x,rfl⟩
    exact Finset.mem_image.mpr ⟨x.1,Finset.mem_univ _,rfl⟩
  · intro hc
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hc
    exact ⟨(i,c.2),Prod.ext hi rfl⟩

theorem gramLocalCyclicFactor_coordinate {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) (x : GramTraceFactor n) :
    gramFactorCoordinate (gramLocalCyclicFactor hk a hn x)=
      gramLocalCyclicCoordinate hk a hn (gramFactorCoordinate x) := rfl

def gramClosedIntervalCoordinateMap {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n≤ k) :
    GramCoordinateOccurrence n ⊕ GramCoordinateOccurrence (k-n) → GramCoordinateOccurrence k :=
  Sum.elim (gramLocalCyclicCoordinate hk a hn)
    (gramLocalCyclicCoordinate hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n))

theorem gramClosedIntervalCoordinateMap_injective {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) : Function.Injective (gramClosedIntervalCoordinateMap hk a hn) := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl ((gramLocalCyclicCoordinate hk a hn).injective h)
    | inr y =>
      have hx := (gramLocalCyclicCoordinate_range_iff hk a hn _).mp ⟨x,rfl⟩
      have hy := (gramLocalCyclicCoordinate_range_iff hk (gramChronologicalEdgeAt hk a n)
        (Nat.sub_le k n) _).mp ⟨y,rfl⟩
      change gramLocalCyclicCoordinate hk a hn x=
        gramLocalCyclicCoordinate hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) y at h
      rw [gramLocalCyclicComplementEdges hk a hn] at hy
      exact False.elim ((Finset.mem_sdiff.mp hy).2 (congrArg Prod.fst h ▸ hx))
  | inr x =>
    cases y with
    | inl y =>
      have hx := (gramLocalCyclicCoordinate_range_iff hk (gramChronologicalEdgeAt hk a n)
        (Nat.sub_le k n) _).mp ⟨x,rfl⟩
      have hy := (gramLocalCyclicCoordinate_range_iff hk a hn _).mp ⟨y,rfl⟩
      change gramLocalCyclicCoordinate hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) x=
        gramLocalCyclicCoordinate hk a hn y at h
      rw [gramLocalCyclicComplementEdges hk a hn] at hx
      exact False.elim ((Finset.mem_sdiff.mp hx).2 ((congrArg Prod.fst h).symm ▸ hy))
    | inr y =>
      apply congrArg Sum.inr
      exact (gramLocalCyclicCoordinate hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)).injective h

theorem gramClosedIntervalCoordinateMap_surjective {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) : Function.Surjective (gramClosedIntervalCoordinateMap hk a hn) := by
  intro c
  by_cases hc : c.1∈gramLocalCyclicEdges hk a hn
  · obtain ⟨x,hx⟩ := (gramLocalCyclicCoordinate_range_iff hk a hn c).mpr hc
    exact ⟨.inl x,hx⟩
  · have hc' : c.1∈gramLocalCyclicEdges hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) := by
      rw [gramLocalCyclicComplementEdges hk a hn]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hc⟩
    obtain ⟨x,hx⟩ := (gramLocalCyclicCoordinate_range_iff hk (gramChronologicalEdgeAt hk a n)
      (Nat.sub_le k n) c).mpr hc'
    exact ⟨.inr x,hx⟩

noncomputable def gramClosedIntervalCoordinateEquiv {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) :
    (GramCoordinateOccurrence n ⊕ GramCoordinateOccurrence (k-n)) ≃ GramCoordinateOccurrence k :=
  Equiv.ofBijective (gramClosedIntervalCoordinateMap hk a hn)
    ⟨gramClosedIntervalCoordinateMap_injective hk a hn,
      gramClosedIntervalCoordinateMap_surjective hk a hn⟩

@[simp] theorem gramClosedIntervalCoordinateEquiv_inl {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) (x : GramCoordinateOccurrence n) :
    gramClosedIntervalCoordinateEquiv hk a hn (.inl x)=gramLocalCyclicCoordinate hk a hn x := rfl

@[simp] theorem gramClosedIntervalCoordinateEquiv_inr {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) (x : GramCoordinateOccurrence (k-n)) :
    gramClosedIntervalCoordinateEquiv hk a hn (.inr x)=
      gramLocalCyclicCoordinate hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) x := rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `coordinate_kernel` -/

section

/-! # Exact generated coordinate kernel of literal interval gluing

Every original mate is in exactly one interval piece. Generated coordinate
classes therefore form the explicit disjoint sum of the two generated
coordinate quotients, including zero-length pieces. No sample-kernel or
root pushout assumption occurs.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramGluedCoordinateLabel {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n≤ k)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n)) (c : GramCoordinateOccurrence k) :
    Quotient (gramCoordinateSetoid P) ⊕ Quotient (gramCoordinateSetoid Q) :=
  match (gramClosedIntervalCoordinateEquiv hk a hn).symm c with
  | .inl x => .inl (Quotient.mk (gramCoordinateSetoid P) x)
  | .inr x => .inr (Quotient.mk (gramCoordinateSetoid Q) x)

@[simp] theorem gramGluedCoordinateLabel_local {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n≤ k)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n)) (c : GramCoordinateOccurrence n) :
    gramGluedCoordinateLabel hk a hn P Q (gramLocalCyclicCoordinate hk a hn c)=
      Sum.inl (Quotient.mk (gramCoordinateSetoid P) c) := by
  change gramGluedCoordinateLabel hk a hn P Q
    (gramClosedIntervalCoordinateEquiv hk a hn (.inl c))=_
  simp only [gramGluedCoordinateLabel,Equiv.symm_apply_apply]

@[simp] theorem gramGluedCoordinateLabel_exterior {k n : ℕ} (hk : 0 < k) (a : Fin k) (hn : n≤ k)
    (P : GramRawPairing n) (Q : GramRawPairing (k-n)) (c : GramCoordinateOccurrence (k-n)) :
    gramGluedCoordinateLabel hk a hn P Q
      (gramLocalCyclicCoordinate hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) c)=
      Sum.inr (Quotient.mk (gramCoordinateSetoid Q) c) := by
  change gramGluedCoordinateLabel hk a hn P Q
    (gramClosedIntervalCoordinateEquiv hk a hn (.inr c))=_
  simp only [gramGluedCoordinateLabel,Equiv.symm_apply_apply]

theorem gramGluedCoordinateSetoid_le_label_kernel {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    gramCoordinateSetoid (gramClosedIntervalGlue hk a hn P Q)≤
      Setoid.ker (gramGluedCoordinateLabel hk a hn P Q) := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate x =>
    obtain ⟨y,rfl⟩ := (gramClosedIntervalSlotEquiv hk a hn).surjective x
    cases y with
    | inl y =>
      change gramGluedCoordinateLabel hk a hn P Q
        (gramFactorCoordinate (gramClosedIntervalGluedPerm hk a hn P Q
          (gramLocalCyclicSlot hk a hn y)).1)=
        gramGluedCoordinateLabel hk a hn P Q
          (gramFactorCoordinate (gramLocalCyclicSlot hk a hn y).1)
      rw [gramClosedIntervalGluedPerm_local]
      change gramGluedCoordinateLabel hk a hn P Q
        (gramLocalCyclicCoordinate hk a hn (gramFactorCoordinate (P.val y).1))=
        gramGluedCoordinateLabel hk a hn P Q
          (gramLocalCyclicCoordinate hk a hn (gramFactorCoordinate y.1))
      simp only [gramGluedCoordinateLabel_local]
      exact congrArg Sum.inl (Quotient.sound
        (Relation.EqvGen.rel _ _ (GramCoordinateStep.mate y)))
    | inr y =>
      change gramGluedCoordinateLabel hk a hn P Q
        (gramFactorCoordinate (gramClosedIntervalGluedPerm hk a hn P Q
          (gramLocalCyclicSlot hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) y)).1)=
        gramGluedCoordinateLabel hk a hn P Q
          (gramFactorCoordinate (gramLocalCyclicSlot hk (gramChronologicalEdgeAt hk a n)
            (Nat.sub_le k n) y).1)
      rw [gramClosedIntervalGluedPerm_exterior]
      change gramGluedCoordinateLabel hk a hn P Q
        (gramLocalCyclicCoordinate hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)
          (gramFactorCoordinate (Q.val y).1))=
        gramGluedCoordinateLabel hk a hn P Q
          (gramLocalCyclicCoordinate hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)
            (gramFactorCoordinate y.1))
      simp only [gramGluedCoordinateLabel_exterior]
      exact congrArg Sum.inr (Quotient.sound
        (Relation.EqvGen.rel _ _ (GramCoordinateStep.mate y)))

theorem gramGluedCoordinateSetoid_local_lift {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    gramCoordinateSetoid P≤ Setoid.comap (gramLocalCyclicCoordinate hk a hn)
      (gramCoordinateSetoid (gramClosedIntervalGlue hk a hn P Q)) := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate x =>
    have hg := Relation.EqvGen.rel _ _
      (GramCoordinateStep.mate (P := gramClosedIntervalGlue hk a hn P Q)
        (gramLocalCyclicSlot hk a hn x))
    change (gramCoordinateSetoid (gramClosedIntervalGlue hk a hn P Q)).r
      (gramFactorCoordinate (gramClosedIntervalGluedPerm hk a hn P Q
        (gramLocalCyclicSlot hk a hn x)).1)
      (gramFactorCoordinate (gramLocalCyclicSlot hk a hn x).1) at hg
    rw [gramClosedIntervalGluedPerm_local] at hg
    exact hg

theorem gramGluedCoordinateSetoid_exterior_lift {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    gramCoordinateSetoid Q≤ Setoid.comap
      (gramLocalCyclicCoordinate hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n))
      (gramCoordinateSetoid (gramClosedIntervalGlue hk a hn P Q)) := by
  apply Setoid.eqvGen_le
  intro c d h
  cases h with
  | mate x =>
    have hg := Relation.EqvGen.rel _ _
      (GramCoordinateStep.mate (P := gramClosedIntervalGlue hk a hn P Q)
        (gramLocalCyclicSlot hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) x))
    change (gramCoordinateSetoid (gramClosedIntervalGlue hk a hn P Q)).r
      (gramFactorCoordinate (gramClosedIntervalGluedPerm hk a hn P Q
        (gramLocalCyclicSlot hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) x)).1)
      (gramFactorCoordinate (gramLocalCyclicSlot hk (gramChronologicalEdgeAt hk a n)
        (Nat.sub_le k n) x).1) at hg
    rw [gramClosedIntervalGluedPerm_exterior] at hg
    exact hg

/-- The reverse implication uses only generated local mate paths, rather
than independently imposed coordinate labels. -/
theorem gramGluedCoordinateLabel_kernel_le {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    Setoid.ker (gramGluedCoordinateLabel hk a hn P Q)≤
      gramCoordinateSetoid (gramClosedIntervalGlue hk a hn P Q) := by
  intro c d h
  obtain ⟨x,rfl⟩ := (gramClosedIntervalCoordinateEquiv hk a hn).surjective c
  obtain ⟨y,rfl⟩ := (gramClosedIntervalCoordinateEquiv hk a hn).surjective d
  change gramGluedCoordinateLabel hk a hn P Q (gramClosedIntervalCoordinateEquiv hk a hn x)=
    gramGluedCoordinateLabel hk a hn P Q (gramClosedIntervalCoordinateEquiv hk a hn y) at h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      simp only [gramClosedIntervalCoordinateEquiv_inl,gramGluedCoordinateLabel_local] at h
      exact gramGluedCoordinateSetoid_local_lift hk a hn P Q (Quotient.exact (Sum.inl.inj h))
    | inr y =>
      simp only [gramClosedIntervalCoordinateEquiv_inl,gramClosedIntervalCoordinateEquiv_inr,
        gramGluedCoordinateLabel_local,gramGluedCoordinateLabel_exterior] at h
      cases h
  | inr x =>
    cases y with
    | inl y =>
      simp only [gramClosedIntervalCoordinateEquiv_inl,gramClosedIntervalCoordinateEquiv_inr,
        gramGluedCoordinateLabel_local,gramGluedCoordinateLabel_exterior] at h
      cases h
    | inr y =>
      simp only [gramClosedIntervalCoordinateEquiv_inr,gramGluedCoordinateLabel_exterior] at h
      exact gramGluedCoordinateSetoid_exterior_lift hk a hn P Q (Quotient.exact (Sum.inr.inj h))

theorem gramGluedCoordinateSetoid_eq_label_kernel {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    gramCoordinateSetoid (gramClosedIntervalGlue hk a hn P Q)=
      Setoid.ker (gramGluedCoordinateLabel hk a hn P Q) :=
  le_antisymm (gramGluedCoordinateSetoid_le_label_kernel hk a hn P Q)
    (gramGluedCoordinateLabel_kernel_le hk a hn P Q)

noncomputable def gramClosedIntervalCoordinateQuotientMap {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    Quotient (gramCoordinateSetoid (gramClosedIntervalGlue hk a hn P Q)) →
      Quotient (gramCoordinateSetoid P) ⊕ Quotient (gramCoordinateSetoid Q) :=
  Quotient.lift (gramGluedCoordinateLabel hk a hn P Q)
    (fun _ _ h => gramGluedCoordinateSetoid_le_label_kernel hk a hn P Q h)

theorem gramClosedIntervalCoordinateQuotientMap_bijective {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    Function.Bijective (gramClosedIntervalCoordinateQuotientMap hk a hn P Q) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h c =>
      induction y using Quotient.inductionOn with
      | h d =>
        intro h
        apply Quotient.sound
        exact gramGluedCoordinateLabel_kernel_le hk a hn P Q h
  · intro x
    cases x with
    | inl x =>
      induction x using Quotient.inductionOn with
      | h c =>
        refine ⟨Quotient.mk _ (gramLocalCyclicCoordinate hk a hn c),?_⟩
        exact gramGluedCoordinateLabel_local hk a hn P Q c
    | inr x =>
      induction x using Quotient.inductionOn with
      | h c =>
        refine ⟨Quotient.mk _ (gramLocalCyclicCoordinate hk
          (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) c),?_⟩
        exact gramGluedCoordinateLabel_exterior hk a hn P Q c

noncomputable def gramClosedIntervalCoordinateQuotientEquiv {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    Quotient (gramCoordinateSetoid (gramClosedIntervalGlue hk a hn P Q)) ≃
      Quotient (gramCoordinateSetoid P) ⊕ Quotient (gramCoordinateSetoid Q) :=
  Equiv.ofBijective (gramClosedIntervalCoordinateQuotientMap hk a hn P Q)
    (gramClosedIntervalCoordinateQuotientMap_bijective hk a hn P Q)

@[simp] theorem gramClosedIntervalCoordinateQuotientEquiv_local {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (c : GramCoordinateOccurrence n) :
    gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q
      (Quotient.mk _ (gramLocalCyclicCoordinate hk a hn c))=
      Sum.inl (Quotient.mk (gramCoordinateSetoid P) c) := by
  change gramGluedCoordinateLabel hk a hn P Q (gramLocalCyclicCoordinate hk a hn c)=_
  exact gramGluedCoordinateLabel_local hk a hn P Q c

@[simp] theorem gramClosedIntervalCoordinateQuotientEquiv_exterior {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (c : GramCoordinateOccurrence (k-n)) :
    gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q
      (Quotient.mk _ (gramLocalCyclicCoordinate hk (gramChronologicalEdgeAt hk a n)
        (Nat.sub_le k n) c))=Sum.inr (Quotient.mk (gramCoordinateSetoid Q) c) := by
  change gramGluedCoordinateLabel hk a hn P Q
    (gramLocalCyclicCoordinate hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) c)=_
  exact gramGluedCoordinateLabel_exterior hk a hn P Q c

theorem gramClosedIntervalCoordinateClasses_card {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    Nat.card (Quotient (gramCoordinateSetoid (gramClosedIntervalGlue hk a hn P Q)))=
      Nat.card (Quotient (gramCoordinateSetoid P))+Nat.card (Quotient (gramCoordinateSetoid Q)) := by
  rw [Nat.card_congr (gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q),Nat.card_sum]

/-- Within-edge coordinate distinctness is inherited exactly from the two
inserted actual generated coordinate kernels. -/
theorem gramClosedIntervalGlue_coordinate_distinct {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (hP : ∀i : Fin n,¬(gramCoordinateSetoid P).r (i,0) (i,1))
    (hQ : ∀i : Fin (k-n),¬(gramCoordinateSetoid Q).r (i,0) (i,1))
    (i : Fin k) :
    ¬(gramCoordinateSetoid (gramClosedIntervalGlue hk a hn P Q)).r (i,0) (i,1) := by
  intro h
  have hl := gramGluedCoordinateSetoid_le_label_kernel hk a hn P Q h
  change gramGluedCoordinateLabel hk a hn P Q (i,0)=gramGluedCoordinateLabel hk a hn P Q (i,1) at hl
  by_cases hi : i∈gramLocalCyclicEdges hk a hn
  · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
    have h0 : gramLocalCyclicCoordinate hk a hn (j,0)=(i,0) := Prod.ext hj rfl
    have h1 : gramLocalCyclicCoordinate hk a hn (j,1)=(i,1) := Prod.ext hj rfl
    rw [←h0,←h1,gramGluedCoordinateLabel_local,gramGluedCoordinateLabel_local] at hl
    exact hP j (Quotient.exact (Sum.inl.inj hl))
  · have hi' : i∈gramLocalCyclicEdges hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) := by
      rw [gramLocalCyclicComplementEdges hk a hn]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi'
    have h0 : gramLocalCyclicCoordinate hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) (j,0)=(i,0) := Prod.ext hj rfl
    have h1 : gramLocalCyclicCoordinate hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) (j,1)=(i,1) := Prod.ext hj rfl
    rw [←h0,←h1,gramGluedCoordinateLabel_exterior,gramGluedCoordinateLabel_exterior] at hl
    exact hQ j (Quotient.exact (Sum.inr.inj hl))

end EllipsoidFitting.Graph.CompressedLiftGram

end
