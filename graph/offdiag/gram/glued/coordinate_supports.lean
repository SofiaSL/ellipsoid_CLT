import graph.offdiag.gram.glued.coordinate
import graph.offdiag.gram.minimal
import graph.offdiag.gram.coordinate.support_connected

/-!
# Coordinate supports

This module collects the following parts, each in its own section:

- `coordinate_colors`: Exact proper coordinate colors across literal interval gluing
- `pattern`: The actual generated pattern of two-piece original-slot gluing
- `coordinate_supports`: Literal coordinate support transport under actual interval insertion
-/

/-! ## `coordinate_colors` -/

section

/-! # Exact proper coordinate colors across literal interval gluing

Only the two ports of each original edge must receive different colors.
There is no inequality across the two interval pieces, so numerical color
coincidences are allowed without depletion factors.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramGeneratedCoordinateClassLabels {n : ℕ} (P : GramRawPairing n) (d : ℕ) :=
  {c : Quotient (gramCoordinateSetoid P)→ Fin d //
    ∀i : Fin n,c (Quotient.mk _ (i,0))≠c (Quotient.mk _ (i,1))}

noncomputable instance gramGeneratedCoordinateClassLabelsFintype {n : ℕ}
    (P : GramRawPairing n) (d : ℕ) : Fintype (GramGeneratedCoordinateClassLabels P d) :=
  Fintype.ofFinite _

noncomputable def gramCoordinateClassLabels_generatedEquiv {n d : ℕ}
    (p : GramWickPattern n) (P : GramRawPairing n) (hcoord : p.coordinate=gramCoordinateSetoid P) :
    GramCoordinateClassLabels p d ≃ GramGeneratedCoordinateClassLabels P d := by
  change {c : Quotient p.coordinate→ Fin d //
    ∀i : Fin n,c (Quotient.mk _ (i,0))≠c (Quotient.mk _ (i,1))} ≃ _
  rw [hcoord]

private theorem gluedCoordinateQuotient_inverse_local {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (c : GramCoordinateOccurrence n) :
    (gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q).symm
      (.inl (Quotient.mk _ c))=Quotient.mk _ (gramLocalCyclicCoordinate hk a hn c) := by
  apply (gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q).injective
  rw [Equiv.apply_symm_apply,gramClosedIntervalCoordinateQuotientEquiv_local]

private theorem gluedCoordinateQuotient_inverse_exterior {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (c : GramCoordinateOccurrence (k-n)) :
    (gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q).symm
      (.inr (Quotient.mk _ c))=Quotient.mk _
        (gramLocalCyclicCoordinate hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) c) := by
  apply (gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q).injective
  rw [Equiv.apply_symm_apply,gramClosedIntervalCoordinateQuotientEquiv_exterior]

noncomputable def gramClosedIntervalCoordinateColorsSplit {k n d : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (L : GramGeneratedCoordinateClassLabels (gramClosedIntervalGlue hk a hn P Q) d) :
    GramGeneratedCoordinateClassLabels P d × GramGeneratedCoordinateClassLabels Q d := by
  let E := gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q
  refine ⟨⟨fun C => L.val (E.symm (.inl C)),?_⟩,
    ⟨fun C => L.val (E.symm (.inr C)),?_⟩⟩
  · intro i h
    change L.val (E.symm (.inl (Quotient.mk _ (i,0))))=
      L.val (E.symm (.inl (Quotient.mk _ (i,1)))) at h
    dsimp only [E] at h
    rw [gluedCoordinateQuotient_inverse_local,gluedCoordinateQuotient_inverse_local] at h
    exact L.property (gramLocalCyclicEdge hk a hn i) h
  · intro i h
    change L.val (E.symm (.inr (Quotient.mk _ (i,0))))=
      L.val (E.symm (.inr (Quotient.mk _ (i,1)))) at h
    dsimp only [E] at h
    rw [gluedCoordinateQuotient_inverse_exterior,gluedCoordinateQuotient_inverse_exterior] at h
    exact L.property (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) i) h

noncomputable def gramClosedIntervalCoordinateColorsJoin {k n d : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (L : GramGeneratedCoordinateClassLabels P d × GramGeneratedCoordinateClassLabels Q d) :
    GramGeneratedCoordinateClassLabels (gramClosedIntervalGlue hk a hn P Q) d := by
  let E := gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q
  refine ⟨fun C => Sum.elim L.1.val L.2.val (E C),?_⟩
  intro i h
  by_cases hi : i∈gramLocalCyclicEdges hk a hn
  · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
    rw [←hj] at h
    change Sum.elim L.1.val L.2.val
      (E (Quotient.mk _ (gramLocalCyclicCoordinate hk a hn (j,0))))=
      Sum.elim L.1.val L.2.val
        (E (Quotient.mk _ (gramLocalCyclicCoordinate hk a hn (j,1)))) at h
    dsimp only [E] at h
    rw [gramClosedIntervalCoordinateQuotientEquiv_local,
      gramClosedIntervalCoordinateQuotientEquiv_local] at h
    exact L.1.property j h
  · have hi' : i∈gramLocalCyclicEdges hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) := by
      rw [gramLocalCyclicComplementEdges hk a hn]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi'
    rw [←hj] at h
    change Sum.elim L.1.val L.2.val
      (E (Quotient.mk _ (gramLocalCyclicCoordinate hk (gramChronologicalEdgeAt hk a n)
        (Nat.sub_le k n) (j,0))))=Sum.elim L.1.val L.2.val
      (E (Quotient.mk _ (gramLocalCyclicCoordinate hk (gramChronologicalEdgeAt hk a n)
        (Nat.sub_le k n) (j,1)))) at h
    dsimp only [E] at h
    rw [gramClosedIntervalCoordinateQuotientEquiv_exterior,
      gramClosedIntervalCoordinateQuotientEquiv_exterior] at h
    exact L.2.property j h

noncomputable def gramClosedIntervalCoordinateColorsEquiv {k n d : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    GramGeneratedCoordinateClassLabels (gramClosedIntervalGlue hk a hn P Q) d ≃
      GramGeneratedCoordinateClassLabels P d × GramGeneratedCoordinateClassLabels Q d where
  toFun := gramClosedIntervalCoordinateColorsSplit hk a hn P Q
  invFun := gramClosedIntervalCoordinateColorsJoin hk a hn P Q
  left_inv L := by
    apply Subtype.ext
    funext C
    let E := gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q
    change Sum.elim (fun A => L.val (E.symm (.inl A)))
      (fun B => L.val (E.symm (.inr B))) (E C)=L.val C
    have hs (x : Quotient (gramCoordinateSetoid P) ⊕ Quotient (gramCoordinateSetoid Q)) :
        Sum.elim (fun A => L.val (E.symm (.inl A)))
          (fun B => L.val (E.symm (.inr B))) x=L.val (E.symm x) := by
      cases x <;> rfl
    rw [hs,Equiv.symm_apply_apply]
  right_inv L := by
    apply Prod.ext
    · apply Subtype.ext
      funext C
      change Sum.elim L.1.val L.2.val
        (gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q
          ((gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q).symm (.inl C)))=L.1.val C
      rw [Equiv.apply_symm_apply]
      rfl
    · apply Subtype.ext
      funext C
      change Sum.elim L.1.val L.2.val
        (gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q
          ((gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q).symm (.inr C)))=L.2.val C
      rw [Equiv.apply_symm_apply]
      rfl

theorem gramClosedIntervalCoordinateColors_card {k n d : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    Nat.card (GramGeneratedCoordinateClassLabels (gramClosedIntervalGlue hk a hn P Q) d)=
      Nat.card (GramGeneratedCoordinateClassLabels P d)*Nat.card (GramGeneratedCoordinateClassLabels Q d) := by
  rw [Nat.card_congr (gramClosedIntervalCoordinateColorsEquiv (d := d) hk a hn P Q),Nat.card_prod]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `pattern` -/

section

/-! # The actual generated pattern of two-piece original-slot gluing

The global sample and coordinate kernels are the actual mate-generated
kernels of the checked original-color glued involution. Within-edge
coordinate distinctness is derived from the two actual original matchings.
The resulting pattern is already its generated minimum; no sample pushout,
deficit, or insertion stability is assumed by this constructor.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramClosedIntervalGluedPattern {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q) : GramWickPattern k where
  sample := gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val V.val)
  coordinate := gramCoordinateSetoid (gramClosedIntervalGlue hk a hn W.val V.val)
  coordinate_distinct := gramClosedIntervalGlue_coordinate_distinct hk a hn W.val V.val
    (fun i hi => p.coordinate_distinct i (gramCoordinateSetoid_le W hi))
    (fun i hi => q.coordinate_distinct i (gramCoordinateSetoid_le V hi))

@[simp] theorem gramClosedIntervalGluedPattern_sample {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q) :
    (gramClosedIntervalGluedPattern hk a hn p q W V).sample=
      gramSampleSetoid (gramClosedIntervalGlue hk a hn W.val V.val) := rfl

@[simp] theorem gramClosedIntervalGluedPattern_coordinate {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q) :
    (gramClosedIntervalGluedPattern hk a hn p q W V).coordinate=
      gramCoordinateSetoid (gramClosedIntervalGlue hk a hn W.val V.val) := rfl

noncomputable def gramClosedIntervalGluedPairing {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q) :
    GramPatternPairing (gramClosedIntervalGluedPattern hk a hn p q W V) := by
  refine ⟨gramClosedIntervalGlue hk a hn W.val V.val,?_⟩
  intro x
  apply Prod.ext
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (GramSampleStep.mate x))
  · exact Quotient.sound (Relation.EqvGen.rel _ _ (GramCoordinateStep.mate x))

@[simp] theorem gramClosedIntervalGluedPairing_raw {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q) :
    (gramClosedIntervalGluedPairing hk a hn p q W V).val=
      gramClosedIntervalGlue hk a hn W.val V.val := rfl

/-- Both generated kernels are actual definitional fields of this pattern. -/
theorem gramMinimalPattern_closedIntervalGlue {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q) :
    gramMinimalPattern (gramClosedIntervalGluedPairing hk a hn p q W V)=
      gramClosedIntervalGluedPattern hk a hn p q W V :=
  GramWickPattern.ext rfl rfl

noncomputable def gramClosedIntervalGluedMinimalConfiguration {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q) : GramMinimalConfiguration k :=
  ⟨gramClosedIntervalGluedPattern hk a hn p q W V,
    gramClosedIntervalGluedPairing hk a hn p q W V,
    gramMinimalPattern_closedIntervalGlue hk a hn p q W V⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `coordinate_supports` -/

section

/-! # Literal coordinate support transport under actual interval insertion

The actual generated coordinate classes of the glued original matching
split into two disjoint classes of origins. Their supports are precisely
the corresponding original edge images. These statements use no sample
pushout, clean-block stability, or deficit premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramGluedLocalCoordinateClass {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    Quotient (gramCoordinateSetoid P) ↪
      Quotient (gramCoordinateSetoid (gramClosedIntervalGlue hk a hn P Q)) where
  toFun C := (gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q).symm (.inl C)
  inj' := by
    intro C D h
    exact Sum.inl.inj ((gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q).symm.injective h)

noncomputable def gramGluedExteriorCoordinateClass {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n)) :
    Quotient (gramCoordinateSetoid Q) ↪
      Quotient (gramCoordinateSetoid (gramClosedIntervalGlue hk a hn P Q)) where
  toFun C := (gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q).symm (.inr C)
  inj' := by
    intro C D h
    exact Sum.inr.inj ((gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q).symm.injective h)

@[simp] theorem gramGluedLocalCoordinateClass_mk {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (c : GramCoordinateOccurrence n) :
    gramGluedLocalCoordinateClass hk a hn P Q (Quotient.mk _ c)=
      Quotient.mk _ (gramLocalCyclicCoordinate hk a hn c) := by
  apply (gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q).injective
  change (gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q)
    ((gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q).symm (.inl (Quotient.mk _ c)))=_
  rw [Equiv.apply_symm_apply,gramClosedIntervalCoordinateQuotientEquiv_local]

@[simp] theorem gramGluedExteriorCoordinateClass_mk {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (c : GramCoordinateOccurrence (k-n)) :
    gramGluedExteriorCoordinateClass hk a hn P Q (Quotient.mk _ c)=
      Quotient.mk _ (gramLocalCyclicCoordinate hk (gramChronologicalEdgeAt hk a n)
        (Nat.sub_le k n) c) := by
  apply (gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q).injective
  change (gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q)
    ((gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q).symm (.inr (Quotient.mk _ c)))=_
  rw [Equiv.apply_symm_apply,gramClosedIntervalCoordinateQuotientEquiv_exterior]

theorem gramGluedCoordinateClass_no_cross {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (P : GramRawPairing n) (Q : GramRawPairing (k-n))
    (C : Quotient (gramCoordinateSetoid P)) (D : Quotient (gramCoordinateSetoid Q)) :
    gramGluedLocalCoordinateClass hk a hn P Q C ≠
      gramGluedExteriorCoordinateClass hk a hn P Q D := by
  intro h
  have hh := congrArg (gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q) h
  change (gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q)
      ((gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q).symm (.inl C))=
    (gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q)
      ((gramClosedIntervalCoordinateQuotientEquiv hk a hn P Q).symm (.inr D)) at hh
  simp only [Equiv.apply_symm_apply] at hh
  cases hh

theorem gramGluedLocalCoordinateClass_support {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (C : Quotient (gramMinimalPattern W).coordinate) :
    coordinateEdgeSupport (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramGluedLocalCoordinateClass hk a hn W.val V.val C)=
      (coordinateEdgeSupport (gramMinimalPattern W) C).image (gramLocalCyclicEdge hk a hn) := by
  ext e
  constructor
  · intro he
    obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists _ _ e).mp he
    obtain ⟨c,hc⟩ := (gramClosedIntervalCoordinateEquiv hk a hn).surjective (e,u)
    cases c with
    | inl c =>
      have hraw : gramLocalCyclicCoordinate hk a hn c=(e,u) := hc
      have hclass : Quotient.mk (gramCoordinateSetoid W.val) c=C := by
        have hh := congrArg (gramClosedIntervalCoordinateQuotientEquiv hk a hn W.val V.val) hu
        change (gramClosedIntervalCoordinateQuotientEquiv hk a hn W.val V.val)
            (Quotient.mk _ (e,u))=
          (gramClosedIntervalCoordinateQuotientEquiv hk a hn W.val V.val)
            ((gramClosedIntervalCoordinateQuotientEquiv hk a hn W.val V.val).symm (.inl C)) at hh
        rw [←hraw,gramClosedIntervalCoordinateQuotientEquiv_local,Equiv.apply_symm_apply] at hh
        exact Sum.inl.inj hh
      refine Finset.mem_image.mpr ⟨c.1,?_,congrArg Prod.fst hraw⟩
      exact (mem_coordinateEdgeSupport_iff_exists _ _ c.1).mpr ⟨c.2,hclass⟩
    | inr c =>
      have hraw : gramLocalCyclicCoordinate hk (gramChronologicalEdgeAt hk a n)
        (Nat.sub_le k n) c=(e,u) := hc
      have hh := congrArg (gramClosedIntervalCoordinateQuotientEquiv hk a hn W.val V.val) hu
      change (gramClosedIntervalCoordinateQuotientEquiv hk a hn W.val V.val)
          (Quotient.mk _ (e,u))=
        (gramClosedIntervalCoordinateQuotientEquiv hk a hn W.val V.val)
          ((gramClosedIntervalCoordinateQuotientEquiv hk a hn W.val V.val).symm (.inl C)) at hh
      rw [←hraw,gramClosedIntervalCoordinateQuotientEquiv_exterior,Equiv.apply_symm_apply] at hh
      cases hh
  · intro he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists _ _ i).mp hi
    apply (mem_coordinateEdgeSupport_iff_exists _ _ _).mpr
    refine ⟨u,?_⟩
    change Quotient.mk _ (gramLocalCyclicCoordinate hk a hn (i,u))=_
    change Quotient.mk (gramCoordinateSetoid W.val) (i,u)=C at hu
    exact (gramGluedLocalCoordinateClass_mk hk a hn W.val V.val (i,u)).symm.trans
      (congrArg (gramGluedLocalCoordinateClass hk a hn W.val V.val) hu)

theorem gramGluedExteriorCoordinateClass_support {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (C : Quotient (gramMinimalPattern V).coordinate) :
    coordinateEdgeSupport (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramGluedExteriorCoordinateClass hk a hn W.val V.val C)=
      (coordinateEdgeSupport (gramMinimalPattern V) C).image
        (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)) := by
  ext e
  constructor
  · intro he
    obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists _ _ e).mp he
    obtain ⟨c,hc⟩ := (gramClosedIntervalCoordinateEquiv hk a hn).surjective (e,u)
    cases c with
    | inl c =>
      have hraw : gramLocalCyclicCoordinate hk a hn c=(e,u) := hc
      have hh := congrArg (gramClosedIntervalCoordinateQuotientEquiv hk a hn W.val V.val) hu
      change (gramClosedIntervalCoordinateQuotientEquiv hk a hn W.val V.val)
          (Quotient.mk _ (e,u))=
        (gramClosedIntervalCoordinateQuotientEquiv hk a hn W.val V.val)
          ((gramClosedIntervalCoordinateQuotientEquiv hk a hn W.val V.val).symm (.inr C)) at hh
      rw [←hraw,gramClosedIntervalCoordinateQuotientEquiv_local,Equiv.apply_symm_apply] at hh
      cases hh
    | inr c =>
      have hraw : gramLocalCyclicCoordinate hk (gramChronologicalEdgeAt hk a n)
        (Nat.sub_le k n) c=(e,u) := hc
      have hclass : Quotient.mk (gramCoordinateSetoid V.val) c=C := by
        have hh := congrArg (gramClosedIntervalCoordinateQuotientEquiv hk a hn W.val V.val) hu
        change (gramClosedIntervalCoordinateQuotientEquiv hk a hn W.val V.val)
            (Quotient.mk _ (e,u))=
          (gramClosedIntervalCoordinateQuotientEquiv hk a hn W.val V.val)
            ((gramClosedIntervalCoordinateQuotientEquiv hk a hn W.val V.val).symm (.inr C)) at hh
        rw [←hraw,gramClosedIntervalCoordinateQuotientEquiv_exterior,Equiv.apply_symm_apply] at hh
        exact Sum.inr.inj hh
      refine Finset.mem_image.mpr ⟨c.1,?_,congrArg Prod.fst hraw⟩
      exact (mem_coordinateEdgeSupport_iff_exists _ _ c.1).mpr ⟨c.2,hclass⟩
  · intro he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists _ _ i).mp hi
    apply (mem_coordinateEdgeSupport_iff_exists _ _ _).mpr
    refine ⟨u,?_⟩
    change Quotient.mk _ (gramLocalCyclicCoordinate hk (gramChronologicalEdgeAt hk a n)
      (Nat.sub_le k n) (i,u))=_
    change Quotient.mk (gramCoordinateSetoid V.val) (i,u)=C at hu
    exact (gramGluedExteriorCoordinateClass_mk hk a hn W.val V.val (i,u)).symm.trans
      (congrArg (gramGluedExteriorCoordinateClass hk a hn W.val V.val) hu)

/-- A twin pair cannot combine the two inserted pieces: every class has
an actual occurrence, while the literal edge ranges are disjoint. -/
theorem gramGluedCoordinate_support_ne_cross {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (C : Quotient (gramMinimalPattern W).coordinate)
    (D : Quotient (gramMinimalPattern V).coordinate) :
    coordinateEdgeSupport (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramGluedLocalCoordinateClass hk a hn W.val V.val C) ≠
      coordinateEdgeSupport (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramGluedExteriorCoordinateClass hk a hn W.val V.val D) := by
  intro h
  obtain ⟨i,hi⟩ := gramCoordinateSupport_nonempty (gramMinimalPattern W) C
  have hl : gramLocalCyclicEdge hk a hn i∈
      coordinateEdgeSupport (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramGluedLocalCoordinateClass hk a hn W.val V.val C) := by
    rw [gramGluedLocalCoordinateClass_support]
    exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
  rw [h,gramGluedExteriorCoordinateClass_support] at hl
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hl
  have hlocal : gramLocalCyclicEdge hk a hn i∈gramLocalCyclicEdges hk a hn :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hext : gramLocalCyclicEdge hk a hn i∈gramLocalCyclicEdges hk
      (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) := by
    rw [←he]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  rw [gramLocalCyclicComplementEdges hk a hn] at hext
  exact (Finset.mem_sdiff.mp hext).2 hlocal

theorem gramGluedLocalCoordinate_support_eq_iff {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (C D : Quotient (gramMinimalPattern W).coordinate) :
    coordinateEdgeSupport (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramGluedLocalCoordinateClass hk a hn W.val V.val C)=
      coordinateEdgeSupport (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramGluedLocalCoordinateClass hk a hn W.val V.val D) ↔
      coordinateEdgeSupport (gramMinimalPattern W) C=coordinateEdgeSupport (gramMinimalPattern W) D := by
  rw [gramGluedLocalCoordinateClass_support,gramGluedLocalCoordinateClass_support]
  constructor
  · intro h
    exact Finset.image_injective (gramLocalCyclicEdge hk a hn).injective h
  · exact congrArg (Finset.image (gramLocalCyclicEdge hk a hn))

theorem gramGluedExteriorCoordinate_support_eq_iff {k n : ℕ} (hk : 0 < k)
    (a : Fin k) (hn : n ≤ k) (p : GramWickPattern n) (q : GramWickPattern (k-n))
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (C D : Quotient (gramMinimalPattern V).coordinate) :
    coordinateEdgeSupport (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramGluedExteriorCoordinateClass hk a hn W.val V.val C)=
      coordinateEdgeSupport (gramClosedIntervalGluedPattern hk a hn p q W V)
        (gramGluedExteriorCoordinateClass hk a hn W.val V.val D) ↔
      coordinateEdgeSupport (gramMinimalPattern V) C=coordinateEdgeSupport (gramMinimalPattern V) D := by
  rw [gramGluedExteriorCoordinateClass_support,gramGluedExteriorCoordinateClass_support]
  constructor
  · intro h
    exact Finset.image_injective
      (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)).injective h
  · exact congrArg (Finset.image
      (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n)))

end EllipsoidFitting.Graph.CompressedLiftGram

end
