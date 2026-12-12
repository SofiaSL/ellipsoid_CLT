import graph.offdiag.gram.restricted.coordinate_partition
import graph.offdiag.gram.pairing_fiber_uniqueness

/-! # Actual coordinate-class transport from a common non-tree restriction

At a fixed sample partition, identical coordinate relations on literal
non-tree ports give a genuine equivalence of full coordinate classes.
The checked even-support tree kernel then shows that corresponding classes
occupy exactly the same physical Gram edges. No global decoder or zero-defect
hypothesis is used.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- The physical discovery pool depends only on the actual sample relation. -/
theorem gramDiscoveryTreeEdges_eq_of_sample_eq {k : ℕ}
    (p q : GramWickPattern k) (hs : p.sample=q.sample) :
    gramDiscoveryTreeEdges p=gramDiscoveryTreeEdges q := by
  cases p
  cases q
  cases hs
  rfl

/-- Both projections use one fixed literal non-tree port pool. -/
def gramCoordinateProjectionOn {k : ℕ} (p q : GramWickPattern k) :
    GramNonTreeCoordinateOccurrence p → Quotient q.coordinate :=
  fun a => Quotient.mk q.coordinate a.val

theorem gramCoordinateProjectionOn_surjective {k : ℕ}
    (p q : GramWickPattern k) (V : GramPatternPairing q) (hs : p.sample=q.sample) :
    Function.Surjective (gramCoordinateProjectionOn p q) := by
  intro C
  let a := gramNonTreeCoordinateAnchor q V C
  have ha : a.val.1∉gramDiscoveryTreeEdges p := by
    rw [gramDiscoveryTreeEdges_eq_of_sample_eq p q hs]
    exact a.property
  exact ⟨⟨a.val,ha⟩,gramNonTreeCoordinateAnchor_class q V C⟩

def GramCommonNonTreeRelations {k : ℕ} (p q : GramWickPattern k) : Prop :=
  ∀ a b : GramNonTreeCoordinateOccurrence p,
    p.coordinate.r a.val b.val ↔ q.coordinate.r a.val b.val

/-- The image of a class is read from any actual non-tree representative. -/
noncomputable def gramRestrictedClassMap {k : ℕ}
    (p q : GramWickPattern k) (W : GramPatternPairing p) :
    Quotient p.coordinate → Quotient q.coordinate :=
  fun C => Quotient.mk q.coordinate (gramNonTreeCoordinateAnchor p W C).val

theorem gramRestrictedClassMap_nonTree {k : ℕ}
    (p q : GramWickPattern k) (W : GramPatternPairing p)
    (hr : GramCommonNonTreeRelations p q) (a : GramNonTreeCoordinateOccurrence p) :
    gramRestrictedClassMap p q W (Quotient.mk p.coordinate a.val)=
      Quotient.mk q.coordinate a.val := by
  have hp : p.coordinate.r
      (gramNonTreeCoordinateAnchor p W (Quotient.mk p.coordinate a.val)).val a.val :=
    Quotient.exact (gramNonTreeCoordinateAnchor_class p W _)
  exact Quotient.sound ((hr _ a).mp hp)

theorem gramRestrictedClassMap_injective {k : ℕ}
    (p q : GramWickPattern k) (W : GramPatternPairing p)
    (hr : GramCommonNonTreeRelations p q) :
    Function.Injective (gramRestrictedClassMap p q W) := by
  intro C D h
  have hq : q.coordinate.r (gramNonTreeCoordinateAnchor p W C).val
      (gramNonTreeCoordinateAnchor p W D).val := Quotient.exact h
  have hp := Quotient.sound ((hr _ _).mpr hq)
  simpa only [gramNonTreeCoordinateAnchor_class] using hp

theorem gramRestrictedClassMap_surjective {k : ℕ}
    (p q : GramWickPattern k) (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hs : p.sample=q.sample) (hr : GramCommonNonTreeRelations p q) :
    Function.Surjective (gramRestrictedClassMap p q W) := by
  intro C
  obtain ⟨a,ha⟩ := gramCoordinateProjectionOn_surjective p q V hs C
  refine ⟨Quotient.mk p.coordinate a.val,?_⟩
  rw [gramRestrictedClassMap_nonTree p q W hr a]
  exact ha

noncomputable def gramRestrictedClassEquiv {k : ℕ}
    (p q : GramWickPattern k) (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hs : p.sample=q.sample) (hr : GramCommonNonTreeRelations p q) :
    Quotient p.coordinate ≃ Quotient q.coordinate :=
  Equiv.ofBijective (gramRestrictedClassMap p q W)
    ⟨gramRestrictedClassMap_injective p q W hr,
      gramRestrictedClassMap_surjective p q W V hs hr⟩

theorem gramRestrictedClassEquiv_nonTree {k : ℕ}
    (p q : GramWickPattern k) (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hs : p.sample=q.sample) (hr : GramCommonNonTreeRelations p q)
    (a : GramNonTreeCoordinateOccurrence p) :
    gramRestrictedClassEquiv p q W V hs hr (Quotient.mk p.coordinate a.val)=
      Quotient.mk q.coordinate a.val :=
  gramRestrictedClassMap_nonTree p q W hr a

/-- Even-support uniqueness transports between two actual Wick patterns
with the same sample relation, not just between two classes of one pattern. -/
theorem gramCoordinateSupport_eq_of_common_sample_nonTree {k : ℕ}
    (p q : GramWickPattern k) (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hs : p.sample=q.sample) (C : Quotient p.coordinate) (D : Quotient q.coordinate)
    (heq : coordinateEdgeSupport p C\gramDiscoveryTreeEdges p=
      coordinateEdgeSupport q D\gramDiscoveryTreeEdges p) :
    coordinateEdgeSupport p C=coordinateEdgeSupport q D := by
  rcases p with ⟨sp,cp,dp⟩
  rcases q with ⟨sq,cq,dq⟩
  dsimp only at hs
  subst sq
  exact gram_even_support_eq_of_nonTree_eq ⟨sp,cp,dp⟩ _ _
    (gramCoordinateSupport_boundary_zero ⟨sp,cp,dp⟩ W C)
    (gramCoordinateSupport_boundary_zero ⟨sp,cq,dq⟩ V D) heq

/-- Every transported coordinate class has exactly the same full edge
support. Only its two literal port orientations can still differ on a tree
edge. -/
theorem gramRestrictedClassEquiv_support {k : ℕ}
    (p q : GramWickPattern k) (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hs : p.sample=q.sample) (hr : GramCommonNonTreeRelations p q)
    (C : Quotient p.coordinate) :
    coordinateEdgeSupport p C=coordinateEdgeSupport q (gramRestrictedClassEquiv p q W V hs hr C) := by
  apply gramCoordinateSupport_eq_of_common_sample_nonTree p q W V hs
  apply Finset.ext
  intro e
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨he,ht⟩
    obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists p C e).mp he
    refine ⟨(mem_coordinateEdgeSupport_iff_exists q _ e).mpr ⟨u,?_⟩,ht⟩
    rw [←gramRestrictedClassEquiv_nonTree p q W V hs hr ⟨(e,u),ht⟩,hu]
  · rintro ⟨he,ht⟩
    obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists q _ e).mp he
    refine ⟨(mem_coordinateEdgeSupport_iff_exists p C e).mpr ⟨u,?_⟩,ht⟩
    apply (gramRestrictedClassEquiv p q W V hs hr).injective
    rw [gramRestrictedClassEquiv_nonTree p q W V hs hr ⟨(e,u),ht⟩]
    exact hu

end EllipsoidFitting.Graph.CompressedLiftGram
