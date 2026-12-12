import graph.offdiag.gram.clean.block_restriction

/-! # Actual generated coordinate supports are connected

A coordinate mate generator joins two physical Gram edges at the same
actual sample class. Thus a generated coordinate class is connected in
the literal sample multigraph. Full numerical kernels may coarsen these
classes and are deliberately not asserted to be connected. Loops remain
literal edges and are not removed from degree counts.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof

inductive GramSupportSampleStep {k : ℕ} (p : GramWickPattern k) (F : Finset (Fin k)) :
    Quotient p.sample → Quotient p.sample → Prop
  | edge (e : Fin k) (he : e∈F) : GramSupportSampleStep p F
      (Quotient.mk p.sample e) (Quotient.mk p.sample (nextIndex e))

def gramSupportSampleSetoid {k : ℕ} (p : GramWickPattern k) (F : Finset (Fin k)) :
    Setoid (Quotient p.sample) := Relation.EqvGen.setoid (GramSupportSampleStep p F)

def GramSupportConnected {k : ℕ} (p : GramWickPattern k) (F : Finset (Fin k)) : Prop :=
  ∀ S∈gramActiveSamples p F,∀ T∈gramActiveSamples p F,(gramSupportSampleSetoid p F).r S T

theorem gramSupportSampleSetoid_edge {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) (e : Fin k) (he : e∈F) :
    (gramSupportSampleSetoid p F).r (Quotient.mk p.sample e)
      (Quotient.mk p.sample (nextIndex e)) :=
  Relation.EqvGen.rel _ _ (GramSupportSampleStep.edge e he)

theorem gramSupportSampleSetoid_source_factor {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) (x : GramTraceFactor k) (he : x.1∈F) :
    (gramSupportSampleSetoid p F).r (Quotient.mk p.sample x.1)
      (Quotient.mk p.sample (gramFactorSample x)) := by
  by_cases h : x.2.val < 2
  · simp only [gramFactorSample,ite_eq_left h]
    exact (gramSupportSampleSetoid p F).refl _
  · simp only [gramFactorSample,ite_eq_right h]
    exact gramSupportSampleSetoid_edge p F x.1 he

theorem gramActiveSample_exists_endpoint {k : ℕ} (p : GramWickPattern k)
    (F : Finset (Fin k)) (S : Quotient p.sample) (hS : S∈gramActiveSamples p F) :
    ∃ e∈F,Quotient.mk p.sample e=S ∨ Quotient.mk p.sample (nextIndex e)=S := by
  by_contra hn
  have hz : gramSampleDegree p F S=0 := by
    unfold gramSampleDegree
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : e∈F
    · have hs : Quotient.mk p.sample e≠S := fun hs => hn ⟨e,he,Or.inl hs⟩
      have ht : Quotient.mk p.sample (nextIndex e)≠S := fun ht => hn ⟨e,he,Or.inr ht⟩
      simp only [ite_eq_left he,ite_eq_right hs,ite_eq_right ht,zero_add]
    · simp only [ite_eq_right he]
  have hp := (mem_gramActiveSamples p F S).mp hS
  omega

/-- The original mate generators, not a presumed connected support,
transport the source endpoints of all physical edges in a coordinate class. -/
theorem gramCoordinateSupport_sources_related_of_generated_coordinate {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (hcoord : gramCoordinateSetoid W.val=p.coordinate) (C : Quotient p.coordinate)
    (e f : Fin k) (he : e∈coordinateEdgeSupport p C) (hf : f∈coordinateEdgeSupport p C) :
    (gramSupportSampleSetoid p (coordinateEdgeSupport p C)).r
      (Quotient.mk p.sample e) (Quotient.mk p.sample f) := by
  let F := coordinateEdgeSupport p C
  let R := gramSupportSampleSetoid p F
  let label : GramCoordinateOccurrence k → Option (Quotient R) := fun a =>
    if Quotient.mk p.coordinate a=C then some (Quotient.mk R (Quotient.mk p.sample a.1)) else none
  have hgen : gramCoordinateSetoid W.val≤ Setoid.ker label := by
    apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | mate x =>
      change label (gramFactorCoordinate (W.val.val x).1)=label (gramFactorCoordinate x.1)
      have hm := congrArg Prod.snd (W.property x)
      by_cases hb : Quotient.mk p.coordinate (gramFactorCoordinate x.1)=C
      · have ha : Quotient.mk p.coordinate (gramFactorCoordinate (W.val.val x).1)=C := hm.trans hb
        have heA : (W.val.val x).1.1∈F :=
          (mem_coordinateEdgeSupport_iff_exists p C _).mpr
            ⟨(gramFactorCoordinate (W.val.val x).1).2,ha⟩
        have heB : x.1.1∈F :=
          (mem_coordinateEdgeSupport_iff_exists p C _).mpr ⟨(gramFactorCoordinate x.1).2,hb⟩
        have hA := gramSupportSampleSetoid_source_factor p F (W.val.val x).1 heA
        have hB := gramSupportSampleSetoid_source_factor p F x.1 heB
        have hs := congrArg Prod.fst (W.property x)
        change Quotient.mk p.sample (gramFactorSample (W.val.val x).1)=
          Quotient.mk p.sample (gramFactorSample x.1) at hs
        have hr : R.r (Quotient.mk p.sample (W.val.val x).1.1)
            (Quotient.mk p.sample x.1.1) := by
          apply R.trans hA
          rw [hs]
          exact R.symm hB
        simp only [label,ite_eq_left ha,ite_eq_left hb]
        exact congrArg some (Quotient.sound hr)
      · have ha : Quotient.mk p.coordinate (gramFactorCoordinate (W.val.val x).1)≠C :=
          fun ha => hb (hm.symm.trans ha)
        simp only [label,ite_eq_right ha,ite_eq_right hb]
  obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists p C e).mp he
  obtain ⟨v,hv⟩ := (mem_coordinateEdgeSupport_iff_exists p C f).mp hf
  have hrel : (gramCoordinateSetoid W.val).r (e,u) (f,v) := by
    rw [hcoord]
    exact Quotient.exact (hu.trans hv.symm)
  have hh := hgen hrel
  change label (e,u)=label (f,v) at hh
  simp only [label,ite_eq_left hu,ite_eq_left hv] at hh
  exact Quotient.exact (Option.some.inj hh)

/-- Connectivity is proved for the actual generated coordinate relation.
Only coordinate minimality is required; sample labels may already coalesce. -/
theorem gramCoordinateSupport_connected_of_generated_coordinate {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (hcoord : gramCoordinateSetoid W.val=p.coordinate) (C : Quotient p.coordinate) :
    GramSupportConnected p (coordinateEdgeSupport p C) := by
  intro S hS T hT
  obtain ⟨e,he,hes⟩ := gramActiveSample_exists_endpoint p _ S hS
  obtain ⟨f,hf,hft⟩ := gramActiveSample_exists_endpoint p _ T hT
  have hs : (gramSupportSampleSetoid p (coordinateEdgeSupport p C)).r
      (Quotient.mk p.sample e) S := by
    rcases hes with hs|hs
    · rw [←hs]
    · rw [←hs];exact gramSupportSampleSetoid_edge p _ e he
  have ht : (gramSupportSampleSetoid p (coordinateEdgeSupport p C)).r
      (Quotient.mk p.sample f) T := by
    rcases hft with ht|ht
    · rw [←ht]
    · rw [←ht];exact gramSupportSampleSetoid_edge p _ f hf
  exact (gramSupportSampleSetoid p _).trans ((gramSupportSampleSetoid p _).symm hs)
    ((gramSupportSampleSetoid p _).trans
      (gramCoordinateSupport_sources_related_of_generated_coordinate p W hcoord C e f he hf) ht)

theorem gramCoordinateSupport_connected_of_minimal {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (C : Quotient p.coordinate) : GramSupportConnected p (coordinateEdgeSupport p C) := by
  have hcoord : gramCoordinateSetoid W.val=p.coordinate := congrArg GramWickPattern.coordinate hmin
  exact gramCoordinateSupport_connected_of_generated_coordinate p W hcoord C

end EllipsoidFitting.Graph.CompressedLiftGram
