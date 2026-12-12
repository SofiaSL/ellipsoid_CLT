import graph.offdiag.gram.trace.reflection
import graph.offdiag.gram.coordinate.support_connected
import graph.graph.marked_edge_segments_iso
import graph.offdiag.gram.intrinsic.segment_coordinates

/-!
# Physical edge segment relation

This module collects the following parts, each in its own section:

- `reflected_support_transport`
- `physical_edge_segment_relation`: Actual dart components equal the physical-edge turn relation
-/

/-! ## `reflected_support_transport` -/

section

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramReflectedCoordinateSupport_mem {k : ℕ} (p : GramWickPattern k)
    (C : Quotient p.reflected.coordinate) (i : Fin k) :
    i∈coordinateEdgeSupport p.reflected C ↔
      Fin.rev i∈coordinateEdgeSupport p (p.reflectionCoordinateEquiv C) := by
  rw [mem_coordinateEdgeSupport_iff_exists,mem_coordinateEdgeSupport_iff_exists]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,congrArg p.reflectionCoordinateEquiv hu⟩
  · rintro ⟨u,hu⟩
    exact ⟨u,p.reflectionCoordinateEquiv.injective hu⟩

theorem gramReflectedSampleClass_eq_iff {k : ℕ} (p : GramWickPattern k)
    (S : Quotient p.reflected.sample) (i : Fin k) :
    Quotient.mk p.reflected.sample i=S ↔
      Quotient.mk p.sample (gramSampleReflection k i)=p.reflectionSampleEquiv S :=
  p.reflectionSampleEquiv.injective.eq_iff.symm

/-- Reversal swaps the two endpoint indicators. Sample loops are still
counted twice; no simplicity or no-loop premise is used. -/
theorem gramSampleDegree_reflected {k : ℕ} (p : GramWickPattern k)
    (F G : Finset (Fin k)) (hF : ∀i,i∈F ↔ Fin.rev i∈G)
    (S : Quotient p.reflected.sample) :
    gramSampleDegree p.reflected F S=gramSampleDegree p G (p.reflectionSampleEquiv S) := by
  unfold gramSampleDegree
  calc
    _=∑i : Fin k,if Fin.rev i∈G then
        (if Quotient.mk p.sample (Fin.rev i)=p.reflectionSampleEquiv S then 1 else 0)+
        (if Quotient.mk p.sample (nextIndex (Fin.rev i))=p.reflectionSampleEquiv S then 1 else 0)
        else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [hF i,gramReflectedSampleClass_eq_iff,gramReflection_next_rev,gramReflection_sample_next]
      split_ifs <;> omega
    _=_ := Equiv.sum_comp Fin.revPerm (fun j : Fin k => if j∈G then
      (if Quotient.mk p.sample j=p.reflectionSampleEquiv S then (1 : ℕ) else 0)+
      (if Quotient.mk p.sample (nextIndex j)=p.reflectionSampleEquiv S then 1 else 0) else 0)

theorem gramCoordinateSampleDegree_reflected {k : ℕ} (p : GramWickPattern k)
    (C : Quotient p.reflected.coordinate) (S : Quotient p.reflected.sample) :
    gramSampleDegree p.reflected (coordinateEdgeSupport p.reflected C) S=
      gramSampleDegree p (coordinateEdgeSupport p (p.reflectionCoordinateEquiv C))
        (p.reflectionSampleEquiv S) :=
  gramSampleDegree_reflected p _ _ (gramReflectedCoordinateSupport_mem p C) S

/-- Every reflected support edge maps to the same original edge with its
endpoints reversed. The generated undirected relation therefore transports. -/
theorem gramSupportSampleSetoid_reflected_forward {k : ℕ} (p : GramWickPattern k)
    (F G : Finset (Fin k)) (hF : ∀i,i∈F ↔ Fin.rev i∈G) :
    gramSupportSampleSetoid p.reflected F ≤
      Setoid.comap p.reflectionSampleEquiv (gramSupportSampleSetoid p G) := by
  apply Setoid.eqvGen_le
  intro S T h
  cases h with
  | edge i hi =>
    change (gramSupportSampleSetoid p G).r
      (Quotient.mk p.sample (gramSampleReflection k i))
      (Quotient.mk p.sample (gramSampleReflection k (nextIndex i)))
    rw [gramReflection_sample_next,←gramReflection_next_rev]
    exact (gramSupportSampleSetoid p G).symm
      (gramSupportSampleSetoid_edge p G (Fin.rev i) ((hF i).mp hi))

theorem gramSupportSampleSetoid_reflected_backward {k : ℕ} (p : GramWickPattern k)
    (F G : Finset (Fin k)) (hF : ∀i,i∈F ↔ Fin.rev i∈G) :
    gramSupportSampleSetoid p G ≤
      Setoid.comap p.reflectionSampleEquiv.symm (gramSupportSampleSetoid p.reflected F) := by
  apply Setoid.eqvGen_le
  intro S T h
  cases h with
  | edge i hi =>
    change (gramSupportSampleSetoid p.reflected F).r
      (Quotient.mk p.reflected.sample (gramSampleReflection k i))
      (Quotient.mk p.reflected.sample (gramSampleReflection k (nextIndex i)))
    rw [gramReflection_sample_next,←gramReflection_next_rev]
    have hr : Fin.rev i∈F := (hF (Fin.rev i)).mpr (by simpa only [Fin.rev_rev] using hi)
    exact (gramSupportSampleSetoid p.reflected F).symm
      (gramSupportSampleSetoid_edge p.reflected F (Fin.rev i) hr)

theorem gramSupportConnected_reflected {k : ℕ} (p : GramWickPattern k)
    (F G : Finset (Fin k)) (hF : ∀i,i∈F ↔ Fin.rev i∈G)
    (hG : GramSupportConnected p G) : GramSupportConnected p.reflected F := by
  intro S hS T hT
  have hs : p.reflectionSampleEquiv S∈gramActiveSamples p G := by
    apply (mem_gramActiveSamples p G _).mpr
    rw [←gramSampleDegree_reflected p F G hF S]
    exact (mem_gramActiveSamples _ F S).mp hS
  have ht : p.reflectionSampleEquiv T∈gramActiveSamples p G := by
    apply (mem_gramActiveSamples p G _).mpr
    rw [←gramSampleDegree_reflected p F G hF T]
    exact (mem_gramActiveSamples _ F T).mp hT
  have hh := gramSupportSampleSetoid_reflected_backward p F G hF (hG _ hs _ ht)
  change (gramSupportSampleSetoid p.reflected F).r
    (p.reflectionSampleEquiv.symm (p.reflectionSampleEquiv S))
    (p.reflectionSampleEquiv.symm (p.reflectionSampleEquiv T)) at hh
  simpa only [Equiv.symm_apply_apply] using hh

theorem gramSupportConnected_reflected_pushforward {k : ℕ} (p : GramWickPattern k)
    (F G : Finset (Fin k)) (hF : ∀i,i∈F ↔ Fin.rev i∈G)
    (hconn : GramSupportConnected p.reflected F) : GramSupportConnected p G := by
  intro S hS T hT
  let S' := p.reflectionSampleEquiv.symm S
  let T' := p.reflectionSampleEquiv.symm T
  have hs : S'∈gramActiveSamples p.reflected F := by
    apply (mem_gramActiveSamples _ _ _).mpr
    rw [gramSampleDegree_reflected p F G hF]
    simpa only [S',Equiv.apply_symm_apply] using (mem_gramActiveSamples p G S).mp hS
  have ht : T'∈gramActiveSamples p.reflected F := by
    apply (mem_gramActiveSamples _ _ _).mpr
    rw [gramSampleDegree_reflected p F G hF]
    simpa only [T',Equiv.apply_symm_apply] using (mem_gramActiveSamples p G T).mp hT
  have hh := gramSupportSampleSetoid_reflected_forward p F G hF (hconn _ hs _ ht)
  change (gramSupportSampleSetoid p G).r
    (p.reflectionSampleEquiv S') (p.reflectionSampleEquiv T') at hh
  simpa only [S',T',Equiv.apply_symm_apply] using hh

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `physical_edge_segment_relation` -/

section

/-! # Actual dart components equal the physical-edge turn relation

Original edge reversal is absorbed by the physical edge itself. Turns
remain allowed precisely at the original nonattachment vertices. This
identifies the genuine core-segment label with the generic physical-edge
relation used by subdivision.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem exists_gramIntrinsicCorePhysicalEdge_dart_at_vertex {k : ℕ}
    (p : GramWickPattern k) (e : GramIntrinsicCorePhysicalEdge p)
    (x : GramIntrinsicCoreVertex p) (hx : x∈e.val) :
    ∃d : GramIntrinsicCoreDart p,gramIntrinsicCoreDartPhysicalEdge p d=e ∧ d.fst=x := by
  obtain ⟨⟨u,v⟩,huv⟩:=Sym2.mk_surjective e.val
  change s(u,v)=e.val at huv
  have h : (gramIntrinsicCoreGraph p).Adj u v:=by
    change s(u,v)∈(gramIntrinsicCoreGraph p).edgeSet
    rw [huv]
    exact e.property
  rw [←huv,Sym2.mem_iff] at hx
  rcases hx with rfl|rfl
  · exact ⟨⟨(x,v),h⟩,Subtype.ext huv,rfl⟩
  · exact ⟨⟨(x,u),h.symm⟩,Subtype.ext (Sym2.eq_swap.trans huv),rfl⟩

 theorem gramIntrinsicCorePhysicalEdgeSegment_relation_iff {k : ℕ}
    (p : GramWickPattern k) (e f : GramIntrinsicCorePhysicalEdge p) :
    (graphMarkedEdgeSetoid (gramIntrinsicCoreGraph p)
      (fun x=>x∈gramIntrinsicCoreAttachments p)).r e f ↔
      gramIntrinsicCorePhysicalEdgeSegment p e=gramIntrinsicCorePhysicalEdgeSegment p f := by
  let R:=graphMarkedEdgeSetoid (gramIntrinsicCoreGraph p)
    (fun x=>x∈gramIntrinsicCoreAttachments p)
  constructor
  · intro h
    let S : Setoid (GramIntrinsicCorePhysicalEdge p):=
      Setoid.ker (gramIntrinsicCorePhysicalEdgeSegment p)
    have hle : R ≤ S:=by
      apply Setoid.eqvGen_le
      intro u v huv
      obtain ⟨x,hx,hu,hv⟩:=huv
      obtain ⟨d,hd,hdx⟩:=exists_gramIntrinsicCorePhysicalEdge_dart_at_vertex p u x hu
      obtain ⟨t,ht,htx⟩:=exists_gramIntrinsicCorePhysicalEdge_dart_at_vertex p v x hv
      have hdt : (gramIntrinsicCoreDartGraph p).Reachable d t:=by
        by_cases he : d=t
        · exact he ▸ SimpleGraph.Reachable.refl d
        · exact (show (gramIntrinsicCoreDartGraph p).Adj d t from
            ⟨he,Or.inr ⟨hdx.trans htx.symm,hdx.symm ▸ hx⟩⟩).reachable
      change gramIntrinsicCorePhysicalEdgeSegment p u=gramIntrinsicCorePhysicalEdgeSegment p v
      rw [←hd,←ht,gramIntrinsicCorePhysicalEdgeSegment_at_dart,
        gramIntrinsicCorePhysicalEdgeSegment_at_dart]
      exact Quotient.sound hdt
    exact hle h
  · intro h
    let d:=gramIntrinsicCorePhysicalEdgeDart p e
    let t:=gramIntrinsicCorePhysicalEdgeDart p f
    have hdt : (gramIntrinsicCoreDartGraph p).Reachable d t:=Quotient.exact h
    obtain ⟨w⟩:=hdt
    have hedge (d t : GramIntrinsicCoreDart p)
        (h : (gramIntrinsicCoreDartGraph p).Adj d t) :
        R.r (gramIntrinsicCoreDartPhysicalEdge p d) (gramIntrinsicCoreDartPhysicalEdge p t):=by
      rcases h.2 with ht|⟨hfst,hn⟩
      · rw [ht,gramIntrinsicCoreDartPhysicalEdge_symm]
      · exact Relation.EqvGen.rel _ _ ⟨d.fst,hn,
          by change d.fst∈s(d.fst,d.snd);exact Sym2.mem_iff.mpr (Or.inl rfl),
          by change d.fst∈s(t.fst,t.snd);exact Sym2.mem_iff.mpr (Or.inl hfst)⟩
    have hwalk : ∀{d t : GramIntrinsicCoreDart p},
        (gramIntrinsicCoreDartGraph p).Walk d t →
          R.r (gramIntrinsicCoreDartPhysicalEdge p d) (gramIntrinsicCoreDartPhysicalEdge p t):=by
      intro d t w
      induction w with
      | nil => exact Relation.EqvGen.refl _
      | cons h w ih => exact Relation.EqvGen.trans _ _ _ (hedge _ _ h) ih
    have hw:=hwalk w
    change R.r e f
    simpa only [d,t,gramIntrinsicCorePhysicalEdgeDart_edge] using hw

 noncomputable def gramIntrinsicCorePhysicalSegmentEquiv {k : ℕ} (p : GramWickPattern k) :
    Quotient (graphMarkedEdgeSetoid (gramIntrinsicCoreGraph p)
      (fun x=>x∈gramIntrinsicCoreAttachments p)) ≃ GramIntrinsicCoreSegmentClass p:=
  Equiv.ofBijective
    (Quotient.lift (gramIntrinsicCorePhysicalEdgeSegment p)
      (fun e f h=>(gramIntrinsicCorePhysicalEdgeSegment_relation_iff p e f).mp h))
    ⟨by
      intro e f h
      induction e using Quotient.inductionOn with
      | h e =>
        induction f using Quotient.inductionOn with
        | h f => exact Quotient.sound ((gramIntrinsicCorePhysicalEdgeSegment_relation_iff p e f).mpr h),by
      intro C
      induction C using Quotient.inductionOn with
      | h d => exact ⟨Quotient.mk _ (gramIntrinsicCoreDartPhysicalEdge p d),
          gramIntrinsicCorePhysicalEdgeSegment_at_dart p d⟩⟩

@[simp] theorem gramIntrinsicCorePhysicalSegmentEquiv_mk {k : ℕ} (p : GramWickPattern k)
    (e : GramIntrinsicCorePhysicalEdge p) :
    gramIntrinsicCorePhysicalSegmentEquiv p
      (Quotient.mk (graphMarkedEdgeSetoid (gramIntrinsicCoreGraph p)
        (fun x=>x∈gramIntrinsicCoreAttachments p)) e)=gramIntrinsicCorePhysicalEdgeSegment p e:=rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end
