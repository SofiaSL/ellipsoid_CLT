import graph.offdiag.gram.intrinsic.segment_coordinates
import graph.offdiag.gram.intrinsic.tagged_core_ports

/-! # Original attachment tags over exact intrinsic segment boundaries

An attachment tag and its literal original endpoint determine a UNIQUE
boundary dart. Thus the neighbor is not independent metadata. The exact
port transport retains two tags even if their original endpoints coincide.
Each actual whole segment carries at most four such literal tagged ports.
No internal path reconstruction or signed scheme-fiber count is asserted.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance segmentPortQuotientFintype
    {X : Type*} [Finite X] (r : Setoid X) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance segmentPortCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _
noncomputable local instance segmentPortBoundaryFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreBoundaryDart p) := Fintype.ofFinite _

/-- The actual original retained incidence determines its outgoing boundary
at the given attachment. The auxiliary neighbor is uniquely recoverable. -/
noncomputable def gramIntrinsicTaggedCorePortBoundary {k : ℕ} (p : GramWickPattern k)
    (z : GramIntrinsicTaggedCorePort p) : GramIntrinsicCoreBoundaryDart p :=
  ⟨⟨(gramIntrinsicTaggedCorePort_attachment z,
      Classical.choose (gramIntrinsicTaggedCorePort_incidence z)),
    (Classical.choose_spec (gramIntrinsicTaggedCorePort_incidence z)).1⟩,z.1.property⟩

@[simp] theorem gramIntrinsicTaggedCorePortBoundary_fst {k : ℕ} (p : GramWickPattern k)
    (z : GramIntrinsicTaggedCorePort p) :
    (gramIntrinsicTaggedCorePortBoundary p z).val.fst=
      gramIntrinsicTaggedCorePort_attachment z := rfl

theorem gramIntrinsicTaggedCorePortBoundary_edge {k : ℕ} (p : GramWickPattern k)
    (z : GramIntrinsicTaggedCorePort p) :
    gramIntrinsicEndpointEdge p (gramIntrinsicTaggedCorePort_original z)=
      s((gramIntrinsicTaggedCorePortBoundary p z).val.fst.val,
        (gramIntrinsicTaggedCorePortBoundary p z).val.snd.val) :=
  (Classical.choose_spec (gramIntrinsicTaggedCorePort_incidence z)).2

/-- Both the attachment and original endpoint are retained in this
uniqueness statement; two equal projected endpoints need not be one tag. -/
theorem gramIntrinsicTaggedCorePortBoundary_unique {k : ℕ} (p : GramWickPattern k)
    (z : GramIntrinsicTaggedCorePort p) (d : GramIntrinsicCoreBoundaryDart p)
    (hf : d.val.fst=gramIntrinsicTaggedCorePort_attachment z)
    (he : gramIntrinsicEndpointEdge p (gramIntrinsicTaggedCorePort_original z)=
      s(d.val.fst.val,d.val.snd.val)) :
    gramIntrinsicTaggedCorePortBoundary p z=d := by
  apply Subtype.ext
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · exact (gramIntrinsicTaggedCorePortBoundary_fst p z).trans hf.symm
  · apply Subtype.ext
    have hh := (gramIntrinsicTaggedCorePortBoundary_edge p z).symm.trans he
    rw [gramIntrinsicTaggedCorePortBoundary_fst,hf] at hh
    exact Sym2.congr_right.mp hh

abbrev GramIntrinsicBoundaryOriginalPort {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreBoundaryDart p) :=
  {a : GramSampleEndpoint k // a∈gramIntrinsicCorePortFiber p d.val.fst d.val.snd}

noncomputable def gramIntrinsicBoundaryOriginalPortTag {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreBoundaryDart p) (a : GramIntrinsicBoundaryOriginalPort p d) :
    GramIntrinsicTaggedCorePort p :=
  ⟨⟨d.val.fst,d.property⟩,⟨a.val,Finset.mem_biUnion.mpr
    ⟨d.val.snd,(SimpleGraph.mem_neighborFinset (G := gramIntrinsicCoreGraph p) _ _).mpr d.val.adj,
      a.property⟩⟩⟩

theorem gramIntrinsicBoundaryOriginalPortTag_boundary {k : ℕ} (p : GramWickPattern k)
    (d : GramIntrinsicCoreBoundaryDart p) (a : GramIntrinsicBoundaryOriginalPort p d) :
    gramIntrinsicTaggedCorePortBoundary p (gramIntrinsicBoundaryOriginalPortTag p d a)=d := by
  apply gramIntrinsicTaggedCorePortBoundary_unique p _ d rfl
  exact (Finset.mem_filter.mp a.property).2

private theorem segmentTaggedPort_ext {k : ℕ} {p : GramWickPattern k}
    {z w : GramIntrinsicTaggedCorePort p}
    (hu : gramIntrinsicTaggedCorePort_attachment z=gramIntrinsicTaggedCorePort_attachment w)
    (ha : gramIntrinsicTaggedCorePort_original z=gramIntrinsicTaggedCorePort_original w) : z=w := by
  rcases z with ⟨u,a⟩
  rcases w with ⟨v,b⟩
  have huv : u=v := Subtype.ext hu
  cases huv
  exact congrArg (fun t => Sigma.mk u t) (Subtype.ext ha)

/-- Exact actual-port transport: the boundary dart and literal endpoint
contain all original attachment-tag information, with no extra neighbor. -/
noncomputable def gramIntrinsicTaggedCorePortEquiv {k : ℕ} (p : GramWickPattern k) :
    GramIntrinsicTaggedCorePort p ≃
      Σ d : GramIntrinsicCoreBoundaryDart p,GramIntrinsicBoundaryOriginalPort p d where
  toFun z := ⟨gramIntrinsicTaggedCorePortBoundary p z,
    ⟨gramIntrinsicTaggedCorePort_original z,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,gramIntrinsicTaggedCorePortBoundary_edge p z⟩⟩⟩
  invFun z := gramIntrinsicBoundaryOriginalPortTag p z.1 z.2
  left_inv z := by
    apply segmentTaggedPort_ext
    · rfl
    · rfl
  right_inv z := by
    rcases z with ⟨d,a⟩
    have hd := gramIntrinsicBoundaryOriginalPortTag_boundary p d a
    apply Sigma.ext hd
    have hp := congrArg (fun e : GramIntrinsicCoreBoundaryDart p =>
      fun v : GramSampleEndpoint k => v∈gramIntrinsicCorePortFiber p e.val.fst e.val.snd) hd
    exact (Subtype.heq_iff_coe_heq rfl (heq_of_eq hp)).mpr HEq.rfl

@[simp] theorem gramIntrinsicTaggedCorePortEquiv_boundary {k : ℕ} (p : GramWickPattern k)
    (z : GramIntrinsicTaggedCorePort p) :
    (gramIntrinsicTaggedCorePortEquiv p z).1=gramIntrinsicTaggedCorePortBoundary p z := rfl

/-- A fiber over the actual original whole segment, retaining every
attachment tag rather than deduplicating projected original endpoints. -/
abbrev GramIntrinsicSegmentTaggedPort {k : ℕ} (p : GramWickPattern k)
    (C : GramIntrinsicCoreSegmentClass p) :=
  {z : GramIntrinsicTaggedCorePort p //
    gramIntrinsicCoreBoundarySegmentProjection p (gramIntrinsicTaggedCorePortBoundary p z)=C}

noncomputable def gramIntrinsicSegmentTaggedPortEquiv {k : ℕ} (p : GramWickPattern k)
    (C : GramIntrinsicCoreSegmentClass p) :
    GramIntrinsicSegmentTaggedPort p C ≃
      Σ d : {b : GramIntrinsicCoreBoundaryDart p // gramIntrinsicCoreBoundarySegmentProjection p b=C},
        GramIntrinsicBoundaryOriginalPort p d.val :=
  (Equiv.subtypeEquiv (gramIntrinsicTaggedCorePortEquiv p) (fun _ => Iff.rfl)).trans
    (Equiv.subtypeSigmaEquiv (GramIntrinsicBoundaryOriginalPort p)
      (fun d => gramIntrinsicCoreBoundarySegmentProjection p d=C))

/-- At most two original endpoint traversals lie over one actual boundary
dart, including both literal ports of an original dirty loop. -/
theorem gramIntrinsicBoundaryOriginalPort_card_le_two {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (d : GramIntrinsicCoreBoundaryDart p) :
    Nat.card (GramIntrinsicBoundaryOriginalPort p d)≤2 := by
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
    gramIntrinsicCorePortFiber_card_le_two p W d.val.fst d.val.snd d.val.adj

/-- Exactly two matched boundary darts and at most two literal endpoint
traversals each. The pure attachment-free component is handled separately. -/
theorem gramIntrinsicSegmentTaggedPort_card_le_four {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k)
    (hA : (gramIntrinsicCoreAttachments p).Nonempty) (C : GramIntrinsicCoreSegmentClass p) :
    Nat.card (GramIntrinsicSegmentTaggedPort p C)≤4 := by
  rw [Nat.card_congr (gramIntrinsicSegmentTaggedPortEquiv p C),Nat.card_sigma]
  calc
    _≤∑ _d : {b : GramIntrinsicCoreBoundaryDart p //
        gramIntrinsicCoreBoundarySegmentProjection p b=C},2 :=
      Finset.sum_le_sum (fun d _ => gramIntrinsicBoundaryOriginalPort_card_le_two p W d.val)
    _=4 := by
      simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,
        ←Nat.card_eq_fintype_card,gramIntrinsicCoreSegmentBoundaryFiber_card p hk hA C]

end EllipsoidFitting.Graph.CompressedLiftGram
