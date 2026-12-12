import graph.offdiag.gram.local.generated_interval
import graph.offdiag.gram.finite.list_stream_product
import graph.offdiag.gram.safe.unit_forward
import graph.offdiag.gram.normalization_mark_maps
import graph.offdiag.gram.labeled.segment_representatives
import graph.offdiag.gram.dirty.last_state_segments

/-!
# Pattern eq segment metadata

This module collects the following parts, each in its own section:

- `interval_raw_length_transport`: Arithmetic transport for actual original raw restrictions. Index length equalities transport only types; genuine matching equality and minimality supply all deficit identities.
- `raw_length_cast`: Literal arithmetic casts of original Gram slots and raw matchings.
- `masked_list_stream_product`: Genuine frozen orientation lists contribute one
- `pattern_eq_segment_metadata`: Genuine equal-pattern transport of all physical segment metadata
-/

/-! ## `interval_raw_length_transport` -/

section

/-! Arithmetic transport for actual original raw restrictions. Index
length equalities transport only types; genuine matching equality and
minimality supply all deficit identities. -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem gramLocalClosedRawPairing_heq_of_length_eq {k n m : ℕ}
    (hk : 0 < k) (a : Fin k) (h : n=m) (hn : n ≤ k) (hm : m ≤ k)
    (P : GramRawPairing k) (hc : GramLocalIntervalMateClosed hk a hn P)
    (hd : GramLocalIntervalMateClosed hk a hm P) :
    HEq (gramLocalClosedRawPairing hk a hn P hc) (gramLocalClosedRawPairing hk a hm P hd) := by
  cases h
  rfl

 theorem gramDimensionDeficit_eq_of_minimal_raw_heq {n m : ℕ}
    (p : GramWickPattern n) (q : GramWickPattern m)
    (W : GramPatternPairing p) (V : GramPatternPairing q)
    (hp : gramMinimalPattern W=p) (hq : gramMinimalPattern V=q)
    (h : n=m) (hraw : HEq W.val V.val) : gramDimensionDeficit p=gramDimensionDeficit q := by
  cases h
  have he := gramMinimalPattern_eq_of_pairing_eq W V (eq_of_heq hraw)
  rw [hp,hq] at he
  rw [he]

 theorem gramLocalGeneratedInterval_full_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p) (hk : 0 < k)
    (a : Fin k) (hclosed : GramLocalIntervalMateClosed hk a (Nat.le_refl k) W.val) :
    gramDimensionDeficit (gramLocalGeneratedIntervalPattern p W hk a (Nat.le_refl k) hclosed)=
      gramDimensionDeficit p := by
  have hc : p.sample.r (gramChronologicalEdgeAt hk a k) a := by
    rw [gramChronologicalEdgeAt_period]
  rw [gramLocalGeneratedInterval_eq_minimal_closed p W hk a (Nat.le_refl k) hclosed hc,
    gramLocalClosedPairing_full_minimal p W hmin hk a hc hclosed,
    gramLocalClosedPattern_full_deficit]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `raw_length_cast` -/

section

/-! Literal arithmetic casts of original Gram slots and raw matchings. -/
namespace EllipsoidFitting.Graph.CompressedLiftGram

 def gramWickSlotLengthCast {n m : ℕ} (h : n=m) : GramWickSlot n ≃ GramWickSlot m := by
  cases h
  exact Equiv.refl _

 def gramRawLengthCast {n m : ℕ} (h : n=m) (P : GramRawPairing n) : GramRawPairing m := h ▸ P

 theorem gramWickSlotLengthCast_edge_val {n m : ℕ} (h : n=m) (z : GramWickSlot n) :
    (gramWickSlotLengthCast h z).1.1.val=z.1.1.val := by cases h;rfl

 theorem gramWickSlotLengthCast_port {n m : ℕ} (h : n=m) (z : GramWickSlot n) :
    (gramWickSlotLengthCast h z).1.2=z.1.2 := by cases h;rfl

 theorem gramRawLengthCast_mate {n m : ℕ} (h : n=m) (P : GramRawPairing n) (z : GramWickSlot n) :
    (gramRawLengthCast h P).val (gramWickSlotLengthCast h z)=
      gramWickSlotLengthCast h (P.val z) := by cases h;rfl

 theorem gramRawLengthCast_heq {n m : ℕ} (h : n=m) (P : GramRawPairing n) :
    HEq P (gramRawLengthCast h P) := by cases h;rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `masked_list_stream_product` -/

section

/-! # Genuine frozen orientation lists contribute one

A disabled label carries the actual empty list. Extending its family by
zero-weight nonempty lists proves the full product formula with the
computed mask and does not introduce another combinatorial choice.
-/

open scoped BigOperators Classical PowerSeries.WithPiTopology
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramMaskedOrientationStreams {N : ℕ} (enabled : Fin N→ Prop):=
  {u : Fin N→ List (Equiv.Perm (Fin 2)) // ∀i,¬enabled i→ u i=[]}

theorem gramMaskedOrientationStreams_hasSum {N : ℕ} (enabled : Fin N→ Prop)
    (w : Fin N→ℝ) (T : Fin N→ PowerSeries ℝ)
    (hT : ∀i,PowerSeries.constantCoeff (T i)=0) :
    HasSum (fun u : GramMaskedOrientationStreams enabled=>
      ∏i,(PowerSeries.C (w i/2)*T i)^(u.val i).length)
      (∏i,if enabled i then (1-PowerSeries.C (w i)*T i)⁻¹ else 1):=by
  classical
  let wm : Fin N→ℝ:=fun i=>if enabled i then w i else 0
  let f : (Fin N→ List (Equiv.Perm (Fin 2)))→ PowerSeries ℝ:=fun u=>
    ∏i,(PowerSeries.C (wm i/2)*T i)^(u i).length
  have hs:=gramOrientationFinLists_hasSum N wm T hT
  have hsup : Function.support f⊆{u | ∀i,¬enabled i→ u i=[]}:=by
    intro u hu i hi
    by_contra hne
    have hlen : (u i).length≠0:=fun h=>hne (List.eq_nil_of_length_eq_zero h)
    have hz : (PowerSeries.C (wm i/2)*T i)^(u i).length=0:=by
      dsimp only [wm]
      rw [ite_eq_right hi,zero_div,map_zero,zero_mul,zero_pow hlen]
    exact hu (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  have ha : HasSum (fun u : GramMaskedOrientationStreams enabled=>f u.val)
      (∏i,(1-PowerSeries.C (wm i)*T i)⁻¹):=
    (hasSum_subtype_iff_of_support_subset hsup).mpr hs
  have hf : (fun u : GramMaskedOrientationStreams enabled=>f u.val)=
      (fun u=>∏i,(PowerSeries.C (w i/2)*T i)^(u.val i).length):=by
    funext u
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi:enabled i
    · simp only [wm,ite_eq_left hi]
    · rw [u.property i hi]
      simp only [List.length_nil,pow_zero]
  have hp : (∏i,(1-PowerSeries.C (wm i)*T i)⁻¹)=
      (∏i,if enabled i then (1-PowerSeries.C (w i)*T i)⁻¹ else 1):=by
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi:enabled i
    · simp only [wm,ite_eq_left hi]
    · simp only [wm,ite_eq_right hi,map_zero,zero_mul,sub_zero,inv_one]
  rw [hf,hp] at ha
  exact ha

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `pattern_eq_segment_metadata` -/

section

/-! # Genuine equal-pattern transport of all physical segment metadata

A minimum's equality to its generated presentation changes no physical
component, true length, mask or original tag. These equality transports
introduce no graph isomorphism or new choice in a strip record.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
namespace GramSafePatternEq
variable {k : ℕ} {p q : GramWickPattern k}

noncomputable def segmentEquiv (h : p=q) :
    GramIntrinsicCoreSegmentClass p ≃ GramIntrinsicCoreSegmentClass q:=by
  cases h
  exact Equiv.refl _

@[simp] theorem taggedPort_segment (h : p=q) (z : GramIntrinsicTaggedCorePort p) :
    gramIntrinsicTaggedCorePortSegment q (taggedPortEquiv h z)=
      segmentEquiv h (gramIntrinsicTaggedCorePortSegment p z):=by
  cases h
  rfl

noncomputable def segmentPhysicalEdgeEquiv (h : p=q) (C : GramIntrinsicCoreSegmentClass p) :
    GramIntrinsicSegmentPhysicalEdge p C ≃ GramIntrinsicSegmentPhysicalEdge q (segmentEquiv h C):=by
  cases h
  exact Equiv.refl _

@[simp] theorem segmentPhysicalEdge_card (h : p=q) (C : GramIntrinsicCoreSegmentClass p) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge q (segmentEquiv h C))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge p C):=by
  cases h
  rfl

@[simp] theorem taggedPort_segment_length (h : p=q) (z : GramIntrinsicTaggedCorePort p) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge q
      (gramIntrinsicTaggedCorePortSegment q (taggedPortEquiv h z)))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge p (gramIntrinsicTaggedCorePortSegment p z)):=by
  cases h
  rfl

@[simp] theorem taggedPort_segment_length_value (h : p=q) (z : GramIntrinsicTaggedCorePort p) :
    gramIntrinsicSegmentStripLength q (gramIntrinsicTaggedCorePortSegment q (taggedPortEquiv h z))=
      gramIntrinsicSegmentStripLength p (gramIntrinsicTaggedCorePortSegment p z):=by
  cases h
  rfl

end GramSafePatternEq
end EllipsoidFitting.Graph.CompressedLiftGram

end
