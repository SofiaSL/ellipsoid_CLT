import graph.offdiag.gram.sample.block_incidence
import graph.offdiag.gram.mate.endpoint_pair_weight

/-! INERT72. A derived ACTUAL zero-deficit rigidity lemma. The original
Wick matching and full physical row/circle setoids are retained. The
hypothesis on F is a literal mod-two boundary equation, which a closed
original trace supplies after the genuine concatenate chart. No mate-
closure or dimension gain is supplied as an oracle. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance round72EvenBlockFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramBlockIndex p) := Fintype.ofFinite _

/-- At genuine zero deficit, every even original edge subset is a union
of the actual disjoint twin blocks and is therefore mate-closed. -/
theorem gram_zero_deficit_even_subset_mate_closed {k : ℕ}
    (p : GramWickPattern k) (V : GramPatternPairing p) (hk : 0< k)
    (hδ : gramDimensionDeficit p=0) (F : Finset (Fin k))
    (hF : ∀S : Quotient p.sample,gramSupportBoundary p F S=0) :
    GramEdgeMateClosed V.val F := by
  let w : Fin k→ ZMod 2 := fun e=>∑b : GramBlockIndex p,
    (if b.val∈F then 1 else 0)*(if e∈gramBlockEdges p b then 1 else 0)
  have hw (e : Fin k) : w e=
      if (gramZeroBlockOfEdge p V hk hδ e).val∈F then 1 else 0 := by
    dsimp only [w]
    rw [Finset.sum_eq_single (gramZeroBlockOfEdge p V hk hδ e)]
    · simp only [gramZeroBlockOfEdge_mem p V hk hδ e,ite_true,mul_one]
    · intro b _ hne
      have hnot : e∉gramBlockEdges p b := by
        intro he
        exact hne (gramZeroBlockOfEdge_eq p V hk hδ b e he).symm
      rw [ite_eq_right hnot,mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have houtside (e : Fin k) (he : e∉gramDiscoveryTreeEdges p) :
      w e=if e∈F then 1 else 0 := by
    let b : GramBlockIndex p:=⟨e,he⟩
    have hem : e∈gramBlockEdges p b :=
      (mem_coordinateEdgeSupport_iff_exists p _ e).mpr ⟨0,rfl⟩
    have hb : gramZeroBlockOfEdge p V hk hδ e=b :=
      gramZeroBlockOfEdge_eq p V hk hδ b e hem
    rw [hw,hb]
  have hboundary (S : Quotient p.sample) :
      (∑e : Fin k,w e*gramEdgeIncidence p e S)=0 := by
    dsimp only [w]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _=∑b : GramBlockIndex p,(if b.val∈F then (1 : ZMod 2) else 0)*
          (∑e : Fin k,(if e∈gramBlockEdges p b then 1 else 0)*gramEdgeIncidence p e S) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring
      _=0 := by
        apply Finset.sum_eq_zero
        intro b _
        change (if b.val∈F then (1 : ZMod 2) else 0)*
          gramSupportBoundary p (gramBlockEdges p b) S=0
        have hz : gramSupportBoundary p (gramBlockEdges p b) S=0 :=
          gramCoordinateSupport_boundary_zero p V (Quotient.mk p.coordinate (b.val,0)) S
        rw [hz,mul_zero]
  let v : Fin k→ ZMod 2 := fun e=>(if e∈F then 1 else 0)-w e
  have htree : ∀e,v e≠0→ e∈gramDiscoveryTreeEdges p := by
    intro e hve
    by_contra he
    apply hve
    change (if e∈F then (1 : ZMod 2) else 0)-w e=0
    rw [houtside e he,sub_self]
  have hvboundary (S : Quotient p.sample) :
      (∑e : Fin k,v e*gramEdgeIncidence p e S)=0 := by
    change (∑e : Fin k,((if e∈F then (1 : ZMod 2) else 0)-w e)*
      gramEdgeIncidence p e S)=0
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    change gramSupportBoundary p F S-(∑e : Fin k,w e*gramEdgeIncidence p e S)=0
    rw [hF S,hboundary S,sub_self]
  have hv := gramDiscoveryTree_weight_kernel p v htree hvboundary
  have hFw (e : Fin k) : (if e∈F then (1 : ZMod 2) else 0)=w e := by
    have he:=hv e
    change (if e∈F then (1 : ZMod 2) else 0)-w e=0 at he
    exact sub_eq_zero.mp he
  have hconstant (C : Quotient p.coordinate) (e f : Fin k)
      (he : e∈coordinateEdgeSupport p C) (hf : f∈coordinateEdgeSupport p C) :
      e∈F↔f∈F := by
    let a:=gramNonTreeCoordinateAnchor p V C
    let b : GramBlockIndex p:=⟨a.val.1,a.property⟩
    have ha : Quotient.mk p.coordinate (a.val.1,a.val.2)=C :=
      gramNonTreeCoordinateAnchor_class p V C
    have hC : coordinateEdgeSupport p C=gramBlockEdges p b := by
      rw [←ha]
      exact coordinateEdgeSupport_eq_left_twin_of_zero_deficit p V hk hδ
        a.val.1 a.property a.val.2
    have heb : gramZeroBlockOfEdge p V hk hδ e=b :=
      gramZeroBlockOfEdge_eq p V hk hδ b e (hC ▸ he)
    have hfb : gramZeroBlockOfEdge p V hk hδ f=b :=
      gramZeroBlockOfEdge_eq p V hk hδ b f (hC ▸ hf)
    have hif : (if e∈F then (1 : ZMod 2) else 0)=
        if f∈F then 1 else 0 := by
      rw [hFw e,hFw f,hw e,hw f,heb,hfb]
    by_cases heF : e∈F
    · have hfF : f∈F := by
        by_contra hfF
        simp only [ite_eq_left heF,ite_eq_right hfF,one_ne_zero] at hif
      exact iff_of_true heF hfF
    · have hfF : f∉F := by
        intro hfF
        simp only [ite_eq_right heF,ite_eq_left hfF,zero_ne_one] at hif
      exact iff_of_false heF hfF
  intro z hz
  let C:=Quotient.mk p.coordinate (gramFactorCoordinate z.1)
  have hc : Quotient.mk p.coordinate (gramFactorCoordinate (V.val.val z).1)=C :=
    congrArg Prod.snd (V.property z)
  have he : z.1.1∈coordinateEdgeSupport p C :=
    (mem_coordinateEdgeSupport_iff_exists p C z.1.1).mpr
      ⟨(gramFactorCoordinate z.1).2,rfl⟩
  have hf : (V.val.val z).1.1∈coordinateEdgeSupport p C :=
    (mem_coordinateEdgeSupport_iff_exists p C (V.val.val z).1.1).mpr
      ⟨(gramFactorCoordinate (V.val.val z).1).2,hc⟩
  exact (hconstant C z.1.1 (V.val.val z).1.1 he hf).mp hz

/-- A literal escaping mate from an actual even edge subset excludes the
zero-deficit sector. The concatenate chart must derive hF from the ORIGINAL
closed copy; this lemma supplies no connectedness or count premise. -/
theorem gram_dimension_deficit_ge_one_of_even_subset_crossing {k : ℕ}
    (p : GramWickPattern k) (V : GramPatternPairing p) (hk : 0< k)
    (F : Finset (Fin k))
    (hF : ∀S : Quotient p.sample,gramSupportBoundary p F S=0)
    (z : GramWickSlot k) (hz : z.1.1∈F) (hcross : (V.val.val z).1.1∉F) :
    1≤ gramDimensionDeficit p := by
  have hn := gram_dimension_deficit_nonneg p V hk
  have hne : gramDimensionDeficit p≠0 := by
    intro hδ
    exact hcross (gram_zero_deficit_even_subset_mate_closed p V hk hδ F hF z hz)
  omega

end EllipsoidFitting.Graph.CompressedLiftGram
