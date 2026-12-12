import graph.offdiag.gram.intrinsic.far
import graph.offdiag.gram.dirty.support_core

/-! # Original two-state mates of an actual clean two-edge block

The literal support determines its endpoint fiber. Original mate closure,
coordinate distinctness and coordinate preservation then force one SAME
Fin2 permutation at source and target. No new matching is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

private theorem cleanPair_endpoint_class_injective {k : ℕ} (p : GramWickPattern k)
    (i : Fin k) (hn : Quotient.mk p.sample i≠Quotient.mk p.sample (nextIndex i)) :
    Function.Injective (fun s : Fin 2 => gramSampleEndpointClass p (i,s)) := by
  intro s t h
  fin_cases s <;> fin_cases t
  · rfl
  · exact False.elim (hn (by simpa [gramSampleEndpointClass] using h))
  · exact False.elim (hn (by simpa [gramSampleEndpointClass] using h.symm))
  · rfl

private theorem cleanPair_endpoint_class_eq {k : ℕ} (p : GramWickPattern k)
    (i j : Fin k) (hsrc : Quotient.mk p.sample j=Quotient.mk p.sample i)
    (htgt : Quotient.mk p.sample (nextIndex j)=Quotient.mk p.sample (nextIndex i))
    (s : Fin 2) : gramSampleEndpointClass p (j,s)=gramSampleEndpointClass p (i,s) := by
  fin_cases s
  · simpa [gramSampleEndpointClass] using hsrc
  · simpa [gramSampleEndpointClass] using htgt

/-- The cover consists of the two actual original occurrences of the SAME
endpoint tag. It is deduced from the whole support and sample alignment. -/
theorem gramCleanPair_endpoint_cover {k : ℕ} (p : GramWickPattern k)
    (B : GramIntrinsicCleanBlocks p) (i j : Fin k)
    (hsupport : gramIntrinsicCleanBlockEdges p B={i,j})
    (hn : Quotient.mk p.sample i≠Quotient.mk p.sample (nextIndex i))
    (hsrc : Quotient.mk p.sample j=Quotient.mk p.sample i)
    (htgt : Quotient.mk p.sample (nextIndex j)=Quotient.mk p.sample (nextIndex i))
    (s : Fin 2) (a : GramSampleEndpoint k)
    (ha : a.1∈gramIntrinsicCleanBlockEdges p B)
    (hs : gramSampleEndpointClass p a=gramSampleEndpointClass p (i,s)) :
    a=(i,s) ∨ a=(j,s) := by
  rw [hsupport] at ha
  rcases a with ⟨e,t⟩
  rcases Finset.mem_insert.mp ha with he|he
  · change e=i at he
    subst e
    exact Or.inl (Prod.ext rfl (cleanPair_endpoint_class_injective p i hn hs))
  · have hej : e=j := Finset.mem_singleton.mp he
    subst e
    have ht : t=s := cleanPair_endpoint_class_injective p i hn
      ((cleanPair_endpoint_class_eq p i j hsrc htgt t).symm.trans hs)
    exact Or.inr (Prod.ext rfl ht)

/-- Every displayed mate is the original raw colored mate, with the actual
coordinate port read from it. -/
theorem gramCleanPair_endpoint_mate {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p) (i j : Fin k)
    (hsupport : gramIntrinsicCleanBlockEdges p B={i,j})
    (hn : Quotient.mk p.sample i≠Quotient.mk p.sample (nextIndex i))
    (hsrc : Quotient.mk p.sample j=Quotient.mk p.sample i)
    (htgt : Quotient.mk p.sample (nextIndex j)=Quotient.mk p.sample (nextIndex i))
    (s u : Fin 2) : W.val.val (gramEndpointSlot (i,s) u)=
      gramEndpointSlot (j,s) (gramDirtyEndpointPortMap W (i,s) u) := by
  let x := gramEndpointSlot (i,s) u
  let y := W.val.val x
  have hxi : x.1.1∈gramIntrinsicCleanBlockEdges p B := by
    rw [gramEndpointSlot_edge,hsupport]
    exact Finset.mem_insert_self _ _
  have hye := gramIntrinsicCleanBlockEdges_mate_mem p W B x hxi
  have hys : gramSampleEndpointClass p (gramSlotEndpoint y)=gramSampleEndpointClass p (i,s) := by
    rw [gramSlotEndpoint_sample_class]
    have hh := congrArg Prod.fst (W.property x)
    change Quotient.mk p.sample (gramFactorSample y.1)=
      Quotient.mk p.sample (gramFactorSample x.1) at hh
    exact hh.trans (gramEndpointSlot_sample_class p (i,s) u)
  have hy : gramSlotEndpoint y=(j,s) := by
    rcases gramCleanPair_endpoint_cover p B i j hsupport hn hsrc htgt s
      (gramSlotEndpoint y) hye hys with ha|hb
    · exact False.elim (gram_same_endpoint_mate_impossible p W (i,s) u ha)
    · exact hb
  have hh := gramEndpointSlot_eta y
  rw [hy] at hh
  exact hh.symm

theorem gramCleanPair_source_port_injective {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p) (i j : Fin k)
    (hsupport : gramIntrinsicCleanBlockEdges p B={i,j})
    (hn : Quotient.mk p.sample i≠Quotient.mk p.sample (nextIndex i))
    (hsrc : Quotient.mk p.sample j=Quotient.mk p.sample i)
    (htgt : Quotient.mk p.sample (nextIndex j)=Quotient.mk p.sample (nextIndex i)) :
    Function.Injective (gramDirtyEndpointPortMap W (i,0)) := by
  intro u v h
  have hm : W.val.val (gramEndpointSlot (i,0) u)=W.val.val (gramEndpointSlot (i,0) v) := by
    rw [gramCleanPair_endpoint_mate p W B i j hsupport hn hsrc htgt,
      gramCleanPair_endpoint_mate p W B i j hsupport hn hsrc htgt,h]
  have he := W.val.val.injective hm
  simpa only [gramEndpointSlot_port] using congrArg gramSlotPort he

noncomputable def gramCleanPairPortEquiv {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p) (i j : Fin k)
    (hsupport : gramIntrinsicCleanBlockEdges p B={i,j})
    (hn : Quotient.mk p.sample i≠Quotient.mk p.sample (nextIndex i))
    (hsrc : Quotient.mk p.sample j=Quotient.mk p.sample i)
    (htgt : Quotient.mk p.sample (nextIndex j)=Quotient.mk p.sample (nextIndex i)) : Equiv.Perm (Fin 2) :=
  Equiv.ofBijective (gramDirtyEndpointPortMap W (i,0))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨gramCleanPair_source_port_injective p W B i j hsupport hn hsrc htgt,rfl⟩)

/-- Coordinate preservation forces the target port permutation to be the
SAME original permutation read at the source. -/
theorem gramCleanPair_same_port_mates {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p) (i j : Fin k)
    (hsupport : gramIntrinsicCleanBlockEdges p B={i,j})
    (hn : Quotient.mk p.sample i≠Quotient.mk p.sample (nextIndex i))
    (hsrc : Quotient.mk p.sample j=Quotient.mk p.sample i)
    (htgt : Quotient.mk p.sample (nextIndex j)=Quotient.mk p.sample (nextIndex i))
    (s u : Fin 2) : W.val.val (gramEndpointSlot (i,s) u)=
      gramEndpointSlot (j,s) (gramCleanPairPortEquiv p W B i j hsupport hn hsrc htgt u) := by
  let E := gramCleanPairPortEquiv p W B i j hsupport hn hsrc htgt
  have hc (t : Fin 2) : Quotient.mk p.coordinate (j,gramDirtyEndpointPortMap W (i,t) u)=
      Quotient.mk p.coordinate (i,u) := by
    have hh := congrArg Prod.snd (W.property (gramEndpointSlot (i,t) u))
    change Quotient.mk p.coordinate (gramFactorCoordinate (W.val.val (gramEndpointSlot (i,t) u)).1)=
      Quotient.mk p.coordinate (gramFactorCoordinate (gramEndpointSlot (i,t) u).1) at hh
    rw [gramCleanPair_endpoint_mate p W B i j hsupport hn hsrc htgt,
      gramEndpointSlot_coordinate,gramEndpointSlot_coordinate] at hh
    exact hh
  have he : gramDirtyEndpointPortMap W (i,s) u=E u :=
    gramCoordinateClass_port_injective p j ((hc s).trans (hc 0).symm)
  rw [gramCleanPair_endpoint_mate p W B i j hsupport hn hsrc htgt,he]

theorem gramCleanPair_reverse_same_port_mates {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p) (i j : Fin k)
    (hsupport : gramIntrinsicCleanBlockEdges p B={i,j})
    (hn : Quotient.mk p.sample i≠Quotient.mk p.sample (nextIndex i))
    (hsrc : Quotient.mk p.sample j=Quotient.mk p.sample i)
    (htgt : Quotient.mk p.sample (nextIndex j)=Quotient.mk p.sample (nextIndex i))
    (s u : Fin 2) : W.val.val (gramEndpointSlot (j,s) u)=
      gramEndpointSlot (i,s) ((gramCleanPairPortEquiv p W B i j hsupport hn hsrc htgt).symm u) := by
  let E := gramCleanPairPortEquiv p W B i j hsupport hn hsrc htgt
  have hh := gramCleanPair_same_port_mates p W B i j hsupport hn hsrc htgt s (E.symm u)
  change W.val.val (gramEndpointSlot (i,s) (E.symm u))=gramEndpointSlot (j,s) (E (E.symm u)) at hh
  rw [E.apply_symm_apply] at hh
  rw [←hh]
  exact W.val.property.1 (gramEndpointSlot (i,s) (E.symm u))

end EllipsoidFitting.Graph.CompressedLiftGram
