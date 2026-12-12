import graph.offdiag.gram.local.closed_interval
import graph.offdiag.gram.cyclic.permutation_uniqueness
import graph.offdiag.gram.rooted.local_word_family
import graph.offdiag.gram.closed.interval_singleton_root
import graph.offdiag.gram.intrinsic.cyclic_ports
import graph.offdiag.gram.one_edge_loop
import graph.offdiag.gram.intrinsic.fixed_block_colors

/-!
# One edge loop weight

This module collects the following parts, each in its own section:

- `full_interval_reindex`: A full literal interval is precisely the original cyclic reindex
- `interval_exterior_boundary_cases`: Exact exterior kernels and the empty removed-word case
- `one_edge_loop_weight`: Exact finite colors and weight of the literal one-edge loop
-/

/-! ## `full_interval_reindex` -/

section

/-! # A full literal interval is precisely the original cyclic reindex

This includes the exterior of an empty removed word. Its numerical weight
and deficit are unchanged; no zero-length sample class is introduced.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem gramLocalCyclicEdge_full {k : ℕ} (hk : 0< k) (a i : Fin k) :
    gramLocalCyclicEdge hk a (Nat.le_refl k) i=finCycle a i := by
  apply Fin.ext
  change (a.val+i.val)%k=(i.val+a.val)%k
  rw [Nat.add_comm]

 theorem gramLocalCyclicSlot_full {k : ℕ} (hk : 0< k) (a : Fin k) (x : GramWickSlot k) :
    gramLocalCyclicSlot hk a (Nat.le_refl k) x=gramSlotReindex (finCycle a) x := by
  apply Sigma.ext
  · exact Prod.ext (gramLocalCyclicEdge_full hk a x.1.1) rfl
  · exact heq_of_eq (Subsingleton.elim _ _)

 theorem gramLocalClosedRawPairing_full_reindex {k : ℕ} (hk : 0< k) (a : Fin k)
    (P : GramRawPairing k) (hclosed : GramLocalIntervalMateClosed hk a (Nat.le_refl k) P) :
    gramLocalClosedRawPairing hk a (Nat.le_refl k) P hclosed=
      gramRawPairingReindex P (finCycle a) := by
  apply Wick.Pairing.ext
  intro x
  apply (gramSlotReindex (finCycle a)).injective
  rw [gramRawPairingReindex_conjugate,←gramLocalCyclicSlot_full hk a,
    gramLocalClosedRawPairing_original,gramLocalCyclicSlot_full hk a]

 theorem gramLocalClosedPattern_full_reindex {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (a : Fin k) :
    gramLocalClosedPattern p hk a (Nat.le_refl k)=p.cyclicReindex (finCycle a) := by
  apply GramWickPattern.ext
  · apply Setoid.ext
    intro i j
    change p.sample.r (gramLocalCyclicEdge hk a (Nat.le_refl k) i)
      (gramLocalCyclicEdge hk a (Nat.le_refl k) j) ↔ p.sample.r (finCycle a i) (finCycle a j)
    rw [gramLocalCyclicEdge_full,gramLocalCyclicEdge_full]
  · apply Setoid.ext
    intro i j
    change p.coordinate.r (gramLocalCyclicEdge hk a (Nat.le_refl k) i.1,i.2)
      (gramLocalCyclicEdge hk a (Nat.le_refl k) j.1,j.2) ↔
      p.coordinate.r (finCycle a i.1,i.2) (finCycle a j.1,j.2)
    rw [gramLocalCyclicEdge_full,gramLocalCyclicEdge_full]

 theorem gramLocalClosedPattern_full_deficit {k : ℕ} (p : GramWickPattern k)
    (hk : 0< k) (a : Fin k) :
    gramDimensionDeficit (gramLocalClosedPattern p hk a (Nat.le_refl k))=gramDimensionDeficit p := by
  rw [gramLocalClosedPattern_full_reindex,gramDimensionDeficit_cyclicReindex]

 theorem gramLocalClosedPairing_full_minimal {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (hk : 0< k) (a : Fin k) (hclose : p.sample.r (gramChronologicalEdgeAt hk a k) a)
    (hclosed : GramLocalIntervalMateClosed hk a (Nat.le_refl k) W.val) :
    gramMinimalPattern (gramLocalClosedPairing p W hk a (Nat.le_refl k) hclose hclosed)=
      gramLocalClosedPattern p hk a (Nat.le_refl k) := by
  apply GramWickPattern.ext
  · change gramSampleSetoid (gramLocalClosedRawPairing hk a (Nat.le_refl k) W.val hclosed)=_
    rw [gramLocalClosedRawPairing_full_reindex,
      gramSampleSetoid_reindex_eq _ _ (finCycle_nextIndex a)]
    change Setoid.comap (finCycle a) (gramMinimalPattern W).sample=_
    rw [hmin]
    exact (congrArg GramWickPattern.sample (gramLocalClosedPattern_full_reindex p hk a)).symm
  · change gramCoordinateSetoid (gramLocalClosedRawPairing hk a (Nat.le_refl k) W.val hclosed)=_
    rw [gramLocalClosedRawPairing_full_reindex,gramCoordinateSetoid_reindex_eq]
    change Setoid.comap (gramCoordinateReindex (finCycle a)) (gramMinimalPattern W).coordinate=_
    rw [hmin]
    exact (congrArg GramWickPattern.coordinate (gramLocalClosedPattern_full_reindex p hk a)).symm

 theorem gramLocalClosedRawPairing_full_weight {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (hk : 0< k) (a : Fin k)
    (hclosed : GramLocalIntervalMateClosed hk a (Nat.le_refl k) W.val) (d m : ℕ) :
    gramGeneratedColorWeight (gramLocalClosedRawPairing hk a (Nat.le_refl k) W.val hclosed) d m=
      gramGeneratedColorWeight W.val d m := by
  rw [gramLocalClosedRawPairing_full_reindex]
  have h := gramMinimalColorWeight_reindex (⟨p,W,hmin⟩ : GramMinimalConfiguration k)
    (finCycle a) (finCycle_nextIndex a) d m
  simp only [gramMinimalColorWeight_eq_generated] at h
  exact h

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `interval_exterior_boundary_cases` -/

section

/-! # Exact exterior kernels and the empty removed-word case

An empty removed interval has no sample class to glue. Its exterior is
just a full cyclic reindex, so both deficit and full numerical weight
are unchanged. Nonempty closed intervals use the injective quotient maps.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k n : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hmin : gramMinimalPattern W=p) (hk : 0< k) (a : Fin k)
variable (hn : n≤ k) (hq0 : 0< k-n)
variable (hclose : p.sample.r (gramChronologicalEdgeAt hk a n) a)
variable (hclosed : GramLocalIntervalMateClosed hk a hn W.val)

include hmin hq0 in
 theorem gramLocalExteriorPairing_minimal_all :
    gramMinimalPattern (gramLocalExteriorPairing p W hk a hn hclose hclosed)=
      gramLocalClosedPattern p hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) := by
  by_cases hn0 : 0< n
  · exact gramLocalExteriorPairing_minimal p W hmin hk a hn hn0 hq0 hclose hclosed
  · have hzero : n=0 := by omega
    subst n
    unfold gramLocalExteriorPairing
    simp only [Nat.sub_zero]
    apply gramLocalClosedPairing_full_minimal p W hmin

include hmin hq0 in
 theorem gramLocalExteriorPairing_empty_deficit (hzero : n=0) :
    gramDimensionDeficit (gramMinimalPattern (gramLocalExteriorPairing p W hk a hn hclose hclosed))=
      gramDimensionDeficit p := by
  rw [gramLocalExteriorPairing_minimal_all p W hmin hk a hn hq0 hclose hclosed]
  subst n
  simp only [gramChronologicalEdgeAt_zero,Nat.sub_zero]
  exact gramLocalClosedPattern_full_deficit p hk a

include hmin in
 theorem gramLocalExteriorPairing_empty_weight (hzero : n=0) (d m : ℕ) :
    gramGeneratedColorWeight (gramLocalExteriorPairing p W hk a hn hclose hclosed).val d m=
      gramGeneratedColorWeight W.val d m := by
  subst n
  unfold gramLocalExteriorPairing
  simp only [Nat.sub_zero]
  apply gramLocalClosedRawPairing_full_weight p W hmin

include hmin hq0 in
 theorem gramLocalExteriorPairing_empty_covered_iff (hzero : n=0) (i : Fin (k-n)) :
    i∈gramIntrinsicCoveredEdges (gramMinimalPattern (gramLocalExteriorPairing p W hk a hn hclose hclosed)) ↔
      gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) i∈
        gramIntrinsicCoveredEdges p := by
  rw [gramLocalExteriorPairing_minimal_all p W hmin hk a hn hq0 hclose hclosed]
  subst n
  simp only [gramChronologicalEdgeAt_zero,Nat.sub_zero]
  rw [gramLocalClosedPattern_full_reindex,gramLocalCyclicEdge_full]
  exact gramIntrinsicCoveredEdges_cyclic_mem p (finCycle a) (finCycle_nextIndex a) i

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `one_edge_loop_weight` -/

section

/-! # Exact finite colors and weight of the literal one-edge loop

The two ordered coordinate ports form one unequal color pair. Fixing that
actual ordered pair leaves one coordinate coloring. Its rooted normalized
weight is1-1/d and its full weight is m times that quantity.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramOneLoopCoordinateColorsEquiv (d : ℕ) :
    GramGeneratedCoordinateClassLabels gramOneLoopRawPairing d ≃ (Fin 2 ↪ Fin d) where
  toFun L := ⟨fun u => L.val (Quotient.mk _ ((0 : Fin 1),u)),by
    intro u v h
    fin_cases u <;> fin_cases v
    · rfl
    · exact False.elim (L.property 0 h)
    · exact False.elim (L.property 0 h.symm)
    · rfl⟩
  invFun e := ⟨fun C => e (gramOneCoordinateQuotientEquiv gramOneLoopPattern C),by
    intro i h
    change e (0 : Fin 2)=e 1 at h
    exact (by decide : (0 : Fin 2)≠1) (e.injective h)⟩
  left_inv L := by
    apply Subtype.ext
    funext C
    induction C using Quotient.inductionOn with
    | h c =>
      rcases c with ⟨i,u⟩
      have hi : i=(0 : Fin 1) := Subsingleton.elim _ _
      subst i
      rfl
  right_inv e := by
    apply Function.Embedding.ext
    intro u
    rfl

theorem gramOneLoopCoordinateColors_card (d : ℕ) :
    Nat.card (GramGeneratedCoordinateClassLabels gramOneLoopRawPairing d)=d.descFactorial 2 := by
  rw [Nat.card_congr (gramOneLoopCoordinateColorsEquiv d)]
  simp only [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin]

abbrev GramOneLoopFixedOrderedColors {d : ℕ} (e : Fin 2 ↪ Fin d) :=
  {L : GramGeneratedCoordinateClassLabels gramOneLoopRawPairing d //
    ∀u : Fin 2,L.val (Quotient.mk _ ((0 : Fin 1),u))=e u}

theorem gramOneLoopFixedOrderedColors_card {d : ℕ} (e : Fin 2 ↪ Fin d) :
    Nat.card (GramOneLoopFixedOrderedColors e)=1 := by
  let E := (gramOneLoopCoordinateColorsEquiv d).subtypeEquiv
    (p := fun L => ∀u : Fin 2,L.val (Quotient.mk _ ((0 : Fin 1),u))=e u)
    (q := fun f => f=e) (by
      intro L
      constructor
      · intro h
        exact Function.Embedding.ext h
      · intro h u
        exact congrArg (fun f : Fin 2 ↪ Fin d => f u) h)
  rw [Nat.card_congr E]
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨e,rfl⟩,?_⟩
  intro f
  exact Subtype.ext f.property

theorem gramOneLoopRootedWeight (d m : ℕ) (hd : 1 < d) :
    gramRootedGeneratedColorWeight gramOneLoopRawPairing (by decide) d m=1-(d : ℝ)⁻¹ := by
  have hd0 : (d : ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  unfold gramRootedGeneratedColorWeight
  rw [gramRootedGeneratedClassLabels_card,gramOneLoopGenerated_sample_card,gramOneLoopCoordinateColors_card]
  simp only [Nat.sub_self,pow_zero,one_mul,Nat.cast_descFactorial_two,Nat.mul_one]
  have hinv : (d : ℝ)*(d : ℝ)⁻¹=1 := mul_inv_cancel₀ hd0
  calc
    _=((d : ℝ)*(d : ℝ)⁻¹)*(((d : ℝ)-1)*(d : ℝ)⁻¹) := by ring
    _=((d : ℝ)-1)*(d : ℝ)⁻¹ := by rw [hinv,one_mul]
    _=1-(d : ℝ)⁻¹ := by rw [sub_mul,hinv,one_mul]

theorem gramOneLoopFullWeight (d m : ℕ) (hd : 1 < d) :
    gramGeneratedColorWeight gramOneLoopRawPairing d m=(m : ℝ)*(1-(d : ℝ)⁻¹) := by
  rw [gramGeneratedColorWeight_eq_m_mul_rooted gramOneLoopRawPairing (by decide) d m,
    gramOneLoopRootedWeight d m hd]

theorem gramOneLoopMinimalWeight (d m : ℕ) (hd : 1 < d) :
    gramMinimalColorWeight gramOneLoopMinimalConfiguration d m=(m : ℝ)*(1-(d : ℝ)⁻¹) := by
  rw [gramMinimalColorWeight_eq_generated]
  exact gramOneLoopFullWeight d m hd

end EllipsoidFitting.Graph.CompressedLiftGram

end
