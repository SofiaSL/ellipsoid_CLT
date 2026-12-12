import graph.vertical.root.pair.independent.gap_builder
import graph.vertical.root.pair.maximal.forest
import graph.vertical.root.pair.maximal.forest_circle_quotient
import graph.vertical.root.pair.chronological

/-! The actual maximal forest determines a native independent array in
 each original copy. Its only entries are the genuine local leading
 minima; the empty gaps carry M0. All lengths and their total are proved
 from the original retained-edge embedding, rather than supplied as data. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type*} [Fintype B]
namespace FreeInterval

 def rootedLeadingWordOfPositive : {t : ℕ} → 0 < t → GramZeroDefectSlice t → GramRootedLeadingWord t
  | 0,h,_ => False.elim ((Nat.lt_irrefl 0) h)
  | _+1,_,C => C

end FreeInterval
namespace FreeLinearInterval
open FreeInterval ProtectedFreeEar
section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ} {l : B → ℕ}
  (P : RawPairing τ k l) (X : SameRawNumericLabels τ k l next P d m)

noncomputable def maximalLocalLeading (I : MaximalSite τ k next P X) :
    GramZeroDefectSlice I.val.length :=
  ⟨⟨maximalLocalPattern τ k next P X I,maximalLocalPairing τ k next P X I,
      minimal τ k next I.val P X (maximalClosed τ k next P X I)⟩,
    maximalLocal_deficit τ k next P X I⟩

noncomputable def maximalLocalWord (I : MaximalSite τ k next P X) :
    GramRootedLeadingWord I.val.length :=
  rootedLeadingWordOfPositive I.val.length_pos (maximalLocalLeading τ k next P X I)

 omit [Fintype B] in
 theorem maximalLocalLeading_raw (I : MaximalSite τ k next P X) :
    gramMinimalConfigurationRaw (maximalLocalLeading τ k next P X I).val=
      maximalLocalRaw τ k next P X I := rfl

noncomputable def maximalAtGap (b : B)
    (j : Fin (forestResidualLength τ k next P X b+1))
    (hj : (chronologicalGapEdges (forestRetainedEmbedding τ k next P X b).toEmbedding j).Nonempty) :
    MaximalSite τ k next P X :=
  Classical.choose (exists_unique_maximal_at_nonempty_gap τ k next P X b j hj)

 omit [Fintype B] in
 theorem maximalAtGap_spec (b : B)
    (j : Fin (forestResidualLength τ k next P X b+1))
    (hj : (chronologicalGapEdges (forestRetainedEmbedding τ k next P X b).toEmbedding j).Nonempty) :
    ∃ hc : (maximalAtGap τ k next P X b j hj).val.1=b,
      maximalGapAt τ k next P X b (maximalAtGap τ k next P X b j hj) hc=j :=
  (Classical.choose_spec (exists_unique_maximal_at_nonempty_gap τ k next P X b j hj)).1

 omit [Fintype B] in
 theorem maximalGapAt_nonempty (b : B) (I : MaximalSite τ k next P X) (hc : I.val.1=b) :
    (chronologicalGapEdges (forestRetainedEmbedding τ k next P X b).toEmbedding
      (maximalGapAt τ k next P X b I hc)).Nonempty := by
  have hp:=I.val.2.property
  have ht:=I.val.2.val.2.isLt
  change I.val.start < I.val.stop at hp
  change I.val.stop < l I.val.1+1 at ht
  rw [hc] at ht
  let e : Fin (l b) := ⟨I.val.start,by omega⟩
  refine ⟨e,(mem_maximalGap_iff τ k next P X b I hc e).mpr ?_⟩
  exact ⟨Nat.le_refl _,hp⟩

 omit [Fintype B] in
 theorem maximalAtGap_eq (b : B)
    (j : Fin (forestResidualLength τ k next P X b+1))
    (hj : (chronologicalGapEdges (forestRetainedEmbedding τ k next P X b).toEmbedding j).Nonempty)
    (I : MaximalSite τ k next P X) (hc : I.val.1=b)
    (hgap : maximalGapAt τ k next P X b I hc=j) :
    maximalAtGap τ k next P X b j hj=I := by
  obtain ⟨hd,hg⟩:=maximalAtGap_spec τ k next P X b j hj
  exact maximalGapAt_injective τ k next P X b _ I hd hc (hg.trans hgap.symm)

 omit [Fintype B] in
 theorem maximalAtGap_length (b : B)
    (j : Fin (forestResidualLength τ k next P X b+1))
    (hj : (chronologicalGapEdges (forestRetainedEmbedding τ k next P X b).toEmbedding j).Nonempty) :
    (maximalAtGap τ k next P X b j hj).val.length=
      (chronologicalGapEdges (forestRetainedEmbedding τ k next P X b).toEmbedding j).card := by
  let I:=maximalAtGap τ k next P X b j hj
  obtain ⟨hc,hgap⟩:=maximalAtGap_spec τ k next P X b j hj
  have hb:=maximalGapAt_boundaries τ k next P X b I hc
  have hg : maximalGapAt τ k next P X b I hc=j := hgap
  have hl : (retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding j).val=I.val.start :=
    (congrArg (fun a => (retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding a).val) hg).symm.trans hb.1
  have hr : (chronologicalGapRight (forestRetainedEmbedding τ k next P X b) j).val=I.val.stop :=
    (congrArg (fun a => (chronologicalGapRight (forestRetainedEmbedding τ k next P X b) a).val) hg).symm.trans hb.2
  symm
  calc
    (chronologicalGapEdges (forestRetainedEmbedding τ k next P X b).toEmbedding j).card=
        (chronologicalGapRight (forestRetainedEmbedding τ k next P X b) j).val-
          (retainedPositionMap (forestRetainedEmbedding τ k next P X b).toEmbedding j).val :=
      chronologicalGapEdges_card_eq_boundaries _ _
    _=I.val.stop-I.val.start := by rw [hr,hl]
    _=I.val.length := rfl

noncomputable def forestGapWord (b : B) (j : Fin (forestResidualLength τ k next P X b+1)) :
    Σt : ℕ,GramRootedLeadingWord t :=
  if hj : (chronologicalGapEdges (forestRetainedEmbedding τ k next P X b).toEmbedding j).Nonempty then
    let I:=maximalAtGap τ k next P X b j hj
    ⟨I.val.length,maximalLocalWord τ k next P X I⟩
  else ⟨0,()⟩

 omit [Fintype B] in
 theorem forestGapWord_length (b : B) (j : Fin (forestResidualLength τ k next P X b+1)) :
    (forestGapWord τ k next P X b j).1=
      (chronologicalGapEdges (forestRetainedEmbedding τ k next P X b).toEmbedding j).card := by
  by_cases hj : (chronologicalGapEdges (forestRetainedEmbedding τ k next P X b).toEmbedding j).Nonempty
  · simpa only [forestGapWord,dite_eq_left hj] using maximalAtGap_length τ k next P X b j hj
  · have he : (chronologicalGapEdges (forestRetainedEmbedding τ k next P X b).toEmbedding j).card=0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hj)
    simp only [forestGapWord,dite_eq_right hj]
    exact he.symm

 omit [Fintype B] in
 theorem forestGapWord_at_maximal (b : B) (I : MaximalSite τ k next P X) (hc : I.val.1=b) :
    forestGapWord τ k next P X b (maximalGapAt τ k next P X b I hc)=
      ⟨I.val.length,maximalLocalWord τ k next P X I⟩ := by
  have hn:=maximalGapAt_nonempty τ k next P X b I hc
  have hI:=maximalAtGap_eq τ k next P X b _ hn I hc rfl
  simp only [forestGapWord,dite_eq_left hn]
  exact congrArg (fun J : MaximalSite τ k next P X =>
    (⟨J.val.length,maximalLocalWord τ k next P X J⟩ : Σt : ℕ,GramRootedLeadingWord t)) hI

 omit [Fintype B] in
 theorem forestGapWord_sum (b : B) :
    (∑j,(forestGapWord τ k next P X b j).1)=l b-forestResidualLength τ k next P X b := by
  calc
    (∑j,(forestGapWord τ k next P X b j).1)=
        ∑j,(chronologicalGapEdges (forestRetainedEmbedding τ k next P X b).toEmbedding j).card := by
      apply Finset.sum_congr rfl
      intro j _
      exact forestGapWord_length τ k next P X b j
    _=l b-forestResidualLength τ k next P X b :=
      chronologicalGap_total_eq_sub (forestRetainedEmbedding τ k next P X b)

noncomputable def forestNativeGapArray (b : B) :
    IndependentLeadingGapArray (forestResidualLength τ k next P X b+1)
      (l b-forestResidualLength τ k next P X b) :=
  independentLeadingGapBuild _ _ (forestGapWord τ k next P X b) (forestGapWord_sum τ k next P X b)

 omit [Fintype B] in
 theorem forestNativeGapArray_lookup (b : B) (j : Fin (forestResidualLength τ k next P X b+1)) :
    independentLeadingGapLookup (forestNativeGapArray τ k next P X b) j=forestGapWord τ k next P X b j :=
  independentLeadingGapLookup_build _ _ _ _ j

 omit [Fintype B] in
 theorem forestNativeGapArray_lookup_length (b : B) (j : Fin (forestResidualLength τ k next P X b+1)) :
    (independentLeadingGapLookup (forestNativeGapArray τ k next P X b) j).1=
      (chronologicalGapEdges (forestRetainedEmbedding τ k next P X b).toEmbedding j).card :=
  (congrArg Sigma.fst (forestNativeGapArray_lookup τ k next P X b j)).trans
    (forestGapWord_length τ k next P X b j)

end Actual
end FreeLinearInterval
end EllipsoidFitting.Graph.VerticalRootPairGramWick
