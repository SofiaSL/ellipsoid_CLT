import graph.core.greedy_finite_encoding
import graph.core.mixed_pair

/-!
# Actual fixed-tree core encoding with binary regular-row entropy

The fixed original graph word needs no tree-reveal or placement payload.
Its literal exceptional metadata determines the physical cut.  The checked
mixed adaptive stream then uses one binary symbol per regular row pair and
one ternary symbol per bad owner.  This module combines those actual records
into a complete pattern/Wick injection; no decoder premise is supplied.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev FixedWordMixedAlphabet {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (e c : ℕ) :=
  Σ R : BoundedCoreMetadata ts e c, GlobalMixedPairRecord ts (metadataCut ts R)

noncomputable def fixedWordMixedEncode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (e c : ℕ)
    (P : CoreGlobalFiniteInput ts e c) : FixedWordMixedAlphabet ts e c :=
  ⟨boundedCoreMetadata ts P.val.2 e c P.property.2.1 P.property.2.2,
    actualGlobalMixedPairRecord ts
      (metadataCut ts (boundedCoreMetadata ts P.val.2 e c P.property.2.1 P.property.2.2))
      P.property.1 P.val.2
      (metadataCut_boundedCoreMetadata ts P.val.2 e c P.property.2.1 P.property.2.2).symm⟩

noncomputable def fixedWordMixedSeed {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (e c : ℕ)
    (R : FixedWordMixedAlphabet ts e c) (b : SquareOccurrence (Shapes ts)) :
    Option (FourierSlotOccurrence (Shapes ts)) :=
  if hb : b∈chronologicalRoots ts (metadataCut ts R.1) then some (R.2.1 ⟨b,hb⟩) else none

def fixedWordMixedPrimary {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (e c : ℕ)
    (R : FixedWordMixedAlphabet ts e c) : List (Fin 2) := R.2.2.1.val

def fixedWordMixedSecondary {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (e c : ℕ)
    (R : FixedWordMixedAlphabet ts e c) : List (Fin 3) := R.2.2.2.val

private theorem mixedPrimary_transport {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D₁ D₂ : Finset (Vertex ts)) (h₁ : mateVertexCuts ts W=D₁)
    (h₂ : mateVertexCuts ts W=D₂) (he : D₁=D₂) :
    (actualGlobalMixedPairRecord ts D₁ hNo W h₁).2.1.val =
      (actualGlobalMixedPairRecord ts D₂ hNo W h₂).2.1.val := by
  cases he
  rfl

private theorem mixedSecondary_transport {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D₁ D₂ : Finset (Vertex ts)) (h₁ : mateVertexCuts ts W=D₁)
    (h₂ : mateVertexCuts ts W=D₂) (he : D₁=D₂) :
    (actualGlobalMixedPairRecord ts D₁ hNo W h₁).2.2.val =
      (actualGlobalMixedPairRecord ts D₂ hNo W h₂).2.2.val := by
  cases he
  rfl

/-- Equal metadata, source-root images, and mixed streams reconstruct the
complete actual overlap/Wick input on the fixed original tree word. -/
theorem fixedWordMixedEncode_injective {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (e c : ℕ) :
    Function.Injective (fixedWordMixedEncode ts e c) := by
  intro P Q hcode
  let Rp := boundedCoreMetadata ts P.val.2 e c P.property.2.1 P.property.2.2
  let Rq := boundedCoreMetadata ts Q.val.2 e c Q.property.2.1 Q.property.2.2
  have hR : Rp=Rq := congrArg Sigma.fst hcode
  let D := metadataCut ts Rp
  have hcut : metadataCut ts Rp=metadataCut ts Rq := congrArg (metadataCut ts) hR
  have hD : mateVertexCuts ts P.val.2=D :=
    (metadataCut_boundedCoreMetadata ts P.val.2 e c P.property.2.1 P.property.2.2).symm
  have hDq0 : mateVertexCuts ts Q.val.2=metadataCut ts Rq :=
    (metadataCut_boundedCoreMetadata ts Q.val.2 e c Q.property.2.1 Q.property.2.2).symm
  have hDq : mateVertexCuts ts Q.val.2=D := hDq0.trans hcut.symm
  have hseeds : ∀ b∈chronologicalRoots ts D,
      P.val.2.mate (rowFiberSlot ts b (chronologicalEnter ts D b)) =
        Q.val.2.mate (rowFiberSlot ts b (chronologicalEnter ts D b)) := by
    intro b hb
    have hh := congrArg (fun R : FixedWordMixedAlphabet ts e c => fixedWordMixedSeed ts e c R b) hcode
    change (if _h : b∈chronologicalRoots ts (metadataCut ts Rp) then
        some (P.val.2.mate (rowFiberSlot ts b (chronologicalEnter ts (metadataCut ts Rp) b))) else none) =
      (if _h : b∈chronologicalRoots ts (metadataCut ts Rq) then
        some (Q.val.2.mate (rowFiberSlot ts b (chronologicalEnter ts (metadataCut ts Rq) b))) else none) at hh
    rw [← hcut] at hh
    split_ifs at hh with hmem
    · exact Option.some.inj hh
    · exact False.elim (hmem hb)
  have hprimary :
      (actualGlobalMixedPairRecord ts D P.property.1 P.val.2 hD).2.1.val =
        (actualGlobalMixedPairRecord ts D Q.property.1 Q.val.2 hDq).2.1.val := by
    have hh := congrArg (fixedWordMixedPrimary ts e c) hcode
    change (actualGlobalMixedPairRecord ts (metadataCut ts Rp) P.property.1 P.val.2 hD).2.1.val =
      (actualGlobalMixedPairRecord ts (metadataCut ts Rq) Q.property.1 Q.val.2 hDq0).2.1.val at hh
    exact hh.trans (mixedPrimary_transport ts Q.property.1 Q.val.2 _ D hDq0 hDq hcut.symm)
  have hsecondary :
      (actualGlobalMixedPairRecord ts D P.property.1 P.val.2 hD).2.2.val =
        (actualGlobalMixedPairRecord ts D Q.property.1 Q.val.2 hDq).2.2.val := by
    have hh := congrArg (fixedWordMixedSecondary ts e c) hcode
    change (actualGlobalMixedPairRecord ts (metadataCut ts Rp) P.property.1 P.val.2 hD).2.2.val =
      (actualGlobalMixedPairRecord ts (metadataCut ts Rq) Q.property.1 Q.val.2 hDq0).2.2.val at hh
    exact hh.trans (mixedSecondary_transport ts Q.property.1 Q.val.2 _ D hDq0 hDq hcut.symm)
  have hrecord : actualGlobalMixedPairRecord ts D P.property.1 P.val.2 hD =
      actualGlobalMixedPairRecord ts D Q.property.1 Q.val.2 hDq := by
    apply Prod.ext
    · funext b
      exact hseeds b.val b.property
    · exact Prod.ext (Subtype.ext hprimary) (Subtype.ext hsecondary)
  have hall := actualGlobalMixedPairRecord_regular_mates ts D P.property.1 Q.property.1
    P.val.2 Q.val.2 hD hDq hrecord
  have hregular : ∀ b, RegularSquare ts P.val.1 b → ∀ s : RowFiber ts b,
      P.val.2.mate (rowFiberSlot ts b s)=Q.val.2.mate (rowFiberSlot ts b s) := by
    intro b hb s
    have hbD : (.inl b : Vertex ts) ∉ D := by
      rw [← hD]
      exact (square_not_mem_mateVertexCuts_iff ts P.val.2 b).mpr hb
    exact hall b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbD⟩) s
  apply Subtype.ext
  exact patternWick_eq_of_boundedCoreMetadata_and_regular_rows ts P.property.1 Q.property.1
    P.val.2 Q.val.2 e c P.property.2.1 Q.property.2.1 P.property.2.2 Q.property.2.2 hR hregular

theorem metadataCut_chronologicalRoots_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hk : 0< k) {e c : ℕ}
    (R : BoundedCoreMetadata ts e c) :
    (chronologicalRoots ts (metadataCut ts R)).card ≤ 1+4*e+2*c := by
  have hr := chronologicalRoots_card_le_components ts (metadataCut ts R)
  have hc := cut_component_card_le_mixed ts hk (metadataCut ts R)
  have he := metadataCut_toLeft_card_le ts R
  have hcircle := metadataCut_toRight_card_le ts R
  change (chronologicalRoots ts (metadataCut ts R)).card ≤
    Nat.card (TraceCut.Component (Adjacent ts) (adjacent_symm ts) (metadataCut ts R)) at hr
  omega

theorem metadataCut_globalMixedPairRecord_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hk : 0< k) {e c : ℕ}
    (R : BoundedCoreMetadata ts e c) :
    Nat.card (GlobalMixedPairRecord ts (metadataCut ts R)) ≤
      (max 1 (Nat.card (FourierSlotOccurrence (Shapes ts))))^(1+4*e+2*c) *
        (2^(Nat.card (SquareOccurrence (Shapes ts))/2) * 3^(4*e+2*c)) := by
  rw [globalMixedPairRecord_card]
  have hroot := metadataCut_chronologicalRoots_card_le ts hk R
  have hrows := regularRowsOfCut_card_le_total_rows ts (metadataCut ts R)
  have hbad := sourceBadOwnerRows_card_le_mixed ts (metadataCut ts R)
  have he := metadataCut_toLeft_card_le ts R
  have hc := metadataCut_toRight_card_le ts R
  apply Nat.mul_le_mul
  · exact (Nat.pow_le_pow_left (le_max_right 1 _) _).trans
      (Nat.pow_le_pow_right (le_max_left 1 _) hroot)
  · exact Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
      (Nat.pow_le_pow_right (by decide : 0<3) (by omega))

theorem fixedWordMixedAlphabet_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hk : 0< k) (e c : ℕ) :
    Nat.card (FixedWordMixedAlphabet ts e c) ≤
      Nat.card (BoundedCoreMetadata ts e c) *
        (max 1 (Nat.card (FourierSlotOccurrence (Shapes ts))))^(1+4*e+2*c) *
        (2^(Nat.card (SquareOccurrence (Shapes ts))/2) * 3^(4*e+2*c)) := by
  classical
  let : Fintype (BoundedCoreMetadata ts e c) := Fintype.ofFinite _
  calc
    _ = ∑ R : BoundedCoreMetadata ts e c,
        Nat.card (GlobalMixedPairRecord ts (metadataCut ts R)) := Nat.card_sigma
    _ ≤ ∑ _R : BoundedCoreMetadata ts e c,
        (max 1 (Nat.card (FourierSlotOccurrence (Shapes ts))))^(1+4*e+2*c) *
          (2^(Nat.card (SquareOccurrence (Shapes ts))/2) * 3^(4*e+2*c)) :=
      Finset.sum_le_sum (fun R _ => metadataCut_globalMixedPairRecord_card_le ts hk R)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]
      exact (Nat.mul_assoc _ _ _).symm

theorem fixedWordMixedInput_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hk : 0< k) (e c : ℕ) :
    Nat.card (CoreGlobalFiniteInput ts e c) ≤
      Nat.card (BoundedCoreMetadata ts e c) *
        (max 1 (Nat.card (FourierSlotOccurrence (Shapes ts))))^(1+4*e+2*c) *
        (2^(Nat.card (SquareOccurrence (Shapes ts))/2) * 3^(4*e+2*c)) :=
  (Nat.card_le_card_of_injective (fixedWordMixedEncode ts e c)
    (fixedWordMixedEncode_injective ts e c)).trans (fixedWordMixedAlphabet_card_le ts hk e c)

theorem fixedWordMixedInput_card_le_total_cost {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hk : 0< k) (e c : ℕ) :
    Nat.card (CoreGlobalFiniteInput ts e c) ≤
      (((e+1)*(max 1 (∑ i, (ts i).cost))^(2*e)*(max 1 (4*e))^(2*e)) *
        ((c+1)*(max 1 (2*∑ i, (ts i).cost))^(2*c))) *
        (max 1 (4*∑ i, (ts i).cost))^(1+4*e+2*c) *
        (2^((∑ i, (ts i).cost)/2) * 3^(4*e+2*c)) := by
  have h := (fixedWordMixedInput_card_le ts hk e c).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (boundedCoreMetadata_card_le ts e c)))
  simpa only [original_slot_card_eq_four_total_cost,square_occurrence_card_eq_total_cost] using h

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
