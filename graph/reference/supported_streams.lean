import graph.reference.last_tree_run
import graph.core.prefix_supported_streams

/-! # Finite supported words for the actual reference LAST streams

The actual normalized clean packets and unmatched tree values enter the
same finite weighted covariance/ordinary alphabets. Weights agree exactly;
no second row-star normalization or unrelated coefficient word is inserted.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open Quantitative ProperOrbitCoefficientMass CostConstrainedWords

theorem actualReferenceLastTreeRun_clean_supported {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (f : DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) :
    ∀ P ∈ (actualReferenceLastTreeRun ts d p h W).compact.clean,
      P.1 ∈ f.support ∧ P.2.1 ∈ f.support :=
  actualGeneralLastTreeRun_clean_supported ts d p h W _ _ _
    (Finset.subset_union_left.trans Finset.subset_union_left)
    (initialReferenceTreeBlocks_subset_unpaired ts d h W) f hs

theorem actualReferenceLastTreeRun_ordinary_supported {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (f : DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) :
    ∀ t ∈ (actualReferenceLastTreeRun ts d p h W).trees, t ∈ f.support :=
  actualGeneralLastTreeRun_ordinary_supported ts d p h W _ _ _
    (Finset.subset_union_left.trans Finset.subset_union_left)
    (initialReferenceTreeBlocks_subset_unpaired ts d h W) f hs

noncomputable def actualReferenceSupportedCleanWord {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (f : DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) :
    Fin (actualReferenceLastTreeRun ts d p h W).compact.clean.length → SupportedCleanPairPayload f :=
  fun i =>
    let P := (actualReferenceLastTreeRun ts d p h W).compact.clean.get i
    let hP := actualReferenceLastTreeRun_clean_supported ts d p h W f hs P (List.get_mem _ _)
    ⟨⟨P.1,hP.1⟩,⟨P.2.1,hP.2⟩,normalizeCleanPayload P.2.2⟩

noncomputable def actualReferenceSupportedOrdinaryWord {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (f : DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) :
    Fin (actualReferenceLastTreeRun ts d p h W).trees.length → f.support :=
  fun i => ⟨(actualReferenceLastTreeRun ts d p h W).trees.get i,
    actualReferenceLastTreeRun_ordinary_supported ts d p h W f hs _ (List.get_mem _ _)⟩

theorem actualReferenceSupportedOrdinaryWord_ofFn {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (f : DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) :
    List.ofFn (fun i => (actualReferenceSupportedOrdinaryWord ts d p h W f hs i).val) =
      (actualReferenceLastTreeRun ts d p h W).trees := by
  exact List.ofFn_get _

theorem actualReferenceSupportedCleanWord_ofFn {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (f : DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) :
    List.ofFn (fun i => forgetSupportedCleanPacket (actualReferenceSupportedCleanWord ts d p h W f hs i)) =
      (actualReferenceLastTreeRun ts d p h W).compact.clean.map normalizeTreeCleanPacket := by
  change List.ofFn (fun i => normalizeTreeCleanPacket
    ((actualReferenceLastTreeRun ts d p h W).compact.clean.get i)) = _
  rw [List.ofFn_comp' (actualReferenceLastTreeRun ts d p h W).compact.clean.get
    normalizeTreeCleanPacket,List.ofFn_get]

theorem actualReferenceSupportedOrdinaryWord_cost {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (f : DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) :
    (∑ i, ((actualReferenceSupportedOrdinaryWord ts d p h W f hs i).val).cost) =
      ((actualReferenceLastTreeRun ts d p h W).trees.map DerivationTree.cost).sum :=
  prefix_list_get_sum _ DerivationTree.cost

theorem actualReferenceSupportedOrdinaryWord_cost_le {k T : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (f : DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) (hsize : ∀ i, (ts i).cost ≤ T) :
    (∑ i, ((actualReferenceSupportedOrdinaryWord ts d p h W f hs i).val).cost) ≤
      28*T*(dimensionDeficit ts p).toNat := by
  rw [actualReferenceSupportedOrdinaryWord_cost,actualReferenceLastTreeRun_trees_cost]
  have hh := cleanUnpairedPositions_cost_le_twenty_eight_deficit ts d p h hsize
  rw [← Int.toNat_of_nonneg (dimensionDeficit_nonneg ts d p h)] at hh
  exact_mod_cast hh

theorem actualReferenceSupportedCleanWord_weight {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (f : DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) (γ : ℝ) :
    cleanPayloadWordWeight f γ (actualReferenceLastTreeRun ts d p h W).compact.clean.length
      (actualReferenceSupportedCleanWord ts d p h W f hs) =
      (((actualReferenceLastTreeRun ts d p h W).compact.clean.map normalizeTreeCleanPacket).map
        (normalizedCleanPacketWeight (γ/2) f)).prod := by
  change (∏ i : Fin (actualReferenceLastTreeRun ts d p h W).compact.clean.length,
    normalizedCleanPacketWeight (γ/2) f (normalizeTreeCleanPacket
      ((actualReferenceLastTreeRun ts d p h W).compact.clean.get i))) = _
  rw [prefix_list_get_prod (actualReferenceLastTreeRun ts d p h W).compact.clean
    (fun P => normalizedCleanPacketWeight (γ/2) f (normalizeTreeCleanPacket P)),List.map_map]
  rfl

theorem actualReferenceSupportedOrdinaryWord_weight {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p)
    (f : DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    discountedWord ρ f (actualReferenceSupportedOrdinaryWord ts d p h W f hs) =
      extractedOrdinaryWordWeight ρ f (actualReferenceLastTreeRun ts d p h W).trees := by
  rw [discountedWord_eq_cost_factor hρ,actualReferenceSupportedOrdinaryWord_cost]
  change (∏ i : Fin (actualReferenceLastTreeRun ts d p h W).trees.length,
    |f ((actualReferenceLastTreeRun ts d p h W).trees.get i)|) * _ = _
  unfold extractedOrdinaryWordWeight
  rw [prefix_list_get_prod (actualReferenceLastTreeRun ts d p h W).trees (fun t => |f t|)]

/-- Pointwise original coefficient/Wick mass in the exact finite supported
alphabet used by the sharp clean-code sum. -/
theorem actualWickCoefficientWeight_le_reference_supported_streams {k : ℕ}
    (ts : Fin k → DerivationTree) {d m : ℕ} (hd : 0 < d)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p)
    (f : DerivationTree →₀ ℝ) (hs : ∀ i, ts i ∈ f.support) {γ : ℝ}
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 2) :
    (∏ i, |f (ts i)|) * actualWickLabelFactor ts d m p ≤
      (d : ℝ) * (8 : ℝ)^(dimensionDeficit ts p).toNat *
        (d : ℝ)^(-(dimensionDeficit ts p : ℝ)) *
        cleanPayloadWordWeight f γ (actualReferenceLastTreeRun ts d p h W).compact.clean.length
          (actualReferenceSupportedCleanWord ts d p h W f hs) *
        discountedWord (γ/2) f (actualReferenceSupportedOrdinaryWord ts d p h W f hs) := by
  rw [actualReferenceSupportedCleanWord_weight,actualReferenceSupportedOrdinaryWord_weight ts d p h W f hs
    (by linarith : 0 ≤ γ/2)]
  exact actualWickCoefficientWeight_le_referenceLast_extracted_streams ts hd p h W f hcal
    (by linarith) (by linarith)

theorem actualReferenceLastTreeRun_word_arity {k : ℕ}
    (ts : Fin k → DerivationTree) (d : ℕ) (p : TraceOverlapPattern (Shapes ts))
    (h : overlapMoment d p ≠ 0) (W : OverlapWickWitness p) :
    2 * (actualReferenceLastTreeRun ts d p h W).compact.clean.length +
      (actualReferenceLastTreeRun ts d p h W).trees.length = k := by
  have hc : (actualReferenceLastTreeRun ts d p h W).compact.clean.length =
      (cleanGoodFirstPositions ts p).card := by
    change (actualGeneralLastTreeRun ts d p h W _ _ _).compact.clean.length = _
    rw [actualGeneralLastTreeRun_compact]
    exact actualGeneralLastAtomicRun_clean_count ts d p h W _ _
  have ht : (actualReferenceLastTreeRun ts d p h W).trees.length =
      (cleanUnpairedPositions ts d p h).card := by
    have hh := congrArg Multiset.card (actualReferenceLastTreeRun_trees_bag ts d p h W)
    simpa only [Multiset.coe_card,revealedTreeBag,Multiset.card_map,Finset.card_val] using hh
  rw [hc,ht]
  have hh := cleanUnpairedPositions_card_add_twice_pairs ts d p h
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
