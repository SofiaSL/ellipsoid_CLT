import graph.reference.tagged_directions

/-!
# Direction context

This module collects the following parts, each in its own section:

- `finite_direction_bytes`: A common finite binary direction record after initial tree reads
- `direction_context`
-/

/-! ## `finite_direction_bytes` -/

section

/-!
# A common finite binary direction record after initial tree reads

The dictionary contains every S tree. Its local raw cuts are reconstructed
from sparse packet data. The range of each local component-byte projection
therefore has a common finite domain across all remaining input words.
A single chosen finite embedding records all those bytes as B binary cells;
its proved cardinal bound is only exponential in E and saved references.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev DictionaryDirectionBytes {k : ℕ}
    (ds : Fin k → Quantitative.DerivationTree) (S : Finset (Fin k))
    (K : Fin k → Finset (ℕ ⊕ ℕ)) :=
  ∀ i : S, Set.range (vertexDirectionBytes (ds i.val) (K i.val))

noncomputable def dictionaryDirectionCapacity {k : ℕ}
    (ds : Fin k → Quantitative.DerivationTree) (S : Finset (Fin k))
    (K : Fin k → Finset (ℕ ⊕ ℕ)) : ℕ :=
  S.card + 4 * ∑ i : S, (PrefixLocal.cutOfRaw (Cactus.encode (ds i.val)).toShape (K i.val)).card

theorem dictionaryDirectionBytes_card_le {k : ℕ}
    (ds : Fin k → Quantitative.DerivationTree) (S : Finset (Fin k))
    (K : Fin k → Finset (ℕ ⊕ ℕ)) :
    Nat.card (DictionaryDirectionBytes ds S K) ≤ 2^(dictionaryDirectionCapacity ds S K) := by
  classical
  change Nat.card (∀ i : S, Set.range (vertexDirectionBytes (ds i.val) (K i.val))) ≤ _
  rw [Nat.card_pi]
  calc
    _ ≤ ∏ i : S, 2^(1+4*(PrefixLocal.cutOfRaw (Cactus.encode (ds i.val)).toShape (K i.val)).card) :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        (fun i _ => vertexDirectionBytes_range_card_le (ds i.val) (K i.val))
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      unfold dictionaryDirectionCapacity
      congr 1
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_coe,smul_eq_mul,mul_one,← Finset.mul_sum]

noncomputable def finiteBinaryEmbedding (A : Type*) [Finite A] (B : ℕ)
    (h : Nat.card A ≤ 2^B) : A ↪ (Fin B → Bool) := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using h

noncomputable def actualDictionaryDirectionBytes {k : ℕ}
    (ts ds : Fin k → Quantitative.DerivationTree) (S : Finset (Fin k))
    (K : Fin k → Finset (ℕ ⊕ ℕ))
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hds : ∀ i ∈ S, ds i = ts i)
    (hK : ∀ i, K i = prefixRawCuts ts (referenceVertexCuts ts W) i) :
    DictionaryDirectionBytes ds S K := fun i =>
  ⟨actualReferenceDirectionBytes ts W i.val,by
    change ∃ c, vertexDirectionBytes (ds i.val) (K i.val) c = actualReferenceDirectionBytes ts W i.val
    rw [hds i.val i.property,hK i.val]
    exact ⟨actualVertexDirectionCode ts p i.val
      (PrefixLocal.cutOfRaw (Shapes ts i.val) (prefixRawCuts ts (referenceVertexCuts ts W) i.val)),rfl⟩⟩

noncomputable def actualFiniteReferenceDirectionCode {k : ℕ}
    (ts ds : Fin k → Quantitative.DerivationTree) (S : Finset (Fin k))
    (K : Fin k → Finset (ℕ ⊕ ℕ))
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hds : ∀ i ∈ S, ds i = ts i)
    (hK : ∀ i, K i = prefixRawCuts ts (referenceVertexCuts ts W) i)
    (B : ℕ) (hB : dictionaryDirectionCapacity ds S K ≤ B) : Fin B → Bool :=
  finiteBinaryEmbedding (DictionaryDirectionBytes ds S K) B
    ((dictionaryDirectionBytes_card_le ds S K).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hB))
    (actualDictionaryDirectionBytes ts ds S K W hds hK)

/-- The capacity is a derived actual cut-incidence budget, not a supplied
bound on the number of true components. -/
theorem dictionaryDirectionCapacity_le_actual {k : ℕ}
    (ts ds : Fin k → Quantitative.DerivationTree) (S : Finset (Fin k))
    (K : Fin k → Finset (ℕ ⊕ ℕ))
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hds : ∀ i ∈ S, ds i = ts i)
    (hK : ∀ i, K i = prefixRawCuts ts (referenceVertexCuts ts W) i) :
    dictionaryDirectionCapacity ds S K ≤
      S.card+32*(exceptionalSquareOccurrences p).card+32*(criticalReferenceSlots p).card := by
  have hs : (∑ i : S, (PrefixLocal.cutOfRaw (Cactus.encode (ds i.val)).toShape (K i.val)).card) =
      ∑ i : S, (sourceLocalVertexCut ts (referenceVertexCuts ts W) i.val).card := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hds i.val i.property,hK i.val]
    exact congrArg Finset.card (reference_cutOfRaw_actual ts W i.val)
  have hsum : (∑ i : S, (sourceLocalVertexCut ts (referenceVertexCuts ts W) i.val).card) ≤
      2*(physicalCutSlots ts (referenceVertexCuts ts W)).card := by
    calc
      _ = ∑ i ∈ S, (sourceLocalVertexCut ts (referenceVertexCuts ts W) i).card := Finset.sum_coe_sort S _
      _ ≤ ∑ i : Fin k, (sourceLocalVertexCut ts (referenceVertexCuts ts W) i).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := sourceLocalVertexCut_sum_card_le_twice_slots ts (referenceVertexCuts ts W)
  have hslots := physicalCutSlots_card_le_mixed ts (referenceVertexCuts ts W)
  rw [referenceVertexCuts_toLeft,referenceVertexCuts_toRight] at hslots
  have hn := referenceCircleNodes_card_le ts W
  unfold dictionaryDirectionCapacity
  rw [hs]
  omega

/-- Equal saved binary cells recover the actual S byte functions, while
F/R tags recover every other output of the parser direction predicate. -/
theorem tagged_directions_eq_of_finite_reference_code {k : ℕ}
    (ts us ds : Fin k → Quantitative.DerivationTree) (S : Finset (Fin k))
    (K : Fin k → Finset (ℕ ⊕ ℕ))
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hdsP : ∀ i ∈ S, ds i = ts i) (hdsQ : ∀ i ∈ S, ds i = us i)
    (hKP : ∀ i, K i = prefixRawCuts ts (referenceVertexCuts ts W) i)
    (hKQ : ∀ i, K i = prefixRawCuts us (referenceVertexCuts us V) i)
    (hS : ∀ i, MiddleBlockStep p i → i ∈ S)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (B : ℕ) (hB : dictionaryDirectionCapacity ds S K ≤ B)
    (hcode : actualFiniteReferenceDirectionCode ts ds S K W hdsP hKP B hB =
      actualFiniteReferenceDirectionCode us ds S K V hdsQ hKQ B hB) :
    actualReferenceTaggedDirections ts W = actualReferenceTaggedDirections us V := by
  have hh := (finiteBinaryEmbedding (DictionaryDirectionBytes ds S K) B
    ((dictionaryDirectionBytes_card_le ds S K).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hB))).injective hcode
  apply actualReferenceTaggedDirections_eq_of_tags_and_S_bytes ts us W V hF hR
  intro i hi
  exact congrArg Subtype.val (congrFun hh ⟨i,hS i hi⟩)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `direction_context` -/

section

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem actualFiniteReferenceDirectionCode_congr_context {k B : ℕ}
    (ts ds es : Fin k → Quantitative.DerivationTree) (S : Finset (Fin k))
    (K L : Fin k → Finset (ℕ ⊕ ℕ))
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p)
    (hds : ∀ i ∈ S, ds i = ts i) (hes : ∀ i ∈ S, es i = ts i)
    (hK : ∀ i, K i = prefixRawCuts ts (referenceVertexCuts ts W) i)
    (hL : ∀ i, L i = prefixRawCuts ts (referenceVertexCuts ts W) i)
    (hBK : dictionaryDirectionCapacity ds S K ≤ B)
    (hBL : dictionaryDirectionCapacity es S L ≤ B)
    (hde : ds = es) (hKL : K = L) :
    actualFiniteReferenceDirectionCode ts ds S K W hds hK B hBK =
      actualFiniteReferenceDirectionCode ts es S L W hes hL B hBL := by
  cases hde
  cases hKL
  rfl

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
