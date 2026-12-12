import graph.critical.reference_owner_budget
import graph.core.prefix_atomic_event

/-!
# Tagged directions

This module collects the following parts, each in its own section:

- `raw_directions`: Cross-word raw component directions on the recovered reference cut
- `global_direction_budget`: Global exponential direction alphabet from the actual reference cut
- `tagged_directions`: General sparse reference components with free F/R direction tags
-/

/-! ## `raw_directions` -/

section

/-! # Cross-word raw component directions on the recovered reference cut

The component record is projected onto literal row numbers. Its alphabet
remains bounded by the actual local cut component count. The actual LAST
predicate is recovered for every regular row, with no C0 condition.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev VertexDirectionCode (t : Quantitative.DerivationTree)
    (D : Finset (Cactus.encode t).toShape.Vertex) :=
  TraceCut.Component (Cactus.encode t).toShape.Adjacent (fun _ _ h => h.symm) D → Bool

noncomputable def actualVertexDirectionCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (p : TraceOverlapPattern (Shapes ts))
    (i : Fin k) (D : Finset (Shapes ts i).Vertex) : VertexDirectionCode (ts i) D :=
  fun C => decide (∃ a : Fin (Shapes ts i).squares,
    ∃ ha : (Sum.inl a : (Shapes ts i).Vertex) ∉ D,
      Quotient.mk (TraceCut.componentSetoid (Shapes ts i).Adjacent (fun _ _ h => h.symm) D)
        ⟨.inl a,ha⟩ = C ∧ squareLast p ⟨i,a⟩ = i)

theorem actualVertexDirectionCode_at_reference_row {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i : Fin k) (a : Fin (Shapes ts i).squares)
    (ha : (Sum.inl a : (Shapes ts i).Vertex) ∉
      sourceLocalVertexCut ts (referenceVertexCuts ts W) i) :
    actualVertexDirectionCode ts p i (sourceLocalVertexCut ts (referenceVertexCuts ts W) i)
      (Quotient.mk _ ⟨.inl a,ha⟩) = decide (squareLast p ⟨i,a⟩ = i) := by
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨b,hb,he,hbl⟩
    exact (last_iff_of_reference_local_retained_path ts d h W i b a hb ha
      (Quotient.exact he)).mp hbl
  · intro hal
    exact ⟨a,ha,rfl,hal⟩


theorem actualVertexDirectionCode_at_reference_row_of_cut_eq {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (i : Fin k) (D : Finset (Shapes ts i).Vertex)
    (hD : D = sourceLocalVertexCut ts (referenceVertexCuts ts W) i)
    (a : Fin (Shapes ts i).squares) (ha : (Sum.inl a : (Shapes ts i).Vertex) ∉ D) :
    actualVertexDirectionCode ts p i D (Quotient.mk _ ⟨.inl a,ha⟩) =
      decide (squareLast p ⟨i,a⟩ = i) := by
  subst D
  exact actualVertexDirectionCode_at_reference_row ts d h W i a ha

noncomputable def vertexDirectionBytes (t : Quantitative.DerivationTree)
    (K : Finset (ℕ ⊕ ℕ))
    (c : VertexDirectionCode t (PrefixLocal.cutOfRaw (Cactus.encode t).toShape K))
    (r : ℕ) : Bool :=
  if hr : r < (Cactus.encode t).toShape.squares then
    if he : (Sum.inl (⟨r,hr⟩ : Fin (Cactus.encode t).toShape.squares) :
        (Cactus.encode t).toShape.Vertex) ∉ PrefixLocal.cutOfRaw (Cactus.encode t).toShape K then
      c (Quotient.mk _ ⟨.inl ⟨r,hr⟩,he⟩)
    else false
  else false

theorem vertexDirectionBytes_range_card_le (t : Quantitative.DerivationTree)
    (K : Finset (ℕ ⊕ ℕ)) :
    Nat.card (Set.range (vertexDirectionBytes t K)) ≤
      2 ^ (1 + 4 * (PrefixLocal.cutOfRaw (Cactus.encode t).toShape K).card) := by
  have hc := encoded_cut_component_card_le_removed t
    (PrefixLocal.cutOfRaw (Cactus.encode t).toShape K)
  have hd : Nat.card (VertexDirectionCode t (PrefixLocal.cutOfRaw (Cactus.encode t).toShape K)) ≤
      2 ^ (1 + 4 * (PrefixLocal.cutOfRaw (Cactus.encode t).toShape K).card) := by
    change Nat.card (_ → Bool) ≤ _
    rw [Nat.card_fun]
    have hb : Nat.card Bool = 2 := by norm_num [Nat.card_eq_fintype_card]
    rw [hb]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hc
  exact (Finite.card_range_le (vertexDirectionBytes t K)).trans hd

noncomputable def actualReferenceDirectionBytes {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (i : Fin k) : ℕ → Bool :=
  let K := prefixRawCuts ts (referenceVertexCuts ts W) i
  vertexDirectionBytes (ts i) K
    (actualVertexDirectionCode ts p i (PrefixLocal.cutOfRaw (Shapes ts i) K))

@[simp] theorem reference_cutOfRaw_actual {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (i : Fin k) :
    PrefixLocal.cutOfRaw (Shapes ts i) (prefixRawCuts ts (referenceVertexCuts ts W) i) =
      sourceLocalVertexCut ts (referenceVertexCuts ts W) i :=
  PrefixLocal.cutOfRaw_rawCut _ _

theorem actualReferenceDirectionBytes_at_regular_row {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts))
    (hb : RegularSquare ts p b) :
    actualReferenceDirectionBytes ts W b.1 b.2.val = decide (squareLast p b = b.1) := by
  unfold actualReferenceDirectionBytes vertexDirectionBytes
  rw [dite_eq_left b.2.isLt]
  have hret : (Sum.inl b.2 : (Shapes ts b.1).Vertex) ∉
      sourceLocalVertexCut ts (referenceVertexCuts ts W) b.1 := by
    have hg := (square_not_mem_referenceVertexCuts ts W b).mpr hb
    intro hlocal
    apply hg
    have hh := (Finset.mem_filter.mp hlocal).2
    have hbe : (⟨b.1,b.2⟩ : SquareOccurrence (Shapes ts)) = b := by cases b; rfl
    change (Sum.inl (⟨b.1,b.2⟩ : SquareOccurrence (Shapes ts)) : Vertex ts) ∈ referenceVertexCuts ts W at hh
    simpa only [hbe] using hh
  have hrawret : (Sum.inl b.2 : (Shapes ts b.1).Vertex) ∉
      PrefixLocal.cutOfRaw (Shapes ts b.1) (prefixRawCuts ts (referenceVertexCuts ts W) b.1) := by
    rw [reference_cutOfRaw_actual]
    exact hret
  rw [dite_eq_left hrawret]
  exact actualVertexDirectionCode_at_reference_row_of_cut_eq ts d h W b.1 _
    (reference_cutOfRaw_actual ts W b.1) b.2 hrawret

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `global_direction_budget` -/

section

/-!
# Global exponential direction alphabet from the actual reference cut

Each removed local vertex is charged to one actual original Fourier slot
at that endpoint, with a binary square/circle tag. Thus the sum of local
cut cardinalities is at most twice the actual physical cut-slot count.
Component direction bits consequently cost only a fixed exponential in
exceptional squares and saved references, with no new address degree.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev LiteralOriginalVertex {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) :=
  SquareOccurrence (Shapes ts) ⊕ CircleOccurrence (Shapes ts)

noncomputable def originalVertexSlot {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) :
    LiteralOriginalVertex ts → FourierSlotOccurrence (Shapes ts)
  | .inl b => rowFiberSlot ts b ((rowFiberNumbering ts b).symm 0)
  | .inr c =>
    ⟨⟨c.1,Classical.choose (Cactus.encode_circle_not_isolated (ts c.1) c.2),c.2⟩,
      ⟨0,Nat.pos_of_ne_zero (Classical.choose_spec
        (Cactus.encode_circle_not_isolated (ts c.1) c.2))⟩⟩

def originalVertexTag {k : ℕ} {ts : Fin k → Quantitative.DerivationTree} :
    LiteralOriginalVertex ts → Bool
  | .inl _ => false
  | .inr _ => true

theorem originalVertex_tag_slot_injective {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) :
    Function.Injective (fun v : LiteralOriginalVertex ts =>
      (originalVertexTag v,originalVertexSlot ts v)) := by
  intro x y hxy
  have ht := congrArg Prod.fst hxy
  have hs := congrArg Prod.snd hxy
  cases x with
  | inl a =>
    cases y with
    | inl b => exact congrArg Sum.inl (congrArg (slotSquare ts) hs)
    | inr c => cases ht
  | inr c =>
    cases y with
    | inl b => cases ht
    | inr e => exact congrArg Sum.inr (congrArg (slotCircle ts) hs)

noncomputable def localOriginalVertexEquiv {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) :
    (Σ i : Fin k, (Shapes ts i).Vertex) ≃ LiteralOriginalVertex ts where
  toFun x := match x.2 with
    | .inl a => .inl ⟨x.1,a⟩
    | .inr c => .inr ⟨x.1,c⟩
  invFun x := match x with
    | .inl a => ⟨a.1,.inl a.2⟩
    | .inr c => ⟨c.1,.inr c.2⟩
  left_inv x := by rcases x with ⟨i,v⟩; cases v <;> rfl
  right_inv x := by cases x <;> rfl

/-- An actual local removed vertex has a canonical original endpoint slot
in the global physical cut. The binary tag preserves both vertex kinds. -/
theorem sourceLocalVertexCut_sum_card_le_twice_slots {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    (∑ i : Fin k, (sourceLocalVertexCut ts D i).card) ≤ 2*(physicalCutSlots ts D).card := by
  classical
  let A := Σ i : Fin k, sourceLocalVertexCut ts D i
  let orig : A → LiteralOriginalVertex ts := fun x => localOriginalVertexEquiv ts ⟨x.1,x.2.val⟩
  have horig : Function.Injective orig := by
    rintro ⟨i,a⟩ ⟨j,b⟩ hab
    have he := (localOriginalVertexEquiv ts).injective hab
    have hij : i = j := congrArg Sigma.fst he
    subst j
    have hab' : a = b := Subtype.ext (eq_of_heq (Sigma.mk.inj he).2)
    subst b
    rfl
  have hslot (x : A) : originalVertexSlot ts (orig x) ∈ physicalCutSlots ts D := by
    rcases x with ⟨i,⟨v,hv⟩⟩
    have hcut := (Finset.mem_filter.mp hv).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    cases v with
    | inl a => exact Or.inl hcut
    | inr c => exact Or.inr hcut
  let f : A → Bool × physicalCutSlots ts D := fun x =>
    ⟨originalVertexTag (orig x),⟨originalVertexSlot ts (orig x),hslot x⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply horig
    apply originalVertex_tag_slot_injective ts
    change (originalVertexTag (orig a),
      (⟨originalVertexSlot ts (orig a),hslot a⟩ : physicalCutSlots ts D)) =
      (originalVertexTag (orig b),
        (⟨originalVertexSlot ts (orig b),hslot b⟩ : physicalCutSlots ts D)) at hab
    exact Prod.ext (congrArg (fun z : Bool × physicalCutSlots ts D => z.1) hab)
      (congrArg (fun z : Bool × physicalCutSlots ts D => z.2.val) hab)
  have hc := Nat.card_le_card_of_injective f hf
  simpa only [A,Nat.card_sigma,Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_sigma,Fintype.card_prod,
    Fintype.card_bool] using hc

abbrev ReferenceGlobalDirectionCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (S : Finset (Fin k))
    (D : Finset (Vertex ts)) :=
  ∀ i : S, VertexDirectionCode (ts i.val) (sourceLocalVertexCut ts D i.val)

/-- This fixed-cut component alphabet counts all S direction bytes jointly. -/
theorem referenceGlobalDirectionCode_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (S : Finset (Fin k))
    (D : Finset (Vertex ts)) :
    Nat.card (ReferenceGlobalDirectionCode ts S D) ≤
      2^(S.card+8*(physicalCutSlots ts D).card) := by
  classical
  have hsum : (∑ i : S, (sourceLocalVertexCut ts D i.val).card) ≤
      2*(physicalCutSlots ts D).card := by
    calc
      _ = ∑ i ∈ S, (sourceLocalVertexCut ts D i).card := Finset.sum_coe_sort S _
      _ ≤ ∑ i : Fin k, (sourceLocalVertexCut ts D i).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := sourceLocalVertexCut_sum_card_le_twice_slots ts D
  have hlocal (i : S) : Nat.card (VertexDirectionCode (ts i.val)
      (sourceLocalVertexCut ts D i.val)) ≤ 2^(1+4*(sourceLocalVertexCut ts D i.val).card) := by
    change Nat.card (_ → Bool) ≤ _
    rw [Nat.card_fun]
    have hb : Nat.card Bool = 2 := by norm_num [Nat.card_eq_fintype_card]
    rw [hb]
    exact Nat.pow_le_pow_right (by decide : 0 < 2)
      (encoded_cut_component_card_le_removed (ts i.val) (sourceLocalVertexCut ts D i.val))
  change Nat.card (∀ i : S, VertexDirectionCode (ts i.val) (sourceLocalVertexCut ts D i.val)) ≤ _
  rw [Nat.card_pi]
  calc
    _ ≤ ∏ i : S, 2^(1+4*(sourceLocalVertexCut ts D i.val).card) :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => hlocal i)
    _ = 2^(∑ i : S, (1+4*(sourceLocalVertexCut ts D i.val).card)) :=
      Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_coe,smul_eq_mul,mul_one,← Finset.mul_sum]
      omega

theorem referenceGlobalDirectionCode_card_le_actual {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (S : Finset (Fin k))
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p) :
    Nat.card (ReferenceGlobalDirectionCode ts S (referenceVertexCuts ts W)) ≤
      2^(S.card+32*(exceptionalSquareOccurrences p).card+32*(criticalReferenceSlots p).card) := by
  have hs := physicalCutSlots_card_le_mixed ts (referenceVertexCuts ts W)
  rw [referenceVertexCuts_toLeft,referenceVertexCuts_toRight] at hs
  have hn := referenceCircleNodes_card_le ts W
  apply (referenceGlobalDirectionCode_card_le ts S (referenceVertexCuts ts W)).trans
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `tagged_directions` -/

section

/-! # General sparse reference components with free F/R direction tags -/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def actualReferenceTaggedDirections {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) {p : TraceOverlapPattern (Shapes ts)}
    (W : OverlapWickWitness p) (i : Fin k) (r : ℕ) : Bool :=
  if FirstBlockStep p i then false else if LastBlockStep p i then true
  else actualReferenceDirectionBytes ts W i r

theorem actualReferenceTaggedDirections_at_regular_row {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (b : SquareOccurrence (Shapes ts)) (hb : RegularSquare ts p b) :
    actualReferenceTaggedDirections ts W b.1 b.2.val = decide (squareLast p b = b.1) := by
  by_cases hF : FirstBlockStep p b.1
  · have hs := square_first_lt_last d p (fun j => Cactus.encode_index_le_two (ts j))
      (fun j => Cactus.encode_square_not_isolated (ts j)) h b
    rw [hF.1 b.2] at hs
    simp only [actualReferenceTaggedDirections,ite_eq_left hF]
    exact (decide_eq_false_iff_not.mpr (ne_of_gt hs)).symm
  · by_cases hR : LastBlockStep p b.1
    · simp only [actualReferenceTaggedDirections,ite_eq_right hF,ite_eq_left hR,hR.1 b.2,decide_true]
    · simp only [actualReferenceTaggedDirections,ite_eq_right hF,ite_eq_right hR]
      exact actualReferenceDirectionBytes_at_regular_row ts d h W b hb

/-- Only S component bytes are saved; every F/R output is a tag constant. -/
theorem actualReferenceTaggedDirections_eq_of_tags_and_S_bytes {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (hS : ∀ i, MiddleBlockStep p i →
      actualReferenceDirectionBytes ts W i = actualReferenceDirectionBytes us V i) :
    actualReferenceTaggedDirections ts W = actualReferenceTaggedDirections us V := by
  funext i r
  by_cases hf : FirstBlockStep p i
  · simp only [actualReferenceTaggedDirections,ite_eq_left hf,ite_eq_left ((hF i).mp hf)]
  · have hqf : ¬FirstBlockStep q i := fun hh => hf ((hF i).mpr hh)
    by_cases hr : LastBlockStep p i
    · simp only [actualReferenceTaggedDirections,ite_eq_right hf,ite_eq_right hqf,
        ite_eq_left hr,ite_eq_left ((hR i).mp hr)]
    · have hqr : ¬LastBlockStep q i := fun hh => hr ((hR i).mpr hh)
      simp only [actualReferenceTaggedDirections,ite_eq_right hf,ite_eq_right hqf,ite_eq_right hr,ite_eq_right hqr]
      exact congrFun (hS i ⟨hf,hr⟩) r

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
