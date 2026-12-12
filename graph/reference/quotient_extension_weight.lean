import graph.reference.global_weighted_mass
import graph.horizontal.global_tail_tag_alphabet
import graph.actual.copy_support_excess
import graph.marked.quotient_extension_encoding
import graph.fixed.word

/-!
# Quotient extension weight

This module collects the following parts, each in its own section:

- `ideal_stream_weight`: Ideal label powers obey the same actual stream weight bound
- `global_ideal_mass`: The actual global marked minimal mass has sharp joint address degree
- `marked_word_alphabet`: A counted global word alphabet for the actual minimal marked copies
- `quotient_extension_weight`: Actual quotient extensions spend only extra weighted class loss
-/

/-! ## `ideal_stream_weight` -/

section

/-! # Ideal label powers obey the same actual stream weight bound

Removing further class identifications can make finite injective labeling
counts vanish. Quotient extension transfer therefore uses undepleted label
powers. Their actual aspect allocation has exactly the same 8^δ stream
bound as a single actual Wick label weight.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative CostConstrainedWords ProperOrbitCoefficientMass

noncomputable def idealReferenceInputWeight {f : DerivationTree →₀ ℝ} {k d δ : ℕ}
    {word : Fin k → Bool × Bool} (γ : ℝ) (X : ActualReferenceCoreInput f k d δ word) : ℝ :=
  (∏ i, |f (X.trees i)|) * (d : ℝ) * (γ/2)^Nat.card (Quotient X.pattern.square) / (d : ℝ)^δ

theorem actualReferenceStreamWeight_encode_eq_aspect_allocation
    {f : DerivationTree →₀ ℝ} {k d δ T : ℕ} {word : Fin k → Bool × Bool} {M : Type*}
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (X : ActualReferenceCoreInput f k d δ word)
    (metadataValue : M) {γ : ℝ} (hγ : 0 ≤ γ) :
    actualReferenceStreamWeight f γ (encodeActualReferenceStreams hcost X metadataValue) =
      (∏ i, |f (X.trees i)|) * ((γ/2)^(∑ i ∈ cleanGoodFirstPositions X.trees X.pattern, (X.trees i).cost) *
        Real.sqrt ((γ/2)^(∑ i ∈ cleanUnpairedPositions X.trees d X.pattern X.nonzero, (X.trees i).cost))) := by
  rw [actualReferenceStreamWeight_encode hcost X metadataValue hγ]
  change (((actualGeneralLastTreeRun X.trees d X.pattern X.nonzero X.witness _ _ _).compact.clean.map
      normalizeTreeCleanPacket).map (normalizedCleanPacketWeight (γ/2) f)).prod *
        extractedOrdinaryWordWeight (γ/2) f
          (actualGeneralLastTreeRun X.trees d X.pattern X.nonzero X.witness _ _ _).trees = _
  have hKE : initialExceptionalTreeBlocks X.trees X.pattern ⊆
      initialReferenceTreeBlocks X.trees X.witness :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hKU := initialReferenceTreeBlocks_subset_unpaired X.trees d X.nonzero X.witness
  have hclean := actualGeneralLastTreeRun_normalized_clean_weight X.trees d X.pattern X.nonzero X.witness
    (actualReferenceLastRootedCode X.trees d X.nonzero X.witness) (exceptionalSquareOccurrences X.pattern)
    (initialReferenceTreeBlocks X.trees X.witness) hKE hKU (γ/2) f
  have hordinary := actualGeneralLastTreeRun_ordinary_weight X.trees d X.pattern X.nonzero X.witness
    (actualReferenceLastRootedCode X.trees d X.nonzero X.witness) (exceptionalSquareOccurrences X.pattern)
    (initialReferenceTreeBlocks X.trees X.witness) hKE hKU (γ/2) f
  rw [hclean,hordinary,
    actual_clean_unpaired_coefficient_partition X.trees d X.pattern X.nonzero (fun t => |f t|)]
  ring

theorem idealReferenceInputWeight_le_reference_stream_code {f : DerivationTree →₀ ℝ}
    {k d δ T : ℕ} {word : Fin k → Bool × Bool} {M : Type*}
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (X : ActualReferenceCoreInput f k d δ word) (metadataValue : M) :
    idealReferenceInputWeight γ X ≤ ((d : ℝ)*(8 : ℝ)^δ/(d : ℝ)^δ) *
      actualReferenceStreamWeight f γ (encodeActualReferenceStreams hcost X metadataValue) := by
  have hh := actual_aspect_weight_le_clean_unpaired X.trees d X.pattern X.nonzero
    (ρ := γ/2) (by linarith) (by linarith)
  rw [X.deficit_nat] at hh
  have hcoeff : 0 ≤ ∏ i, |f (X.trees i)| := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hh hcoeff
  have hscale : 0 ≤ (d : ℝ)/(d : ℝ)^δ := by positivity
  have hb := mul_le_mul_of_nonneg_left hmul hscale
  rw [actualReferenceStreamWeight_encode_eq_aspect_allocation hcost X metadataValue (by linarith)]
  unfold idealReferenceInputWeight
  convert hb using 1 <;> ring

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `global_ideal_mass` -/

section

/-! # The actual global marked minimal mass has sharp joint address degree

The true weighted sum over all supported varying words and actual minimal
patterns injects into one local-token/joint-packet/stream alphabet. Saved
source positions are reconstructed after initial reads, and are not counted
as an independent global address vector.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative MinimalMarkedWick CostConstrainedWords ProperOrbitCoefficientMass

theorem idealReferenceGlobalMinimal_mass_le_sharpCodeMass
    {f : DerivationTree →₀ ℝ} {k d δ Dv T M R : ℕ} {word : Fin k → Bool × Bool}
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy) :
    (∑ X : ActualReferenceMinimalArityInput f k d δ M R word marks,
      idealReferenceInputWeight γ X.val) ≤
        ((d : ℝ)*(8 : ℝ)^δ/(d : ℝ)^δ) *
          sharpAllCleanCodeMass f γ k (actualSharpCostCap k T δ)
            (ActualReferenceGlobalMetadata k Dv δ M R word × (Fin (56*δ) → Fin 3)) := by
  classical
  let A := ActualReferenceGlobalMetadata k Dv δ M R word
  let : Fintype A := Fintype.ofFinite _
  let : ∀ p : Fin (k/2+1),
      Fintype (SharpCleanAlphabet f p.val (k-2*p.val) (actualSharpCostCap k T δ)
        (A × (Fin (56*δ) → Fin 3))) := fun _ => by
    unfold SharpCleanAlphabet
    infer_instance
  let : Fintype (ActualReferenceStreamAlphabet f k T δ A) := Sigma.instFintype
  let : Fintype (ActualReferenceMinimalArityInput f k d δ M R word marks) := inferInstance
  let enc : ActualReferenceMinimalArityInput f k d δ M R word marks →
      ActualReferenceStreamAlphabet f k T δ A := encodeActualReferenceGlobalMinimal hvertex hcost fallback
  let c : ℝ := (d : ℝ)*(8 : ℝ)^δ/(d : ℝ)^δ
  have hc : 0 ≤ c := by dsimp [c]; positivity
  calc
    _ ≤ ∑ X : ActualReferenceMinimalArityInput f k d δ M R word marks,
        c*actualReferenceStreamWeight f γ (enc X) := by
      apply Finset.sum_le_sum
      intro X _
      exact idealReferenceInputWeight_le_reference_stream_code hcost hγ hγ1 X.val
        (X.val.localMiddleMetadata hvertex,
          X.val.referenceJointMetadata hvertex fallback X.middleEnumeration X.referenceEnumeration)
    _ = ∑ z ∈ Finset.univ.image enc, c*actualReferenceStreamWeight f γ z := by
      rw [Finset.sum_image]
      exact fun X _ Y _ he => encodeActualReferenceGlobalMinimal_injective hvertex hcost fallback he
    _ ≤ ∑ z : ActualReferenceStreamAlphabet f k T δ A, c*actualReferenceStreamWeight f γ z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun z _ _ => mul_nonneg hc (sharpCleanAlphabetWeight_nonneg f (by linarith) z.2))
    _ = _ := by
      rw [←Finset.mul_sum]
      congr 1
      rw [Fintype.sum_sigma]
      unfold sharpAllCleanCodeMass
      apply Finset.sum_congr rfl
      intro p _
      exact sum_sharpCleanAlphabetWeight_eq_mass f γ p.val (k-2*p.val)
        (actualSharpCostCap k T δ) (A × (Fin (56*δ) → Fin 3))

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `marked_word_alphabet` -/

section

/-! # A counted global word alphabet for the actual minimal marked copies

Each copy contributes one local S address. Only S positions beyond those
2q addresses use the global position pool, and tail tags use one threshold
per S-free run. This alphabet contains no unconstrained binary trace word.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative MarkedCopyWords SegmentedTailTags

def referenceRectangularCopy (q n : ℕ) (i : Fin (2*q*(n+2))) : Fin (2*q) :=
  (finProdFinEquiv.symm i).1

noncomputable def referenceMarkedFRWords (q n δ0 : ℕ) :
    Finset (Fin (2*q*(n+2)) → Bool × Bool) :=
  (Finset.range (2*(δ0-q)+1)).biUnion (fun r =>
    Finset.univ.biUnion (fun S : AddressedCopyHittingSet (2*q*(n+2)) (2*q) r (referenceRectangularCopy q n) =>
      globalThresholdWords (copyTailPositions S.val)))

theorem referenceMarkedFRWords_card_le (q n δ0 : ℕ) (hq : 0 < q) (hqδ : q ≤ δ0) :
    (referenceMarkedFRWords q n δ0).card ≤
      (2*(δ0-q)+1)*(n+2)^(2*q)*(2*q*(n+2))^(2*(δ0-q))*4^(2*q)*(n+2)^(2*δ0+2*q) := by
  classical
  let k := 2*q*(n+2)
  let rmax := 2*(δ0-q)
  let addr : Fin k ↪ Fin (2*q) × Fin (n+2) := finProdFinEquiv.symm.toEmbedding
  have hcopy : ∀ i, (addr i).1 = referenceRectangularCopy q n i := fun _ => rfl
  have hglobal (r : ℕ)
      (S : AddressedCopyHittingSet k (2*q) r (referenceRectangularCopy q n)) :
      (globalThresholdWords (copyTailPositions S.val)).card ≤ 4^(2*q)*(n+2)^(2*q+r+2*q) := by
    have hh := globalThresholdWords_copyTailPositions_card_le S.val
    rw [S.property.1] at hh
    exact hh
  unfold referenceMarkedFRWords
  calc
    _ ≤ ∑ r ∈ Finset.range (rmax+1),
        ∑ S : AddressedCopyHittingSet k (2*q) r (referenceRectangularCopy q n),
          (globalThresholdWords (copyTailPositions S.val)).card := by
      apply (Finset.card_biUnion_le).trans
      apply Finset.sum_le_sum
      intro r _
      exact Finset.card_biUnion_le
    _ ≤ ∑ r ∈ Finset.range (rmax+1),
        Nat.card (AddressedCopyHittingSet k (2*q) r (referenceRectangularCopy q n))*
          (4^(2*q)*(n+2)^(2*q+r+2*q)) := by
      apply Finset.sum_le_sum
      intro r _
      calc
        _ ≤ ∑ S : AddressedCopyHittingSet k (2*q) r (referenceRectangularCopy q n),
            4^(2*q)*(n+2)^(2*q+r+2*q) := Finset.sum_le_sum (fun S _ => hglobal r S)
        _ = _ := by simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ r ∈ Finset.range (rmax+1),
        (n+2)^(2*q)*(2*q*(n+2))^r*(4^(2*q)*(n+2)^(2*δ0+2*q)) := by
      apply Finset.sum_le_sum
      intro r hr
      have hrmax : r ≤ rmax := by have := Finset.mem_range.mp hr; omega
      have hs : 2*q+r+2*q ≤ 2*δ0+2*q := by dsimp [rmax] at hrmax; omega
      have hc := addressedCopyHittingSet_card_le (e := r) addr hcopy
      exact Nat.mul_le_mul hc (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hs))
    _ ≤ ∑ _r ∈ Finset.range (rmax+1),
        (n+2)^(2*q)*(2*q*(n+2))^rmax*(4^(2*q)*(n+2)^(2*δ0+2*q)) := by
      apply Finset.sum_le_sum
      intro r hr
      have hrmax : r ≤ rmax := by have := Finset.mem_range.mp hr; omega
      gcongr
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      dsimp [rmax]
      ring

theorem actual_word_mem_referenceMarkedFRWords {q n d δ0 : ℕ}
    (ts : Fin (2*q*(n+2)) → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (hp : overlapMoment d p ≠ 0)
    (hδ : dimensionDeficit ts p ≤ (δ0 : ℤ))
    (hgap : ∀ c : Fin (2*q), ∃ i, referenceRectangularCopy q n i = c ∧ MiddleBlockStep p i)
    (htail : blockFRWord p ∈ globalThresholdWords
      (copyTailPositions (Finset.univ.filter (MiddleBlockStep p)))) :
    blockFRWord p ∈ referenceMarkedFRWords q n δ0 := by
  let S := actualMiddleCopySupport p (referenceRectangularCopy q n) hgap
  have hr := actualMiddleCopySupport_excess_le ts d p hp hδ (referenceRectangularCopy q n) hgap
  apply Finset.mem_biUnion.mpr
  refine ⟨middleStepCount p-2*q,Finset.mem_range.mpr (by omega),?_⟩
  apply Finset.mem_biUnion.mpr
  exact ⟨S,Finset.mem_univ _,htail⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `quotient_extension_weight` -/

section

/-! # Actual quotient extensions spend only extra weighted class loss

A fixed minimal original-slot mate permutation has at most one Wick witness
on each extension pattern. Sparse pooled class anchors count those patterns
with degree three per extra weighted identification. Ideal label powers
transfer the true finite label weight with factor (8/d)^e, retaining the
square weight two and avoiding any division by depleted label counts.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick
open Quantitative CorePhysical

theorem dimensionDeficit_sub_of_refinement {k : ℕ}
    (ts : Fin k → DerivationTree) (p0 p : TraceOverlapPattern (Shapes ts))
    (hs : p0.square ≤ p.square) (hc : p0.circle ≤ p.circle) :
    dimensionDeficit ts p-dimensionDeficit ts p0 = (weightedClassLoss p0 p : ℤ) := by
  have hS := quotient_card_antitone hs
  have hC := quotient_card_antitone hc
  unfold dimensionDeficit weightedClassLoss
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hS,Nat.cast_sub hC]
  ring

private theorem aspect_power_le_of_square_loss {ρ : ℝ} (hρ : 1/8 ≤ ρ) (hρ1 : ρ ≤ 1)
    {a b e : ℕ} (hba : b ≤ a) (he : a-b ≤ e) : ρ^b ≤ (8 : ℝ)^e*ρ^a := by
  have hρ0 : 0 ≤ ρ := by linarith
  have hone : (1 : ℝ) ≤ (8 : ℝ)^e*ρ^e := by
    rw [←mul_pow]
    exact one_le_pow₀ (by linarith)
  have hpow : ρ^b*ρ^e ≤ ρ^a := by
    rw [←pow_add]
    exact pow_le_pow_of_le_one hρ0 hρ1 (by omega)
  calc
    _ ≤ ρ^b*((8 : ℝ)^e*ρ^e) := le_mul_of_one_le_right (pow_nonneg hρ0 _) hone
    _ = (8 : ℝ)^e*(ρ^b*ρ^e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

noncomputable def idealWickCoefficientWeight {k : ℕ}
    (ts : Fin k → DerivationTree) (d δ : ℕ) (γ : ℝ) (f : DerivationTree →₀ ℝ)
    (p : TraceOverlapPattern (Shapes ts)) : ℝ :=
  (∏ i, |f (ts i)|)*(d : ℝ)*(γ/2)^Nat.card (Quotient p.square)/(d : ℝ)^δ

theorem actualWickCoefficientWeight_le_ideal_refinement {k d m δ0 e : ℕ}
    (ts : Fin k → DerivationTree) (hd : 0 < d)
    (p0 p : TraceOverlapPattern (Shapes ts)) (W : OverlapWickWitness p)
    (hs : p0.square ≤ p.square) (hc : p0.circle ≤ p.circle)
    (hdef0 : dimensionDeficit ts p0 = (δ0 : ℤ)) (hloss : weightedClassLoss p0 p = e)
    (f : DerivationTree →₀ ℝ) {γ : ℝ}
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) :
    (∏ i, |f (ts i)|)*actualWickLabelFactor ts d m p ≤
      idealWickCoefficientWeight ts d δ0 γ f p0 * ((8 : ℝ)/(d : ℝ))^e := by
  have hS := quotient_card_antitone hs
  have hC := quotient_card_antitone hc
  have he : Nat.card (Quotient p0.square)-Nat.card (Quotient p.square) ≤ e := by
    unfold weightedClassLoss at hloss
    omega
  have hAsp := aspect_power_le_of_square_loss (ρ := γ/2) (by linarith) (by linarith) hS he
  have hdim := dimensionDeficit_sub_of_refinement ts p0 p hs hc
  have hdef : dimensionDeficit ts p = ((δ0+e : ℕ) : ℤ) := by rw [hloss] at hdim; omega
  have hreal : (dimensionDeficit ts p : ℝ) = ((δ0+e : ℕ) : ℝ) := by exact_mod_cast hdef
  have hb := actualWickLabelFactor_le_actual_aspect (m := m) ts hd p W
  rw [hcal,hreal,Real.rpow_neg (Nat.cast_nonneg d),Real.rpow_natCast] at hb
  have hscale : 0 ≤ ((d : ℝ)^(δ0+e))⁻¹ := by positivity
  have halloc := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hAsp (Nat.cast_nonneg d)) hscale
  have hfactor := hb.trans halloc
  have hcoeff : 0 ≤ ∏ i, |f (ts i)| := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  have hh := mul_le_mul_of_nonneg_left hfactor hcoeff
  unfold idealWickCoefficientWeight
  convert hh using 1
  simp only [div_eq_mul_inv,pow_add,mul_inv_rev]
  ring

abbrev ExactWickExtensions {k : ℕ} {τ : Fin k → BipartiteShape}
    (p0 : TraceOverlapPattern τ) (W0 : OverlapWickWitness p0) (e : ℕ) :=
  {P : PatternWickWitness τ // p0.square ≤ P.1.square ∧ p0.circle ≤ P.1.circle ∧
    weightedClassLoss p0 P.1 = e ∧ P.2.mate = W0.mate}

noncomputable instance exactWickExtensionsFintype {k : ℕ} {τ : Fin k → BipartiteShape}
    (p0 : TraceOverlapPattern τ) (W0 : OverlapWickWitness p0) (e : ℕ) :
    Fintype (ExactWickExtensions p0 W0 e) := Fintype.ofFinite _

noncomputable def exactWickExtensionPattern {k : ℕ} {τ : Fin k → BipartiteShape}
    (p0 : TraceOverlapPattern τ) (W0 : OverlapWickWitness p0) (e : ℕ)
    (P : ExactWickExtensions p0 W0 e) : BoundedPatternExtensions p0 e :=
  ⟨P.val.1,P.property.1,P.property.2.1,P.property.2.2.1.le⟩

theorem exactWickExtensionPattern_injective {k : ℕ} {τ : Fin k → BipartiteShape}
    (p0 : TraceOverlapPattern τ) (W0 : OverlapWickWitness p0) (e : ℕ) :
    Function.Injective (exactWickExtensionPattern p0 W0 e) := by
  intro P Q he
  have hpq : P.val.1 = Q.val.1 := congrArg Subtype.val he
  apply Subtype.ext
  rcases P with ⟨⟨p,W⟩,hp⟩
  rcases Q with ⟨⟨q,V⟩,hq⟩
  change p = q at hpq
  subst q
  have hWV : W = V := OverlapWickWitness.mate_injective (hp.2.2.2.trans hq.2.2.2.symm)
  subst V
  rfl

theorem exactWickExtensions_card_le_pool {k : ℕ} {τ : Fin k → BipartiteShape}
    (p0 : TraceOverlapPattern τ) (W0 : OverlapWickWitness p0) (e : ℕ) :
    Nat.card (ExactWickExtensions p0 W0 e) ≤ (max 2 (occurrencePool τ))^(3*e) :=
  (Nat.card_le_card_of_injective (exactWickExtensionPattern p0 W0 e)
    (exactWickExtensionPattern_injective p0 W0 e)).trans (boundedPatternExtensions_natCard_le_pool p0 e)

theorem sum_actualWickExtensions_le_ideal {k d m δ0 e : ℕ}
    (ts : Fin k → DerivationTree) (hd : 0 < d)
    (p0 : TraceOverlapPattern (Shapes ts)) (W0 : OverlapWickWitness p0)
    (hdef0 : dimensionDeficit ts p0 = (δ0 : ℤ))
    (f : DerivationTree →₀ ℝ) {γ : ℝ}
    (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) :
    (∑ P : ExactWickExtensions p0 W0 e,
      (∏ i, |f (ts i)|)*actualWickLabelFactor ts d m P.val.1) ≤
      ((max 2 (occurrencePool (Shapes ts)) : ℕ) : ℝ)^(3*e) *
        idealWickCoefficientWeight ts d δ0 γ f p0 * ((8 : ℝ)/(d : ℝ))^e := by
  classical
  let : Fintype (ExactWickExtensions p0 W0 e) := Fintype.ofFinite _
  have hnonneg : 0 ≤ idealWickCoefficientWeight ts d δ0 γ f p0 * ((8 : ℝ)/(d : ℝ))^e := by
    unfold idealWickCoefficientWeight
    apply mul_nonneg
    · apply div_nonneg
      · exact mul_nonneg (mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (Nat.cast_nonneg d))
          (pow_nonneg (by linarith) _)
      · positivity
    · positivity
  calc
    _ ≤ ∑ _P : ExactWickExtensions p0 W0 e,
        idealWickCoefficientWeight ts d δ0 γ f p0 * ((8 : ℝ)/(d : ℝ))^e := by
      apply Finset.sum_le_sum
      intro P _
      exact actualWickCoefficientWeight_le_ideal_refinement ts hd p0 P.val.1 P.val.2
        P.property.1 P.property.2.1 hdef0 P.property.2.2.1 f hcal hγ hγ1
    _ = (Nat.card (ExactWickExtensions p0 W0 e) : ℝ) *
        (idealWickCoefficientWeight ts d δ0 γ f p0 * ((8 : ℝ)/(d : ℝ))^e) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    _ ≤ ((max 2 (occurrencePool (Shapes ts)) : ℕ) : ℝ)^(3*e) *
        (idealWickCoefficientWeight ts d δ0 γ f p0 * ((8 : ℝ)/(d : ℝ))^e) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast exactWickExtensions_card_le_pool p0 W0 e) hnonneg
    _ = _ := by ring

end EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

end
