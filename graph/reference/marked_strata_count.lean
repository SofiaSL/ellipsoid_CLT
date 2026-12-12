import graph.reference.quotient_extension_weight

/-!
# Marked strata count

This module collects the following parts, each in its own section:

- `global_extension_mass`: Uniform global actual extension mass above the minimal marked deficit
- `original_extension_encoding`: Actual original marked inputs inject into minimal inputs and extensions
- `original_extension_mass`: The original marked extension stratum is bounded by actual global code mass
- `marked_survivor_strata`: Actual marked survivors inject into the counted finite strata
- `marked_strata_count`: Cardinality of the actual finite marked strata
-/

/-! ## `global_extension_mass` -/

section

/-! # Uniform global actual extension mass above the minimal marked deficit

The pooled quotient alphabet is bounded by the original supported vertex
pool. Each extra weighted class loss contributes its sparse extension count
and its own dimension depletion; the minimal weighted mass is summed by the
constructed global reference encoder.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative MinimalMarkedWick CostConstrainedWords ProperOrbitCoefficientMass

theorem occurrencePool_le_supported_vertex_pool {k Dv : ℕ}
    (ts : Fin k → DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv) :
    occurrencePool (Shapes ts) ≤ k*Dv := by
  unfold occurrencePool
  simp only [Nat.card_eq_fintype_card,SquareOccurrence,CircleOccurrence,
    Fintype.card_sigma,Fintype.card_fin]
  rw [←Finset.sum_add_distrib]
  calc
    _ = ∑ i : Fin k, (Shapes ts i).vertexCount := rfl
    _ ≤ ∑ _i : Fin k, Dv := Finset.sum_le_sum (fun i _ => hsize i)
    _ = k*Dv := by simp

theorem actualReferenceGlobalExtensions_mass_le_sharpCodeMass
    {f : DerivationTree →₀ ℝ} {k d m δ0 e Dv T M R : ℕ} {word : Fin k → Bool × Bool}
    (hd : 0 < d)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy) :
    (∑ X : ActualReferenceMinimalArityInput f k d δ0 M R word marks,
      ∑ P : ExactWickExtensions X.val.pattern X.val.witness e,
        (∏ i, |f (X.val.trees i)|)*actualWickLabelFactor X.val.trees d m P.val.1) ≤
      (((max 2 (k*Dv) : ℕ) : ℝ)^(3*e) * ((8 : ℝ)/(d : ℝ))^e) *
        (((d : ℝ)*(8 : ℝ)^δ0/(d : ℝ)^δ0) *
          sharpAllCleanCodeMass f γ k (actualSharpCostCap k T δ0)
            (ActualReferenceGlobalMetadata k Dv δ0 M R word × (Fin (56*δ0) → Fin 3))) := by
  classical
  let c := ((max 2 (k*Dv) : ℕ) : ℝ)^(3*e)*((8 : ℝ)/(d : ℝ))^e
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hpoint (X : ActualReferenceMinimalArityInput f k d δ0 M R word marks) :
      (∑ P : ExactWickExtensions X.val.pattern X.val.witness e,
        (∏ i, |f (X.val.trees i)|)*actualWickLabelFactor X.val.trees d m P.val.1) ≤
      c*idealReferenceInputWeight γ X.val := by
    have hb := sum_actualWickExtensions_le_ideal (e := e) X.val.trees hd X.val.pattern X.val.witness
      X.val.deficit_eq f hcal hγ hγ1
    have hpool := occurrencePool_le_supported_vertex_pool X.val.trees
      (fun i => hvertex _ (X.val.1 i).property)
    have hp : ((max 2 (occurrencePool (Shapes X.val.trees)) : ℕ) : ℝ)^(3*e) ≤
        ((max 2 (k*Dv) : ℕ) : ℝ)^(3*e) := by
      exact_mod_cast Nat.pow_le_pow_left (max_le_max_left 2 hpool) (3*e)
    have hw : 0 ≤ idealWickCoefficientWeight X.val.trees d δ0 γ f X.val.pattern := by
      unfold idealWickCoefficientWeight
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (Nat.cast_nonneg d))
          (pow_nonneg (by linarith) _)
      · positivity
    have he : 0 ≤ ((8 : ℝ)/(d : ℝ))^e := by positivity
    apply hb.trans
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hw) he using 1; 
      dsimp [c,idealReferenceInputWeight,idealWickCoefficientWeight]; ring
  calc
    _ ≤ ∑ X : ActualReferenceMinimalArityInput f k d δ0 M R word marks,
        c*idealReferenceInputWeight γ X.val := Finset.sum_le_sum (fun X _ => hpoint X)
    _ = c*∑ X : ActualReferenceMinimalArityInput f k d δ0 M R word marks,
        idealReferenceInputWeight γ X.val := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (idealReferenceGlobalMinimal_mass_le_sharpCodeMass hvertex hcost fallback hγ hγ1 marks) hc

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `original_extension_encoding` -/

section

/-! # Actual original marked inputs inject into minimal inputs and extensions

The map takes the genuine generated marked quotient and retains the original
pattern/Wick pair as an exact extension with the same mate permutation.
Forgetting the output recovers the original supported word and witness
literally. Thus the extension mass bound applies to actual original inputs,
without a reconstruction or counting premise supplied by a caller.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative MinimalMarkedWick CostConstrainedWords ProperOrbitCoefficientMass

abbrev SupportedOriginalWickInput (f : DerivationTree →₀ ℝ) (k : ℕ) :=
  Σ ts : Fin k → f.support, PatternWickWitness (Shapes (fun i => (ts i).val))

namespace SupportedOriginalWickInput
abbrev trees {f : DerivationTree →₀ ℝ} {k : ℕ} (X : SupportedOriginalWickInput f k) :
    Fin k → DerivationTree := fun i => (X.1 i).val
abbrev pattern {f : DerivationTree →₀ ℝ} {k : ℕ} (X : SupportedOriginalWickInput f k) := X.2.1
abbrev witness {f : DerivationTree →₀ ℝ} {k : ℕ} (X : SupportedOriginalWickInput f k) := X.2.2
end SupportedOriginalWickInput

structure ActualMarkedOriginalExtensionProperty
    {f : DerivationTree →₀ ℝ} {k d δ0 e M R : ℕ} {word : Fin k → Bool × Bool}
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy)
    (X : SupportedOriginalWickInput f k) : Prop where
  nonzero : overlapMoment d X.pattern ≠ 0
  realized : (marks X.trees).Realized X.pattern
  minimalWord : word = blockFRWord (MinimalMarkedWick.pattern X.witness (marks X.trees) realized)
  minimalDeficit : dimensionDeficit X.trees
    (MinimalMarkedWick.pattern X.witness (marks X.trees) realized) = (δ0 : ℤ)
  middleCard : (middleOccurrences
    (MinimalMarkedWick.pattern X.witness (marks X.trees) realized).square Sigma.fst).card = M
  referenceCard : (criticalReferenceSlots
    (MinimalMarkedWick.pattern X.witness (marks X.trees) realized)).card = R
  classLoss : weightedClassLoss
    (MinimalMarkedWick.pattern X.witness (marks X.trees) realized) X.pattern = e

abbrev ActualMarkedOriginalExtensionInput
    (f : DerivationTree →₀ ℝ) (k d δ0 e M R : ℕ) (word : Fin k → Bool × Bool)
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy) :=
  {X : SupportedOriginalWickInput f k //
    ActualMarkedOriginalExtensionProperty (d := d) (δ0 := δ0) (e := e) (M := M) (R := R)
      (word := word) marks X}

noncomputable instance actualMarkedOriginalExtensionInputFintype
    (f : DerivationTree →₀ ℝ) (k d δ0 e M R : ℕ) (word : Fin k → Bool × Bool)
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy) :
    Fintype (ActualMarkedOriginalExtensionInput f k d δ0 e M R word marks) := Fintype.ofFinite _

abbrev ActualReferenceMinimalWithExtension
    (f : DerivationTree →₀ ℝ) (k d δ0 e M R : ℕ) (word : Fin k → Bool × Bool)
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy) :=
  Σ X : ActualReferenceMinimalArityInput f k d δ0 M R word marks,
    ExactWickExtensions X.val.pattern X.val.witness e

noncomputable def encodeActualMarkedOriginalExtension
    {f : DerivationTree →₀ ℝ} {k d δ0 e M R : ℕ} {word : Fin k → Bool × Bool}
    (hd : 0 < d) {C : Type*} {copy : Fin k → C}
    {marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy}
    (X : ActualMarkedOriginalExtensionInput f k d δ0 e M R word marks) :
    ActualReferenceMinimalWithExtension f k d δ0 e M R word marks := by
  let p0 := MinimalMarkedWick.pattern X.val.witness (marks X.val.trees) X.property.realized
  let W0 := MinimalMarkedWick.witness X.val.witness (marks X.val.trees) X.property.realized
  have h0 : overlapMoment d p0 ≠ 0 := overlapMoment_ne_zero_of_witness X.val.trees hd p0 W0
  have hM0 : (marks X.val.trees).Realized p0 :=
    marks_realized_pattern X.val.witness (marks X.val.trees) X.property.realized
  have hmate : W0.mate = X.val.witness.mate := by
    apply Equiv.ext
    exact witness_mate X.val.witness (marks X.val.trees) X.property.realized
  have hmin : p0 = MinimalMarkedWick.pattern W0 (marks X.val.trees) hM0 :=
    (pattern_eq_of_mate_eq W0 X.val.witness (marks X.val.trees) hM0 X.property.realized hmate).symm
  let core : ActualReferenceCoreInput f k d δ0 word :=
    ⟨X.val.1,⟨⟨p0,W0⟩,h0,X.property.minimalWord,X.property.minimalDeficit⟩⟩
  let minimal : ActualReferenceMinimalArityInput f k d δ0 M R word marks :=
    ⟨core,X.property.middleCard,X.property.referenceCard,⟨hM0,hmin⟩⟩
  let hle := pattern_le_original X.val.witness (marks X.val.trees) X.property.realized
  exact ⟨minimal,⟨X.val.2,hle.1,hle.2,X.property.classLoss,hmate.symm⟩⟩

noncomputable def forgetActualReferenceMinimalExtension
    {f : DerivationTree →₀ ℝ} {k d δ0 e M R : ℕ} {word : Fin k → Bool × Bool}
    {C : Type*} {copy : Fin k → C}
    {marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy}
    (Z : ActualReferenceMinimalWithExtension f k d δ0 e M R word marks) : SupportedOriginalWickInput f k :=
  ⟨Z.1.val.1,Z.2.val⟩

@[simp] theorem forgetActualReferenceMinimalExtension_encode
    {f : DerivationTree →₀ ℝ} {k d δ0 e M R : ℕ} {word : Fin k → Bool × Bool}
    (hd : 0 < d) {C : Type*} {copy : Fin k → C}
    {marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy}
    (X : ActualMarkedOriginalExtensionInput f k d δ0 e M R word marks) :
    forgetActualReferenceMinimalExtension (encodeActualMarkedOriginalExtension hd X) = X.val := rfl

theorem encodeActualMarkedOriginalExtension_injective
    {f : DerivationTree →₀ ℝ} {k d δ0 e M R : ℕ} {word : Fin k → Bool × Bool}
    (hd : 0 < d) {C : Type*} {copy : Fin k → C}
    {marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy} :
    Function.Injective (encodeActualMarkedOriginalExtension (f := f) (marks := marks) (δ0 := δ0) (e := e)
      (M := M) (R := R) (word := word) hd) := by
  intro X Y he
  apply Subtype.ext
  simpa only [forgetActualReferenceMinimalExtension_encode] using
    congrArg forgetActualReferenceMinimalExtension he

theorem actualMarkedOriginalExtension_deficit
    {f : DerivationTree →₀ ℝ} {k d δ0 e M R : ℕ} {word : Fin k → Bool × Bool}
    {C : Type*} {copy : Fin k → C}
    {marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy}
    (X : ActualMarkedOriginalExtensionInput f k d δ0 e M R word marks) :
    dimensionDeficit X.val.trees X.val.pattern = ((δ0+e : ℕ) : ℤ) := by
  have hh := dimensionDeficit_sub_pattern X.val.trees X.val.witness (marks X.val.trees) X.property.realized
  rw [X.property.minimalDeficit,X.property.classLoss] at hh
  change dimensionDeficit X.val.trees X.val.pattern-(δ0 : ℤ)=(e : ℤ) at hh
  push_cast
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `original_extension_mass` -/

section

/-! # The original marked extension stratum is bounded by actual global code mass

A proved left inverse injects the real original supported pattern/Wick inputs
into generated minimal inputs and exact sparse quotient extensions. Summing
the nonnegative actual single-Wick label weights then applies the uniform
extension depletion and the constructed global sharp weighted encoder.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative MinimalMarkedWick CostConstrainedWords ProperOrbitCoefficientMass

noncomputable def supportedOriginalWickWeight {f : DerivationTree →₀ ℝ} {k : ℕ}
    (d m : ℕ) (X : SupportedOriginalWickInput f k) : ℝ :=
  (∏ i, |f (X.trees i)|)*actualWickLabelFactor X.trees d m X.pattern

theorem actualMarkedOriginalExtension_mass_le_sharpCodeMass
    {f : DerivationTree →₀ ℝ} {k d m δ0 e Dv T M R : ℕ} {word : Fin k → Bool × Bool}
    (hd : 0 < d)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy) :
    (∑ X : ActualMarkedOriginalExtensionInput f k d δ0 e M R word marks,
      supportedOriginalWickWeight d m X.val) ≤
      (((max 2 (k*Dv) : ℕ) : ℝ)^(3*e) * ((8 : ℝ)/(d : ℝ))^e) *
        (((d : ℝ)*(8 : ℝ)^δ0/(d : ℝ)^δ0) *
          sharpAllCleanCodeMass f γ k (actualSharpCostCap k T δ0)
            (ActualReferenceGlobalMetadata k Dv δ0 M R word × (Fin (56*δ0) → Fin 3))) := by
  classical
  let enc : ActualMarkedOriginalExtensionInput f k d δ0 e M R word marks →
      ActualReferenceMinimalWithExtension f k d δ0 e M R word marks := encodeActualMarkedOriginalExtension hd
  let w : ActualReferenceMinimalWithExtension f k d δ0 e M R word marks → ℝ :=
    fun Z => supportedOriginalWickWeight d m (forgetActualReferenceMinimalExtension Z)
  calc
    _ = ∑ X : ActualMarkedOriginalExtensionInput f k d δ0 e M R word marks, w (enc X) := by
      apply Finset.sum_congr rfl
      intro X _
      rfl
    _ = ∑ Z ∈ Finset.univ.image enc, w Z := by
      rw [Finset.sum_image]
      exact fun X _ Y _ he => encodeActualMarkedOriginalExtension_injective hd he
    _ ≤ ∑ Z : ActualReferenceMinimalWithExtension f k d δ0 e M R word marks, w Z := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro Z _ _
      exact mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
        (actualWickLabelFactor_nonneg _ _ _ _)
    _ = ∑ X : ActualReferenceMinimalArityInput f k d δ0 M R word marks,
        ∑ P : ExactWickExtensions X.val.pattern X.val.witness e,
          (∏ i, |f (X.val.trees i)|)*actualWickLabelFactor X.val.trees d m P.val.1 := by
      rw [Fintype.sum_sigma]
      rfl
    _ ≤ _ := actualReferenceGlobalExtensions_mass_le_sharpCodeMass hd hvertex hcost fallback hcal hγ hγ1 marks

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `marked_survivor_strata` -/

section

/-! # Actual marked survivors inject into the counted finite strata

The chosen local mark code, genuine minimal deficit, exact middle/reference
cardinalities, and segmented step word are all extracted from the actual
input. The original pair is retained in its exact extension stratum; a
literal forgetting map is a left inverse. No counting or decoder estimate
is a premise of the stratification.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative MinimalMarkedWick MarkedCopyWords SegmentedTailTags

structure ReferenceMarkedSurvivorProperty {f : DerivationTree →₀ ℝ} {q n d δ : ℕ}
    {A : Type*}
    (marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n))
    (X : SupportedOriginalWickInput f (2*q*(n+2))) : Prop where
  nonzero : overlapMoment d X.pattern ≠ 0
  deficit : dimensionDeficit X.trees X.pattern = (δ : ℤ)
  marked : ∃ a : A, ∃ hM : (marks a X.trees).Realized X.pattern,
    (∀ c : Fin (2*q), ∃ i, referenceRectangularCopy q n i=c ∧
      MiddleBlockStep (MinimalMarkedWick.pattern X.witness (marks a X.trees) hM) i) ∧
    blockFRWord (MinimalMarkedWick.pattern X.witness (marks a X.trees) hM) ∈
      globalThresholdWords (copyTailPositions (Finset.univ.filter
        (MiddleBlockStep (MinimalMarkedWick.pattern X.witness (marks a X.trees) hM))))

abbrev ReferenceMarkedSurvivorInput (f : DerivationTree →₀ ℝ) (q n d δ : ℕ)
    {A : Type*}
    (marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)) :=
  {X : SupportedOriginalWickInput f (2*q*(n+2)) // ReferenceMarkedSurvivorProperty (d := d) (δ := δ) marks X}

noncomputable instance referenceMarkedSurvivorInputFintype
    (f : DerivationTree →₀ ℝ) (q n d δ : ℕ) {A : Type*}
    (marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)) :
    Fintype (ReferenceMarkedSurvivorInput f q n d δ marks) := Fintype.ofFinite _

abbrev ReferenceMarkedStratumIndex (q n δ : ℕ) (A : Type*) :=
  Σ _a : A, Σ δ0 : {r : Fin (δ+1) // q ≤ r.val},
    {mr : Fin (2*δ0.val.val+1) × Fin (8*δ0.val.val+1) //
      2*mr.1.val+mr.2.val ≤ 4*q+8*(δ0.val.val-q)} ×
      {w : Fin (2*q*(n+2)) → Bool × Bool // w ∈ referenceMarkedFRWords q n δ0.val.val}

noncomputable instance referenceMarkedStratumIndexFintype (q n δ : ℕ) (A : Type*) [Fintype A] :
    Fintype (ReferenceMarkedStratumIndex q n δ A) := Sigma.instFintype

namespace ReferenceMarkedStratumIndex
abbrev deficit {q n δ : ℕ} {A : Type*} (I : ReferenceMarkedStratumIndex q n δ A) : ℕ := I.2.1.val.val
abbrev middle {q n δ : ℕ} {A : Type*} (I : ReferenceMarkedStratumIndex q n δ A) : ℕ := I.2.2.1.val.1.val
abbrev reference {q n δ : ℕ} {A : Type*} (I : ReferenceMarkedStratumIndex q n δ A) : ℕ := I.2.2.1.val.2.val
abbrev word {q n δ : ℕ} {A : Type*} (I : ReferenceMarkedStratumIndex q n δ A) := I.2.2.2.val
end ReferenceMarkedStratumIndex

abbrev ReferenceStratifiedOriginalInput (f : DerivationTree →₀ ℝ) (q n d δ : ℕ)
    {A : Type*}
    (marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)) :=
  Σ I : ReferenceMarkedStratumIndex q n δ A,
    ActualMarkedOriginalExtensionInput f (2*q*(n+2)) d I.deficit (δ-I.deficit)
      I.middle I.reference I.word (marks I.1)

noncomputable def encodeReferenceMarkedSurvivor
    {f : DerivationTree →₀ ℝ} {q n d δ : ℕ} {A : Type*} (hd : 0 < d)
    {marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)}
    (X : ReferenceMarkedSurvivorInput f q n d δ marks) : ReferenceStratifiedOriginalInput f q n d δ marks := by
  let a := Classical.choose X.property.marked
  let hM := Classical.choose (Classical.choose_spec X.property.marked)
  have hprops := Classical.choose_spec (Classical.choose_spec X.property.marked)
  let p0 := MinimalMarkedWick.pattern X.val.witness (marks a X.val.trees) hM
  let W0 := MinimalMarkedWick.witness X.val.witness (marks a X.val.trees) hM
  have h0 : overlapMoment d p0 ≠ 0 := overlapMoment_ne_zero_of_witness X.val.trees hd p0 W0
  let δ0 := (dimensionDeficit X.val.trees p0).toNat
  have hdef0 : dimensionDeficit X.val.trees p0 = (δ0 : ℤ) :=
    (Int.toNat_of_nonneg (dimensionDeficit_nonneg X.val.trees d p0 h0)).symm
  have hgap : ∀ c : Fin (2*q), ∃ i, referenceRectangularCopy q n i=c ∧ MiddleBlockStep p0 i := hprops.1
  have hqZ := traceOrder_le_dimensionDeficit_of_copy_S_steps X.val.trees d p0 h0
    (referenceRectangularCopy q n) hgap
  have hq0 : q ≤ δ0 := by
    change (q : ℤ) ≤ dimensionDeficit X.val.trees p0 at hqZ
    rw [hdef0] at hqZ
    exact_mod_cast hqZ
  have hmin := dimensionDeficit_pattern_le X.val.trees X.val.witness (marks a X.val.trees) hM
  have hupper : δ0 ≤ δ := by
    change dimensionDeficit X.val.trees p0 ≤ dimensionDeficit X.val.trees X.val.pattern at hmin
    rw [X.property.deficit,hdef0] at hmin
    exact_mod_cast hmin
  let word0 := blockFRWord p0
  let core : ActualReferenceCoreInput f (2*q*(n+2)) d δ0 word0 :=
    ⟨X.val.1,⟨⟨p0,W0⟩,h0,rfl,hdef0⟩⟩
  let M := (middleOccurrences p0.square Sigma.fst).card
  let R := (criticalReferenceSlots p0).card
  have hMbound : M ≤ 2*δ0 := core.middle_count_le
  have hRbound : R ≤ 8*δ0 := core.reference_count_le
  have hSbound : 2*q ≤ middleStepCount p0 := by
    have hh := card_copies_le_middleStepCount p0 (referenceRectangularCopy q n) hgap
    simpa only [Fintype.card_fin] using hh
  have hdegree : 2*M+R ≤ 4*q+8*(δ0-q) := core.joint_address_degree_le q hSbound
  have hword : word0 ∈ referenceMarkedFRWords q n δ0 :=
    actual_word_mem_referenceMarkedFRWords X.val.trees p0 h0 hdef0.le hgap hprops.2
  let δindex : {r : Fin (δ+1) // q ≤ r.val} := ⟨⟨δ0,Nat.lt_succ_of_le hupper⟩,hq0⟩
  let mr : {mr : Fin (2*δ0+1) × Fin (8*δ0+1) // 2*mr.1.val+mr.2.val ≤ 4*q+8*(δ0-q)} :=
    ⟨(⟨M,Nat.lt_succ_of_le hMbound⟩,⟨R,Nat.lt_succ_of_le hRbound⟩),hdegree⟩
  let I : ReferenceMarkedStratumIndex q n δ A := ⟨a,δindex,mr,⟨word0,hword⟩⟩
  have hloss : weightedClassLoss p0 X.val.pattern = δ-δ0 := by
    have hh := dimensionDeficit_sub_pattern X.val.trees X.val.witness (marks a X.val.trees) hM
    change dimensionDeficit X.val.trees X.val.pattern-dimensionDeficit X.val.trees p0 =
      (weightedClassLoss p0 X.val.pattern : ℤ) at hh
    rw [X.property.deficit,hdef0] at hh
    omega
  exact ⟨I,⟨X.val,X.property.nonzero,hM,rfl,hdef0,rfl,rfl,hloss⟩⟩

noncomputable def forgetReferenceStratifiedOriginal
    {f : DerivationTree →₀ ℝ} {q n d δ : ℕ} {A : Type*}
    {marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)}
    (Y : ReferenceStratifiedOriginalInput f q n d δ marks) : SupportedOriginalWickInput f (2*q*(n+2)) :=
  Y.2.val

@[simp] theorem forgetReferenceStratifiedOriginal_encode
    {f : DerivationTree →₀ ℝ} {q n d δ : ℕ} {A : Type*} (hd : 0 < d)
    {marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)}
    (X : ReferenceMarkedSurvivorInput f q n d δ marks) :
    forgetReferenceStratifiedOriginal (encodeReferenceMarkedSurvivor hd X) = X.val := rfl

theorem encodeReferenceMarkedSurvivor_injective
    {f : DerivationTree →₀ ℝ} {q n d δ : ℕ} {A : Type*} (hd : 0 < d)
    {marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)} :
    Function.Injective (encodeReferenceMarkedSurvivor (f := f) (marks := marks) (δ := δ) hd) := by
  intro X Y he
  apply Subtype.ext
  simpa only [forgetReferenceStratifiedOriginal_encode] using congrArg forgetReferenceStratifiedOriginal he

theorem referenceMarkedSurvivor_mass_le_strata
    {f : DerivationTree →₀ ℝ} {q n d m δ : ℕ} {A : Type*} [Fintype A] (hd : 0 < d)
    (marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)) :
    (∑ X : ReferenceMarkedSurvivorInput f q n d δ marks, supportedOriginalWickWeight d m X.val) ≤
      ∑ I : ReferenceMarkedStratumIndex q n δ A,
        ∑ X : ActualMarkedOriginalExtensionInput f (2*q*(n+2)) d I.deficit (δ-I.deficit)
          I.middle I.reference I.word (marks I.1), supportedOriginalWickWeight d m X.val := by
  classical
  let : Fintype (ReferenceMarkedSurvivorInput f q n d δ marks) := Fintype.ofFinite _
  let : Fintype (ReferenceStratifiedOriginalInput f q n d δ marks) := Sigma.instFintype
  let enc := encodeReferenceMarkedSurvivor (f := f) (marks := marks) (δ := δ) hd
  let w : ReferenceStratifiedOriginalInput f q n d δ marks → ℝ :=
    fun Y => supportedOriginalWickWeight d m (forgetReferenceStratifiedOriginal Y)
  calc
    _ = ∑ X : ReferenceMarkedSurvivorInput f q n d δ marks, w (enc X) := by rfl
    _ = ∑ Y ∈ Finset.univ.image enc, w Y := by
      rw [Finset.sum_image]
      exact fun X _ Y _ he => encodeReferenceMarkedSurvivor_injective hd he
    _ ≤ ∑ Y : ReferenceStratifiedOriginalInput f q n d δ marks, w Y := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro Y _ _
      exact mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (actualWickLabelFactor_nonneg _ _ _ _)
    _ = _ := by rw [Fintype.sum_sigma]; rfl

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `marked_strata_count` -/

section

/-! # Cardinality of the actual finite marked strata

Both the copy-hitting S support and every original F/R tag have already
been counted by the segmented word alphabet. This final finite sum adds
only the mark family and the three genuine integer strata.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative MinimalMarkedWick MarkedCopyWords SegmentedTailTags

noncomputable def referenceMarkedWordBound (q n δ : ℕ) : ℕ :=
  (2*(δ-q)+1)*(n+2)^(2*q)*(2*q*(n+2))^(2*(δ-q))*4^(2*q)*(n+2)^(2*δ+2*q)

theorem referenceMarkedFRWords_mono {q n δ0 δ : ℕ} (hδ : δ0 ≤ δ) :
    referenceMarkedFRWords q n δ0 ⊆ referenceMarkedFRWords q n δ := by
  intro w hw
  obtain ⟨r,hr,hw⟩ := Finset.mem_biUnion.mp hw
  apply Finset.mem_biUnion.mpr
  refine ⟨r,Finset.mem_range.mpr ?_,hw⟩
  have hh := Finset.mem_range.mp hr
  omega

theorem referenceMarkedStratumIndex_card_le (q n δ : ℕ) (A : Type*) [Fintype A]
    (hq : 0 < q) (hqδ : q ≤ δ) :
    Fintype.card (ReferenceMarkedStratumIndex q n δ A) ≤
      Fintype.card A*(δ+1)*(2*δ+1)*(8*δ+1)*referenceMarkedWordBound q n δ := by
  classical
  let B := referenceMarkedWordBound q n δ
  have hword (r : {r : Fin (δ+1) // q ≤ r.val}) :
      Fintype.card {w // w ∈ referenceMarkedFRWords q n r.val.val} ≤ B := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_card (referenceMarkedFRWords_mono (by omega))).trans
      (referenceMarkedFRWords_card_le q n δ hq hqδ)
  have harity (r : {r : Fin (δ+1) // q ≤ r.val}) :
      Fintype.card {mr : Fin (2*r.val.val+1) × Fin (8*r.val.val+1) //
        2*mr.1.val+mr.2.val ≤ 4*q+8*(r.val.val-q)} ≤ (2*δ+1)*(8*δ+1) := by
    apply (Fintype.card_subtype_le _).trans
    simp only [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hlocal (r : {r : Fin (δ+1) // q ≤ r.val}) :
      Fintype.card ({mr : Fin (2*r.val.val+1) × Fin (8*r.val.val+1) //
        2*mr.1.val+mr.2.val ≤ 4*q+8*(r.val.val-q)} ×
          {w // w ∈ referenceMarkedFRWords q n r.val.val}) ≤ (2*δ+1)*(8*δ+1)*B := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul (harity r) (hword r)
  have hdef : Fintype.card {r : Fin (δ+1) // q ≤ r.val} ≤ δ+1 := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun r : Fin (δ+1) => q ≤ r.val)
  have hsum : (∑ r : {r : Fin (δ+1) // q ≤ r.val},
      Fintype.card ({mr : Fin (2*r.val.val+1) × Fin (8*r.val.val+1) //
        2*mr.1.val+mr.2.val ≤ 4*q+8*(r.val.val-q)} ×
          {w // w ∈ referenceMarkedFRWords q n r.val.val})) ≤
        (δ+1)*((2*δ+1)*(8*δ+1)*B) := by
    calc
      _ ≤ ∑ _r : {r : Fin (δ+1) // q ≤ r.val}, (2*δ+1)*(8*δ+1)*B :=
        Finset.sum_le_sum (fun r _ => hlocal r)
      _ = Fintype.card {r : Fin (δ+1) // q ≤ r.val}*((2*δ+1)*(8*δ+1)*B) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hdef
  change Fintype.card (Σ _a : A, Σ r : {r : Fin (δ+1) // q ≤ r.val},
      {mr : Fin (2*r.val.val+1) × Fin (8*r.val.val+1) //
        2*mr.1.val+mr.2.val ≤ 4*q+8*(r.val.val-q)} ×
          {w // w ∈ referenceMarkedFRWords q n r.val.val}) ≤ _
  simp only [Fintype.card_sigma]
  calc
    _ ≤ ∑ _a : A, (δ+1)*((2*δ+1)*(8*δ+1)*B) := Finset.sum_le_sum (fun _ _ => hsum)
    _ = _ := by simp [B]; ring

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
