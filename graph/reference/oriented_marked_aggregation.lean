import graph.reference.marked_polynomial_mass
import graph.horizontal.refined_tail_tags

/-! # Actual marked aggregation with the source at either known endpoint

All F/R tags remain in the chronological order of the one original pattern.
The fixed copy orientation changes only its free source position and its
contiguous injective-tail restriction. The word/S/mark and quotient-extension
counts are identical to the source-first counts.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open NonnegativeMoments
open Quantitative MarkedCopyWords SegmentedTailTags

noncomputable def orientedReferenceMarkedFRWords (q n δ0 : ℕ) {flip : Fin (2*q) → Bool} :
    Finset (Fin (2*q*(n+2)) → Bool × Bool) :=
  (Finset.range (2*(δ0-q)+1)).biUnion (fun r =>
    Finset.univ.biUnion (fun S : AddressedCopyHittingSet (2*q*(n+2)) (2*q) r (referenceRectangularCopy q n) =>
      orientedGlobalThresholdWords flip (orientedCopyTailPositions flip S.val)))

theorem orientedReferenceMarkedFRWords_card_le (q n δ0 : ℕ) {flip : Fin (2*q) → Bool} (hq : 0 < q) (hqδ : q ≤ δ0) :
    (orientedReferenceMarkedFRWords q n δ0 (flip := flip)).card ≤
      (2*(δ0-q)+1)*(n+2)^(2*q)*(2*q*(n+2))^(2*(δ0-q))*4^(2*q)*(n+2)^(2*δ0+2*q) := by
  classical
  let k := 2*q*(n+2)
  let rmax := 2*(δ0-q)
  let addr : Fin k ↪ Fin (2*q) × Fin (n+2) := finProdFinEquiv.symm.toEmbedding
  have hcopy : ∀ i, (addr i).1 = referenceRectangularCopy q n i := fun _ => rfl
  have hglobal (r : ℕ)
      (S : AddressedCopyHittingSet k (2*q) r (referenceRectangularCopy q n)) :
      (orientedGlobalThresholdWords flip (orientedCopyTailPositions flip S.val)).card ≤ 4^(2*q)*(n+2)^(2*q+r+2*q) := by
    have hh := orientedGlobalThresholdWords_copyTailPositions_card_le flip S.val
    rw [S.property.1] at hh
    exact hh
  unfold orientedReferenceMarkedFRWords
  calc
    _ ≤ ∑ r ∈ Finset.range (rmax+1),
        ∑ S : AddressedCopyHittingSet k (2*q) r (referenceRectangularCopy q n),
          (orientedGlobalThresholdWords flip (orientedCopyTailPositions flip S.val)).card := by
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

theorem actual_word_mem_orientedReferenceMarkedFRWords {q n d δ0 : ℕ} {flip : Fin (2*q) → Bool}
    (ts : Fin (2*q*(n+2)) → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (hp : overlapMoment d p ≠ 0)
    (hδ : dimensionDeficit ts p ≤ (δ0 : ℤ))
    (hgap : ∀ c : Fin (2*q), ∃ i, referenceRectangularCopy q n i = c ∧ MiddleBlockStep p i)
    (htail : blockFRWord p ∈ orientedGlobalThresholdWords flip
      (orientedCopyTailPositions flip (Finset.univ.filter (MiddleBlockStep p)))) :
    blockFRWord p ∈ orientedReferenceMarkedFRWords q n δ0 (flip := flip) := by
  let S := actualMiddleCopySupport p (referenceRectangularCopy q n) hgap
  have hr := actualMiddleCopySupport_excess_le ts d p hp hδ (referenceRectangularCopy q n) hgap
  apply Finset.mem_biUnion.mpr
  refine ⟨middleStepCount p-2*q,Finset.mem_range.mpr (by omega),?_⟩
  apply Finset.mem_biUnion.mpr
  exact ⟨S,Finset.mem_univ _,htail⟩

open Quantitative MinimalMarkedWick MarkedCopyWords SegmentedTailTags

structure OrientedReferenceMarkedSurvivorProperty {f : DerivationTree →₀ ℝ} {q n d δ : ℕ} {flip : Fin (2*q) → Bool}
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
      orientedGlobalThresholdWords flip (orientedCopyTailPositions flip (Finset.univ.filter
        (MiddleBlockStep (MinimalMarkedWick.pattern X.witness (marks a X.trees) hM))))

abbrev OrientedReferenceMarkedSurvivorInput (f : DerivationTree →₀ ℝ) (q n d δ : ℕ) {flip : Fin (2*q) → Bool}
    {A : Type*}
    (marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)) :=
  {X : SupportedOriginalWickInput f (2*q*(n+2)) // OrientedReferenceMarkedSurvivorProperty (flip := flip) (d := d) (δ := δ) marks X}

noncomputable instance orientedReferenceMarkedSurvivorInputFintype
    (f : DerivationTree →₀ ℝ) (q n d δ : ℕ) {flip : Fin (2*q) → Bool} {A : Type*}
    (marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)) :
    Fintype (OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks) := Fintype.ofFinite _

abbrev OrientedReferenceMarkedStratumIndex (q n δ : ℕ) {flip : Fin (2*q) → Bool} (A : Type*) :=
  Σ _a : A, Σ δ0 : {r : Fin (δ+1) // q ≤ r.val},
    {mr : Fin (2*δ0.val.val+1) × Fin (8*δ0.val.val+1) //
      2*mr.1.val+mr.2.val ≤ 4*q+8*(δ0.val.val-q)} ×
      {w : Fin (2*q*(n+2)) → Bool × Bool // w ∈ orientedReferenceMarkedFRWords q n δ0.val.val (flip := flip)}

noncomputable instance orientedReferenceMarkedStratumIndexFintype (q n δ : ℕ) {flip : Fin (2*q) → Bool} (A : Type*) [Fintype A] :
    Fintype (OrientedReferenceMarkedStratumIndex q n δ (flip := flip) A) := Sigma.instFintype

namespace OrientedReferenceMarkedStratumIndex
abbrev deficit {q n δ : ℕ} {flip : Fin (2*q) → Bool} {A : Type*} (I : OrientedReferenceMarkedStratumIndex q n δ (flip := flip) A) : ℕ := I.2.1.val.val
abbrev middle {q n δ : ℕ} {flip : Fin (2*q) → Bool} {A : Type*} (I : OrientedReferenceMarkedStratumIndex q n δ (flip := flip) A) : ℕ := I.2.2.1.val.1.val
abbrev reference {q n δ : ℕ} {flip : Fin (2*q) → Bool} {A : Type*} (I : OrientedReferenceMarkedStratumIndex q n δ (flip := flip) A) : ℕ := I.2.2.1.val.2.val
abbrev word {q n δ : ℕ} {flip : Fin (2*q) → Bool} {A : Type*} (I : OrientedReferenceMarkedStratumIndex q n δ (flip := flip) A) := I.2.2.2.val
end OrientedReferenceMarkedStratumIndex

abbrev OrientedReferenceStratifiedOriginalInput (f : DerivationTree →₀ ℝ) (q n d δ : ℕ) {flip : Fin (2*q) → Bool}
    {A : Type*}
    (marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)) :=
  Σ I : OrientedReferenceMarkedStratumIndex q n δ (flip := flip) A,
    ActualMarkedOriginalExtensionInput f (2*q*(n+2)) d I.deficit (δ-I.deficit)
      I.middle I.reference I.word (marks I.1)

noncomputable def encodeOrientedReferenceMarkedSurvivor
    {f : DerivationTree →₀ ℝ} {q n d δ : ℕ} {flip : Fin (2*q) → Bool} {A : Type*} (hd : 0 < d)
    {marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)}
    (X : OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks) : OrientedReferenceStratifiedOriginalInput f q n d δ (flip := flip) marks := by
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
  have hword : word0 ∈ orientedReferenceMarkedFRWords q n δ0 (flip := flip) :=
    actual_word_mem_orientedReferenceMarkedFRWords X.val.trees p0 h0 hdef0.le hgap hprops.2
  let δindex : {r : Fin (δ+1) // q ≤ r.val} := ⟨⟨δ0,Nat.lt_succ_of_le hupper⟩,hq0⟩
  let mr : {mr : Fin (2*δ0+1) × Fin (8*δ0+1) // 2*mr.1.val+mr.2.val ≤ 4*q+8*(δ0-q)} :=
    ⟨(⟨M,Nat.lt_succ_of_le hMbound⟩,⟨R,Nat.lt_succ_of_le hRbound⟩),hdegree⟩
  let I : OrientedReferenceMarkedStratumIndex q n δ (flip := flip) A := ⟨a,δindex,mr,⟨word0,hword⟩⟩
  have hloss : weightedClassLoss p0 X.val.pattern = δ-δ0 := by
    have hh := dimensionDeficit_sub_pattern X.val.trees X.val.witness (marks a X.val.trees) hM
    change dimensionDeficit X.val.trees X.val.pattern-dimensionDeficit X.val.trees p0 =
      (weightedClassLoss p0 X.val.pattern : ℤ) at hh
    rw [X.property.deficit,hdef0] at hh
    omega
  exact ⟨I,⟨X.val,X.property.nonzero,hM,rfl,hdef0,rfl,rfl,hloss⟩⟩

noncomputable def forgetOrientedReferenceStratifiedOriginal
    {f : DerivationTree →₀ ℝ} {q n d δ : ℕ} {flip : Fin (2*q) → Bool} {A : Type*}
    {marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)}
    (Y : OrientedReferenceStratifiedOriginalInput f q n d δ (flip := flip) marks) : SupportedOriginalWickInput f (2*q*(n+2)) :=
  Y.2.val

@[simp] theorem forgetOrientedReferenceStratifiedOriginal_encode
    {f : DerivationTree →₀ ℝ} {q n d δ : ℕ} {flip : Fin (2*q) → Bool} {A : Type*} (hd : 0 < d)
    {marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)}
    (X : OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks) :
    forgetOrientedReferenceStratifiedOriginal (encodeOrientedReferenceMarkedSurvivor hd X) = X.val := rfl

theorem encodeOrientedReferenceMarkedSurvivor_injective
    {f : DerivationTree →₀ ℝ} {q n d δ : ℕ} {flip : Fin (2*q) → Bool} {A : Type*} (hd : 0 < d)
    {marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)} :
    Function.Injective (encodeOrientedReferenceMarkedSurvivor (f := f) (flip := flip) (marks := marks) (δ := δ) hd) := by
  intro X Y he
  apply Subtype.ext
  simpa only [forgetOrientedReferenceStratifiedOriginal_encode] using congrArg forgetOrientedReferenceStratifiedOriginal he

theorem orientedReferenceMarkedSurvivor_mass_le_strata
    {f : DerivationTree →₀ ℝ} {q n d m δ : ℕ} {flip : Fin (2*q) → Bool} {A : Type*} [Fintype A] (hd : 0 < d)
    (marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)) :
    (∑ X : OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks, supportedOriginalWickWeight d m X.val) ≤
      ∑ I : OrientedReferenceMarkedStratumIndex q n δ (flip := flip) A,
        ∑ X : ActualMarkedOriginalExtensionInput f (2*q*(n+2)) d I.deficit (δ-I.deficit)
          I.middle I.reference I.word (marks I.1), supportedOriginalWickWeight d m X.val := by
  classical
  let : Fintype (OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks) := Fintype.ofFinite _
  let : Fintype (OrientedReferenceStratifiedOriginalInput f q n d δ (flip := flip) marks) := Sigma.instFintype
  let enc := encodeOrientedReferenceMarkedSurvivor (f := f) (flip := flip) (marks := marks) (δ := δ) hd
  let w : OrientedReferenceStratifiedOriginalInput f q n d δ (flip := flip) marks → ℝ :=
    fun Y => supportedOriginalWickWeight d m (forgetOrientedReferenceStratifiedOriginal Y)
  calc
    _ = ∑ X : OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks, w (enc X) := by rfl
    _ = ∑ Y ∈ Finset.univ.image enc, w Y := by
      rw [Finset.sum_image]
      exact fun X _ Y _ he => encodeOrientedReferenceMarkedSurvivor_injective hd he
    _ ≤ ∑ Y : OrientedReferenceStratifiedOriginalInput f q n d δ (flip := flip) marks, w Y := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro Y _ _
      exact mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (actualWickLabelFactor_nonneg _ _ _ _)
    _ = _ := by rw [Fintype.sum_sigma]; rfl

open Quantitative MinimalMarkedWick MarkedCopyWords SegmentedTailTags

theorem orientedReferenceMarkedFRWords_mono {q n δ0 δ : ℕ} {flip : Fin (2*q) → Bool} (hδ : δ0 ≤ δ) :
    orientedReferenceMarkedFRWords q n δ0 (flip := flip) ⊆ orientedReferenceMarkedFRWords q n δ (flip := flip) := by
  intro w hw
  obtain ⟨r,hr,hw⟩ := Finset.mem_biUnion.mp hw
  apply Finset.mem_biUnion.mpr
  refine ⟨r,Finset.mem_range.mpr ?_,hw⟩
  have hh := Finset.mem_range.mp hr
  omega

theorem orientedReferenceMarkedStratumIndex_card_le (q n δ : ℕ) {flip : Fin (2*q) → Bool} (A : Type*) [Fintype A]
    (hq : 0 < q) (hqδ : q ≤ δ) :
    Fintype.card (OrientedReferenceMarkedStratumIndex q n δ (flip := flip) A) ≤
      Fintype.card A*(δ+1)*(2*δ+1)*(8*δ+1)*referenceMarkedWordBound q n δ := by
  classical
  let B := referenceMarkedWordBound q n δ
  have hword (r : {r : Fin (δ+1) // q ≤ r.val}) :
      Fintype.card {w // w ∈ orientedReferenceMarkedFRWords q n r.val.val (flip := flip)} ≤ B := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_card (orientedReferenceMarkedFRWords_mono (by omega))).trans
      (orientedReferenceMarkedFRWords_card_le q n δ (flip := flip) hq hqδ)
  have harity (r : {r : Fin (δ+1) // q ≤ r.val}) :
      Fintype.card {mr : Fin (2*r.val.val+1) × Fin (8*r.val.val+1) //
        2*mr.1.val+mr.2.val ≤ 4*q+8*(r.val.val-q)} ≤ (2*δ+1)*(8*δ+1) := by
    apply (Fintype.card_subtype_le _).trans
    simp only [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hlocal (r : {r : Fin (δ+1) // q ≤ r.val}) :
      Fintype.card ({mr : Fin (2*r.val.val+1) × Fin (8*r.val.val+1) //
        2*mr.1.val+mr.2.val ≤ 4*q+8*(r.val.val-q)} ×
          {w // w ∈ orientedReferenceMarkedFRWords q n r.val.val (flip := flip)}) ≤ (2*δ+1)*(8*δ+1)*B := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul (harity r) (hword r)
  have hdef : Fintype.card {r : Fin (δ+1) // q ≤ r.val} ≤ δ+1 := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun r : Fin (δ+1) => q ≤ r.val)
  have hsum : (∑ r : {r : Fin (δ+1) // q ≤ r.val},
      Fintype.card ({mr : Fin (2*r.val.val+1) × Fin (8*r.val.val+1) //
        2*mr.1.val+mr.2.val ≤ 4*q+8*(r.val.val-q)} ×
          {w // w ∈ orientedReferenceMarkedFRWords q n r.val.val (flip := flip)})) ≤
        (δ+1)*((2*δ+1)*(8*δ+1)*B) := by
    calc
      _ ≤ ∑ _r : {r : Fin (δ+1) // q ≤ r.val}, (2*δ+1)*(8*δ+1)*B :=
        Finset.sum_le_sum (fun r _ => hlocal r)
      _ = Fintype.card {r : Fin (δ+1) // q ≤ r.val}*((2*δ+1)*(8*δ+1)*B) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hdef
  change Fintype.card (Σ _a : A, Σ r : {r : Fin (δ+1) // q ≤ r.val},
      {mr : Fin (2*r.val.val+1) × Fin (8*r.val.val+1) //
        2*mr.1.val+mr.2.val ≤ 4*q+8*(r.val.val-q)} ×
          {w // w ∈ orientedReferenceMarkedFRWords q n r.val.val (flip := flip)}) ≤ _
  simp only [Fintype.card_sigma]
  calc
    _ ≤ ∑ _a : A, (δ+1)*((2*δ+1)*(8*δ+1)*B) := Finset.sum_le_sum (fun _ _ => hsum)
    _ = _ := by simp [B]; ring

open Quantitative MinimalMarkedWick ProperRecursion CostConstrainedWords ProperOrbitCoefficientMass

theorem orientedReferenceMarkedSurvivor_mass_le_alphabets_of_code
    {f : DerivationTree →₀ ℝ} {q n d m δ Dv T : ℕ} {flip : Fin (2*q) → Bool}
    (hd : 0 < d) (hq : 0 < q) (hqδ : q ≤ δ)
    (hT : T ≤ Dv)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hcode : ∀ (k cap : ℕ) (Z : Type) [Fintype Z], sharpAllCleanCodeMass f γ k cap Z ≤
      ((k/2+1 : ℕ) : ℝ) * (Nat.card Z : ℝ) * Real.sqrt (cap+1 : ℝ) * (2:ℝ)^cap) {A : Type*} [Fintype A]
    (marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)) :
    (∑ X : OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks, supportedOriginalWickWeight d m X.val) ≤
      (referenceMarkedAlphabetBound (Fintype.card A) q n δ : ℝ)*
        referenceMarkedNumericMass (n+2) q d δ Dv T := by
  classical
  have hpoint (I : OrientedReferenceMarkedStratumIndex q n δ (flip := flip) A) :
      (∑ X : ActualMarkedOriginalExtensionInput f (2*q*(n+2)) d I.deficit (δ-I.deficit)
        I.middle I.reference I.word (marks I.1), supportedOriginalWickWeight d m X.val) ≤
          referenceMarkedNumericMass (n+2) q d δ Dv T := by
    have hi : I.deficit ≤ δ := Nat.le_of_lt_succ I.2.1.val.isLt
    have hm : I.middle ≤ 2*I.deficit := Nat.le_of_lt_succ I.2.2.1.val.1.isLt
    have hr : I.reference ≤ 8*I.deficit := Nat.le_of_lt_succ I.2.2.1.val.2.isLt
    exact actualMarkedOriginalExtension_mass_le_numeric_of_code hd hq I.2.1.property hi
      (by rw [Nat.mul_comm (2*q) (n+2)]) hT hvertex hcost fallback hcal hγ hγ1 (hcode _ _)
      hm hr I.2.2.1.property (marks I.1)
  have hnum : 0 ≤ referenceMarkedNumericMass (n+2) q d δ Dv T := by
    dsimp only [referenceMarkedNumericMass,referenceStratumConstant,referenceMetadataConstant]
    positivity
  calc
    _ ≤ ∑ I : OrientedReferenceMarkedStratumIndex q n δ (flip := flip) A,
        ∑ X : ActualMarkedOriginalExtensionInput f (2*q*(n+2)) d I.deficit (δ-I.deficit)
          I.middle I.reference I.word (marks I.1), supportedOriginalWickWeight d m X.val :=
      orientedReferenceMarkedSurvivor_mass_le_strata hd marks
    _ ≤ ∑ _I : OrientedReferenceMarkedStratumIndex q n δ (flip := flip) A, referenceMarkedNumericMass (n+2) q d δ Dv T :=
      Finset.sum_le_sum (fun I _ => hpoint I)
    _ = (Fintype.card (OrientedReferenceMarkedStratumIndex q n δ (flip := flip) A) : ℝ)*
        referenceMarkedNumericMass (n+2) q d δ Dv T := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      exact_mod_cast orientedReferenceMarkedStratumIndex_card_le q n δ (flip := flip) A hq hqδ) hnum

theorem orientedReferenceMarkedSurvivor_mass_le_explicit_alphabets
    {f : DerivationTree →₀ ℝ} {q n d m δ Dv T : ℕ} {flip : Fin (2*q) → Bool}
    (hd : 0 < d) (hf : Separated f) (hq : 0 < q) (hqδ : q ≤ δ) (_hδ : δ ≤ 2*q)
    (hT : T ≤ Dv)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hV : leadingVariance γ f = 1) {A : Type*} [Fintype A]
    (marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)) :
    (∑ X : OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks, supportedOriginalWickWeight d m X.val) ≤
      (referenceMarkedAlphabetBound (Fintype.card A) q n δ : ℝ)*
        referenceMarkedNumericMass (n+2) q d δ Dv T :=
  orientedReferenceMarkedSurvivor_mass_le_alphabets_of_code hd hq hqδ hT hvertex hcost fallback
    hcal hγ hγ1 (fun k cap Z _ => sharpAllCleanCodeMass_le_variance_one f hf (by linarith) hV k cap Z)
    marks

/-- Specializing the marks to the universal literal local-address family
removes the final abstract alphabet size from the actual weighted bound. -/
theorem orientedReferenceLiteralMarkedSurvivor_mass_le_explicit_alphabets
    {f : DerivationTree →₀ ℝ} {q n d m δ Dv T B : ℕ} {flip : Fin (2*q) → Bool}
    (hd : 0 < d) (hf : Separated f) (hq : 0 < q) (hqδ : q ≤ δ) (hδ : δ ≤ 2*q)
    (hT : T ≤ Dv)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hV : leadingVariance γ f = 1)
    (marks : (Fin (2*q) → LiteralIntervalMarkCode B Dv) →
      ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
        WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)) :
    (∑ X : OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks, supportedOriginalWickWeight d m X.val) ≤
      (referenceMarkedAlphabetBound ((2*B*Dv^2)^(2*q)) q n δ : ℝ)*
        referenceMarkedNumericMass (n+2) q d δ Dv T := by
  have hh := orientedReferenceMarkedSurvivor_mass_le_explicit_alphabets (flip := flip) hd hf hq hqδ hδ hT
    hvertex hcost fallback hcal hγ hγ1 hV marks
  have hc : Fintype.card (Fin (2*q) → LiteralIntervalMarkCode B Dv) = (2*B*Dv^2)^(2*q) := by
    rw [←Nat.card_eq_fintype_card]
    exact literalIntervalMarkFamilies_card (2*q) B Dv
  simpa only [hc] using hh

open Quantitative MinimalMarkedWick ProperRecursion

theorem orientedReferenceLiteralMarkedSurvivor_mass_le_polynomial
    {f : DerivationTree →₀ ℝ} {q n d m δ Dv T B : ℕ} {flip : Fin (2*q) → Bool}
    (hd : 0 < d) (hf : Separated f) (hq : 0 < q) (hqδ : q ≤ δ) (hδ : δ ≤ 2*q)
    (hT : T ≤ Dv) (hB : B ≤ n+2)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hV : leadingVariance γ f = 1)
    (marks : (Fin (2*q) → LiteralIntervalMarkCode B Dv) →
      ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
        WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)) :
    (∑ X : OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks, supportedOriginalWickWeight d m X.val) ≤
      (d : ℝ)*referenceMarkedMassConstant^δ*((Dv : ℝ)+1)^(100*δ)*
        ((n+2 : ℕ) + 1 : ℝ)^(100*δ)*((q : ℝ)+1)^(4*q+20*(δ-q)+20)*
          (2 : ℝ)^(28*T*δ)/(d : ℝ)^δ := by
  have hactual := orientedReferenceLiteralMarkedSurvivor_mass_le_explicit_alphabets (flip := flip) hd hf hq hqδ hδ hT
    hvertex hcost fallback hcal hγ hγ1 hV marks
  have houter := reference_marked_outer_numeric_bound q n δ B Dv hq hqδ hδ hB
  have hnum : 0 ≤ referenceMarkedNumericMass (n+2) q d δ Dv T := by
    dsimp only [referenceMarkedNumericMass,referenceStratumConstant,referenceMetadataConstant]
    positivity
  have hD : ((Dv : ℝ)+1)^(55*δ) ≤ ((Dv : ℝ)+1)^(100*δ) :=
    pow_le_pow_right₀ (by have := Nat.cast_nonneg (α := ℝ) Dv; linarith) (by omega)
  have hj : ((n : ℝ)+3)^(23*δ) ≤ ((n : ℝ)+3)^(100*δ) :=
    pow_le_pow_right₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by omega)
  have hqpow : ((q : ℝ)+1)^(4*q+10*(δ-q)+6) ≤ ((q : ℝ)+1)^(4*q+20*(δ-q)+20) :=
    pow_le_pow_right₀ (by have := Nat.cast_nonneg (α := ℝ) q; linarith) (by omega)
  have hlocal := mul_le_mul (mul_le_mul hD hj (by positivity) (by positivity)) hqpow (by positivity) (by positivity)
  calc
    _ ≤ (referenceMarkedAlphabetBound ((2*B*Dv^2)^(2*q)) q n δ : ℝ)*
        referenceMarkedNumericMass (n+2) q d δ Dv T := hactual
    _ ≤ (((2 : ℝ)^17)^δ*((Dv : ℝ)+1)^(4*δ)*((n : ℝ)+3)^(10*δ)*
        ((q : ℝ)+1)^(2*(δ-q)+4))*referenceMarkedNumericMass (n+2) q d δ Dv T :=
      mul_le_mul_of_nonneg_right houter hnum
    _ = ((d : ℝ)*referenceMarkedMassConstant^δ*(2 : ℝ)^(28*T*δ)/(d : ℝ)^δ)*
        (((Dv : ℝ)+1)^(55*δ)*((n : ℝ)+3)^(23*δ)*((q : ℝ)+1)^(4*q+10*(δ-q)+6)) := by
      dsimp only [referenceMarkedNumericMass,referenceMarkedMassConstant]
      push_cast
      rw [show 55*δ=4*δ+51*δ by omega,show 23*δ=10*δ+13*δ by omega,
        show 10*(δ-q)=2*(δ-q)+8*(δ-q) by omega]
      simp only [mul_pow,pow_add,div_eq_mul_inv]
      ring
    _ ≤ ((d : ℝ)*referenceMarkedMassConstant^δ*(2 : ℝ)^(28*T*δ)/(d : ℝ)^δ)*
        (((Dv : ℝ)+1)^(100*δ)*((n : ℝ)+3)^(100*δ)*((q : ℝ)+1)^(4*q+20*(δ-q)+20)) :=
      mul_le_mul_of_nonneg_left hlocal (by
        dsimp only [referenceMarkedMassConstant,referenceStratumConstant,referenceMetadataConstant]
        positivity)
    _ = _ := by push_cast; ring

/-- All constants are universal. The only hypotheses on the actual input
are coefficient normalization, local bounds, and the literal mark support
already encoded by OrientedReferenceMarkedSurvivorInput. -/
theorem exists_orientedReferenceLiteralMarkedSurvivor_low_excess_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : DerivationTree →₀ ℝ) (q n d m δ Dv T B : ℕ) (flip : Fin (2*q) → Bool),
      0 < d → Separated f → 0 < q → q ≤ δ → 3*T ≤ Dv →
      1000*δ ≤ 1001*q → B ≤ n+2 →
      (((q : ℝ)+1)^20)/(d : ℝ) ≤ 1/2 →
      (∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv) →
      (∀ t ∈ f.support, t.cost ≤ T) → ∀ (_fallback : DerivationTree) (γ : ℝ),
      (m : ℝ)/(d : ℝ)^2 = γ/2 → 1/4 ≤ γ → γ ≤ 3/4 → leadingVariance γ f=1 →
      ∀ marks : (Fin (2*q) → LiteralIntervalMarkCode B Dv) →
        ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
          WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n),
      (∑ X : OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks, supportedOriginalWickWeight d m X.val) ≤
        (d : ℝ)*C^(2*q)*(2 : ℝ)^((n+2)*(2*q))*(3 : ℝ)^(6*Dv*q)*
          (q : ℝ)^(4*q)/(d : ℝ)^q*(1/2 : ℝ)^(δ-q) := by
  obtain ⟨C,hC,habs⟩ := exists_low_excess_marked_absorption 100 20 20 referenceMarkedMassConstant
    referenceMarkedMassConstant_one_le
  refine ⟨C,hC,?_⟩
  intro f q n d m δ Dv T B flip hd hf hq hqδ hT hδ hB hratio hvertex hcost fallback γ hcal hγ hγ1 hV marks
  exact (orientedReferenceLiteralMarkedSurvivor_mass_le_polynomial (flip := flip) hd hf hq hqδ (by omega) (by omega)
    hB hvertex hcost fallback hcal hγ hγ1 hV marks).trans
    (habs T Dv (n+2) q δ d hq hqδ hd hT hδ hratio)


/-- The actual low-deficit mass, including all deficit strata, has only
the universal geometric factor two. -/
theorem exists_orientedReferenceLiteralMarkedSurvivor_low_excess_sum_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : DerivationTree →₀ ℝ) (q n d m Dv T B : ℕ)
      (flip : Fin (2*q) → Bool) (F : Finset ℕ),
      0 < d → Separated f → 0 < q → 3*T ≤ Dv → B ≤ n+2 →
      (∀ δ ∈ F, q ≤ δ ∧ 1000*δ ≤ 1001*q) →
      (((q : ℝ)+1)^20)/(d : ℝ) ≤ 1/2 →
      (∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv) →
      (∀ t ∈ f.support, t.cost ≤ T) → ∀ (_fallback : DerivationTree) (γ : ℝ),
      (m : ℝ)/(d : ℝ)^2 = γ/2 → 1/4 ≤ γ → γ ≤ 3/4 → leadingVariance γ f=1 →
      ∀ marks : (Fin (2*q) → LiteralIntervalMarkCode B Dv) →
        ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
          WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n),
      (∑ δ ∈ F, ∑ X : OrientedReferenceMarkedSurvivorInput f q n d δ (flip := flip) marks,
        supportedOriginalWickWeight d m X.val) ≤
        2*((d : ℝ)*C^(2*q)*(2 : ℝ)^((n+2)*(2*q))*(3 : ℝ)^(6*Dv*q)*
          (q : ℝ)^(4*q)/(d : ℝ)^q) := by
  obtain ⟨C,hC,hbound⟩ := exists_orientedReferenceLiteralMarkedSurvivor_low_excess_bound
  refine ⟨C,hC,?_⟩
  intro f q n d m Dv T B flip F hd hf hq hT hB hF hratio hvertex hcost fallback γ hcal hγ hγ1 hV marks
  apply finite_low_excess_mass_le (by positivity) q F (fun δ hδ => (hF δ hδ).1)
  intro δ hδ
  exact hbound f q n d m δ Dv T B flip hd hf hq (hF δ hδ).1 hT (hF δ hδ).2 hB
    hratio hvertex hcost fallback γ hcal hγ hγ1 hV marks

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
