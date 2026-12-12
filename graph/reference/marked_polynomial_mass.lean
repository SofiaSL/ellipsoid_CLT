import graph.reference.marked_strata_count
import graph.sharp.variance_one_deficit_tail
import graph.reference.counted
import graph.reference.global_weighted_mass
import graph.walk_bridge_single_excursion
import graph.low

/-!
# Marked polynomial mass

This module collects the following parts, each in its own section:

- `original_variance_mass`: Explicit variance-one original marked extension bound
- `actual_stratum_numeric_mass`: Uniform numeric bound for the actual original marked stratum
- `marked_survivor_mass`: Actual marked collision mass, summed over every finite stratum
- `marked_outer_numeric`: Polynomial domination of the fully counted mark/S/tag/arity family
- `marked_polynomial_mass`: The fully aggregated actual marked mass has the sharp q degree
-/

/-! ## `original_variance_mass` -/

section

/-! # Explicit variance-one original marked extension bound

All remaining factors are literal finite alphabets and the exact discounted
ordinary-word covariance sum. The only power of global trace arity in the
joint packet has degree 2M+R; quotient extensions add degree three per extra
weighted identification and carry matching dimension depletion.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open NonnegativeMoments
open Quantitative MinimalMarkedWick ProperRecursion CostConstrainedWords ProperOrbitCoefficientMass

noncomputable def referenceGlobalMetadataBound (k Dv δ M R : ℕ) : ℕ :=
  (2*Dv+2)^(6*δ)*10590^M*(k*Dv)^(2*M)*(2*k*Dv^2)^R*2^(450*δ)*3^(56*δ)

theorem actualMarkedOriginalExtension_mass_le_variance_one
    {f : DerivationTree →₀ ℝ} {k d m δ0 e Dv T M R : ℕ} {word : Fin k → Bool × Bool}
    (hd : 0 < d) (hf : Separated f)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hV : leadingVariance γ f = 1)
    (hMN : M ≤ k*Dv) (hS : (referenceMiddleBlocks word).card ≤ 2*δ0)
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy) :
    (∑ X : ActualMarkedOriginalExtensionInput f k d δ0 e M R word marks,
      supportedOriginalWickWeight d m X.val) ≤
      (((max 2 (k*Dv) : ℕ) : ℝ)^(3*e)*((8 : ℝ)/(d : ℝ))^e) *
        (((d : ℝ)*(8 : ℝ)^δ0/(d : ℝ)^δ0) *
          (((k/2+1 : ℕ) : ℝ)*(referenceGlobalMetadataBound k Dv δ0 M R : ℝ)*
            Real.sqrt (actualSharpCostCap k T δ0+1 : ℝ)*(2 : ℝ)^(actualSharpCostCap k T δ0))) := by
  classical
  let A := ActualReferenceGlobalMetadata k Dv δ0 M R word × (Fin (56*δ0) → Fin 3)
  let : Fintype A := inferInstance
  have hmass := actualMarkedOriginalExtension_mass_le_sharpCodeMass (δ0 := δ0) (e := e)
    (M := M) (R := R) (word := word) hd hvertex hcost fallback hcal hγ hγ1 marks
  have hcode := sharpAllCleanCodeMass_le_variance_one f hf (by linarith : 0 ≤ γ) hV
    k (actualSharpCostCap k T δ0) A
  have hmeta : (Nat.card A : ℝ) ≤ (referenceGlobalMetadataBound k Dv δ0 M R : ℝ) := by
    exact_mod_cast actualReferenceGlobalMetadata_with_secondary_card_le k Dv δ0 M R word hMN hS
  have hcodeBound : sharpAllCleanCodeMass f γ k (actualSharpCostCap k T δ0) A ≤
      ((k/2+1 : ℕ) : ℝ)*(referenceGlobalMetadataBound k Dv δ0 M R : ℝ)*
        Real.sqrt (actualSharpCostCap k T δ0+1 : ℝ)*(2 : ℝ)^(actualSharpCostCap k T δ0) := by
    apply hcode.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmeta (Nat.cast_nonneg _))
        (Real.sqrt_nonneg _)) (by positivity)
  exact hmass.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hcodeBound (by positivity)) (by positivity))

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `actual_stratum_numeric_mass` -/

section

/-! # Uniform numeric bound for the actual original marked stratum

The finite writer, actual quotient extensions, and exact covariance mass
supply the whole left side. All arity, local tree, metadata, and dimension
factors are combined here; no stratum mass estimate is an input.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open NonnegativeMoments
open Quantitative MinimalMarkedWick ProperRecursion CostConstrainedWords ProperOrbitCoefficientMass

noncomputable def referenceStratumConstant : ℝ := 8*114*(2 : ℝ)^12*referenceMetadataConstant

/-- Dimension and metadata factors with an independent cutoff for the ordinary word. -/
theorem reference_stratum_unpaired_numeric {j k q d δ0 δ Dv T M R cap U : ℕ}
    (hd : 0 < d) (hq : 0 < q) (hq0 : q ≤ δ0) (h0δ : δ0 ≤ δ)
    (hk : k ≤ j*(2*q)) (hT : T ≤ Dv) (hcap : cap ≤ 28*T*δ) (hU : cap ≤ U)
    (hM : M ≤ 2*δ0) (hR : R ≤ 8*δ0) (hdegree : 2*M+R ≤ 4*q+8*(δ0-q)) :
    (((max 2 (k*Dv) : ℕ) : ℝ)^(3*(δ-δ0))*((8 : ℝ)/(d : ℝ))^(δ-δ0))*
      (((d : ℝ)*(8 : ℝ)^δ0/(d : ℝ)^δ0)*
        (((k/2+1 : ℕ) : ℝ)*(referenceGlobalMetadataBound k Dv δ0 M R : ℝ)*
          Real.sqrt (cap+1 : ℝ)*(2 : ℝ)^cap)) ≤
      (d : ℝ)*referenceStratumConstant^δ*((Dv : ℝ)+1)^(51*δ)*((j : ℝ)+1)^(13*δ)*
        ((q : ℝ)+1)^(4*q+8*(δ-q)+2)*(2 : ℝ)^U/(d : ℝ)^δ := by
  let e := δ-δ0
  have hqδ : q ≤ δ := hq0.trans h0δ
  have hmeta : (referenceGlobalMetadataBound k Dv δ0 M R : ℝ)*
        ((max 2 (k*Dv) : ℕ) : ℝ)^(3*e) ≤
      referenceMetadataConstant^δ*((Dv : ℝ)+1)^(50*δ)*((k : ℝ)+1)^(4*q+8*(δ-q)) := by
    simpa only [referenceGlobalMetadataBound,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_max,e] using
      reference_metadata_extension_numeric_bound k Dv q δ0 δ M R hq0 h0δ hM hR hdegree
  have hflat := reference_flattened_address_numeric_bound j k q δ 8 hqδ hk
  have hmetaFlat : (referenceGlobalMetadataBound k Dv δ0 M R : ℝ)*
        ((max 2 (k*Dv) : ℕ) : ℝ)^(3*e) ≤
      (referenceMetadataConstant*(2 : ℝ)^12)^δ*((Dv : ℝ)+1)^(50*δ)*
        ((j : ℝ)+1)^(12*δ)*((q : ℝ)+1)^(4*q+8*(δ-q)) := by
    calc
      _ ≤ referenceMetadataConstant^δ*((Dv : ℝ)+1)^(50*δ)*((k : ℝ)+1)^(4*q+8*(δ-q)) := hmeta
      _ ≤ referenceMetadataConstant^δ*((Dv : ℝ)+1)^(50*δ)*
          ((2 : ℝ)^(12*δ)*((j : ℝ)+1)^(12*δ)*((q : ℝ)+1)^(4*q+8*(δ-q))) :=
        mul_le_mul_of_nonneg_left hflat (by dsimp only [referenceMetadataConstant]; positivity)
      _ = _ := by simp only [mul_pow,pow_mul]; ring
  have hsqrt := reference_arity_sqrt_cost_all j k q δ T Dv cap hq hqδ hk hT hcap
  have hp : (2 : ℝ)^cap ≤ (2 : ℝ)^U := pow_le_pow_right₀ (by norm_num) hU
  have hdimension := reference_extension_dimension_scalar d δ0 e hd
  have hsum : δ0+e=δ := by dsimp only [e]; omega
  rw [hsum] at hdimension
  have hmetaSqrt := mul_le_mul hmetaFlat hsqrt (by positivity)
    (by dsimp only [referenceMetadataConstant]; positivity)
  have hfull := mul_le_mul hmetaSqrt hp (by positivity)
    (by dsimp only [referenceMetadataConstant]; positivity)
  calc
    _ = ((d : ℝ)*(8 : ℝ)^δ/(d : ℝ)^δ)*
        (((referenceGlobalMetadataBound k Dv δ0 M R : ℝ)*
          ((max 2 (k*Dv) : ℕ) : ℝ)^(3*e))*
            (((k/2+1 : ℕ) : ℝ)*Real.sqrt (cap+1 : ℝ))*(2 : ℝ)^cap) := by
      rw [←hdimension]
      ring
    _ ≤ ((d : ℝ)*(8 : ℝ)^δ/(d : ℝ)^δ)*
        ((((referenceMetadataConstant*(2 : ℝ)^12)^δ*((Dv : ℝ)+1)^(50*δ)*
          ((j : ℝ)+1)^(12*δ)*((q : ℝ)+1)^(4*q+8*(δ-q)))*
            ((114 : ℝ)^δ*((Dv : ℝ)+1)^δ*((j : ℝ)+1)^δ*((q : ℝ)+1)^2))*
              (2 : ℝ)^U) := mul_le_mul_of_nonneg_left hfull (by positivity)
    _ = _ := by
      dsimp only [referenceStratumConstant]
      rw [show 51*δ=50*δ+δ by omega,show 13*δ=12*δ+δ by omega]
      simp only [mul_pow,pow_add,div_eq_mul_inv]
      ring

/-- The finite code bound is the only coefficient input needed for summing a marked stratum. -/
theorem actualMarkedOriginalExtension_mass_le_numeric_of_code
    {f : DerivationTree →₀ ℝ} {j k q d m δ0 δ Dv T M R : ℕ} {word : Fin k → Bool × Bool}
    (hd : 0 < d) (hq : 0 < q) (hq0 : q ≤ δ0)
    (h0δ : δ0 ≤ δ) (hk : k ≤ j*(2*q)) (hT : T ≤ Dv)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hcode : ∀ (A : Type) [Fintype A], sharpAllCleanCodeMass f γ k (actualSharpCostCap k T δ0) A ≤
      ((k/2+1 : ℕ) : ℝ) * (Nat.card A : ℝ) * Real.sqrt (actualSharpCostCap k T δ0+1 : ℝ) *
        (2 : ℝ)^(actualSharpCostCap k T δ0))
    (hM : M ≤ 2*δ0) (hR : R ≤ 8*δ0) (hdegree : 2*M+R ≤ 4*q+8*(δ0-q))
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy) :
    (∑ X : ActualMarkedOriginalExtensionInput f k d δ0 (δ-δ0) M R word marks,
      supportedOriginalWickWeight d m X.val) ≤
      (d : ℝ)*referenceStratumConstant^δ*((Dv : ℝ)+1)^(51*δ)*((j : ℝ)+1)^(13*δ)*
        ((q : ℝ)+1)^(4*q+8*(δ-q)+2)*(2 : ℝ)^(28*T*δ)/(d : ℝ)^δ := by
  classical
  by_cases hne : Nonempty (ActualMarkedOriginalExtensionInput f k d δ0 (δ-δ0) M R word marks)
  swap
  · have hz : (∑ X : ActualMarkedOriginalExtensionInput f k d δ0 (δ-δ0) M R word marks,
        supportedOriginalWickWeight d m X.val)=0 := Finset.sum_eq_zero (fun X _ => False.elim (hne ⟨X⟩))
    rw [hz]
    dsimp only [referenceStratumConstant,referenceMetadataConstant]
    positivity
  let X := Classical.choice hne
  let Y := (encodeActualMarkedOriginalExtension hd X).1
  have hMN : M ≤ k*Dv := by
    rw [←Y.property.middleCard]
    exact Y.val.middle_count_le_pool hvertex
  have hS : (referenceMiddleBlocks word).card ≤ 2*δ0 := Y.val.middle_block_count_le
  let A := ActualReferenceGlobalMetadata k Dv δ0 M R word × (Fin (56*δ0) → Fin 3)
  have hraw := actualMarkedOriginalExtension_mass_le_sharpCodeMass (δ0 := δ0) (e := δ-δ0)
    (M := M) (R := R) (word := word) hd hvertex hcost fallback hcal hγ hγ1 marks
  have hmetaCard : (Nat.card A : ℝ) ≤ referenceGlobalMetadataBound k Dv δ0 M R := by
    exact_mod_cast actualReferenceGlobalMetadata_with_secondary_card_le k Dv δ0 M R word hMN hS
  have halphabet := (hcode A).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmetaCard (Nat.cast_nonneg _))
      (Real.sqrt_nonneg _)) (by positivity))
  have hactual := hraw.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left halphabet (by positivity)) (by positivity))
  have hcap : actualSharpCostCap k T δ0 ≤ 28*T*δ :=
    (Nat.min_le_left _ _).trans (Nat.mul_le_mul_left _ h0δ)
  exact hactual.trans (reference_stratum_unpaired_numeric hd hq hq0 h0δ hk hT hcap hcap hM hR hdegree)

theorem actualMarkedOriginalExtension_mass_le_numeric
    {f : DerivationTree →₀ ℝ} {j k q d m δ0 δ Dv T M R : ℕ} {word : Fin k → Bool × Bool}
    (hd : 0 < d) (hf : Separated f) (hq : 0 < q) (hq0 : q ≤ δ0)
    (h0δ : δ0 ≤ δ) (_hδ : δ ≤ 2*q) (hk : k ≤ j*(2*q)) (hT : T ≤ Dv)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hV : leadingVariance γ f = 1)
    (hM : M ≤ 2*δ0) (hR : R ≤ 8*δ0) (hdegree : 2*M+R ≤ 4*q+8*(δ0-q))
    {C : Type*} {copy : Fin k → C}
    (marks : ∀ ts : Fin k → DerivationTree, WithinCopyCollisionMarks (Shapes ts) copy) :
    (∑ X : ActualMarkedOriginalExtensionInput f k d δ0 (δ-δ0) M R word marks,
      supportedOriginalWickWeight d m X.val) ≤
      (d : ℝ)*referenceStratumConstant^δ*((Dv : ℝ)+1)^(51*δ)*((j : ℝ)+1)^(13*δ)*
        ((q : ℝ)+1)^(4*q+8*(δ-q)+2)*(2 : ℝ)^(28*T*δ)/(d : ℝ)^δ :=
  actualMarkedOriginalExtension_mass_le_numeric_of_code hd hq hq0 h0δ hk hT hvertex hcost fallback
    hcal hγ hγ1 (fun A _ => sharpAllCleanCodeMass_le_variance_one f hf (by linarith) hV k _ A)
    hM hR hdegree marks

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `marked_survivor_mass` -/

section

/-! # Actual marked collision mass, summed over every finite stratum

Local marks, copy-hitting S supports, segmented tag words, actual minimal
deficit, and packet arities are summed here. The remaining expression has
only explicit polynomial factors, and the full original dimension loss.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open NonnegativeMoments
open Quantitative MinimalMarkedWick ProperRecursion CostConstrainedWords ProperOrbitCoefficientMass

noncomputable def referenceMarkedAlphabetBound (a q n δ : ℕ) : ℕ :=
  a*(δ+1)*(2*δ+1)*(8*δ+1)*referenceMarkedWordBound q n δ

noncomputable def referenceMarkedNumericMass (j q d δ Dv T : ℕ) : ℝ :=
  (d : ℝ)*referenceStratumConstant^δ*((Dv : ℝ)+1)^(51*δ)*((j : ℝ)+1)^(13*δ)*
    ((q : ℝ)+1)^(4*q+8*(δ-q)+2)*(2 : ℝ)^(28*T*δ)/(d : ℝ)^δ

theorem referenceMarkedSurvivor_mass_le_explicit_alphabets
    {f : DerivationTree →₀ ℝ} {q n d m δ Dv T : ℕ}
    (hd : 0 < d) (hf : Separated f) (hq : 0 < q) (hqδ : q ≤ δ) (hδ : δ ≤ 2*q)
    (hT : T ≤ Dv)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hV : leadingVariance γ f = 1) {A : Type*} [Fintype A]
    (marks : A → ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
      WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)) :
    (∑ X : ReferenceMarkedSurvivorInput f q n d δ marks, supportedOriginalWickWeight d m X.val) ≤
      (referenceMarkedAlphabetBound (Fintype.card A) q n δ : ℝ)*
        referenceMarkedNumericMass (n+2) q d δ Dv T := by
  classical
  have hpoint (I : ReferenceMarkedStratumIndex q n δ A) :
      (∑ X : ActualMarkedOriginalExtensionInput f (2*q*(n+2)) d I.deficit (δ-I.deficit)
        I.middle I.reference I.word (marks I.1), supportedOriginalWickWeight d m X.val) ≤
          referenceMarkedNumericMass (n+2) q d δ Dv T := by
    have hi : I.deficit ≤ δ := Nat.le_of_lt_succ I.2.1.val.isLt
    have hm : I.middle ≤ 2*I.deficit := Nat.le_of_lt_succ I.2.2.1.val.1.isLt
    have hr : I.reference ≤ 8*I.deficit := Nat.le_of_lt_succ I.2.2.1.val.2.isLt
    exact actualMarkedOriginalExtension_mass_le_numeric hd hf hq I.2.1.property hi hδ
      (by rw [Nat.mul_comm (2*q) (n+2)]) hT hvertex hcost fallback hcal hγ hγ1 hV
      hm hr I.2.2.1.property (marks I.1)
  have hnum : 0 ≤ referenceMarkedNumericMass (n+2) q d δ Dv T := by
    dsimp only [referenceMarkedNumericMass,referenceStratumConstant,referenceMetadataConstant]
    positivity
  calc
    _ ≤ ∑ I : ReferenceMarkedStratumIndex q n δ A,
        ∑ X : ActualMarkedOriginalExtensionInput f (2*q*(n+2)) d I.deficit (δ-I.deficit)
          I.middle I.reference I.word (marks I.1), supportedOriginalWickWeight d m X.val :=
      referenceMarkedSurvivor_mass_le_strata hd marks
    _ ≤ ∑ _I : ReferenceMarkedStratumIndex q n δ A, referenceMarkedNumericMass (n+2) q d δ Dv T :=
      Finset.sum_le_sum (fun I _ => hpoint I)
    _ = (Fintype.card (ReferenceMarkedStratumIndex q n δ A) : ℝ)*
        referenceMarkedNumericMass (n+2) q d δ Dv T := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      exact_mod_cast referenceMarkedStratumIndex_card_le q n δ A hq hqδ) hnum

/-- Specializing the marks to the universal literal local-address family
removes the final abstract alphabet size from the actual weighted bound. -/
theorem referenceLiteralMarkedSurvivor_mass_le_explicit_alphabets
    {f : DerivationTree →₀ ℝ} {q n d m δ Dv T B : ℕ}
    (hd : 0 < d) (hf : Separated f) (hq : 0 < q) (hqδ : q ≤ δ) (hδ : δ ≤ 2*q)
    (hT : T ≤ Dv)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hV : leadingVariance γ f = 1)
    (marks : (Fin (2*q) → LiteralIntervalMarkCode B Dv) →
      ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
        WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)) :
    (∑ X : ReferenceMarkedSurvivorInput f q n d δ marks, supportedOriginalWickWeight d m X.val) ≤
      (referenceMarkedAlphabetBound ((2*B*Dv^2)^(2*q)) q n δ : ℝ)*
        referenceMarkedNumericMass (n+2) q d δ Dv T := by
  have hh := referenceMarkedSurvivor_mass_le_explicit_alphabets hd hf hq hqδ hδ hT
    hvertex hcost fallback hcal hγ hγ1 hV marks
  have hc : Fintype.card (Fin (2*q) → LiteralIntervalMarkCode B Dv) = (2*B*Dv^2)^(2*q) := by
    rw [←Nat.card_eq_fintype_card]
    exact literalIntervalMarkFamilies_card (2*q) B Dv
  simpa only [hc] using hh

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `marked_outer_numeric` -/

section

/-! # Polynomial domination of the fully counted mark/S/tag/arity family -/

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- Two global addresses are used only for S support beyond the required
one S per copy. The literal marks themselves have only local addresses. -/
theorem reference_marked_outer_all (q n δ B D : ℕ)
    (hq : 0 < q) (hqδ : q ≤ δ) (hB : B ≤ n+2) :
    (referenceMarkedAlphabetBound ((2*B*D^2)^(2*q)) q n δ : ℝ) ≤
      ((2 : ℝ)^17)^δ*((D : ℝ)+1)^(4*δ)*((n : ℝ)+3)^(10*δ)*
        ((q : ℝ)+1)^(2*(δ-q)+4) := by
  let J : ℝ := (n : ℝ)+3
  let U : ℝ := (D : ℝ)+1
  let Q : ℝ := (q : ℝ)+1
  let e := δ-q
  have hδ1 : 1 ≤ δ := by omega
  have heδ : e ≤ δ := Nat.sub_le _ _
  have hJ : 1 ≤ J := by dsimp only [J]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hU : 1 ≤ U := by dsimp only [U]; have := Nat.cast_nonneg (α := ℝ) D; linarith
  have hQ : 1 ≤ Q := by dsimp only [Q]; have := Nat.cast_nonneg (α := ℝ) q; linarith
  have hnJ : (n : ℝ)+2 ≤ J := by dsimp only [J]; linarith
  have hBU : (B : ℝ) ≤ J := by
    have hb : (B : ℝ) ≤ (n : ℝ)+2 := by exact_mod_cast hB
    exact hb.trans hnJ
  have hDU : (D : ℝ) ≤ U := by dsimp only [U]; linarith
  have hqQ : (q : ℝ) ≤ Q := by dsimp only [Q]; linarith
  have hmarkBase : 2*(B : ℝ)*(D : ℝ)^2 ≤ 2*J*U^2 := by gcongr
  have hmark : (2*(B : ℝ)*(D : ℝ)^2)^(2*q) ≤
      (2 : ℝ)^(2*δ)*J^(2*δ)*U^(4*δ) := by
    have hp2 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.mul_le_mul_left 2 hqδ)
    have hpJ := pow_le_pow_right₀ hJ (Nat.mul_le_mul_left 2 hqδ)
    have hpU := pow_le_pow_right₀ hU (Nat.mul_le_mul_left 4 hqδ)
    calc
      _ ≤ (2*J*U^2)^(2*q) := pow_le_pow_left₀ (by positivity) hmarkBase _
      _ = (2 : ℝ)^(2*q)*J^(2*q)*U^(4*q) := by simp only [mul_pow,pow_mul]; congr 1; ring
      _ ≤ _ := mul_le_mul (mul_le_mul hp2 hpJ (by positivity) (by positivity)) hpU (by positivity) (by positivity)
  have bern (a : ℝ) (ha : 0 ≤ a) : a*δ+1 ≤ (1+a)^δ := by
    simpa only [add_comm, mul_comm] using one_add_mul_le_pow (a := a) (by linarith) δ
  have h1d : ((δ+1 : ℕ) : ℝ) ≤ 2^δ := by simpa [show (1:ℝ)+1=2 by norm_num] using bern 1 (by norm_num)
  have h2d : ((2*δ+1 : ℕ) : ℝ) ≤ 3^δ := by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, show (1:ℝ)+2=3 by norm_num] using bern 2 (by norm_num)
  have h8d : ((8*δ+1 : ℕ) : ℝ) ≤ 9^δ := by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, show (1:ℝ)+8=9 by norm_num] using bern 8 (by norm_num)
  have h2e : ((2*e+1 : ℕ) : ℝ) ≤ 3^δ :=
    (Nat.cast_le.mpr (by omega : 2*e+1 ≤ 2*δ+1)).trans h2d
  have hprod := mul_le_mul (mul_le_mul (mul_le_mul h1d h2d (by positivity) (by positivity))
    h8d (by positivity) (by positivity)) h2e (by positivity) (by positivity)
  have hpref : (((δ+1)*(2*δ+1)*(8*δ+1)*(2*e+1) : ℕ) : ℝ) ≤ (512 : ℝ)^δ*Q^4 := by
    push_cast at hprod ⊢
    apply hprod.trans
    rw [←mul_pow, ←mul_pow, ←mul_pow]
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ)*3*9*3 ≤ 512) δ).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hQ))
  have hJfirst : ((n : ℝ)+2)^(2*q) ≤ J^(2*δ) :=
    (pow_le_pow_left₀ (by positivity) hnJ _).trans
      (pow_le_pow_right₀ hJ (Nat.mul_le_mul_left 2 hqδ))
  have hpoolBase : 2*(q : ℝ)*((n : ℝ)+2) ≤ 2*Q*J := by gcongr
  have hpool : (2*(q : ℝ)*((n : ℝ)+2))^(2*e) ≤
      (2 : ℝ)^(2*δ)*Q^(2*e)*J^(2*δ) := by
    have hp2 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.mul_le_mul_left 2 heδ)
    have hpJ := pow_le_pow_right₀ hJ (Nat.mul_le_mul_left 2 heδ)
    calc
      _ ≤ (2*Q*J)^(2*e) := pow_le_pow_left₀ (by positivity) hpoolBase _
      _ = (2 : ℝ)^(2*e)*Q^(2*e)*J^(2*e) := by rw [mul_pow,mul_pow]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hp2 (by positivity)) hpJ (by positivity) (by positivity)
  have hfour : (4 : ℝ)^(2*q) ≤ (2 : ℝ)^(4*δ) := by
    calc
      _ ≤ (4 : ℝ)^(2*δ) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 hqδ)
      _ = _ := by norm_num only [show (4 : ℝ) = 2^2 by norm_num,pow_mul]
  have hJlast : ((n : ℝ)+2)^(2*δ+2*q) ≤ J^(4*δ) :=
    (pow_le_pow_left₀ (by positivity) hnJ _).trans (pow_le_pow_right₀ hJ (by omega))
  have h1 := mul_le_mul hpref hmark (by positivity) (by positivity)
  have h2 := mul_le_mul h1 hJfirst (by positivity) (by positivity)
  have h3 := mul_le_mul h2 hpool (by positivity) (by positivity)
  have h4 := mul_le_mul h3 hfour (by positivity) (by positivity)
  have h5 := mul_le_mul h4 hJlast (by positivity) (by positivity)
  calc
    _ = (((δ+1)*(2*δ+1)*(8*δ+1)*(2*e+1) : ℕ) : ℝ)*
        (2*(B : ℝ)*(D : ℝ)^2)^(2*q)*((n : ℝ)+2)^(2*q)*
        (2*(q : ℝ)*((n : ℝ)+2))^(2*e)*(4 : ℝ)^(2*q)*((n : ℝ)+2)^(2*δ+2*q) := by
      simp only [referenceMarkedAlphabetBound,referenceMarkedWordBound,Nat.cast_mul,Nat.cast_add,
        Nat.cast_pow,Nat.cast_ofNat,e]
      ring
    _ ≤ ((512 : ℝ)^δ*Q^4)*((2 : ℝ)^(2*δ)*J^(2*δ)*U^(4*δ))*J^(2*δ)*
        ((2 : ℝ)^(2*δ)*Q^(2*e)*J^(2*δ))*(2 : ℝ)^(4*δ)*J^(4*δ) := h5
    _ = _ := by
      change _ = ((2 : ℝ)^17)^δ*U^(4*δ)*J^(10*δ)*Q^(2*e+4)
      rw [show (512 : ℝ)=2^9 by norm_num]
      simp only [←pow_mul]
      rw [show 17*δ=9*δ+2*δ+2*δ+4*δ by omega,
        show 10*δ=2*δ+2*δ+2*δ+4*δ by omega]
      simp only [pow_add]
      ring

set_option linter.unusedVariables false in
theorem reference_marked_outer_numeric_bound (q n δ B D : ℕ)
    (hq : 0 < q) (hqδ : q ≤ δ) (hδ : δ ≤ 2*q) (hB : B ≤ n+2) :
    (referenceMarkedAlphabetBound ((2*B*D^2)^(2*q)) q n δ : ℝ) ≤
      ((2 : ℝ)^17)^δ*((D : ℝ)+1)^(4*δ)*((n : ℝ)+3)^(10*δ)*
        ((q : ℝ)+1)^(2*(δ-q)+4) :=
  reference_marked_outer_all q n δ B D hq hqδ hB

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `marked_polynomial_mass` -/

section

/-! # The fully aggregated actual marked mass has the sharp q degree -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open NonnegativeMoments
open Quantitative MinimalMarkedWick ProperRecursion

noncomputable def referenceMarkedMassConstant : ℝ := (2 : ℝ)^17*referenceStratumConstant

theorem referenceMarkedMassConstant_one_le : 1 ≤ referenceMarkedMassConstant := by
  unfold referenceMarkedMassConstant referenceStratumConstant referenceMetadataConstant
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (by norm_num)) (one_le_pow₀ (by norm_num)))
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
        (one_le_pow₀ (by norm_num))))

theorem referenceLiteralMarkedSurvivor_mass_le_polynomial
    {f : DerivationTree →₀ ℝ} {q n d m δ Dv T B : ℕ}
    (hd : 0 < d) (hf : Separated f) (hq : 0 < q) (hqδ : q ≤ δ) (hδ : δ ≤ 2*q)
    (hT : T ≤ Dv) (hB : B ≤ n+2)
    (hvertex : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hcost : ∀ t ∈ f.support, t.cost ≤ T) (fallback : DerivationTree)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hV : leadingVariance γ f = 1)
    (marks : (Fin (2*q) → LiteralIntervalMarkCode B Dv) →
      ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
        WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n)) :
    (∑ X : ReferenceMarkedSurvivorInput f q n d δ marks, supportedOriginalWickWeight d m X.val) ≤
      (d : ℝ)*referenceMarkedMassConstant^δ*((Dv : ℝ)+1)^(100*δ)*
        ((n+2 : ℕ) + 1 : ℝ)^(100*δ)*((q : ℝ)+1)^(4*q+20*(δ-q)+20)*
          (2 : ℝ)^(28*T*δ)/(d : ℝ)^δ := by
  have hactual := referenceLiteralMarkedSurvivor_mass_le_explicit_alphabets hd hf hq hqδ hδ hT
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
already encoded by ReferenceMarkedSurvivorInput. -/
theorem exists_referenceLiteralMarkedSurvivor_low_excess_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : DerivationTree →₀ ℝ) (q n d m δ Dv T B : ℕ),
      0 < d → Separated f → 0 < q → q ≤ δ → 3*T ≤ Dv →
      1000*δ ≤ 1001*q → B ≤ n+2 →
      (((q : ℝ)+1)^20)/(d : ℝ) ≤ 1/2 →
      (∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv) →
      (∀ t ∈ f.support, t.cost ≤ T) → ∀ (_fallback : DerivationTree) (γ : ℝ),
      (m : ℝ)/(d : ℝ)^2 = γ/2 → 1/4 ≤ γ → γ ≤ 3/4 → leadingVariance γ f=1 →
      ∀ marks : (Fin (2*q) → LiteralIntervalMarkCode B Dv) →
        ∀ ts : Fin (2*q*(n+2)) → DerivationTree,
          WithinCopyCollisionMarks (Shapes ts) (referenceRectangularCopy q n),
      (∑ X : ReferenceMarkedSurvivorInput f q n d δ marks, supportedOriginalWickWeight d m X.val) ≤
        (d : ℝ)*C^(2*q)*(2 : ℝ)^((n+2)*(2*q))*(3 : ℝ)^(6*Dv*q)*
          (q : ℝ)^(4*q)/(d : ℝ)^q*(1/2 : ℝ)^(δ-q) := by
  obtain ⟨C,hC,habs⟩ := exists_low_excess_marked_absorption 100 20 20 referenceMarkedMassConstant
    referenceMarkedMassConstant_one_le
  refine ⟨C,hC,?_⟩
  intro f q n d m δ Dv T B hd hf hq hqδ hT hδ hB hratio hvertex hcost fallback γ hcal hγ hγ1 hV marks
  exact (referenceLiteralMarkedSurvivor_mass_le_polynomial hd hf hq hqδ (by omega) (by omega)
    hB hvertex hcost fallback hcal hγ hγ1 hV marks).trans
    (habs T Dv (n+2) q δ d hq hqδ hd hT hδ hratio)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
