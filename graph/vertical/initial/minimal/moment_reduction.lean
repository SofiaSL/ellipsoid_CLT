import graph.vertical.initial.structural_literal_marks
import graph.vertical.initial.rooted.weight_bound
import graph.vertical.initial.refinement_mass
import graph.vertical.initial.outer_root_skeleton
import graph.vertical.initial.rooted.role_packet

/-!
# Moment reduction

This module collects the following parts, each in its own section:

- `configuration`: Actual configurations decompose into a literal minimal core and extension
- `mass_reduction`: Actual rooted diagram mass reduces to literal minimal cores
- `excess_mass`: The actual minimal-core excess mass
- `moment_reduction`: Actual initial norm moment reduced to literal minimal excess cores
-/

/-! ## `configuration` -/

section

/-! # Actual configurations decompose into a literal minimal core and extension

The original mate permutation and final rooted pattern are recovered exactly.
Minimality is generated from the stored raw mates and finite literal marks;
no count or deficit bound is part of the decomposition interface.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick

abbrev RootedMarkedConfiguration {K : ℕ} (τ : Fin K → FramedShape) (k : Fin K → Fin 5) :=
  Σ p : Pattern τ,{_W : Pairing p k // AllSectorMarked p k}

abbrev LiteralMinimalConfiguration {K : ℕ} (τ : Fin K → FramedShape) (k : Fin K → Fin 5) :=
  Σ z : (∀ b,LiteralMark (τ b)),Σ p : Pattern τ,
    {W : Pairing p k // AllSectorMarked p k ∧
      (∀ b,CompatibleLiteralMark (τ b) (k b) (z b)) ∧
      p.square=squareSetoid W.val (literalMarks τ z) ∧
      p.circle=circleSetoid W.val (literalMarks τ z)}

noncomputable instance rootedMarkedConfigurationFintype {K : ℕ}
    (τ : Fin K → FramedShape) (k : Fin K → Fin 5) : Fintype (RootedMarkedConfiguration τ k) := by
  classical
  letI (p : Pattern τ) : Fintype (Pairing p k) := Fintype.ofFinite _
  exact Sigma.instFintype
noncomputable instance literalMinimalConfigurationFintype {K : ℕ}
    (τ : Fin K → FramedShape) (k : Fin K → Fin 5) : Fintype (LiteralMinimalConfiguration τ k) :=
  Fintype.ofFinite _

abbrev RootedExtensions {K : ℕ} {τ : Fin K → FramedShape} (p0 : Pattern τ) :=
  {p : Pattern τ // p0.square ≤ p.square ∧ p0.circle ≤ p.circle}

noncomputable def literalMinimalCore {K : ℕ} {τ : Fin K → FramedShape}
    {k : Fin K → Fin 5} (A : RootedMarkedConfiguration τ k) : LiteralMinimalConfiguration τ k := by
  let p := A.1
  let W := A.2.val
  let hm := A.2.property
  let z := chosenLiteralPacket p k hm
  let hreal := chosenLiteralPacket_realized p k hm
  let p0 := minimalPattern W (literalMarks τ z) hreal
  let W0 := minimalPairing W (literalMarks τ z) hreal
  refine ⟨z,p0,W0,?_,chosenLiteralPacket_compatible p k hm,?_,?_⟩
  · exact structural_minimalPattern_allSectorMarked p k W hm
  · rfl
  · rfl

theorem literalMinimalCore_raw {K : ℕ} {τ : Fin K → FramedShape}
    {k : Fin K → Fin 5} (A : RootedMarkedConfiguration τ k) :
    (literalMinimalCore A).2.2.val.val=A.2.val.val := rfl

theorem literalMinimalCore_le {K : ℕ} {τ : Fin K → FramedShape}
    {k : Fin K → Fin 5} (A : RootedMarkedConfiguration τ k) :
    (literalMinimalCore A).2.1.square ≤ A.1.square ∧
      (literalMinimalCore A).2.1.circle ≤ A.1.circle := by
  exact ⟨squareSetoid_le A.2.val _ (chosenLiteralPacket_realized A.1 k A.2.property),
    circleSetoid_le A.2.val _ (chosenLiteralPacket_realized A.1 k A.2.property)⟩

noncomputable def decomposeMarkedConfiguration {K : ℕ} {τ : Fin K → FramedShape}
    {k : Fin K → Fin 5} (A : RootedMarkedConfiguration τ k) :
    Σ C : LiteralMinimalConfiguration τ k,RootedExtensions C.2.1 :=
  ⟨literalMinimalCore A,A.1,literalMinimalCore_le A⟩

def rootedConfigurationData {K : ℕ} {τ : Fin K → FramedShape} {k : Fin K → Fin 5}
    (A : RootedMarkedConfiguration τ k) : Pattern τ × RawPairing τ k := ⟨A.1,A.2.val.val⟩

theorem rootedConfigurationData_injective {K : ℕ} {τ : Fin K → FramedShape}
    {k : Fin K → Fin 5} : Function.Injective (rootedConfigurationData (τ := τ) (k := k)) := by
  rintro ⟨p,W,hm⟩ ⟨q,V,hn⟩ h
  have hp : p=q := congrArg Prod.fst h
  subst q
  have hraw : W.val=V.val := congrArg Prod.snd h
  have hW : W=V := Subtype.ext hraw
  subst V
  rfl

def decomposedConfigurationData {K : ℕ} {τ : Fin K → FramedShape} {k : Fin K → Fin 5}
    (A : Σ C : LiteralMinimalConfiguration τ k,RootedExtensions C.2.1) :
    Pattern τ × RawPairing τ k := ⟨A.2.val,A.1.2.2.val.val⟩

theorem decomposeMarkedConfiguration_injective {K : ℕ} {τ : Fin K → FramedShape}
    {k : Fin K → Fin 5} : Function.Injective (decomposeMarkedConfiguration (τ := τ) (k := k)) := by
  intro A B h
  apply rootedConfigurationData_injective
  exact congrArg decomposedConfigurationData h

/-- Once packet and raw mates are fixed, the minimal rooted kernel is fixed.
Extra relations cannot silently enter the baseline configuration. -/
theorem literalMinimalConfiguration_pattern_determined {K : ℕ} {τ : Fin K → FramedShape}
    {k : Fin K → Fin 5} (A B : LiteralMinimalConfiguration τ k)
    (hz : A.1=B.1) (hP : A.2.2.val.val=B.2.2.val.val) : A.2.1=B.2.1 := by
  have hdata : ((A.1,A.2.2.val.val) : (∀ b,LiteralMark (τ b)) × RawPairing τ k)=
      (B.1,B.2.2.val.val) := Prod.ext hz hP
  apply Pattern.ext
  · rw [A.2.2.property.2.2.1,B.2.2.property.2.2.1]
    exact congrArg (fun zP : (∀ b,LiteralMark (τ b)) × RawPairing τ k =>
      squareSetoid zP.2 (literalMarks τ zP.1)) hdata
  · rw [A.2.2.property.2.2.2,B.2.2.property.2.2.2]
    exact congrArg (fun zP : (∀ b,LiteralMark (τ b)) × RawPairing τ k =>
      circleSetoid zP.2 (literalMarks τ zP.1)) hdata

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `mass_reduction` -/

section

/-! # Actual rooted diagram mass reduces to literal minimal cores

The extension factor is summed after an injective decomposition of every
actual marked configuration. Only the weighted mass of minimal cores remains;
no sharp estimate on that mass is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite

noncomputable local instance massPairingFintype {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) : Fintype (Pairing p k) := Fintype.ofFinite _

noncomputable def rootedPatternWeight {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (ρ : ℝ) (d : ℕ) : ℝ :=
  ρ^Nat.card (Quotient p.square)*(d : ℝ)^(1-dimensionDeficit p)

noncomputable def markedConfigurationMass {K : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (ρ : ℝ) (d : ℕ) : ℝ :=
  ∑ A : RootedMarkedConfiguration τ k,rootedPatternWeight A.1 ρ d

noncomputable def literalMinimalMass {K : ℕ} (τ : Fin K → FramedShape)
    (k : Fin K → Fin 5) (ρ : ℝ) (d : ℕ) : ℝ :=
  ∑ C : LiteralMinimalConfiguration τ k,rootedPatternWeight C.2.1 ρ d

theorem markedConfigurationMass_le_twice_minimal {K d : ℕ}
    (τ : Fin K → FramedShape) (k : Fin K → Fin 5) (ρ : ℝ)
    (hρ : 1/8 ≤ ρ) (hd : 0 < d) (hsize : 16*(max 2 (occurrencePool τ))^3 ≤ d) :
    markedConfigurationMass τ k ρ d ≤ 2*literalMinimalMass τ k ρ d := by
  classical
  let (p0 : Pattern τ) : Fintype (RootedExtensions p0) := Fintype.ofFinite _
  let E := Σ C : LiteralMinimalConfiguration τ k,RootedExtensions C.2.1
  let f : E → ℝ := fun X => rootedPatternWeight X.2.val ρ d
  have hρ0 : 0 ≤ ρ := by linarith
  have hf (X : E) : 0 ≤ f X :=
    mul_nonneg (pow_nonneg hρ0 _) (zpow_nonneg (Nat.cast_nonneg d) _)
  have hinj := decomposeMarkedConfiguration_injective (τ := τ) (k := k)
  have hsub (C : LiteralMinimalConfiguration τ k) :
      (∑ p : RootedExtensions C.2.1,rootedPatternWeight p.val ρ d) ≤
        2*rootedPatternWeight C.2.1 ρ d := by
    have heq : (∑ p : RootedExtensions C.2.1,rootedPatternWeight p.val ρ d)=
        ∑ p : Pattern τ,if C.2.1.square ≤ p.square ∧ C.2.1.circle ≤ p.circle
          then rootedPatternWeight p ρ d else 0 := by
      symm
      rw [←Finset.sum_filter]
      exact Finset.sum_subtype _
        (p := fun p : Pattern τ => C.2.1.square ≤ p.square ∧ C.2.1.circle ≤ p.circle)
        (F := inferInstance) (by simp) _
    rw [heq]
    exact rooted_refinement_weight_mass_le_two_of_size C.2.1 ρ hρ hd hsize
  calc
    _ = ∑ A : RootedMarkedConfiguration τ k,f (decomposeMarkedConfiguration A) := rfl
    _ = ∑ X∈Finset.univ.image (decomposeMarkedConfiguration (τ := τ) (k := k)),f X := by
      rw [Finset.sum_image]
      intro A _ B _ h
      exact hinj h
    _ ≤ ∑ X : E,f X := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun X _ _ => hf X)
    _ = ∑ C : LiteralMinimalConfiguration τ k,
        ∑ p : RootedExtensions C.2.1,rootedPatternWeight p.val ρ d := by
      rw [Fintype.sum_sigma]
    _ ≤ ∑ C : LiteralMinimalConfiguration τ k,2*rootedPatternWeight C.2.1 ρ d :=
      Finset.sum_le_sum (fun C _ => hsub C)
    _ = _ := by rw [←Finset.mul_sum];rfl

theorem rootedGammaDiagramMass_eq_markedConfigurationMass {K : ℕ}
    (τ : Fin K → FramedShape) (γ : ℝ) (d : ℕ) :
    rootedGammaDiagramMass τ γ d=∑ k : Fin K → Fin 5,markedConfigurationMass τ k (γ/2) d := by
  classical
  unfold rootedGammaDiagramMass markedConfigurationMass
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  have hs : (∑ W : {W : Pairing p k // AllSectorMarked p k},rootedPatternWeight p (γ/2) d)=
      ∑ _W : Pairing p k,if AllSectorMarked p k then rootedPatternWeight p (γ/2) d else 0 := by
    symm
    rw [←Finset.sum_filter]
    exact Finset.sum_subtype _ (p := fun _W : Pairing p k => AllSectorMarked p k)
      (F := inferInstance) (by intro W;by_cases hm : AllSectorMarked p k <;> simp [hm]) _
  rw [hs]
  by_cases hm : AllSectorMarked p k
  · simp only [ite_eq_left hm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Nat.card_eq_fintype_card,rootedPatternWeight]
    ring
  · simp only [ite_eq_right hm,Finset.sum_const_zero]

/-- The remaining sharp entropy problem is entirely on generated minimal
cores, rather than on arbitrary additional rooted identifications. -/
theorem rootedGammaDiagramMass_le_twice_literalMinimalMass {K d : ℕ}
    (τ : Fin K → FramedShape) (γ : ℝ) (hγ : 1/8 ≤ γ/2) (hd : 0 < d)
    (hsize : 16*(max 2 (occurrencePool τ))^3 ≤ d) :
    rootedGammaDiagramMass τ γ d ≤
      2*∑ k : Fin K → Fin 5,literalMinimalMass τ k (γ/2) d := by
  rw [rootedGammaDiagramMass_eq_markedConfigurationMass]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun k _ => markedConfigurationMass_le_twice_minimal τ k (γ/2) hγ hd hsize)
  simpa only [Finset.mul_sum] using h

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `excess_mass` -/

section

/-! # The actual minimal-core excess mass

The injective minimal-core reduction and the proved geometric deficit gap
combine without a counting premise. The sole remaining finite sum carries
only literal minimal cores and their genuine nonnegative excess powers.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite HorizontalSpaceSupport

noncomputable def literalMinimalExcessMass {q : ℕ} (τ : Fin (2*q) → FramedShape)
    (k : Fin (2*q) → Fin 5) (ρ : ℝ) (d : ℕ) : ℝ :=
  ∑ C : LiteralMinimalConfiguration τ k,
    ρ^Nat.card (Quotient C.2.1.square)*
      (d : ℝ)⁻¹^((dimensionDeficit C.2.1-(q : ℤ)).toNat)

theorem literalMinimalMass_eq_traceOrder_excess {q d : ℕ}
    (τ : Fin (2*q) → FramedShape) (k : Fin (2*q) → Fin 5) (ρ : ℝ)
    (hq : 0 < q) (hd : 0 < d) (hshape : ∀ b,ProperHorizontalShape (τ b)) :
    literalMinimalMass τ k ρ d=(d : ℝ)^(1-(q : ℤ))*literalMinimalExcessMass τ k ρ d := by
  unfold literalMinimalMass literalMinimalExcessMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C _
  have hg := dimensionDeficit_ge_traceOrder C.2.1 k C.2.2.val hq hshape C.2.2.property.1
  unfold rootedPatternWeight
  rw [dimension_power_eq_traceOrder_excess C.2.1 hd hg]
  ring

/-- The entire original rooted mass is bounded by twice the genuine
minimal-core excess sum, after extracting the mandatory d^(1-q). -/
theorem rootedGammaDiagramMass_le_twice_minimal_excess {q d : ℕ}
    (τ : Fin (2*q) → FramedShape) (γ : ℝ) (hq : 0 < q) (hd : 0 < d)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hγ : 1/8 ≤ γ/2)
    (hsize : 16*(max 2 (occurrencePool τ))^3 ≤ d) :
    rootedGammaDiagramMass τ γ d ≤
      2*(d : ℝ)^(1-(q : ℤ))*∑ k : Fin (2*q) → Fin 5,literalMinimalExcessMass τ k (γ/2) d := by
  have heq : (∑ k : Fin (2*q) → Fin 5,literalMinimalMass τ k (γ/2) d)=
      (d : ℝ)^(1-(q : ℤ))*∑ k : Fin (2*q) → Fin 5,literalMinimalExcessMass τ k (γ/2) d := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => literalMinimalMass_eq_traceOrder_excess τ k (γ/2) hq hd hshape)
  have hh := rootedGammaDiagramMass_le_twice_literalMinimalMass τ γ hγ hd hsize
  rw [heq] at hh
  simpa only [mul_assoc] using hh

/-- This bound already concerns the actual normalized trace mass, rather
than a separately assumed graph-counting model. -/
theorem initialTraceMass_le_twice_minimal_excess {q d m : ℕ}
    (τ : Fin (2*q) → FramedShape) (γ : ℝ) (hq : 0 < q) (hd : 0 < d)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hγ : 1/8 ≤ γ/2)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsize : 16*(max 2 (occurrencePool τ))^3 ≤ d) :
    initialTraceMass τ (fun _ => false) d m ≤
      2*(d : ℝ)^(1-(q : ℤ))*∑ k : Fin (2*q) → Fin 5,literalMinimalExcessMass τ k (γ/2) d :=
  (initialTraceMass_le_rootedGammaDiagramMass τ hd γ hcal).trans
    (rootedGammaDiagramMass_le_twice_minimal_excess τ γ hq hd hshape hγ hsize)

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `moment_reduction` -/

section

/-! # Actual initial norm moment reduced to literal minimal excess cores

The original coefficient word is retained exactly once. The full Gaussian
moment now reduces to the actual generated minimal-core excess sum; no sharp
entropy or noise rate is supplied as a hypothesis.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite HorizontalSpaceSupport HorizontalMPEvolution ProperRecursion Quantitative

/-- The remaining combinatorial task is the sharp upper bound on this
literal sum of minimal cores, with the original coefficient product. -/
theorem integral_horizontalPositiveInitialCollision_norm_even_le_minimal_excess
    {d m q : ℕ} (H : FramedCombination) (hH : H∈horizontalSpace)
    (hq : 0 < q) (hd : 0 < d) (γ : ℝ) (hγ : 1/8 ≤ γ/2)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hsize : ∀ word : Fin (2*q) → H.support,
      16*(max 2 (occurrencePool (fun b => (word b).val)))^3 ≤ d) :
    (∫ v : Fin m → Fin d → ℝ,‖horizontalPositiveInitialCollision H v‖^(2*q)
      ∂gaussianSample d m) ≤
      2*(d : ℝ)^(1-(q : ℤ))*
        ∑ word : Fin (2*q) → H.support,(∏ b,|H (word b).val|)*
          ∑ k : Fin (2*q) → Fin 5,literalMinimalExcessMass (fun b => (word b).val) k (γ/2) d := by
  apply (integral_horizontalPositiveInitialCollision_norm_even_le_rootedGammaDiagramMass H hH hq hd γ hcal).trans
  calc
    _ ≤ ∑ word : Fin (2*q) → H.support,(∏ b,|H (word b).val|)*
        (2*(d : ℝ)^(1-(q : ℤ))*
          ∑ k : Fin (2*q) → Fin 5,literalMinimalExcessMass (fun b => (word b).val) k (γ/2) d) := by
      apply Finset.sum_le_sum
      intro word _
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun b _ => abs_nonneg _))
      exact rootedGammaDiagramMass_le_twice_minimal_excess _ γ hq hd
        (fun b => horizontalSpace_support hH _ (word b).property) hγ (hsize word)
    _ = _ := by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro word _;ring

end EllipsoidFitting.Graph.InitialRootedWick

end
