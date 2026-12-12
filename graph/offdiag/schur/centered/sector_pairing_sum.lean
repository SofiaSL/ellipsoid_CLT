import graph.offdiag.schur.cyclic.projector
import graph.offdiag.schur.endpoint.sector_dimension_mass

/-!
# Sector pairing sum

This module collects the following parts, each in its own section:

- `numeric_sector_mass`: Exact finite numerical sector count for the actual centered cyclic Schur moment. The pairing still has all original factor colors, and both the original Gram inequalities and active projector equaliti
- `sector_pairing_sum`: Regrouping on the SAME original-factor pairing, followed by the true joined-quotient palette. The two cardinalities are connected by a literal Equiv, rather than a supplied classification or a label-c
-/

/-! ## `numeric_sector_mass` -/

section

/-! Exact finite numerical sector count for the actual centered cyclic
Schur moment. The pairing still has all original factor colors, and both
the original Gram inequalities and active projector equalities are enforced.
This is a finite-cardinality reduction, not a long-cap counting estimate. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne InitialWrapHermite OriginalEstimatesProof
variable {j d m : ℕ}

abbrev SchurEndpointSectorFiber {l : Fin j → ℕ} (S : Finset (Fin j))
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d)
    (c : SchurCyclicRoot j → Fin d) :=
  {_P : SchurEndpointSurvivingPairing A D c //
    SchurCyclicCoordinateValid D ∧ SchurCyclicProjectorSector S c}

abbrev SchurEndpointSectorLabeling (l : Fin j → ℕ) (d m : ℕ)
    (S : Finset (Fin j)) :=
  ΣA : SchurCyclicSamples l m,ΣD : SchurCyclicCoordinates l d,
    Σc : SchurCyclicRoot j → Fin d,SchurEndpointSectorFiber S A D c

private theorem sectorFiber_card {l : Fin j → ℕ} (S : Finset (Fin j))
    (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d)
    (c : SchurCyclicRoot j → Fin d) :
    Nat.card (SchurEndpointSectorFiber S A D c) =
      if SchurCyclicCoordinateValid D ∧ SchurCyclicProjectorSector S c then
        Nat.card (SchurEndpointSurvivingPairing A D c) else 0 := by
  by_cases h : SchurCyclicCoordinateValid D ∧ SchurCyclicProjectorSector S c
  · simp only [ite_eq_left h]
    exact Nat.card_congr {
      toFun := Subtype.val
      invFun := fun P => ⟨P,h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  · let : IsEmpty (SchurEndpointSectorFiber S A D c) :=
      ⟨fun P => h P.property⟩
    simp only [ite_eq_right h,Nat.card_of_isEmpty]

/-- This is the cardinality of the literal numerical fiber, including
accidental coincidences; no injectivity or independence is imposed. -/
theorem schurEndpointSectorLabeling_card (l : Fin j → ℕ) (S : Finset (Fin j)) :
    (Nat.card (SchurEndpointSectorLabeling l d m S) : ℝ) =
      ∑A : SchurCyclicSamples l m,∑D : SchurCyclicCoordinates l d,
        if SchurCyclicCoordinateValid D then
          ∑c : SchurCyclicRoot j → Fin d,
            if SchurCyclicProjectorSector S c then
              (Nat.card (SchurEndpointSurvivingPairing A D c) : ℝ) else 0
        else 0 := by
  rw [Nat.card_sigma]
  push_cast
  apply Finset.sum_congr rfl
  intro A _
  rw [Nat.card_sigma]
  push_cast
  apply Finset.sum_congr rfl
  intro D _
  rw [Nat.card_sigma]
  push_cast
  by_cases hD : SchurCyclicCoordinateValid D
  · simp only [ite_eq_left hD]
    apply Finset.sum_congr rfl
    intro c _
    rw [sectorFiber_card]
    simp only [hD,true_and,Nat.cast_ite,Nat.cast_zero]
  · simp only [sectorFiber_card,hD,false_and,ite_false,Nat.cast_zero,
      Finset.sum_const_zero]

private theorem rotate_three_sums {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (f : X → Y → Z → ℝ) :
    (∑x,∑y,∑z,f x y z)=∑z,∑x,∑y,f x y z := by
  calc
    _ = ∑x,∑z,∑y,f x y z := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- All angular signs are summed on the numerical sectors before the
absolute-value estimate. Inactive edges contribute precisely -1/d. -/
theorem schurRandomCenteredCyclicWickMass_eq_signed_sector_cards
    (l : Fin j → ℕ) (hj : 0 < j) :
    schurRandomCenteredCyclicWickMass l d m =
      ∑S : Finset (Fin j),(-(d : ℝ)⁻¹)^(j-S.card)*
        (Nat.card (SchurEndpointSectorLabeling l d m S) : ℝ)*
          (d : ℝ)⁻¹^(2*((∑b,l b)+j)) := by
  rw [schurRandomCenteredCyclicWickMass_eq_projectors l hj]
  simp_rw [schurCyclicProjector_product_eq_sectors]
  have h (A : SchurCyclicSamples l m) (D : SchurCyclicCoordinates l d) :
      (if SchurCyclicCoordinateValid D then
        ∑c : SchurCyclicRoot j → Fin d,
          (∑S : Finset (Fin j),if SchurCyclicProjectorSector S c then
            (-(d : ℝ)⁻¹)^(j-S.card) else 0)*
            (Nat.card (SchurEndpointSurvivingPairing A D c) : ℝ)*
              (d : ℝ)⁻¹^(2*((∑b,l b)+j)) else 0) =
      ∑S : Finset (Fin j),(-(d : ℝ)⁻¹)^(j-S.card)*
        (if SchurCyclicCoordinateValid D then
          ∑c : SchurCyclicRoot j → Fin d,
            if SchurCyclicProjectorSector S c then
              (Nat.card (SchurEndpointSurvivingPairing A D c) : ℝ) else 0
          else 0)*(d : ℝ)⁻¹^(2*((∑b,l b)+j)) := by
    by_cases hD : SchurCyclicCoordinateValid D
    · simp only [ite_eq_left hD]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : SchurCyclicProjectorSector S c <;>
        simp only [hc,ite_true,ite_false,zero_mul,mul_zero]
    · simp only [ite_eq_right hD,mul_zero,zero_mul,Finset.sum_const_zero]
  simp_rw [h]
  rw [rotate_three_sums]
  apply Finset.sum_congr rfl
  intro S _
  rw [schurEndpointSectorLabeling_card]
  simp_rw [Finset.mul_sum,Finset.sum_mul]

/-- Absolute sector mass with the TRUE numerical sector count. A sector
forcing an original Gram-port collision has an empty fiber and costs zero. -/
theorem abs_schurRandomCenteredCyclicWickMass_le_sector_cards
    (l : Fin j → ℕ) (hj : 0 < j) :
    |schurRandomCenteredCyclicWickMass l d m| ≤
      ∑S : Finset (Fin j),(d : ℝ)⁻¹^(j-S.card)*
        (Nat.card (SchurEndpointSectorLabeling l d m S) : ℝ)*
          (d : ℝ)⁻¹^(2*((∑b,l b)+j)) := by
  rw [schurRandomCenteredCyclicWickMass_eq_signed_sector_cards l hj]
  calc
    _ ≤ ∑S : Finset (Fin j),|(-(d : ℝ)⁻¹)^(j-S.card)*
        (Nat.card (SchurEndpointSectorLabeling l d m S) : ℝ)*
          (d : ℝ)⁻¹^(2*((∑b,l b)+j))| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S _
      simp only [abs_mul,abs_pow,abs_neg,abs_inv,
        abs_of_nonneg (show (0 : ℝ) ≤ d from Nat.cast_nonneg d),
        abs_of_nonneg (show (0 : ℝ) ≤ Nat.card (SchurEndpointSectorLabeling l d m S)
          from Nat.cast_nonneg _)]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `sector_pairing_sum` -/

section

/-! Regrouping on the SAME original-factor pairing, followed by the true
joined-quotient palette. The two cardinalities are connected by a literal
Equiv, rather than a supplied classification or a label-count premise. -/
open MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram
open SchurEndpointPhysical
variable {j d m : ℕ}

abbrev SchurCenteredRawPairing (l : Fin j → ℕ) :=
  {P : SchurEndpointRawPairing l // EverySchurEndpointGroupCrosses P}

noncomputable local instance centeredRawPairingFintype (l : Fin j → ℕ) :
    Fintype (SchurCenteredRawPairing l) := Fintype.ofFinite _

/-- Every original numerical label and the complete matching are preserved
in both directions. Only the finite summation order changes. -/
def schurEndpointSectorPairingEquiv (l : Fin j → ℕ) (S : Finset (Fin j)) :
    SchurEndpointSectorLabeling l d m S ≃
      ΣP : SchurCenteredRawPairing l,NumericSectorLabels P.val S d m where
  toFun Y := ⟨⟨Y.2.2.2.val.val,Y.2.2.2.val.property.2⟩,{
    samples := Y.1
    gram := Y.2.1
    root := Y.2.2.1
    gram_distinct := Y.2.2.2.property.1
    active := Y.2.2.2.property.2
    preserving := Y.2.2.2.val.property.1 }⟩
  invFun Y := ⟨Y.2.samples,Y.2.gram,Y.2.root,
    ⟨⟨Y.1.val,Y.2.preserving,Y.1.property⟩,Y.2.gram_distinct,Y.2.active⟩⟩
  left_inv := by
    rintro ⟨A,D,c,⟨⟨P,hP,hcross⟩,hD,hS⟩⟩
    rfl
  right_inv := by
    rintro ⟨⟨P,hcross⟩,⟨A,D,c,hD,hS,hP⟩⟩
    rfl

theorem schurEndpointSectorLabeling_card_eq_pairing_sum
    (l : Fin j → ℕ) (S : Finset (Fin j)) :
    Nat.card (SchurEndpointSectorLabeling l d m S) =
      ∑P : SchurCenteredRawPairing l,Nat.card (NumericSectorLabels P.val S d m) := by
  rw [Nat.card_congr (schurEndpointSectorPairingEquiv l S),Nat.card_sigma]

/-- The exact original family, before any coarse pairing count. -/
theorem schurRandomCenteredCyclicWickMass_eq_signed_pairing_sectors
    (l : Fin j → ℕ) (hj : 0 < j) :
    schurRandomCenteredCyclicWickMass l d m =
      ∑S : Finset (Fin j),∑P : SchurCenteredRawPairing l,
        (-(d : ℝ)⁻¹)^(j-S.card)*
          (Nat.card (NumericSectorLabels P.val S d m) : ℝ)*
            (d : ℝ)⁻¹^(2*((∑b,l b)+j)) := by
  rw [schurRandomCenteredCyclicWickMass_eq_signed_sector_cards l hj]
  apply Finset.sum_congr rfl
  intro S _
  rw [schurEndpointSectorLabeling_card_eq_pairing_sum]
  push_cast
  rw [Finset.mul_sum,Finset.sum_mul]

/-- The exact nonnegative sector masses bound the fully signed cyclic
moment; original inequalities have not yet been relaxed. -/
theorem abs_schurRandomCenteredCyclicWickMass_le_pairing_counts
    (l : Fin j → ℕ) (hj : 0 < j) :
    |schurRandomCenteredCyclicWickMass l d m| ≤
      ∑S : Finset (Fin j),∑P : SchurCenteredRawPairing l,
        (d : ℝ)⁻¹^(j-S.card)*
          (Nat.card (NumericSectorLabels P.val S d m) : ℝ)*
            (d : ℝ)⁻¹^(2*((∑b,l b)+j)) := by
  rw [schurRandomCenteredCyclicWickMass_eq_signed_pairing_sectors l hj]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro S _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro P _
  simp only [abs_mul,abs_pow,abs_neg,abs_inv,
    abs_of_nonneg (show (0 : ℝ) ≤ d from Nat.cast_nonneg d),
    abs_of_nonneg (show (0 : ℝ) ≤ Nat.card (NumericSectorLabels P.val S d m)
      from Nat.cast_nonneg _),le_refl]

/-- Each original signed projector sector has its own actual circle
quotient. The original inequalities are relaxed only after its empty-fiber
case is retained in the exact count. -/
theorem abs_schurRandomCenteredCyclicWickMass_le_pairing_palettes
    (l : Fin j → ℕ) (hj : 0 < j) :
    |schurRandomCenteredCyclicWickMass l d m| ≤
      ∑S : Finset (Fin j),∑P : SchurCenteredRawPairing l,
        (d : ℝ)⁻¹^(j-S.card)*
          ((m^(Nat.card (Quotient (rowSetoid P.val)))*
            d^(Nat.card (Quotient (sectorCircleSetoid P.val S))) : ℕ) : ℝ)*
              (d : ℝ)⁻¹^(2*((∑b,l b)+j)) := by
  apply (abs_schurRandomCenteredCyclicWickMass_le_sector_cards l hj).trans
  apply Finset.sum_le_sum
  intro S _
  rw [schurEndpointSectorLabeling_card_eq_pairing_sum]
  push_cast
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro P _
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast numericSectorLabels_card_le_palette P.val S

/-- The support-sensitive palette is the one used with dimension charges:
impossible original numerical sectors contribute exactly zero. -/
theorem abs_schurRandomCenteredCyclicWickMass_le_supported_pairing_palettes
    (l : Fin j → ℕ) (hj : 0 < j) :
    |schurRandomCenteredCyclicWickMass l d m| ≤
      ∑S : Finset (Fin j),∑P : SchurCenteredRawPairing l,
        if Nonempty (NumericSectorLabels P.val S d m) then
          (d : ℝ)⁻¹^(j-S.card)*
            ((m^(Nat.card (Quotient (rowSetoid P.val)))*
              d^(Nat.card (Quotient (sectorCircleSetoid P.val S))) : ℕ) : ℝ)*
                (d : ℝ)⁻¹^(2*((∑b,l b)+j)) else 0 := by
  rw [schurRandomCenteredCyclicWickMass_eq_signed_pairing_sectors l hj]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro S _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro P _
  by_cases h : Nonempty (NumericSectorLabels P.val S d m)
  · rw [ite_eq_left h]
    simp only [abs_mul,abs_pow,abs_neg,abs_inv,
      abs_of_nonneg (show (0 : ℝ) ≤ d from Nat.cast_nonneg d),
      abs_of_nonneg (show (0 : ℝ) ≤ Nat.card (NumericSectorLabels P.val S d m)
        from Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast numericSectorLabels_card_le_palette P.val S
  · let : IsEmpty (NumericSectorLabels P.val S d m) := not_nonempty_iff.mp h
    simp only [ite_eq_right h,Nat.card_of_isEmpty,Nat.cast_zero,mul_zero,
      zero_mul,abs_zero,le_refl]

/-- The signed polynomial lengths remain INSIDE the same numerical
pairing sum. Future response resummation can retain these coefficients;
no absolute coefficient norm or cutoff-length count has been introduced. -/
theorem integral_schurRandomCenteredPolynomialProduct_trace_eq_signed_pairing_sectors
    (hd : d ≠ 0) (p : Fin j → Polynomial ℝ) (hj : 0 < j) :
    (∫v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b => schurRandomCenteredKernel v (p b))).prod.trace
        ∂gaussianSample d m) =
      ∑L : (∀b,Fin ((p b).natDegree+1)),(∏b,(p b).coeff (L b).val)*
        ∑S : Finset (Fin j),∑P : SchurCenteredRawPairing (fun b => (L b).val),
          (-(d : ℝ)⁻¹)^(j-S.card)*
            (Nat.card (NumericSectorLabels P.val S d m) : ℝ)*
              (d : ℝ)⁻¹^(2*((∑b,(L b).val)+j)) := by
  rw [integral_schurRandomCenteredPolynomialProduct_trace_eq_surviving hd p hj]
  simp_rw [schurRandomCenteredCyclicWickMass_eq_signed_pairing_sectors _ hj]

end EllipsoidFitting.Graph.CompressedLiftGram

end
