import graph.offdiag.gram.finite.window_remainder
import graph.wick.matching_edge_chart

/-!
# Defect tail split

This module collects the following parts, each in its own section:

- `high_defect_tail`: A genuine raw-mate bound for the high-defect finite-label tail
- `defect_tail_split`: An exact low/high split of the signed finite-label defect remainder
-/

/-! ## `high_defect_tail` -/

section

/-! # A genuine raw-mate bound for the high-defect finite-label tail

This deliberately coarse bound is reserved for large deficit. Small
positive deficits still require signed clean-attachment cancellation.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite

/-- Generated minima retain their same original raw matching, so the
ordinary half-slot pairing bound also bounds their actual number. -/
theorem gramMinimalConfiguration_card_le_raw_mates (k : ℕ) :
    Nat.card (GramMinimalConfiguration k) ≤ (4*k)^(2*k) := by
  have hc : Fintype.card (GramWickSlot k)=4*k := by
    simp only [GramWickSlot,GlobalSlots,Fintype.card_sigma,Fintype.card_fin,
      Finset.sum_const,Finset.card_univ,GramTraceFactor,Fintype.card_prod,
      nsmul_eq_mul,mul_one,Nat.cast_id]
    omega
  have hp := Wick.pairing_card_le_pow_half (fun x : GramWickSlot k => x.1)
  rw [hc,show 4*k/2=2*k by omega] at hp
  exact (Nat.card_le_card_of_injective _ gramMinimalConfigurationRaw_injective).trans hp

/-- Finite proper colors never exceed the independent coordinate alphabet.
This estimate is used only for the absolute high-defect tail. -/
theorem gramMinimalColorWeight_le_independent_class_weight {k d m : ℕ}
    (C : GramMinimalConfiguration k) (hd : 0 < d) :
    gramMinimalColorWeight C d m ≤
      ((m : ℝ)/(d : ℝ)^2)^Nat.card (Quotient C.1.sample)*
        (d : ℝ)^(2-gramDimensionDeficit C.1) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hi0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg d)
  have hi1 : (d : ℝ)⁻¹ ≤ 1 := by
    have hh := inv_anti₀ (by norm_num : (0 : ℝ) < 1) hd1
    simpa only [inv_one] using hh
  have ha0 : 0 ≤ gramFiniteFeatureScale d := by unfold gramFiniteFeatureScale;linarith
  have ha1 : gramFiniteFeatureScale d ≤ 1 := by unfold gramFiniteFeatureScale;linarith
  have hp : (gramFiniteFeatureScale d)^(gramCleanAnchorEdges C.1).card ≤ 1 := pow_le_one₀ ha0 ha1
  have hden := gramDirtyCoordinateDensity_le_one C.1 hd
  have hden0 := gramDirtyCoordinateDensity_nonneg C.1 d
  have hbase : 0 ≤ ((m : ℝ)/(d : ℝ)^2)^Nat.card (Quotient C.1.sample)*
      (d : ℝ)^(2-gramDimensionDeficit C.1) := by positivity
  rw [gramMinimalColorWeight_eq_clean_scale_dirty_density C hd]
  calc
    _ ≤ (((m : ℝ)/(d : ℝ)^2)^Nat.card (Quotient C.1.sample)*
        (d : ℝ)^(2-gramDimensionDeficit C.1))*1*gramDirtyCoordinateDensity C.1 d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hbase) hden0
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hden hbase

noncomputable def gramFiniteHighDefectTraceMoment (k d m D : ℕ) : ℝ :=
  if k=0 then 0 else ∑ C : GramMinimalConfiguration k,
    if (D : ℤ) ≤ gramDimensionDeficit C.1 then gramMinimalColorWeight C d m else 0

theorem gramFiniteHighDefectTraceMoment_nonneg (k d m D : ℕ) :
    0 ≤ gramFiniteHighDefectTraceMoment k d m D := by
  unfold gramFiniteHighDefectTraceMoment
  split_ifs
  · exact le_rfl
  · apply Finset.sum_nonneg
    intro C _
    split_ifs
    · unfold gramMinimalColorWeight
      positivity
    · exact le_rfl

/-- All actual generated minima and all their allowed numerical labels are
retained in this tail; the deficit alone supplies its dimension gain. -/
theorem gramFiniteHighDefectTraceMoment_le {k d m D : ℕ} (hd : 0 < d)
    (hm : (m : ℝ)/(d : ℝ)^2 ≤ 1) :
    gramFiniteHighDefectTraceMoment k d m D ≤
      ((4*k : ℕ) : ℝ)^(2*k)*(d : ℝ)^(2-(D : ℤ)) := by
  classical
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hρ0 : 0 ≤ (m : ℝ)/(d : ℝ)^2 := by positivity
  have hz : 0 ≤ (d : ℝ)^(2-(D : ℤ)) := zpow_nonneg (Nat.cast_nonneg d) _
  unfold gramFiniteHighDefectTraceMoment
  split_ifs with hk
  · exact mul_nonneg (pow_nonneg (by positivity) _) hz
  · calc
      _ ≤ ∑ _C : GramMinimalConfiguration k,(d : ℝ)^(2-(D : ℤ)) := by
        apply Finset.sum_le_sum
        intro C _
        split_ifs with hD
        · calc
            _ ≤ _ := gramMinimalColorWeight_le_independent_class_weight C hd
            _ ≤ 1*(d : ℝ)^(2-gramDimensionDeficit C.1) :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hρ0 hm) (zpow_nonneg (Nat.cast_nonneg d) _)
            _ ≤ _ := by
              rw [one_mul]
              exact zpow_le_zpow_right₀ hd1 (by omega)
        · exact hz
      _=(Nat.card (GramMinimalConfiguration k) : ℝ)*(d : ℝ)^(2-(D : ℤ)) := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast gramMinimalConfiguration_card_le_raw_mates k) hz

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `defect_tail_split` -/

section

/-! # An exact low/high split of the signed finite-label defect remainder

Only the large-defect term is bounded by absolute polynomial coefficients.
The actual small positive-defect sum remains signed throughout.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramFiniteLowPositiveDefectTraceMoment (k d m D : ℕ) : ℝ :=
  if k=0 then 0 else ∑ C : GramMinimalConfiguration k,
    if 0 < gramDimensionDeficit C.1 ∧ gramDimensionDeficit C.1 < (D : ℤ)
      then gramMinimalColorWeight C d m else 0

noncomputable def gramFiniteLowPositiveDefectPolynomialMoment
    (d m D : ℕ) (p : ℝ[X]) : ℝ :=
  ∑ j∈Finset.range (p.natDegree+1),p.coeff j*gramFiniteLowPositiveDefectTraceMoment j d m D

noncomputable def gramFiniteHighDefectPolynomialMoment
    (d m D : ℕ) (p : ℝ[X]) : ℝ :=
  ∑ j∈Finset.range (p.natDegree+1),p.coeff j*gramFiniteHighDefectTraceMoment j d m D

/-- The split is by the same actual generated deficit at every degree. -/
theorem gramFinitePositiveDefectTraceMoment_eq_low_add_high
    (k d m : ℕ) {D : ℕ} (hD : 1 ≤ D) :
    gramFinitePositiveDefectTraceMoment k d m=
      gramFiniteLowPositiveDefectTraceMoment k d m D+gramFiniteHighDefectTraceMoment k d m D := by
  classical
  by_cases hk : k=0
  · subst k
    simp only [gramFinitePositiveDefectTraceMoment,gramFiniteLowPositiveDefectTraceMoment,
      gramFiniteHighDefectTraceMoment,ite_true,zero_add]
  · rw [gramFinitePositiveDefectTraceMoment,gramFiniteLowPositiveDefectTraceMoment,
      gramFiniteHighDefectTraceMoment,ite_eq_right hk,ite_eq_right hk,ite_eq_right hk,
      ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C _
    have hδ := gram_dimension_deficit_nonneg C.1 C.2.val (Nat.pos_of_ne_zero hk)
    by_cases hl : gramDimensionDeficit C.1 < (D : ℤ)
    · have hh : ¬(D : ℤ) ≤ gramDimensionDeficit C.1 := not_le.mpr hl
      by_cases hz : gramDimensionDeficit C.1=0
      · simp only [hz,lt_self_iff_false,false_and,ite_false,ite_true,zero_add]
        rw [ite_eq_right (by omega : ¬(D : ℤ) ≤ 0)]
      · have hp : 0 < gramDimensionDeficit C.1 := by omega
        simp only [hz,ite_false,hp,hl,true_and,ite_true,hh,add_zero]
    · have hh : (D : ℤ) ≤ gramDimensionDeficit C.1 := le_of_not_gt hl
      have hz : gramDimensionDeficit C.1≠0 := by omega
      simp only [hz,ite_false,hl,and_false,hh,ite_true,zero_add]

theorem gramFinitePositiveDefectPolynomialMoment_eq_low_add_high
    (d m : ℕ) {D : ℕ} (hD : 1 ≤ D) (p : ℝ[X]) :
    gramFinitePositiveDefectPolynomialMoment d m p=
      gramFiniteLowPositiveDefectPolynomialMoment d m D p+
        gramFiniteHighDefectPolynomialMoment d m D p := by
  unfold gramFinitePositiveDefectPolynomialMoment
    gramFiniteLowPositiveDefectPolynomialMoment gramFiniteHighDefectPolynomialMoment
  simp_rw [gramFinitePositiveDefectTraceMoment_eq_low_add_high _ _ _ hD,mul_add]
  rw [Finset.sum_add_distrib]

/-- Absolute coefficients are sufficient for this explicitly separated
large-defect tail. No such replacement is made in the small-defect sum. -/
theorem abs_gramFiniteHighDefectPolynomialMoment_le {d m D : ℕ}
    (hd : 0 < d) (hm : (m : ℝ)/(d : ℝ)^2 ≤ 1) (p : ℝ[X]) :
    |gramFiniteHighDefectPolynomialMoment d m D p| ≤
      (∑ j∈Finset.range (p.natDegree+1),|p.coeff j|)*
        ((4*(p.natDegree+1) : ℕ) : ℝ)^(2*p.natDegree)*(d : ℝ)^(2-(D : ℤ)) := by
  classical
  let K := p.natDegree
  let L : ℝ := ((4*(K+1) : ℕ) : ℝ)^(2*K)
  have hz : 0 ≤ (d : ℝ)^(2-(D : ℤ)) := zpow_nonneg (Nat.cast_nonneg d) _
  have hbound (j : ℕ) (hj : j∈Finset.range (p.natDegree+1)) :
      gramFiniteHighDefectTraceMoment j d m D ≤ L*(d : ℝ)^(2-(D : ℤ)) := by
    have hjK : j ≤ K := by dsimp only [K];have hh := Finset.mem_range.mp hj;omega
    have hbase : ((4*j : ℕ) : ℝ) ≤ ((4*(K+1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 4*j ≤ 4*(K+1))
    have hbase1 : (1 : ℝ) ≤ ((4*(K+1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4*(K+1))
    have hp : ((4*j : ℕ) : ℝ)^(2*j) ≤ L := by
      exact (pow_le_pow_left₀ (by positivity) hbase _).trans
        (pow_le_pow_right₀ hbase1 (by omega : 2*j ≤ 2*K))
    exact (gramFiniteHighDefectTraceMoment_le hd hm).trans (mul_le_mul_of_nonneg_right hp hz)
  unfold gramFiniteHighDefectPolynomialMoment
  calc
    _ ≤ ∑ j∈Finset.range (p.natDegree+1),|p.coeff j*gramFiniteHighDefectTraceMoment j d m D| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j∈Finset.range (p.natDegree+1),|p.coeff j| *(L*(d : ℝ)^(2-(D : ℤ))) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul,abs_of_nonneg (gramFiniteHighDefectTraceMoment_nonneg j d m D)]
      exact mul_le_mul_of_nonneg_left (hbound j hj) (abs_nonneg _)
    _=_ := by rw [←Finset.sum_mul];dsimp only [L,K];ring

end EllipsoidFitting.Graph.CompressedLiftGram

end
