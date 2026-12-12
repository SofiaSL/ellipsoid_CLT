import graph.offdiag.gram.finite.window_remainder
import graph.offdiag.gram.finite.list_stream_product
import graph.finite.mp.logarithmic_ratio
import graph.offdiag.gram.pure.detector_ratio

/-!
# Marked signed reduction

This module collects the following parts, each in its own section:

- `low_defect_reduction`: Actual window failure reduced only to the signed low-defect sector
- `marked_signed_reduction`: Only genuine marked low-defect configurations remain in the window
-/

/-! ## `low_defect_reduction` -/

section

/-! # Actual window failure reduced only to the signed low-defect sector

Both the exact leading baseline and the genuine high-defect raw-mate tail
have explicit inverse-square probability costs. The remaining term is the
literal signed finite-label square sum at small positive minimum deficit.
-/

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse OriginalEstimatesProof

private theorem dimension_eighth_le_sixteenth_square {d : ℕ} (hd : 2000 ≤ d) :
    (d : ℝ)^(-8 : ℤ) ≤ 1/(16*(d : ℝ)^2) := by
  have hdR : (2000 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have h6 : (16 : ℝ) ≤ (d : ℝ)^6 :=
    (show (16 : ℝ) ≤ d by linarith).trans (le_self_pow₀ hd1 (by decide : 6≠0))
  have hden : 16*(d : ℝ)^2 ≤ (d : ℝ)^8 := by
    have hh := mul_le_mul_of_nonneg_right h6 (sq_nonneg (d : ℝ))
    nlinarith only [hh,show (d : ℝ)^6*(d : ℝ)^2=(d : ℝ)^8 by ring]
  simpa only [_root_.zpow_neg,zpow_ofNat,one_div] using
    div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
      (by positivity : (0 : ℝ) < 16*(d : ℝ)^2) hden

/-- This is a direct bound for the original random-matrix window. Its only
unestimated quantity is an explicit signed sum of actual configurations
with 0< delta< the literal logarithmic high-defect cutoff. -/
theorem offdiagGram_window_failure_le_low_signed_defect {d m n : ℕ}
    (hd : 2000 ≤ d) {γ K : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) (hn : 1 ≤ n)
    (hlarge : 5005*Real.log (d : ℝ) ≤ n)
    (hdegree : (n : ℝ) ≤ K*Real.log (d : ℝ)) :
    let a := gramFiniteFeatureScale d
    let p := finiteMPOrthogonal a γ n
    gaussianSample d m {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))} ≤
      ENNReal.ofReal (1/(8*(d : ℝ)^2)+
        gramFiniteLowPositiveDefectPolynomialMoment d m (finiteMPHighDefectCutoff K n) (p^2)/
          ((a*γ)^n*(1001/1000 : ℝ)^(2*n))) := by
  dsimp only
  let a := gramFiniteFeatureScale d
  let p := finiteMPOrthogonal a γ n
  let D := finiteMPHighDefectCutoff K n
  let L := gramFiniteLowPositiveDefectPolynomialMoment d m D (p^2)
  let H := gramFiniteHighDefectPolynomialMoment d m D (p^2)
  let A := (a*γ)^n
  let r := (1001/1000 : ℝ)^(2*n)
  have hp := finite_mp_scale_parameters hd hγ0 hγ1
  change 0 < a ∧ _ at hp
  have hA : 0 < A := pow_pos (mul_pos hp.1 (by linarith)) _
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 1001/1000)
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hD : 1 ≤ D := by dsimp only [D,finiteMPHighDefectCutoff];omega
  have hsplit : gramFinitePositiveDefectPolynomialMoment d m (p^2)=L+H :=
    gramFinitePositiveDefectPolynomialMoment_eq_low_add_high d m hD (p^2)
  have hhigh : |H|/A ≤ (d : ℝ)^(-8 : ℤ) :=
    abs_gramFiniteHighDefectDetectorMoment_at_cutoff_le hd hcal hγ0 hγ1 hn hdegree
  have hH : H/(A*r) ≤ 1/(16*(d : ℝ)^2) := by
    calc
      _=(H/A)/r := by rw [div_div]
      _ ≤ (|H|/A)/r := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (le_abs_self H) hA.le) hr0.le
      _ ≤ |H|/A := div_le_self (div_nonneg (abs_nonneg H) hA.le) hr
      _ ≤ (d : ℝ)^(-8 : ℤ) := hhigh
      _ ≤ _ := dimension_eighth_le_sixteenth_square hd
  have hm : (m : ℝ) ≤ (d : ℝ)^2 := by
    have hd0 : (d : ℝ)≠0 := by exact_mod_cast (by omega : d≠0)
    have hh := (div_le_iff₀ (sq_pos_of_ne_zero hd0)).mp
      (show (m : ℝ)/(d : ℝ)^2 ≤ 1 by linarith)
    simpa only [one_mul] using hh
  have hlead : 5*(m : ℝ)/r ≤ 1/(16*(d : ℝ)^2) :=
    finite_mp_leading_ratio_le (by omega : 80 ≤ d) hm hlarge
  apply (offdiagGram_window_failure_le_actual_signed_remainder hd hcal hγ0 hγ1 n).trans
  apply ENNReal.ofReal_le_ofReal
  rw [hsplit]
  change (5*(m : ℝ)+(L+H)/A)/r ≤ 1/(8*(d : ℝ)^2)+L/(A*r)
  calc
    _=5*(m : ℝ)/r+L/(A*r)+H/(A*r) := by
      field_simp [hA.ne',hr0.ne']
      ring
    _ ≤ 1/(16*(d : ℝ)^2)+L/(A*r)+1/(16*(d : ℝ)^2) :=
      add_le_add (add_le_add hlead (le_refl _)) hH
    _ = _ := by ring

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `marked_signed_reduction` -/

section

/-! # Only genuine marked low-defect configurations remain in the window

The exact actual low-defect sum splits by its actual attachment set.
The whole signed pure part has already been estimated through its family
bijection. No absolute coefficient bound is imposed on the marked part.
-/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse OriginalEstimatesProof

 noncomputable def gramActualMarkedLowTraceMoment (k d m D : ℕ) : ℝ :=
  if k=0 then 0 else ∑ A : GramMinimalConfiguration k,
    if 0 < gramDimensionDeficit A.1 ∧ gramDimensionDeficit A.1 < (D : ℤ) ∧
        gramIntrinsicCoreAttachments A.1≠∅ then gramMinimalColorWeight A d m else 0

 noncomputable def gramActualMarkedLowPolynomialMoment (d m D : ℕ) (p : ℝ[X]) : ℝ :=
  ∑ k∈Finset.range (p.natDegree+1),p.coeff k*gramActualMarkedLowTraceMoment k d m D

 theorem gramFiniteLowPositiveDefectTraceMoment_eq_pure_add_marked
    (k d m D : ℕ) (hD : 3 ≤ D) :
    gramFiniteLowPositiveDefectTraceMoment k d m D=
      gramActualPurePositiveTraceMoment k d m+gramActualMarkedLowTraceMoment k d m D := by
  by_cases hk : k=0
  · subst k
    simp [gramFiniteLowPositiveDefectTraceMoment,gramActualPurePositiveTraceMoment,
      gramActualMarkedLowTraceMoment]
  · rw [gramFiniteLowPositiveDefectTraceMoment,gramActualPurePositiveTraceMoment,
      gramActualMarkedLowTraceMoment,ite_eq_right hk,ite_eq_right hk,ite_eq_right hk,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A _
    by_cases ha : gramIntrinsicCoreAttachments A.1=∅
    · by_cases hp : 0 < gramDimensionDeficit A.1
      · obtain ⟨ell,hell,hcard⟩:=exists_gramPureCore_source_size A.1 A.2.val A.2.property
          (by omega) ha hp
        have he:=gramPureCoreSourceSlice_deficit_eq_two ell A (by omega) ⟨ha,hcard⟩
        have hl : gramDimensionDeficit A.1 < (D : ℤ):=by omega
        simp [hp,hl,ha]
      · simp [hp]
    · simp [ha]

 theorem gramFiniteLowPositiveDefectPolynomialMoment_eq_pure_add_marked
    (d m D : ℕ) (hD : 3 ≤ D) (p : ℝ[X]) :
    gramFiniteLowPositiveDefectPolynomialMoment d m D p=
      gramActualPurePositivePolynomialMoment d m p+gramActualMarkedLowPolynomialMoment d m D p := by
  unfold gramFiniteLowPositiveDefectPolynomialMoment
    gramActualPurePositivePolynomialMoment gramActualMarkedLowPolynomialMoment
  simp_rw [gramFiniteLowPositiveDefectTraceMoment_eq_pure_add_marked _ _ _ _ hD,mul_add]
  rw [Finset.sum_add_distrib]

 theorem eventually_offdiagGram_window_failure_le_marked_signed_defect (K : ℝ) :
    ∀ᶠ d : ℕ in atTop,∀ (m n : ℕ) (γ : ℝ),
      2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4 ≤ γ → γ ≤ 3/4 → 1 ≤ n →
      5005*Real.log (d : ℝ) ≤ n → (n : ℝ) ≤ K*Real.log (d : ℝ) →
      gaussianSample d m {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))}≤
      ENNReal.ofReal (3/(16*(d : ℝ)^2)+
        gramActualMarkedLowPolynomialMoment d m (finiteMPHighDefectCutoff K n)
          ((finiteMPOrthogonal (gramFiniteFeatureScale d) γ n)^2)/
          ((gramFiniteFeatureScale d*γ)^n*(1001/1000 : ℝ)^(2*n))) := by
  filter_upwards [eventually_ge_atTop (2000 : ℕ),
    eventually_gramActualPurePositiveDetector_ratio_le K] with d hd hp m n γ hcal hγ0 hγ1 hn hl hu
  have hm : 0 < m:=by
    by_contra hh
    have hm0 : m=0:=by omega
    simp only [hm0,Nat.cast_zero,zero_div,mul_zero] at hcal
    linarith
  have hPure:=hp m n γ hm hn hcal hγ0 hγ1 hl hu
  have hD : 3 ≤ finiteMPHighDefectCutoff K n:=by unfold finiteMPHighDefectCutoff;omega
  have hlow:=offdiagGram_window_failure_le_low_signed_defect hd hcal hγ0 hγ1 hn hl hu
  apply hlow.trans
  apply ENNReal.ofReal_le_ofReal
  rw [gramFiniteLowPositiveDefectPolynomialMoment_eq_pure_add_marked d m _ hD]
  have hscale:=finite_mp_scale_parameters hd hγ0 hγ1
  have hγ : 0 < γ:=by linarith
  have hden : 0 < (gramFiniteFeatureScale d*γ)^n*(1001/1000 : ℝ)^(2*n):=
    mul_pos (pow_pos (mul_pos hscale.1 hγ) _) (by positivity)
  have hPure' := (div_le_div_of_nonneg_right (le_abs_self _) hden.le).trans hPure
  rw [add_div]
  have hdR : (0 : ℝ) < d:=by exact_mod_cast (by omega : 0 < d)
  have he : 1/(8*(d : ℝ)^2)+1/(16*(d : ℝ)^2)=3/(16*(d : ℝ)^2):=by field_simp;ring
  linarith only [hPure',he]

end EllipsoidFitting.Graph.CompressedLiftGram

end
