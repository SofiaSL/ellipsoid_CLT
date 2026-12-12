import graph.offdiag.inverse_projection_energy
import graph.horizontal.mp_signed_graph_telescope
import graph.offdiag.lift
import graph.mp.long_cap_label_room

/-! # Actual vertical residual through the offdiagonal inverse

The finite identity retains the literal signed collision error, all three
terminal modes and the actual projected diagonal correction. The only
inverse-polynomial estimate below uses the genuine offdiagonal MP window.
-/

open Filter MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open CompressedLiftGram MPInverse VerticalInverse
  ProperRecursion WrapTelescope VerticalRawEvaluation

variable {d m : ℕ}

noncomputable def compressedInversePolynomialError (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (L : ℕ) (H : Mat d) : Mat d :=
  (1-γ)⁻¹ • offdiagLift v
    ((aeval (offdiagGram v) (mpInversePolynomial γ L)-(offdiagGram v)⁻¹)*ᵥ
      constraintMap v H)

theorem compressedInversePolynomialError_eq_lifted (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (L : ℕ) (H : Mat d) :
    compressedInversePolynomialError v γ L H=
      (1-γ)⁻¹ • SeedAlgebra.seedOffDiag
        (mpLiftedInverseError v γ L (offdiagGram v) H) := by
  change (1-γ)⁻¹ • offdiagProjection d (liftMap v
    ((aeval (offdiagGram v) (mpInversePolynomial γ L)-(offdiagGram v)⁻¹)*ᵥconstraintMap v H))=
      (1-γ)⁻¹ • offdiagProjection d
        (liftMap v ((aeval (offdiagGram v) (mpInversePolynomial γ L))*ᵥconstraintMap v H)-
          liftMap v ((offdiagGram v)⁻¹*ᵥconstraintMap v H))
  rw [Matrix.sub_mulVec,map_sub]

theorem compressedInverseCorrection_add_corrPrimal (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det)
    (γ : ℝ) (L : ℕ) (H : Mat d) :
    compressedInverseCorrection v γ L H+corrPrimal v γ H=
      compressedInversePolynomialError v γ L H-
        (1-γ)⁻¹ • projPerp v (offdiagInverseLiftDiagonal v H) := by
  rw [corrPrimal_eq_offdiag_inverse_and_diagonal v hG hM]
  simp only [compressedInverseCorrection,compressedInversePolynomialError,
    offdiagInverseProjection,LinearMap.comp_apply,Matrix.mulVecLin_apply,
    Matrix.sub_mulVec,map_sub]
  module

theorem rawVerticalLeading_add_corrPrimal_offdiag_identity (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (hγ : γ≠1) (hH : H∈horizontalSpace)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (L : ℕ)
    (hm : ∀ τ∈H.support,τ.squares+(L+2) ≤ m)
    (hG : IsUnit (offdiagGram v).det) (hM : IsUnit (gramMatrix v).det) :
    rawVerticalLeading v γ (L+2) H+corrPrimal v γ (evaluateFramed v H)=
      horizontalRawMPError H v γ (L+2)+rawMPTerminalCorrection v γ L (evaluateFramed v H)+
        compressedInversePolynomialError v γ L (evaluateFramed v H)-
          (1-γ)⁻¹ • projPerp v (offdiagInverseLiftDiagonal v (evaluateFramed v H)) := by
  rw [rawVerticalLeading_eq_compressedInverseCorrection H v γ hγ hH hcal L hm]
  have he:=compressedInverseCorrection_add_corrPrimal v hG hM γ L (evaluateFramed v H)
  linear_combination (norm := module) he

theorem rawVerticalLeading_add_corrPrimal_offdiag_window (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hH : H∈horizontalSpace) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (L : ℕ)
    (hm : ∀ τ∈H.support,τ.squares+(L+2) ≤ m)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) :
    rawVerticalLeading v γ (L+2) H+corrPrimal v γ (evaluateFramed v H)=
      horizontalRawMPError H v γ (L+2)+rawMPTerminalCorrection v γ L (evaluateFramed v H)+
        compressedInversePolynomialError v γ L (evaluateFramed v H)-
          (1-γ)⁻¹ • projPerp v (offdiagInverseLiftDiagonal v (evaluateFramed v H)) :=
  rawVerticalLeading_add_corrPrimal_offdiag_identity H v γ (by linarith) hH hcal L hm
    (isUnit_det_of_mp_window hγ hγ1 hG)
    (GramRankOne.gramMatrix_inverse_of_offdiag_window v hγ hγ1 hG).1

/-- The literal compressed inverse error costs a factor at most eight
through offdiagonal projection and the admissible scalar denominator. -/
theorem compressedInversePolynomialError_qfBound_of_lifted
    (v : Fin m → Fin d → ℝ) {γ R : ℝ} (hγ : γ ≤ 3/4) (hR : 0 ≤ R)
    (L : ℕ) (H : Mat d)
    (hE : QFBound (mpLiftedInverseError v γ L (offdiagGram v) H) R) :
    QFBound (compressedInversePolynomialError v γ L H) (8*R) := by
  have hpos : 0 < 1-γ:=by linarith
  have hc : |(1-γ)⁻¹| ≤ 4:=by
    rw [abs_of_pos (inv_pos.mpr hpos)]
    have h : (1 : ℝ)/(1-γ) ≤ 4:=(div_le_iff₀ hpos).mpr (by linarith)
    simpa only [one_div] using h
  rw [compressedInversePolynomialError_eq_lifted]
  apply ((qfBound_seedOffDiag hE).smul _).mono
  nlinarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR)]

/-- Genuine logarithmic inverse accuracy after its actual offdiagonal lift. -/
theorem eventually_compressedInversePolynomialError_failure_le (κ : ℝ) (hκ : 640 ≤ κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N : ℕ) (γ R : ℝ)
      (H : (Fin m → Fin d → ℝ) → Mat d),
      1/4 ≤ γ → γ ≤ 3/4 → 0 ≤ R → (m : ℝ) ≤ (d : ℝ)^2/2 →
      gaussianSample d m {v | QFBound (H v) R ∧ ¬QFBound
        (compressedInversePolynomialError v γ (mpLongInverseCap κ d N) (H v))
        (128*(1+R)/(d : ℝ)^2)} ≤
      gaussianSample d m {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))}+
          ENNReal.ofReal (1/(8*(d : ℝ)^2)) := by
  filter_upwards [eventually_mp_lifted_inverse_error_failure_le κ hκ] with d hd
  intro m N γ R H hγ hγ1 hR hm
  have hs : {v | QFBound (H v) R ∧ ¬QFBound
      (compressedInversePolynomialError v γ (mpLongInverseCap κ d N) (H v))
      (128*(1+R)/(d : ℝ)^2)} ⊆
      {v | QFBound (H v) R ∧ ¬QFBound
        (mpLiftedInverseError v γ (mpLongInverseCap κ d N) (offdiagGram v) (H v))
        (16*(1+R)/(d : ℝ)^2)} := by
    intro v hv
    refine ⟨hv.1,fun he=>hv.2 ?_⟩
    have h:=compressedInversePolynomialError_qfBound_of_lifted v hγ1
      (by positivity : (0 : ℝ) ≤ 16*(1+R)/(d : ℝ)^2)
      (mpLongInverseCap κ d N) (H v) he
    convert h using 1
    ring
  exact (measure_mono hs).trans (hd m N γ R offdiagGram H hγ hγ1 hR hm)

end EllipsoidFitting.Graph.HorizontalMPEvolution
