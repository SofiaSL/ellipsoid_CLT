import Ellipsoid.CLT.haar_energy
import Ellipsoid.CLT.initial_uncap

/-! # Second moments from the initial energy CLT -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped Topology

namespace EllipsoidFitting.CriticalCLT
open EllipsoidFitting.TighterWindow

/-- The variational quadratic maximum on the PSD cone is the squared
support of the PSD ball for the same Gaussian input. -/
theorem projectionEnergy_eq_coneSup_sq {d : ℕ} (g : MatE d) :
    projectionEnergy 0 (symPart (toMat g)) = coneSup g ^ 2 := by
  let hS := symPart_isHermitian (toMat g)
  let p := fun i => max (hS.eigenvalues i) 0
  let q := fun i => max (-hS.eigenvalues i) 0
  let P := specMat hS p
  let Q := specMat hS q
  have he : symPart (toMat g) = P - Q := by
    have hdiff : (fun i => p i - q i) = hS.eigenvalues := by
      funext i
      unfold p q
      rcases le_total 0 (hS.eigenvalues i) with hi | hi
      · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
      · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_sub, neg_neg]
    unfold P Q
    rw [← specMat_sub, hdiff]
    exact eq_specMat_eigenvalues hS
  have hqp : frobInner Q P = 0 := by
    rw [frobInner_specMat]
    apply Finset.sum_eq_zero
    intro i _
    rcases le_total 0 (hS.eigenvalues i) with hi | hi
    · simp [q, neg_nonpos.mpr hi]
    · simp [p, hi]
  rw [coneSup_eq_posPart, Real.sq_sqrt (frobInner_self_nonneg _)]
  change _ = frobInner P P
  rw [projectionEnergy, he]
  simp only [stretchTrace, zero_mul, zero_smul, add_zero]
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨P, posSemidef_iff_loewnerLB_zero.mpr
      (loewnerLB_specMat hS fun i => le_max_right _ _), ?_⟩
    rw [frobInner_sub_left, hqp]
    ring
  · rintro _ ⟨X,hX,rfl⟩
    have hx : 0 ≤ frobInner Q X := frobInner_specMat_nonneg hS (fun _ => le_max_right _ _) hX
    have h := frobInner_self_nonneg (X-P)
    rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right, frobInner_comm X P] at h
    rw [frobInner_sub_left]
    linarith

theorem energyRV_eq_coneSup_sq {d : ℕ} (z : RowNoise d) :
    energyRV d 0 z = coneSup (initialProbe z) ^ 2 := by
  rw [energyRV, zero_div, ← projectionEnergy_eq_coneSup_sq]
  simp only [haarMatrix, canonicalGaussian, symPart, one_div]
  rfl

end EllipsoidFitting.CriticalCLT
