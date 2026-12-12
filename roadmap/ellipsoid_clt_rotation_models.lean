import roadmap.ellipsoid_clt_orbit
import roadmap.ellipsoid_clt_pilot_tails
import tighter.features_regularity
import tighter.gaussian_design

/-!
# Orthogonal invariance for the two last-block ensembles

Simultaneous conjugation rotates each independent Gaussian vector. On the
Gaussian matrix side, conjugation is an isometry of the ambient Frobenius
space and commutes with the symmetric projection and polynomial correction.
-/

noncomputable section
open Matrix MeasureTheory ProbabilityTheory Real
namespace EllipsoidFitting.CriticalCLT.Spectral
open TighterWindow
variable {d m : ℕ}

lemma rot_mul (U : Rot d) : U.val * U.valᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp U.property
lemma rot_mul' (U : Rot d) : U.valᵀ * U.val = 1 := mul_eq_one_comm.mp (rot_mul U)

theorem conjugate_sub (U : Rot d) (X Y : Mat d) :
    conjugate U (X-Y) = conjugate U X - conjugate U Y := by
  simp only [conjugate,Matrix.mul_sub,Matrix.sub_mul]

theorem conjugate_one (U : Rot d) : conjugate U 1 = 1 := by
  rw [conjugate,Matrix.mul_one,rot_mul']

theorem conjugate_product (U : Rot d) (A B : Mat d) :
    conjugate U (A*B) = conjugate U A * conjugate U B := by
  simp only [conjugate, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U.val U.valᵀ,rot_mul, Matrix.one_mul]

theorem conjugate_transpose (U : Rot d) (A : Mat d) :
    conjugate U Aᵀ = (conjugate U A)ᵀ := by
  simp only [conjugate, transpose_mul,transpose_transpose,Matrix.mul_assoc]

theorem conjugate_trace (U : Rot d) (A : Mat d) : (conjugate U A).trace = A.trace := by
  rw [conjugate,Matrix.trace_mul_comm,← Matrix.mul_assoc,rot_mul,Matrix.one_mul]

theorem conjugate_frob (U : Rot d) (A B : Mat d) :
    frobInner (conjugate U A) (conjugate U B) = frobInner A B := by
  rw [frobInner, ← conjugate_transpose, ← conjugate_product, conjugate_trace]
  rfl

/-- Weighted translated rank-one matrices in the normalization of the paper. -/
def sampleMatrix (w : Fin m → ℝ) (c : ℝ) (v : Fin m → Fin d → ℝ) :=
  ∑ i, (w i / √2) • (vecMulVec (v i) (v i) - c • (1 : Mat d))

theorem sample_invariant (d : ℕ) (w : Fin m → ℝ) (c : ℝ) :
    Invariant (pilotLawMeasure d m) (sampleMatrix w c) := by
  intro U
  have hp : MeasurePreserving (fun g : Fin d → ℝ => U.valᵀ *ᵥ g)
      (standardPointLaw d) (standardPointLaw d) :=
    ⟨(Continuous.matrix_mulVec continuous_const continuous_id).measurable,
      stdGaussianPi_map_mulVec _ (by rw [transpose_transpose,rot_mul])⟩
  refine ⟨fun v i => U.valᵀ *ᵥ v i,measurePreserving_pi _ _ (fun _ => hp),?_⟩
  intro v
  have he (x : Fin d → ℝ) : conjugate U (vecMulVec x x) =
      vecMulVec (U.valᵀ *ᵥ x) (U.valᵀ *ᵥ x) := by
    rw [conjugate,mul_vecMulVec,vecMulVec_mul,← mulVec_transpose]
  have hs (f : Fin m → Mat d) : conjugate U (∑ i, f i) = ∑ i, conjugate U (f i) := by
    simp only [conjugate,Finset.mul_sum,Finset.sum_mul]
  simp only [sampleMatrix,hs,conjugate_smul,conjugate_sub,he,conjugate_one]

private def rotateRaw (U : Rot d) : MatE d →ₗᵢ[ℝ] MatE d where
  toFun X := ofMat (conjugate U (toMat X))
  map_add' X Y := by
    change ofMat (conjugate U (toMat X + toMat Y)) = _
    rw [conjugate_add]
    rfl
  map_smul' a X := by
    change ofMat (conjugate U (a • toMat X)) = _
    rw [conjugate_smul]
    rfl
  norm_map' X := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖ofMat (conjugate U (toMat X))‖^2 = _
    rw [norm_sq_ofMat,conjugate_frob,← norm_sq_ofMat,ofMat_toMat]

theorem goe_invariant (d : ℕ) :
    Invariant (stdGaussian (MatE d)) (fun X => symPart (toMat X)) := by
  intro U
  let e := (rotateRaw U).toLinearIsometryEquiv rfl
  refine ⟨e,⟨e.continuous.measurable,stdGaussian_map e⟩,?_⟩
  intro X
  change symPart (toMat (ofMat (conjugate U (toMat X)))) = _
  simp only [toMat_ofMat,symPart,conjugate_smul,conjugate_add,conjugate_transpose]

def centerSpectrum (X : Mat d) := X - (X.trace / d) • (1 : Mat d)

/-- The first two perturbations of the semicircle quantile.
Paper: Completing a narrow pilot cone, Section 3, equation (6). -/
def corrected (q p : ℝ) (G : Mat d) :=
  let H := √(2 / (d:ℝ)) • G
  G + (q * √((d:ℝ)/2)/3) • (H*H - 1) + (p * √((d:ℝ)/2)/4) • (H*H*H - (2:ℝ) • H)

theorem center_conjugate (U : Rot d) (A : Mat d) :
    centerSpectrum (conjugate U A) = conjugate U (centerSpectrum A) := by
  rw [centerSpectrum,centerSpectrum,conjugate_trace,conjugate_sub,conjugate_smul,conjugate_one]

theorem corrected_invariant (d : ℕ) (q p : ℝ) :
    Invariant (stdGaussian (MatE d)) (fun X => centerSpectrum (corrected q p (symPart (toMat X)))) := by
  apply (goe_invariant d).map (f := fun G => centerSpectrum (corrected q p G))
  intro U A
  have he : corrected q p (conjugate U A) = conjugate U (corrected q p A) := by
    simp only [corrected,conjugate_sub,conjugate_smul,conjugate_one,conjugate_add,conjugate_product]
  rw [he,center_conjugate]

theorem shifted_invariant (d : ℕ) (w : Fin m → ℝ) (c : ℝ) :
    Invariant (pilotLawMeasure d m) (fun v => centerSpectrum (sampleMatrix w c v)) :=
  (sample_invariant d w c).map center_conjugate

theorem trace_centerSpectrum (hd : 0 < d) (A : Mat d) : (centerSpectrum A).trace = 0 := by
  simp only [centerSpectrum,trace_sub,trace_smul,smul_eq_mul,trace_one,Fintype.card_fin,
    div_mul_cancel₀ _ (by positivity : (d:ℝ) ≠ 0),sub_self]

end EllipsoidFitting.CriticalCLT.Spectral
