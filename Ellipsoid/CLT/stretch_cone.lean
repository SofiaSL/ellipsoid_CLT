import Ellipsoid.CLT.cone_loss
import Ellipsoid.CLT.haar_energy
import Ellipsoid.CLT.initial_uncap

/-! # The stretched PSD cone in the ambient Gaussian coordinates -/

noncomputable section
open Matrix WithLp
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT
open TighterWindow

variable {d : ℕ}

open private haar_traceAxis_unit from Ellipsoid.CLT.haar_energy

theorem stretchTrace_axis (hd : 0 < d) (a : ℝ) (X : Mat d) :
    frobInner (traceAxis d) (stretchTrace a X) = (1+a) * frobInner (traceAxis d) X := by
  rw [stretchTrace, frobInner_add_right, frobInner_smul_right, haar_traceAxis_unit hd]
  ring

theorem stretchTrace_symmetric (a : ℝ) {X : Mat d} (hX : X.IsSymm) :
    (stretchTrace a X).IsSymm :=
  hX.add ((isSymm_one.smul _).smul _)

private theorem stretchTrace_inv {a b : ℝ} (h : b+a*(1+b) = 0) (X : Mat d) :
    stretchTrace a (stretchTrace b X) = X := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · exact Subsingleton.elim _ _
  rw [stretchTrace, stretchTrace_axis hd, stretchTrace, add_assoc, ← add_smul,
    ← mul_assoc, ← add_mul, h, zero_mul, zero_smul, add_zero]

private theorem continuous_stretchTrace (a : ℝ) : Continuous (stretchTrace (d := d) a) := by
  unfold stretchTrace
  simp_rw [frobInner_eq_sum]
  fun_prop

private theorem closed_stretched (a : ℝ) (ha : 0 < 1+a) :
    IsClosed {g : MatE d | ∃ X : Mat d, X.PosSemidef ∧ g = ofMat (stretchTrace a X)} := by
  let b := -a/(1+a)
  have inv1 : b+a*(1+b) = 0 := by unfold b; field_simp; ring
  have inv2 : a+b*(1+a) = 0 := by unfold b; rw [div_mul_cancel₀ _ ha.ne']; ring
  have he : {g : MatE d | ∃ X : Mat d, X.PosSemidef ∧ g = ofMat (stretchTrace a X)} =
      (fun g => stretchTrace b (toMat g)) ⁻¹' {X | X.PosSemidef} := by
    ext g
    constructor
    · rintro ⟨X,hX,rfl⟩
      change (stretchTrace b (toMat (ofMat _))).PosSemidef
      rwa [toMat_ofMat, stretchTrace_inv inv2]
    · intro hg
      exact ⟨stretchTrace b (toMat g), hg, by rw [stretchTrace_inv inv1, ofMat_toMat]⟩
  rw [he]
  exact isClosed_setOfPred_posSemidef.preimage
    ((continuous_stretchTrace b).comp continuous_toMat)

theorem stretchTrace_add (a : ℝ) (X Y : Mat d) :
    stretchTrace a (X+Y) = stretchTrace a X + stretchTrace a Y := by
  rw [stretchTrace, stretchTrace, stretchTrace, frobInner_add_right, mul_add, add_smul]
  abel

theorem stretchTrace_smul (a r : ℝ) (X : Mat d) :
    stretchTrace a (r • X) = r • stretchTrace a X := by
  rw [stretchTrace, stretchTrace, frobInner_smul_right, smul_add, smul_smul, mul_left_comm]

theorem stretchTrace_zero (a : ℝ) : stretchTrace a (0 : Mat d) = 0 := by
  simpa using stretchTrace_smul a 0 (0 : Mat d)

/-- The positive semidefinite cone with trace multiplier 1+a. -/
def stretchedCone (a : ℝ) (ha : 0 < 1+a) : SectionCone (MatE d) where
  carrier := {g | ∃ X : Mat d, X.PosSemidef ∧ g = ofMat (stretchTrace a X)}
  zero_mem := ⟨0, PosSemidef.zero, by rw [stretchTrace_zero]; rfl⟩
  closed := closed_stretched a ha
  convex := by
    rintro _ ⟨X,hX,rfl⟩ _ ⟨Y,hY,rfl⟩ r s hr hs _
    refine ⟨r • X + s • Y, (hX.smul hr).add (hY.smul hs), ?_⟩
    rw [stretchTrace_add, stretchTrace_smul, stretchTrace_smul]
    rfl
  smul_mem := by
    rintro _ ⟨X,hX,rfl⟩ r hr
    refine ⟨r • X,hX.smul hr,?_⟩
    rw [stretchTrace_smul]
    rfl

theorem mem_stretchedCone (a : ℝ) (ha : 0 < 1+a) (g : MatE d) :
    g ∈ stretchedCone a ha ↔ ∃ X : Mat d, X.PosSemidef ∧ g = ofMat (stretchTrace a X) :=
  Iff.rfl

theorem stretchedCone_energy (a : ℝ) (ha : 0 < 1+a) (z : RowNoise d) :
    (stretchedCone a ha).energy (initialProbe z) = projectionEnergy a (haarMatrix z) := by
  have h (X : Mat d) (hX : X.PosSemidef) :
      ⟪initialProbe z,ofMat (stretchTrace a X)⟫ = frobInner (haarMatrix z) (stretchTrace a X) := by
    rw [inner_ofMat, ← frobInner_symPart _
      (stretchTrace_symmetric a (isHermitian_iff_isSymm.mp hX.isHermitian))]
    simp only [haarMatrix, canonicalGaussian, symPart, one_div]
    rfl
  unfold SectionCone.energy RowVariation.energy projectionEnergy
  congr 1
  ext q
  constructor
  · rintro ⟨_,⟨X,hX,rfl⟩,rfl⟩
    exact ⟨X,hX,by rw [h X hX, norm_sq_ofMat]⟩
  · rintro ⟨X,hX,rfl⟩
    exact ⟨ofMat (stretchTrace a X),⟨X,hX,rfl⟩,by rw [h X hX, norm_sq_ofMat]⟩

end EllipsoidFitting.CriticalCLT
