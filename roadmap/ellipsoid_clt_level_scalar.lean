import roadmap.ellipsoid_clt_row_frequency
import roadmap.ellipsoid_clt_section_characteristic

/-!
# A capped prefix at a fixed real level

The rows in a prefix are rescaled deterministically to recover a
standard capped cone. For a fresh row drawn under the original law,
completion of the radial square leaves the Gaussian precision unchanged.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped Matrix RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow
open RowVariation (tilt weightedPart rowScale realPrecision imagPrecision quadExp gaussianTransform)

variable {d m : ℕ}

/-! ## The cone and its rows -/

/-- The level-dependent rank-one direction, divided by d.
Paper: Coupling the pilot dimensions, Section 1. -/
def row (a : ℝ) (g : Fin d → ℝ) : Mat d :=
  ((Real.sqrt 2 * d)⁻¹ : ℝ) • (vecMulVec g g - (1 - a / (d : ℝ)) • (1 : Mat d))

def rowVector (a : ℝ) (g : Fin d → ℝ) := ofMat (row a g)

theorem continuous_rowVector (a : ℝ) : Continuous (@rowVector d a) := by
  unfold rowVector ofMat row vecMulVec
  fun_prop

theorem row_inner (a : ℝ) (g : Fin d → ℝ) (X : Mat d) :
    frobInner (row a g) X =
      (Real.sqrt 2 * d)⁻¹ * (g ⬝ᵥ (X *ᵥ g) - (1 - a / (d : ℝ)) * X.trace) := by
  have h : frobInner (vecMulVec g g) X = g ⬝ᵥ (X *ᵥ g) := by
    rw [frobInner, transpose_vecMulVec, vecMulVec_mul, trace_vecMulVec, dotProduct_mulVec,
      dotProduct_comm]
  rw [row, frobInner_smul_left, frobInner_comm, frobInner_sub_right,
    frobInner_comm X _, frobInner_comm X _, frobInner_smul_left, h, frobInner_one_left]

open private RowVariation.diff_sq from roadmap.ellipsoid_clt_row_gaussian

theorem row_sq (a : ℝ) (g : Fin d → ℝ) :
    let c := 1 - a / (d : ℝ)
    frobInner (row a g) (row a g) =
      ((radiusSq g)^2 - 2 * c * radiusSq g + (d : ℝ) * c^2) / (2 * (d : ℝ)^2) := by
  unfold row
  rw [frobInner_smul_left, frobInner_comm, frobInner_smul_left, RowVariation.diff_sq, ← mul_assoc,
    ← sq, inv_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact (div_eq_inv_mul _ _).symm

def scale (a : ℝ) (d : ℕ) := √((1-4/(d:ℝ))/(1-a/d))

def history (a : ℝ) (v : Fin m → Fin d → ℝ) := fun i => scale a d • v i

/-- Level a coded as a standard prefix at a rescaled history. The
formula for its rows holds when d exceeds both a and 4.
Paper: Coupling the pilot dimensions, Section 1. -/
def cone (a : ℝ) (v : Fin m → Fin d → ℝ) (l : ℕ) := prefixCone (history a v) l

theorem mem_cone {a : ℝ} (hd : 4 < (d:ℝ)) (ha : a < d)
    (v : Fin m → Fin d → ℝ) (l : ℕ) (x : MatE d) :
    x ∈ cone a v l ↔
      (toMat x).PosSemidef ∧
      (((10:ℝ)*(toMat x).trace) • (1:Mat d) - (d:ℝ) • toMat x).PosSemidef ∧
      ∀ i : Fin m, i.val < l →
        v i ⬝ᵥ (toMat x *ᵥ v i) = (1-a/(d:ℝ))*(toMat x).trace := by
  have hD : 0 < (d:ℝ) := by linarith
  have h4 : 0 < 1-4/(d:ℝ) := sub_pos.mpr ((div_lt_one hD).mpr hd)
  have hc : 0 < 1-a/d := sub_pos.mpr ((div_lt_one hD).mpr ha)
  rw [cone,mem_prefixCone]
  unfold InSectionCone
  refine and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun i => forall_congr' fun _ => ?_
  simp only [history,mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  rw [← mul_assoc,← sq,scale,Real.sq_sqrt (by positivity)]
  field_simp

theorem cone_four (hd : 4 < (d:ℝ)) (v : Fin m → Fin d → ℝ) (l : ℕ) :
    cone 4 v l = prefixCone v l :=
  SetLike.ext fun x => (mem_cone hd hd v l x).trans (mem_prefixCone v l x).symm

theorem cone_succ {a : ℝ} (hd : 4 < (d:ℝ)) (ha : a < d)
    (v : Fin m → Fin d → ℝ) (i : Fin m) :
    cone a v (i.val+1) = (cone a v i.val).cut (rowVector a (v i)) := by
  apply SetLike.ext
  intro x
  have hD : 0 < (d:ℝ) := by linarith
  have he : ⟪rowVector a (v i),x⟫ = 0 ↔
      v i ⬝ᵥ (toMat x *ᵥ v i) = (1-a/d)*(toMat x).trace := by
    rw [rowVector,real_inner_comm,inner_ofMat,frobInner_comm,row_inner,mul_eq_zero,or_iff_right (by positivity),sub_eq_zero]
  rw [SectionCone.mem_cut,mem_cone hd ha,mem_cone hd ha,he]
  constructor
  · rintro ⟨hp,hc,hr⟩
    exact ⟨⟨hp,hc,fun j hj => hr j (by omega)⟩,hr i (by omega)⟩
  rintro ⟨⟨hp,hc,hr⟩,hi⟩
  refine ⟨hp,hc,fun j hj => ?_⟩
  by_cases h : j.val < i.val
  · exact hr j h
  have heq : j = i := Fin.ext (by omega)
  exact heq.symm ▸ hi

/-! ## Square completion at a fixed level -/

def rowPair (a : ℝ) (X : Mat d) (g : Fin d → ℝ) := frobInner (row a g) X

def rowWeight (a : ℝ) (G : Mat d) (T : ℝ) (g : Fin d → ℝ) :=
  -(T*rowPair a G g) - T^2*frobInner (row a g) (row a g)/2

def rowTilt (a : ℝ) (X G : Mat d) (T : ℝ) :=
  tilt (standardPointLaw d) (rowPair a X) (rowWeight a G T)

def rowPart (a : ℝ) (X G : Mat d) (T : ℝ) :=
  weightedPart (standardPointLaw d) (rowPair a X) (rowWeight a G T)

def radialCenter (a : ℝ) (d : ℕ) := (d:ℝ) + (1-a/d)

def radialConstant (a : ℝ) (d : ℕ) (T : ℝ) :=
  (rowScale d*T)^2 * (radialCenter a d ^ 2 - d*(1-a/d)^2)/2

def tiltConstant (a : ℝ) (X G : Mat d) (T : ℝ) (z : ℂ) : ℂ :=
  radialConstant a d T - (rowScale d*(1-a/d):ℝ) * (z*X.trace - (T * G.trace:ℝ))

private theorem radial_completed (a : ℝ) (hd : 0 < d) (T : ℝ) (g : Fin d → ℝ) :
    -T^2 * frobInner (row a g) (row a g) / 2 =
      radialConstant a d T - T^2/(d:ℝ)*radiusSq g/2 -
        (rowScale d*T*(radiusSq g-radialCenter a d))^2/2 := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hs : rowScale d ^ 2 = (2*(d:ℝ)^2)⁻¹ := by
    rw [RowVariation.rowScale,inv_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  rw [row_sq,radialConstant,mul_pow,hs,mul_pow,mul_pow,hs]
  unfold radialCenter
  field_simp
  ring

open private RowVariation.quadExp_precision from roadmap.ellipsoid_clt_row_scalar

theorem tilt_integrand (a : ℝ) (hd : 0 < d) (X G : Mat d) (T : ℝ) (z : ℂ) (g : Fin d → ℝ) :
    Complex.exp (z * rowPair a X g + rowWeight a G T g) = Complex.exp (tiltConstant a X G T z) *
      (Complex.exp (-(↑(rowScale d*T*(g ⬝ᵥ g-radialCenter a d):ℝ) : ℂ)^2/2) *
        quadExp (realPrecision X G T z) (imagPrecision X z) g) := by
  have hw : rowWeight a G T g = -(T*rowPair a G g) +
      (radialConstant a d T - T^2/(d:ℝ)*radiusSq g/2 -
        (rowScale d*T*(radiusSq g-radialCenter a d))^2/2) := by
    rw [← radial_completed a hd, rowWeight]
    ring
  rw [hw,RowVariation.quadExp_precision,← Complex.exp_add,← Complex.exp_add,
    show g ⬝ᵥ g = radiusSq g by simp only [dotProduct,radiusSq,sq]]
  unfold rowPair tiltConstant
  rw [row_inner,row_inner,← RowVariation.rowScale]
  push_cast
  congr 1
  ring

theorem rowTilt_scalar (a : ℝ) (hd : 0 < d) (X G : Mat d) (T : ℝ) (z : ℂ)
    (h : (realPrecision X G T z).PosDef) :
    let q := rowScale d * T
    rowTilt a X G T z = Complex.exp (tiltConstant a X G T z) *
      ∫ s : ℝ, Complex.exp (-Complex.I * (q*radialCenter a d*s:ℝ)) *
        gaussianTransform (realPrecision X G T z)
          (imagPrecision X z - (2*q*s) • (1:Mat d)) ∂gaussianReal 0 1 := by
  intro q
  unfold rowTilt tilt
  simp_rw [tilt_integrand a hd]
  rw [integral_const_mul,RowVariation.scalar_representation h]

end EllipsoidFitting.CriticalCLT.Level
