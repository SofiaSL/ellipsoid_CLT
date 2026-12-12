import roadmap.ellipsoid_clt_empirical

/-!
# Spectral representation of a complex resolvent
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
namespace EllipsoidFitting.CriticalCLT.Spectral.Green
open TighterWindow
variable {d : ℕ} {A : Mat d} {z : ℂ}

abbrev CMat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev CVec (d : ℕ) := Fin d → ℂ
def embed : Mat d →+* CMat d := Complex.ofRealHom.mapMatrix
def col (x : Fin d → ℝ) : CVec d := fun i => (x i : ℂ)
def quad (x : CVec d) (U : CMat d) := x ⬝ᵥ (U *ᵥ x)
def pencil (A : Mat d) (z : ℂ) := z • (1 : CMat d) - embed A
def resolve (A : Mat d) (z : ℂ) := (pencil A z)⁻¹
def spec (hA : A.IsHermitian) (f : Fin d → ℂ) : CMat d :=
  embed (eigU hA) * diagonal f * embed (eigU hA)ᵀ

@[simp] theorem embed_apply (A : Mat d) (i j) : embed A i j = (A i j : ℂ) := rfl

theorem embed_smul (a : ℝ) (A : Mat d) : embed (a • A) = (a:ℂ) • embed A := by
  ext i j; simp

theorem embed_rank (x y : Fin d → ℝ) :
    embed (vecMulVec x y) = vecMulVec (col x) (col y) := by
  ext i j; simp [vecMulVec,col]

theorem embed_mv (A : Mat d) (x) :
    embed A *ᵥ col x = col (A *ᵥ x) := by
  funext i; simp [mulVec,dotProduct,col]

theorem resolve_meas (d : ℕ) (z : ℂ) : Measurable (fun A : Mat d => resolve A z) := by
  have he : Continuous (embed (d:=d)) := by
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    simp only [embed_apply]; fun_prop
  have hp : Continuous (fun A : Mat d => pencil A z) := continuous_const.sub he
  simp only [resolve,Matrix.inv_def,Ring.inverse_eq_inv]
  exact hp.matrix_det.measurable.inv.smul hp.matrix_adjugate.measurable

theorem spec_mul (hA : A.IsHermitian) (f g : Fin d → ℂ) :
    spec hA f * spec hA g = spec hA (fun i => f i*g i) := by
  unfold spec
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (embed (eigU hA)ᵀ) (embed (eigU hA)),
    ← map_mul,eigU_transpose_mul,map_one,Matrix.mul_one,Matrix.mul_assoc _ (diagonal f),
    diagonal_mul_diagonal]

theorem spec_trace (hA : A.IsHermitian) (f : Fin d → ℂ) :
    (spec hA f).trace = ∑ i, f i := by
  rw [spec,trace_mul_comm,← Matrix.mul_assoc,← map_mul,eigU_transpose_mul,map_one,
    Matrix.one_mul,trace_diagonal]

theorem spec_one (hA : A.IsHermitian) (c : ℂ) :
    spec hA (fun _ => c) = c • (1 : CMat d) := by
  unfold spec
  have h : diagonal (fun _ : Fin d => c) = c • (1 : CMat d) := by
    ext i j; by_cases h : i=j <;> simp [diagonal,h]
  rw [h,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,← map_mul,eigU_mul_transpose,map_one]

theorem spec_embedded (hA : A.IsHermitian) (f : Fin d → ℝ) :
    embed (specMat hA f) = spec hA (col f) := by
  unfold specMat spec
  rw [map_mul,map_mul]
  have hd : embed (diagonal f) = diagonal (col f) := by
    ext i j; by_cases h : i=j <;> simp [diagonal,h,col]
  rw [hd]

theorem spec_quad (hA : A.IsHermitian) (f : Fin d → ℂ) (x : Fin d → ℝ) :
    quad (col x) (spec hA f) = ∑ i, f i * (((eigU hA)ᵀ *ᵥ x) i : ℂ)^2 := by
  rw [quad,spec,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
  change embed (eigU hA)ᵀ *ᵥ col x ⬝ᵥ _ = _
  rw [embed_mv]
  unfold dotProduct
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal,col]
  ring

theorem spec_resolve {f : Fin d → ℝ} (hA : A.IsHermitian) (hz : 0 < z.im) :
    pencil (specMat hA f) z * spec hA (fun i => (z - f i)⁻¹) = 1 := by
  rw [pencil,spec_embedded,← spec_one hA]
  have h : spec hA (fun _ => z) - spec hA (col f) = spec hA (fun i => z - f i) := by
    unfold spec col
    rw [← Matrix.sub_mul,← Matrix.mul_sub,← diagonal_sub]
  rw [h,spec_mul]
  have hg : (fun i => (z - (f i:ℂ)) * (z - f i)⁻¹) = (fun _ : Fin d => (1:ℂ)) := by
    funext i; apply mul_inv_cancel₀
    intro he
    have hi := congrArg Complex.im he
    simp only [Complex.sub_im,Complex.ofReal_im,Complex.zero_im,sub_zero] at hi
    exact hz.ne' hi
  rw [hg,spec_one,one_smul]

theorem resolve_spec (hA : A.IsHermitian) (hz : 0 < z.im) :
    resolve A z = spec hA (fun i => (z - hA.eigenvalues i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  have h := spec_resolve (f:=hA.eigenvalues) hA hz
  rwa [← eq_specMat_eigenvalues] at h

theorem pencil_resolve (hA : A.IsHermitian) (hz : 0 < z.im) :
    pencil A z * resolve A z = 1 := by
  rw [resolve_spec hA hz]
  have h := spec_resolve (f:=hA.eigenvalues) hA hz
  rwa [← eq_specMat_eigenvalues] at h

theorem resolve_pencil (hA : A.IsHermitian) (hz : 0 < z.im) :
    resolve A z * pencil A z = 1 := mul_eq_one_comm.mp (pencil_resolve hA hz)

theorem resolve_trace (hA : A.IsHermitian) (hz : 0 < z.im) :
    (resolve A z).trace / d = stieltjes hA.eigenvalues z := by
  rw [resolve_spec hA hz,spec_trace]; rfl

theorem scaled_trace (hA : A.IsHermitian) (hz : 0 < z.im) :
    (resolve ((√2/√d) • A) z).trace / d = stieltjes (scaledEigen hA) z := by
  have he : (√2/√d) • A = specMat hA (scaledEigen hA) := by
    unfold scaledEigen
    rw [specMat_smul,← eq_specMat_eigenvalues]
  have h := Matrix.inv_eq_right_inv (spec_resolve (f:=scaledEigen hA) hA hz)
  rw [he,resolve,h,spec_trace]; rfl

end EllipsoidFitting.CriticalCLT.Spectral.Green
