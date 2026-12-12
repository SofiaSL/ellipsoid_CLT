import roadmap.ellipsoid_clt_empirical_schur

/-!
# Exposing an independent Gaussian row of the GOE

An orthogonal change of coordinates separates one row from the matrix
with this row and its column removed. It keeps the diagonal variance.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix WithLp
namespace EllipsoidFitting.CriticalCLT.Spectral.Green
open TighterWindow
variable {d : ℕ}

def turn (i : Fin d) (A : Mat d) : Mat d := Matrix.of fun j k =>
  if j = k then A j k else
    if j = i then (A j k + A k j)/√2 else
      if k = i then (A k j - A j k)/√2 else A j k

private theorem turn_pair (i : Fin d) (A : Mat d) (j k : Fin d) :
    turn i A j k ^ 2 + turn i A k j ^ 2 = A j k ^ 2 + A k j ^ 2 := by
  by_cases h : j = k
  · simp [turn,h]
  by_cases h' : j = i
  · subst j
    simp only [turn,of_apply,ite_eq_right h,ite_eq_right (Ne.symm h),ite_true,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  by_cases h'' : k = i
  · subst k
    simp only [turn,of_apply,ite_eq_right h,ite_eq_right (Ne.symm h),ite_true,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  simp [turn,h,h',h'',Ne.symm h]

private theorem norm_turn (i : Fin d) (A : Mat d) :
    ‖ofMat (turn i A)‖ = ‖ofMat A‖ := by
  have h := congrArg (fun f : Fin d → Fin d → ℝ => ∑ j, ∑ k, f j k)
    (funext fun j => funext fun k => turn_pair i A j k)
  simp only [Finset.sum_add_distrib] at h
  have he (B : Mat d) : (∑ j, ∑ k, B k j ^ 2) = ∑ j, ∑ k, B j k ^ 2 := sum_comm
  rw [he,he A] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_ofMat,norm_sq_ofMat,frobInner_eq_sum,frobInner_eq_sum]
  simp only [← sq]
  linarith only [h]

def rotation (i : Fin d) : MatE d →ₗᵢ[ℝ] MatE d where
  toFun g := ofMat (turn i (toMat g))
  map_add' x y := by
    ext ⟨j,k⟩
    change turn i (toMat x + toMat y) j k = turn i (toMat x) j k + turn i (toMat y) j k
    simp only [turn,of_apply,Matrix.add_apply]
    split_ifs <;> ring
  map_smul' a x := by
    ext ⟨j,k⟩
    change turn i (a • toMat x) j k = a * turn i (toMat x) j k
    simp only [turn,of_apply,Matrix.smul_apply,smul_eq_mul]
    split_ifs <;> ring
  norm_map' g := by change ‖ofMat (turn i (toMat g))‖ = ‖g‖; rw [norm_turn,ofMat_toMat]

def rotated (i : Fin d) (v : Fin d → Fin d → ℝ) := ofMat (turn i (Matrix.of v))

theorem rotated_law (i : Fin d) :
    MeasurePreserving (rotated i) (pilotLawMeasure d d) (stdGaussian (MatE d)) := by
  have hc : MeasurePreserving (MeasurableEquiv.curry (Fin d) (Fin d) ℝ)
      (stdGaussianOn (Fin d × Fin d)) (Measure.pi fun _ : Fin d => stdGaussianOn (Fin d)) :=
    ⟨(MeasurableEquiv.curry _ _ _).measurable, by
      simpa only [Measure.infinitePi_eq_pi] using
        Measure.infinitePi_map_curry (fun (_ : Fin d) (_ : Fin d) => gaussianReal 0 1)⟩
  have hg : MeasurePreserving (toLp 2) (stdGaussianOn (Fin d × Fin d)) (stdGaussian (MatE d)) :=
    ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  let e := (rotation i).toLinearIsometryEquiv rfl
  have he : MeasurePreserving e (stdGaussian (MatE d)) (stdGaussian (MatE d)) :=
    ⟨e.continuous.measurable,stdGaussian_map e⟩
  exact he.comp (hg.comp (hc.symm _))

def cut (i : Fin d) (v : Fin d → Fin d → ℝ) : Mat d := Matrix.of fun j k =>
  if j=i ∨ k=i then 0 else GOE.normalized (ofMat (Matrix.of v)) j k

theorem cut_sym (i : Fin d) (v : Fin d → Fin d → ℝ) : (cut i v).IsHermitian := by
  rw [IsHermitian,conjTranspose_eq_transpose_of_trivial]
  ext j k
  simp [cut,GOE.normalized,symPart,or_comm,add_comm]

theorem cut_zero (i : Fin d) (v : Fin d → Fin d → ℝ) (j) : cut i v j i = 0 := by simp [cut]

theorem cut_unchanged (i : Fin d) (v : Fin d → Fin d → ℝ) (x : Fin d → ℝ) :
    cut i (Function.update v i x) = cut i v := by
  ext j k
  by_cases h : j=i ∨ k=i
  · simp [cut,h]
  obtain ⟨hj,hk⟩ := not_or.mp h
  simp [cut,GOE.normalized,symPart,Function.swap,Function.update_of_ne,hj,hk]

theorem cut_meas (i : Fin d) : Measurable (cut i) := by
  apply Continuous.measurable
  apply continuous_pi; intro j
  apply continuous_pi; intro k
  simp only [cut,of_apply,GOE.normalized,symPart,toMat_ofMat,Matrix.smul_apply,Matrix.add_apply,
    transpose_apply,smul_eq_mul]
  split_ifs <;> fun_prop

theorem normalized_sym (g : MatE d) : (GOE.normalized g).IsHermitian := by
  rw [IsHermitian,conjTranspose_eq_transpose_of_trivial]
  simp [GOE.normalized,symPart,add_comm]

theorem rotated_cut (i : Fin d) (v : Fin d → Fin d → ℝ) :
    GOE.normalized (rotated i v) - cut i v =
      vecMulVec (axis i) (off (v i) i + (√2/√d*v i i) • axis i) +
      vecMulVec (off (v i) i) (axis i) := by
  have hd : 0 < d := Fin.pos i
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i
  · subst j; subst k
    simp [cut,GOE.normalized,symPart,rotated,turn,off,vecMulVec,Function.swap]
    ring
  · subst j
    simp [cut,GOE.normalized,symPart,rotated,turn,off,vecMulVec,Function.swap,hk,Ne.symm hk]
    field_simp
    ring
  · subst k
    simp [cut,GOE.normalized,symPart,rotated,turn,off,vecMulVec,Function.swap,hj,Ne.symm hj]
    field_simp
    ring
  · simp [cut,GOE.normalized,symPart,rotated,turn,off,vecMulVec,Function.swap,hj,hk]
    ring

end EllipsoidFitting.CriticalCLT.Spectral.Green
