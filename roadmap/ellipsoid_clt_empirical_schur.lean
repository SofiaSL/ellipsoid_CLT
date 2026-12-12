import roadmap.ellipsoid_clt_empirical_rank

/-!
# The diagonal resolvent identity at a deleted GOE row

The minor is padded by a zero row and column. Its trace differs by at
most two inverse imaginary heights, by two rank-one updates.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
namespace EllipsoidFitting.CriticalCLT.Spectral.Green
open TighterWindow
variable {d : ℕ} {A B : Mat d} {z : ℂ}

def axis (i : Fin d) : Fin d → ℝ := Pi.single i 1
def off (x : Fin d → ℝ) (i : Fin d) := (√d)⁻¹ • (x - x i • axis i)

@[simp] theorem axis_at (i j : Fin d) : axis i j = if j=i then 1 else 0 := by
  simp [axis,Pi.single_apply]

@[simp] theorem axis_dot (i : Fin d) (x : CVec d) : col (axis i) ⬝ᵥ x = x i := by
  simp [dotProduct,col,apply_ite Complex.ofReal]

@[simp] theorem mv_axis (i : Fin d) (U : CMat d) (j) : (U *ᵥ col (axis i)) j = U j i := by
  simp [mulVec,dotProduct,col,apply_ite Complex.ofReal]

theorem resolved_axis {i : Fin d} (hB : B.IsHermitian) (hz : 0 < z.im) (hb : ∀ j, B j i = 0) :
    resolve B z *ᵥ col (axis i) = z⁻¹ • col (axis i) := by
  have hn : z ≠ 0 := fun h => hz.ne' (by simp [h])
  have hv : pencil B z *ᵥ col (axis i) = z • col (axis i) := by
    rw [pencil,sub_mulVec,smul_mulVec,one_mulVec]
    have he : embed B *ᵥ col (axis i) = 0 := by
      funext j; simp [hb]
    rw [he,sub_zero]
  rw [← inv_smul_smul₀ hn (resolve B z *ᵥ col (axis i)),← mulVec_smul,← hv,mulVec_mulVec,
    resolve_pencil hB hz,one_mulVec]

theorem resolved_row {i : Fin d} (hB : B.IsHermitian) (hz : 0 < z.im) (hb : ∀ j, B j i = 0)
    (x : CVec d) : (resolve B z *ᵥ x) i = z⁻¹ * x i := by
  have hD : (resolve B z)ᵀ = resolve B z := by
    have ht : (embed B)ᵀ = embed B := by
      change embed Bᵀ = _
      rw [(isHermitian_iff_isSymm.mp hB).eq]
    rw [resolve,transpose_nonsing_inv,pencil,transpose_sub,transpose_smul,transpose_one,ht]
  rw [← axis_dot i (resolve B z *ᵥ x),dotProduct_mulVec,← mulVec_transpose,hD,
    resolved_axis hB hz hb,smul_dotProduct,axis_dot,smul_eq_mul]

theorem off_quad {i : Fin d} (hB : B.IsHermitian) (hz : 0 < z.im) (hb : ∀ j, B j i = 0)
    (x : Fin d → ℝ) :
    quad (col (off x i)) (resolve B z) =
      (quad (col x) (resolve B z) - (x i : ℂ)^2*z⁻¹)/d := by
  have he : col (off x i) = ((√d:ℝ):ℂ)⁻¹ • (col x - (x i:ℂ) • col (axis i)) := by
    funext j; by_cases h : j = i <;> simp [off,col,h]
  have h : (((√d:ℝ):ℂ))^2 = d := by rw [← Complex.ofReal_pow,sq_sqrt (by positivity),
    Complex.ofReal_natCast]
  rw [he,quad,smul_dotProduct,mulVec_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,inv_pow,h,inv_mul_eq_div,mulVec_sub,mulVec_smul,resolved_axis hB hz hb,
    sub_dotProduct,smul_dotProduct,axis_dot]
  simp only [Pi.sub_apply,Pi.smul_apply,resolved_row hB hz hb,col,axis_at,ite_true,
    smul_eq_mul,Complex.ofReal_one,mul_one]
  change (col x ⬝ᵥ _ - _)/_ = _
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_comm _ (col (axis i)),
    axis_dot,smul_eq_mul,smul_eq_mul,quad]
  simp only [col]
  ring

theorem schur {i : Fin d} (hA : A.IsHermitian) (hB : B.IsHermitian) (hz : 0 < z.im)
    (hb : ∀ j, B j i = 0) {u : Fin d → ℝ} (hu : u i = 0)
    (a : ℝ) (he : A-B = vecMulVec (axis i) (u + a • axis i) + vecMulVec u (axis i)) :
    (z - a - quad (col u) (resolve B z)) * resolve A z i i = 1 := by
  let D := resolve B z
  let R := resolve A z
  let e := col (axis i)
  let y := col u
  let C := R *ᵥ e
  have hce : C i = resolve A z i i := mv_axis i _ _
  have h₀ : y i = 0 := by simp [y,col,hu]
  have hs : C = z⁻¹ • e +
      ((y ⬝ᵥ C + (a:ℂ)*C i) • (z⁻¹ • e) + C i • (D *ᵥ y)) := by
    have h := resolve_sub hA hB hz
    rw [he,map_add,embed_rank,embed_rank] at h
    have hy : col (u + a • axis i) = col u + (a:ℂ) • col (axis i) := by
      funext j; by_cases h : j=i <;> simp [col,h]
    rw [hy] at h
    have hv := congrArg (fun M => M *ᵥ col (axis i)) h
    rw [sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,add_mulVec,rank_mv,rank_mv,axis_dot,
      add_dotProduct,smul_dotProduct,axis_dot,smul_eq_mul,mulVec_add,mulVec_smul,mulVec_smul,
      resolved_axis hB hz hb] at hv
    exact sub_eq_iff_eq_add'.mp hv
  have hy : y ⬝ᵥ C = C i * quad y D := by
    have hye : y ⬝ᵥ e = 0 := (dotProduct_comm _ _).trans ((axis_dot _ _).trans h₀)
    conv_lhs => rw [hs]
    simp only [dotProduct_add,dotProduct_smul,hye,mul_zero,zero_add,quad,smul_eq_mul]
  have hi := congrFun hs i
  have hd : (D *ᵥ y) i = 0 := by rw [show D = resolve B z from rfl,resolved_row hB hz hb,h₀,mul_zero]
  have hei : e i = 1 := by simp [e,col]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hei,mul_one,hd,mul_zero,add_zero,hy] at hi
  have hn : z ≠ 0 := fun h => hz.ne' (by simp [h])
  field_simp [hn] at hi
  rw [← hce]
  change (z-a-quad y D)*C i = 1
  linear_combination hi

theorem row_trace_distance {i : Fin d} (hA : A.IsHermitian) (hB : B.IsHermitian) (hz : 0 < z.im)
    {u : Fin d → ℝ} (a : ℝ)
    (he : A-B = vecMulVec (axis i) (u + a • axis i) + vecMulVec u (axis i)) :
    ‖(resolve A z).trace - (resolve B z).trace‖ ≤ 2/z.im := by
  let q := u + (a/2) • axis i
  let P := q + axis i
  let M := q - axis i
  let C := B + (-(1/2):ℝ) • vecMulVec M M
  have hC : C.IsHermitian := by
    rw [IsHermitian,conjTranspose_eq_transpose_of_trivial]
    simp [C,transpose_vecMulVec,(isHermitian_iff_isSymm.mp hB).eq]
  have h₁ : A-C = (1/2:ℝ) • vecMulVec P P := by
    rw [show C = B + _ from rfl,← sub_sub,he]
    ext j k
    simp only [P,M,q,vecMulVec_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
      Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have h₂ : C-B = (-(1/2):ℝ) • vecMulVec M M := add_sub_cancel_left _ _
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (rank_trace_distance hA hC hz h₁) (rank_trace_distance hC hB hz h₂)).trans_eq
      (by ring))
end EllipsoidFitting.CriticalCLT.Spectral.Green
