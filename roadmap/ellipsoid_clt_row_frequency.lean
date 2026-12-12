import roadmap.ellipsoid_clt_row_expansion
import graph.offdiag.lift
import tighter.gaussian_design

/-!
# High-frequency damping of the rank-one transform

The logarithm of the modulus of the complex determinant controls the
squared Frobenius norm divided by one plus the squared operator norm.
This yields a uniform high-frequency bound that can be integrated
against the absolutely integrable Fourier inversion kernel.
-/

noncomputable section
open Matrix MeasureTheory ProbabilityTheory Real Set
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT
namespace RowVariation

variable {d : ℕ}

/-! ## Comparing norms before and after whitening -/

private theorem op_transpose (M : Mat d) : ‖Mᵀ‖ = ‖M‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]

private theorem op_square (M : Mat d) : ‖Mᵀ * M‖ = ‖M‖^2 := by
  rw [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose_mul_self,sq]

private theorem op_one : ‖(1:Mat d)‖ ≤ 1 := by
  rw [show (1:Mat d) = Matrix.diagonal (fun _ => (1:ℝ)) from rfl, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => norm_one.le

private theorem frob_left (M N : Mat d) :
    frobInner (M*N) (M*N) ≤ ‖M‖^2 * frobInner N N := by
  simp only [frobInner_eq_sum]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i j => N i j * N i j),Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => Graph.CompressedLiftGram.dotProduct_mulVec_self_le_l2_opNorm
    M (fun i => N i j)

private theorem frob_transpose (M : Mat d) : frobInner Mᵀ Mᵀ = frobInner M M := by
  simp only [frobInner_eq_sum,transpose_apply]
  rw [Finset.sum_comm]

private theorem frob_right (M N : Mat d) :
    frobInner (M*N) (M*N) ≤ ‖N‖^2 * frobInner M M := by
  rw [← frob_transpose,transpose_mul]
  simpa only [op_transpose,frob_transpose] using frob_left Nᵀ Mᵀ

private theorem congr_op (M L : Mat d) : ‖Lᵀ * M * L‖ ≤ ‖L‖^2 * ‖M‖ := by
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
    (norm_mul_le _ _) (norm_nonneg _)).trans_eq ?_)
  rw [op_transpose];ring

private theorem whiten_op {A L : Mat d} (ha : ‖1-A‖ ≤ 1/2) (hl : Lᵀ * A * L = 1) :
    ‖L‖^2 ≤ 2 := by
  have h := congr_op (1-A) L
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hl] at h
  have hh := norm_le_norm_sub_add (Lᵀ*L) (1:Mat d)
  rw [op_square] at hh
  linarith [mul_le_mul_of_nonneg_left ha (sq_nonneg ‖L‖),op_one (d := d)]

private theorem whiten_frob {A L : Mat d} (hA : A.IsHermitian) (ha : ‖1-A‖ ≤ 1/2)
    (hl : Lᵀ * A * L = 1) (B : Mat d) :
    frobInner B B ≤ 4 * frobInner (Lᵀ*B*L) (Lᵀ*B*L) := by
  let N := Lᵀ * A
  have hN : L * N = 1 := mul_eq_one_comm.mp (show N * L = 1 from hl)
  have h1 : Nᵀ * N = A := by
    have e : Aᵀ = A := by rw [← conjTranspose_eq_transpose_of_trivial,hA.eq]
    rw [show Nᵀ = A * L by unfold N;rw [transpose_mul,e,transpose_transpose],
      Matrix.mul_assoc,hN,Matrix.mul_one]
  have h2 : ‖N‖^2 ≤ 2 := by
    rw [← op_square,h1]
    have h := norm_le_norm_sub_add A (1:Mat d)
    rw [norm_sub_rev] at h
    linarith [op_one (d := d)]
  have h3 : Nᵀ * (Lᵀ * B * L) * N = B := by
    rw [← Matrix.mul_assoc _ _ L, ← Matrix.mul_assoc _ _ B, ← transpose_mul,
      hN,transpose_one,Matrix.one_mul, Matrix.mul_assoc,hN,Matrix.mul_one]
  let K := Lᵀ * B * L
  have hb : frobInner (Nᵀ*K*N) (Nᵀ*K*N) ≤ ‖N‖^2 * (‖Nᵀ‖^2 * frobInner K K) :=
    (frob_right _ _).trans (mul_le_mul_of_nonneg_left (frob_left _ _) (sq_nonneg _))
  rw [h3,op_transpose,← mul_assoc] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ‖N‖])
    (frobInner_self_nonneg _))

private theorem determinant_lower {A L B : Mat d} {b : Fin d → ℝ}
    (hA : A.IsHermitian) (ha : ‖1-A‖ ≤ 1/2) (hl : Lᵀ * A * L = 1)
    (hb : Lᵀ * B * L = diagonal b) :
    frobInner B B / (4*(1+4*‖B‖^2)) ≤ Real.log (∏ i, (1+b i^2)) := by
  have h1 : ∀ i, b i^2 ≤ 4*‖B‖^2 := by
    intro i
    have h := (norm_le_pi_norm b i)
    rw [Real.norm_eq_abs,← Matrix.l2_opNorm_diagonal,← hb] at h
    have hh := h.trans ((congr_op _ _).trans
      (mul_le_mul_of_nonneg_right (whiten_op ha hl) (norm_nonneg _)))
    simpa only [sq_abs,mul_pow,show (2:ℝ)^2 = 4 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg _) hh 2
  have h2 := whiten_frob hA ha hl B
  rw [hb] at h2
  unfold frobInner at h2
  rw [diagonal_transpose, diagonal_mul_diagonal,trace_diagonal] at h2
  have hf (i) : b i * b i / (1+4*‖B‖^2) ≤ Real.log (1+b i^2) := by
    rw [← sq]
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (add_le_add le_rfl (h1 i))).trans ?_
    apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity))
    exact le_of_eq (by field_simp;ring)
  rw [Real.log_prod (by intros;positivity)]
  refine (div_le_div_of_nonneg_right h2 (by positivity)).trans ?_
  rw [mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0), Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => hf i

/-- Uniform determinant damping from the two norms of the imaginary
precision. The estimate does not require counting large eigenvalues.
Paper: Successive sections, Section 3, determinant bound for Fourier tails. -/
theorem gaussianTransform_decay {A B : Mat d} (hA : A.PosDef) (hB : B.IsHermitian)
    (ha : ‖1-A‖ ≤ 1/2) :
    ‖gaussianTransform A B‖ ≤ ‖gaussianTransform A 0‖ *
      Real.exp (-(frobInner B B / (16*(1+4*‖B‖^2)))) := by
  obtain ⟨L,b,_,hl,hb,h⟩ := gaussianTransform_damping hA hB
  have hu := determinant_lower hA.isHermitian ha hl hb
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [mul_pow, ← h, mul_assoc,← Real.exp_nat_mul,
    ← Real.exp_log (show 0 < ∏ i, (1+b i^2) from Finset.prod_pos (fun i _ => by positivity)),
    ← Real.exp_add]
  refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr ?_)
  norm_num
  linarith [show frobInner B B / (4*(1+4*‖B‖^2)) =
    4*(frobInner B B / (16*(1+4*‖B‖^2))) by field_simp; ring]

/-! ## Norm bounds on the Fourier and auxiliary normal frequencies -/

open TighterWindow

private theorem ofMat_one : ‖ofMat (1:Mat d)‖ = Real.sqrt d := by
  rw [← Real.sqrt_sq (norm_nonneg (ofMat (1:Mat d))),norm_sq_ofMat]
  simp [frobInner]

private theorem rowScale_sq (hd : 0 < d) : (rowScale d * d)^2 = 1/2 := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [rowScale,mul_pow,inv_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  field_simp

private theorem imaginary_frob (hd : 0 < d) {X : Mat d} {T s : ℝ} {z : ℂ}
    (hx : ‖ofMat X‖ = d) (ht : 2 * |T| * |s| ≤ |z.im| * Real.sqrt d) :
    z.im^2/2 ≤ frobInner (imagPrecision X z - (2*(rowScale d*T)*s) • (1:Mat d))
      (imagPrecision X z - (2*(rowScale d*T)*s) • (1:Mat d)) := by
  have hq : 0 ≤ rowScale d := by unfold rowScale;positivity
  let a := -2*rowScale d*z.im
  let b := 2*(rowScale d*T)*s
  rw [← norm_sq_ofMat]
  change _ ≤ ‖a • ofMat X - b • ofMat (1:Mat d)‖^2
  have h := norm_le_norm_sub_add (a • ofMat X) (b • ofMat (1:Mat d))
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hx,ofMat_one] at h
  have hu : |b| * Real.sqrt d ≤ rowScale d * |z.im| * d := by
    unfold b
    simp only [abs_mul,abs_of_nonneg hq,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have he := mul_le_mul_of_nonneg_right ht (mul_nonneg hq (Real.sqrt_nonneg d))
    rw [show |z.im| * Real.sqrt d*(rowScale d*Real.sqrt d) = rowScale d * |z.im| * d by
      rw [show |z.im| * Real.sqrt d*(rowScale d*Real.sqrt d) =
        rowScale d * |z.im| * (Real.sqrt d)^2 by ring,Real.sq_sqrt (by positivity)]] at he
    linarith
  have ha : |a| = 2*rowScale d * |z.im| := by
    unfold a; rw [abs_mul, abs_mul,abs_neg,abs_of_nonneg hq,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [ha] at h
  have hl : rowScale d*d * |z.im| ≤ ‖a • ofMat X - b • ofMat (1:Mat d)‖ := by linarith
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hl 2)
  rw [mul_pow,rowScale_sq hd,sq_abs]; linarith

private theorem imaginary_op (hd : 0 < d) {X : Mat d} {T s : ℝ} {z : ℂ}
    (hx : ‖X‖ ≤ 10*Real.sqrt d) (ht : 2 * |T| * |s| ≤ |z.im| * Real.sqrt d) :
    ‖imagPrecision X z - (2*(rowScale d*T)*s) • (1:Mat d)‖^2 ≤ 242*z.im^2/d := by
  have hq : 0 ≤ rowScale d := by unfold rowScale;positivity
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hu : ‖imagPrecision X z - (2*(rowScale d*T)*s) • (1:Mat d)‖ ≤
      22 * rowScale d * |z.im| * Real.sqrt d := by
    refine (norm_sub_le _ _).trans ?_
    rw [imagPrecision,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    simp only [abs_mul,abs_neg,abs_of_nonneg hq,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h1 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*rowScale d * |z.im|)
    have h2 := mul_le_mul_of_nonneg_left (op_one (d := d))
      (by positivity : 0 ≤ 2*(rowScale d * |T|) * |s|)
    linarith [mul_le_mul_of_nonneg_left ht hq,
      show 0 ≤ rowScale d * |z.im| * Real.sqrt d by positivity]
  apply (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans
  rw [mul_pow,mul_pow,mul_pow,sq_abs,Real.sq_sqrt (by positivity),le_div_iff₀ hd']
  have h := rowScale_sq hd
  rw [mul_pow] at h
  exact le_of_eq (by linear_combination 484*z.im^2*h)

private theorem decay_arithmetic {p u D x y : ℝ} (hp : 0 ≤ p) (hu : p ≤ |u|)
    (hD : 0 < D) (hd : p^2 ≤ D) (hx : u^2/2 ≤ x) (hy : y^2 ≤ 242*u^2/D) :
    p^2/32000 ≤ x / (16*(1+4*y^2)) := by
  have h1 : p^2 ≤ u^2 := by simpa using pow_le_pow_left₀ hp hu 2
  have h2 : p^2*y^2 ≤ 242*u^2 := by
    have h := (le_div_iff₀ hD).mp hy
    nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg y)]
  rw [le_div_iff₀ (by positivity)]
  linarith [sq_nonneg u]

theorem gaussianTransform_frequency (hd : 0 < d) {A X : Mat d} (hA : A.PosDef)
    (ha : ‖1-A‖ ≤ 1/2) (hX : X.IsHermitian) (hf : ‖ofMat X‖ = d)
    (hx : ‖X‖ ≤ 10*Real.sqrt d) {p T s : ℝ} {z : ℂ}
    (hp : 0 ≤ p) (hdp : p^2 ≤ d) (hu : p ≤ |z.im|)
    (ht : 2 * |T| * |s| ≤ |z.im| * Real.sqrt d) :
    ‖gaussianTransform A (imagPrecision X z - (2*(rowScale d*T)*s) • (1:Mat d))‖ ≤
      ‖gaussianTransform A 0‖ * Real.exp (-(p^2/32000)) := by
  refine (gaussianTransform_decay hA (shifted_imaginary_hermitian hX z _) ha).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (decay_arithmetic
    hp hu (by exact_mod_cast hd) hdp (imaginary_frob hd hf ht) (imaginary_op hd hx ht))))
    (norm_nonneg _)

/-! ## The integrated high-frequency estimate -/

/-- Normalizing constant of the real quadratic tilt, including the
constant from completing the radial square. -/
def rowNormalizer (X G : Mat d) (T a : ℝ) : ℝ :=
  Real.exp (tiltConstant X G T a).re *
    ‖gaussianTransform (realPrecision X G T a) 0‖

theorem rowNormalizer_eq (X G : Mat d) (T : ℝ) (z : ℂ) :
    rowNormalizer X G T z.re = Real.exp (tiltConstant X G T z).re *
      ‖gaussianTransform (realPrecision X G T z) 0‖ := by
  simp [rowNormalizer,tiltConstant,realPrecision, Complex.mul_re]

/-- A pointwise high-frequency estimate, uniform all the way to infinity.
It can be used directly with the absolutely integrable inversion kernel.
Paper: Successive sections, Section 3, Fourier tail after (6). -/
theorem rowTilt_frequency (hd : 0 < d) (X G : Mat d) (T : ℝ) (z : ℂ)
    (hX : X.IsHermitian) (hf : ‖ofMat X‖ = d) (hx : ‖X‖ ≤ 10*Real.sqrt d)
    (hA : (realPrecision X G T z).PosDef) (ha : ‖1-realPrecision X G T z‖ ≤ 1/2)
    {p R : ℝ} (hp : 0 ≤ p) (hdp : p^2 ≤ d) (hu : p ≤ |z.im|) (hR : 0 ≤ R)
    (ht : 2 * |T| * R ≤ p * Real.sqrt d) :
    ‖rowTilt X G T z‖ ≤ rowNormalizer X G T z.re *
      (Real.exp (-(p^2/32000)) + 2*Real.exp (-R^2/2)) := by
  let A := realPrecision X G T z
  let q := rowScale d*T
  let f := fun s : ℝ => Complex.exp (-Complex.I * (q*radialCenter d*s:ℝ)) *
        gaussianTransform A (imagPrecision X z - (2*q*s) • (1:Mat d))
  let M := ‖gaussianTransform A 0‖
  let μ := gaussianReal 0 1
  have hc (s) (hs : s ∈ Icc (-R) R) : ‖f s‖ ≤ M * Real.exp (-(p^2/32000)) := by
    have hu' : 2 * |T| * |s| ≤ |z.im| * Real.sqrt d :=
      (mul_le_mul_of_nonneg_left (abs_le.mpr hs) (by positivity : 0 ≤ 2 * |T|)).trans
        (ht.trans (mul_le_mul_of_nonneg_right hu (by positivity)))
    simp only [f,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.I_re,
      neg_zero,zero_mul,Complex.ofReal_im,mul_zero,sub_zero,Real.exp_zero,one_mul]
    exact gaussianTransform_frequency hd hA ha hX hf hx hp hdp hu hu'
  have hm : ‖∫ s in Icc (-R) R, f s ∂μ‖ ≤ M * Real.exp (-(p^2/32000)) := by
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hc).trans ?_
    exact mul_le_of_le_one_right (by unfold M;positivity)
      ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  have hh := scalar_transform_tail hA (imagPrecision X z) q (radialCenter d) hR
  rw [rowTilt_scalar hd X G T z hA,norm_mul,Complex.norm_exp,rowNormalizer_eq]
  change _ * ‖∫ s, f s ∂μ‖ ≤ _ * M * _
  rw [mul_assoc, mul_add M, add_comm (M * _)]
  exact mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add _ _).trans (add_le_add hh hm))
    (Real.exp_pos _).le

end RowVariation
end EllipsoidFitting.CriticalCLT
