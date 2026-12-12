import roadmap.ellipsoid_clt_row_resolvent

/-!
# Complex matrix tests for typical Gaussian probes

Transfer both families of moment estimates to the complex matrices in
the row expansion. The direction may depend arbitrarily on the probe,
which allows a shifted objective in the projection.
-/

noncomputable section
open Real Matrix
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT
open TighterWindow Graph.OriginalEstimatesProof RowVariation
namespace Spectral

variable {d : ℕ}

open private PilotWidth.norm_eigenvalues from roadmap.ellipsoid_clt_row_shift
open private RowVariation.coe_trace from roadmap.ellipsoid_clt_row_expansion

/-! ## Norms and traces of complexifications -/

theorem complexHermitian {A : Mat d} (ha : A.IsHermitian) :
    (Complex.ofRealHom.mapMatrix A).IsHermitian :=
  ha.map Complex.ofReal (by intro r;simp)

theorem coe_smul_matrix (a : ℝ) (A : Mat d) :
    Complex.ofRealHom.mapMatrix (a • A) = (a:ℂ) • Complex.ofRealHom.mapMatrix A := by
  ext i j
  simp

private theorem coe_star_matrix (A : Mat d) :
    Complex.ofRealHom.mapMatrix Aᵀ = star (Complex.ofRealHom.mapMatrix A) := by
  ext i j
  simp

theorem coe_norm_matrix {A : Mat d} (h : A.IsHermitian) :
    ‖Complex.ofRealHom.mapMatrix A‖ = ‖A‖ := by
  let B := Complex.ofRealHom.mapMatrix (eigU h)
  have hu : B ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    unfold B
    rw [← coe_star_matrix,← map_mul,← conjTranspose_eq_transpose_of_trivial]
    have he : (eigU h)ᴴ * eigU h = 1 := Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.property
    rw [he,map_one]
  let U : Matrix.unitaryGroup (Fin d) ℂ := ⟨B,hu⟩
  have hd : Complex.ofRealHom.mapMatrix (Matrix.diagonal h.eigenvalues) =
      Matrix.diagonal (fun i => (h.eigenvalues i:ℂ)) := by
    ext i j
    by_cases he : i = j <;> simp [he]
  conv_lhs => rw [eq_specMat_eigenvalues h,specMat,map_mul,map_mul,coe_star_matrix,hd]
  change ‖(U : CMat d) * Matrix.diagonal (fun i => (h.eigenvalues i:ℂ)) *
    ((star U : Matrix.unitaryGroup (Fin d) ℂ) : CMat d)‖ = _
  rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal,PilotWidth.norm_eigenvalues h]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun i => by rw [Complex.norm_real];exact norm_le_pi_norm _ _))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => by
      rw [← Complex.norm_real];exact norm_le_pi_norm (fun i => (h.eigenvalues i:ℂ)) i))

def complexProbe (g : MatE d) : CMat d := Complex.ofRealHom.mapMatrix (GOE.normalized g)

theorem normalized_hermitian (g : MatE d) : (GOE.normalized g).IsHermitian := by
  rw [GOE.normalized_probe]
  exact (probe_symmetric _).smul (IsSelfAdjoint.all _)

theorem probeHermitian (g : MatE d) : (complexProbe g).IsHermitian :=
  complexHermitian (normalized_hermitian g)

theorem probe_norm {g : MatE d} (hg : ‖probeMatrix g‖ ≤ 2) : ‖complexProbe g‖ ≤ 4 := by
  rw [complexProbe,coe_norm_matrix (normalized_hermitian _)]
  exact GOE.normalized_norm hg

theorem PurePowers.defect {g : MatE d} (h : PurePowers g) :
    DefectBound (traceDefect (complexProbe g)) (4*log d) := by
  refine ⟨by simp [traceDefect,semicircle_zero],fun n => ?_⟩
  rw [traceDefect,complexProbe,← map_pow,RowVariation.coe_trace,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact h n

/-! ## Combining the directional and ordinary trace estimates -/

private theorem centered_identity {A : Mat d} (ha : A.IsHermitian) (V : Mat d) :
    frobInner (centerSpectrum A) V = (V*A).trace - (A.trace/d)*V.trace := by
  rw [centerSpectrum,frobInner_sub_left,frobInner_smul_left,frobInner,frobInner,
    (isHermitian_iff_isSymm.mp ha).eq,transpose_one,Matrix.one_mul,trace_mul_comm]

private theorem center_normalized (g : MatE d) (n : ℕ) :
    centerSpectrum (GOE.normalized g ^ n) = (√2)^n • centerSpectrum (probeMatrix g ^ n) := by
  rw [GOE.normalized_probe,smul_pow,centerSpectrum,trace_smul,smul_eq_mul,centerSpectrum,
    smul_sub,smul_smul,mul_div_assoc]

variable {K : SectionCone (MatE d)} {g v : MatE d} {η : ℝ}

private theorem normalized_directional (hd : 0 < d) (hη : 0 < η)
    (hk : η*(√K.dimension+2*log d+1) ≤ 4*√d)
    (hg : DirectionalPowers K g) (hv : v ∈ coneDirections K) (n : ℕ) :
    |frobInner (centerSpectrum (GOE.normalized g^n)) (toMat v)| ≤ 800/η*128^n := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have hs : √2 ≤ 2 := by rw [Real.sqrt_le_iff];norm_num
  rw [center_normalized,frobInner_smul_left,abs_mul,abs_of_pos (by positivity : 0 < (√2)^n)]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hs n) (hg.2 n v hv)
    (abs_nonneg _) (by positivity)).trans ?_
  rw [show (2:ℝ)^n * (200*4^n/√d*(√K.dimension+2*log d+1)) =
      200*(2*4)^n/√d*(√K.dimension+2*log d+1) by rw [mul_pow];ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ)*4 ≤ 128) n) (by positivity))
  field_simp
  linarith only [hk]

private theorem pure_direction_error (hd : 0 < d) (hη : 0 < η) (hl : η*log d ≤ √d)
    (hp : PurePowers g) (hv : v ∈ coneDirections K) (n : ℕ) :
    |((GOE.normalized g ^ n).trace - d*unitSemicircleMoment n) * (toMat v).trace/d| ≤
      4/η*128^n := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have ht := GOE.trace_frob_bound (toMat v)
  rw [ofMat_toMat] at ht
  rw [abs_div,abs_mul,abs_of_pos hD,div_le_iff₀ hD]
  refine (mul_le_mul (hp n) (ht.trans (mul_le_of_le_one_right (by positivity) hv.2))
    (abs_nonneg _) ((abs_nonneg _).trans (hp n))).trans ?_
  field_simp
  have hh := mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg d)
  rw [← sq,sq_sqrt hD.le] at hh
  linarith only [hh]

theorem direction_trace (hd : 0 < d) (hη : 0 < η)
    (hk : η*(√K.dimension+2*log d+1) ≤ 4*√d) (hl : η*log d ≤ √d)
    (hg : DirectionalPowers K g) (hp : PurePowers g) (hv : v ∈ coneDirections K) (n : ℕ) :
    |(toMat v*GOE.normalized g^n).trace - (toMat v).trace*unitSemicircleMoment n| ≤
      804/η*128^n := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have he := normalized_directional hd hη hk hg hv n
  rw [centered_identity ((normalized_hermitian _).pow _)] at he
  refine le_trans ?_ ((add_le_add he (pure_direction_error hd hη hl hp hv n)).trans_eq
    (show _ = 804/η*128^n by ring))
  refine le_trans ?_ (abs_add_le _ _)
  exact le_of_eq (congrArg abs (by field_simp;ring))

/-- The matrix produced by the complex Fourier test on a unit direction. -/
def complexTest (v : MatE d) (z : ℂ) := ((√2:ℂ)*z) • Complex.ofRealHom.mapMatrix (toMat v)

theorem test_defect (hd : 0 < d) (hη : 0 < η)
    (hk : η*(√K.dimension+2*log d+1) ≤ 4*√d) (hl : η*log d ≤ √d)
    (hg : DirectionalPowers K g) (hp : PurePowers g) (hv : v ∈ coneDirections K)
    {z : ℂ} (hz : ‖z‖ ≤ 2*log d) :
    DefectBound (testDefect (complexProbe g) (complexTest v z)) (4000*log d/η) := by
  have hs : √2 ≤ 2 := by rw [Real.sqrt_le_iff];norm_num
  refine ⟨by simp [testDefect,semicircle_zero],fun n => ?_⟩
  rw [testDefect,complexProbe,complexTest,← map_pow,Matrix.smul_mul,← map_mul,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,RowVariation.coe_trace,RowVariation.coe_trace,
    mul_assoc ((√2:ℂ)*z),← mul_sub,← Complex.ofReal_mul,← Complex.ofReal_sub,norm_mul,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_eq_abs]
  have hL : 0 ≤ log d := by linarith [norm_nonneg z]
  exact (mul_le_mul (mul_le_mul hs hz (norm_nonneg _) (by norm_num))
    (direction_trace hd hη hk hl hg hp hv n) (abs_nonneg _) (by positivity)).trans
      (by field_simp;linarith [show 0 ≤ log d*128^n by positivity])

/-! ## The shifted precision in these coordinates -/

def tilt (d : ℕ) (T : ℝ) := -T/√d

theorem tilt_sq (T : ℝ) : (tilt d T)^2 = T^2/(d:ℝ) := by
  rw [tilt,div_pow,sq_sqrt (by positivity),neg_sq]

theorem precisionShift_tilt (T : ℝ) : precisionShift d T = (tilt d T:ℂ)^2 := by
  rw [← Complex.ofReal_pow,tilt_sq,precisionShift]
  push_cast
  rfl

theorem precision_argument (hd : 0 < d) {X : Mat d} (hx : X = (d:ℝ) • toMat v)
    (g : MatE d) (T : ℝ) (z : ℂ) :
    precisionScale d • argument X (symPart (toMat g)) T z =
      (tilt d T:ℂ) • complexProbe g + complexTest v z := by
  have hs : (√d:ℂ)^2 = d := by rw [← Complex.ofReal_pow,sq_sqrt (by positivity)];norm_cast
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have hn : (√d:ℂ) ≠ 0 := by exact_mod_cast (by positivity : √d ≠ 0)
  rw [hx,argument,complexTest,complexProbe,GOE.normalized,coe_smul_matrix,coe_smul_matrix,
    smul_smul,smul_sub,smul_smul,smul_smul,smul_smul,smul_smul,sub_eq_add_neg,← neg_smul,add_comm]
  unfold precisionScale tilt
  push_cast
  congr 2
  · ring
  · rw [← hs]
    field_simp

theorem complexTest_norm (hd : 0 < d) {X : Mat d} (hx : X = (d:ℝ) • toMat v)
    (hs : X.IsHermitian) (hop : ‖X‖ ≤ 10*√d) {z : ℂ} (hz : ‖z‖ ≤ 2*log d) :
    ‖complexTest v z‖ ≤ 40*log d/√d := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have hv : ‖Complex.ofRealHom.mapMatrix (toMat v)‖ ≤ 10/√d := by
    rw [← coe_norm_matrix hs,hx,coe_smul_matrix,norm_smul,Complex.ofReal_natCast,Complex.norm_natCast] at hop
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < √d)
    rw [mul_assoc,← sq,sq_sqrt hD.le,mul_comm]
    exact hop
  have hu : √2 ≤ 2 := by rw [Real.sqrt_le_iff];norm_num
  have hl : 0 ≤ log d := by linarith [norm_nonneg z]
  rw [complexTest,norm_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul (mul_le_mul hu hz (norm_nonneg _) (by norm_num)) hv
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem varianceGap_eq (hd : 0 < d) (g : MatE d) (T : ℝ) :
    T^2/2*varianceGap (symPart (toMat g)) =
      (tilt d T)^2/4*((GOE.normalized g ^ 2).trace - d - 1) := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [varianceGap,frobInner,(isHermitian_iff_isSymm.mp (symPart_isHermitian _)).eq,
    GOE.normalized,smul_pow,trace_smul,smul_eq_mul,div_pow,sq_sqrt (by positivity),
    sq_sqrt hD.le,tilt_sq,sq (symPart _)]
  field_simp
  ring

theorem varianceGap_bound (hd : 0 < d) (hl : 1 ≤ log d) (hg : PurePowers g) (T : ℝ) :
    |T^2/2*varianceGap (symPart (toMat g))| ≤ 20000*log d*|tilt d T|^2 := by
  have h2 := hg 2
  rw [semicircle_second,mul_one] at h2
  rw [varianceGap_eq hd,abs_mul,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add h2 (le_of_eq (abs_one : |(1:ℝ)| = 1)))) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ |tilt d T|^2 by positivity),
    sq_nonneg |tilt d T|]

end Spectral
end EllipsoidFitting.CriticalCLT
