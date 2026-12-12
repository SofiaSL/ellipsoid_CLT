import roadmap.ellipsoid_clt_offset_spectral

/-!
# Stability of the compressed remainder

Moving a large-eigenvalue frame to a nearby net point and compressing
its small-eigenvalue remainder preserves the operator cap exactly.
Bounds on the measurement and trace changes give a deterministic cover
of the exceptional event by the individual frame events.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow

variable {d j : ℕ} {J : Finset (Fin d)}

/-! ## Compression -/

private theorem complement_contraction {P : Mat d} (hP : Pᵀ = P) (h2 : P*P = P) :
    ‖(1 : Mat d)-P‖ ≤ 1 := by
  have hQ : (1-P)*(1-P) = 1-P := by
    rw [sub_mul,one_mul,mul_sub,mul_one,h2,sub_self,sub_zero]
  have h := CStarRing.norm_star_mul_self (x := 1-P)
  rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_sub,Matrix.transpose_one,hP,hQ] at h
  nlinarith

private theorem compress {P B : Mat d} (hP : Pᵀ = P) (h2 : P*P = P) (hB : B.PosSemidef) :
    ((1-P)*B*(1-P)).PosSemidef ∧ P*((1-P)*B*(1-P)) = 0 ∧
      ‖(1-P)*B*(1-P)‖ ≤ ‖B‖ := by
  have hn := complement_contraction hP h2
  refine ⟨?_,?_,(norm_mul_le _ _).trans ?_⟩
  · have hh := hB.mul_mul_conjTranspose_same (1-P)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_sub,
      Matrix.transpose_one,hP] at hh
    exact hh
  · rw [← mul_assoc,← mul_assoc,mul_sub P,mul_one,h2,sub_self,zero_mul,zero_mul]
  · refine (mul_le_of_le_one_right (norm_nonneg _) hn).trans ((norm_mul_le _ _).trans ?_)
    exact mul_le_of_le_one_left (norm_nonneg _) hn

private theorem compression_identity {P U B : Mat d} (hP : Pᵀ = P) (hB : B.PosSemidef)
    (hPB : P*B = 0) :
    (1-U)*B*(1-U) - B = (U-P)*B*(U-P) - (U-P)*B - B*(U-P) := by
  have hBP : B*P = 0 := by
    have hb := (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian).eq
    simpa only [Matrix.transpose_mul,hP,hb,Matrix.transpose_zero] using congrArg Matrix.transpose hPB
  rw [sub_mul U P,hPB,sub_zero,mul_sub (U*B),mul_assoc U B P,hBP,mul_zero,sub_zero,
      mul_sub B U P,hBP,sub_zero]
  rw [sub_mul,one_mul,mul_sub,mul_one,sub_mul]
  abel

private theorem ofMat_diff (A B : Mat d) : ofMat (A-B) = ofMat A - ofMat B := rfl

private theorem ofMat_sum (A B : Mat d) : ofMat (A+B) = ofMat A + ofMat B := rfl

private theorem compression_error {P U B : Mat d} (hP : Pᵀ = P) (hB : B.PosSemidef)
    (hPB : P*B = 0) (h : ‖ofMat B‖ ≤ 1) (he : ‖ofMat (U-P)‖ ≤ 1) :
    ‖ofMat ((1-U)*B*(1-U)) - ofMat B‖ ≤ 3*‖ofMat (U-P)‖ := by
  let D := U-P
  have hDB : ‖ofMat (D*B)‖ ≤ ‖ofMat D‖ :=
    (frob_product D B).trans (mul_le_of_le_one_right (norm_nonneg _) h)
  have hBD : ‖ofMat (B*D)‖ ≤ ‖ofMat D‖ :=
    (frob_product B D).trans (mul_le_of_le_one_left (norm_nonneg _) h)
  have hDBD : ‖ofMat (D*B*D)‖ ≤ ‖ofMat D‖ :=
    (frob_product _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) he).trans hDB)
  have hu := compression_identity (U := U) hP hB hPB
  rw [← ofMat_diff,hu,ofMat_diff,ofMat_diff]
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add ((norm_sub_le _ _).trans (add_le_add hDBD hDB)) hBD).trans_eq
    (by ring)

/-! ## Discretization errors -/

def radius (d : ℕ) := ((d:ℝ)^8)⁻¹

private lemma frame_error {x y : Frame J} (hx : valid x) (hy : valid y)
    (hd : 32 ≤ d) (h : ‖x-y‖ ≤ radius d) (b : Bool) :
    ‖ofMat (frameMat x b) - ofMat (frameMat y b)‖ ≤ ε d / 16 := by
  have hd' : (32:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  refine (frame_bound hx hy b).trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans ?_)
  rw [radius,ε]
  field_simp
  nlinarith [one_le_pow₀ (by linarith : (1:ℝ) ≤ d) (n := 2),
    mul_le_mul_of_nonneg_right hd' (sq_nonneg (d:ℝ))]

private lemma norm_window {x y : MatE d} {a : ℝ} (hx : ‖x‖ ≤ 1)
    (h : ‖x-y‖ ≤ a) (ha : a ≤ 1) : |‖x‖^2 - ‖y‖^2| ≤ 3*a := by
  have hp := (abs_norm_sub_norm_le x y).trans h
  have hy := (abs_le.mp hp).1
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖x‖ + ‖y‖)]
  exact mul_le_mul (by linarith) hp (abs_nonneg _) (by norm_num)

private lemma norm_total {x y B C : MatE d} {e : ℝ} (he : e ≤ 1)
    (h : ‖x‖^2+‖B‖^2 = 1) (ht : ‖x-y‖ ≤ e/16) (hb : ‖B-C‖ ≤ 3*(e/16)) :
    |‖y‖^2+‖C‖^2-1| ≤ e ∧ ‖x+B - (y+C)‖ ≤ e := by
  have h1 := abs_le.mp (norm_window (by nlinarith [sq_nonneg ‖B‖]) ht (by linarith))
  have h2 := abs_le.mp (norm_window (by nlinarith [sq_nonneg ‖x‖]) hb (by linarith))
  have hp : 0 ≤ e := by linarith [norm_nonneg (x-y)]
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  rw [show x+B-(y+C) = x-y+(B-C) by abel]
  exact (norm_add_le _ _).trans (by linarith)

private lemma stable {x y : Frame J} {B : Mat d} {c : ℝ}
    (hx : SeparatedFrame c x B) (hy : valid y)
    (hd : 32 ≤ d) (h : ‖x-y‖ ≤ radius d) :
    ∃ C : Mat d, C.PosSemidef ∧ frameMat y true * C = 0 ∧ ‖C‖ ≤ c ∧
      |‖ofMat (frameMat y false)‖^2+‖ofMat C‖^2-1| ≤ ε d ∧
      ‖ofMat (frameMat x false+B) - ofMat (frameMat y false+C)‖ ≤ ε d := by
  obtain ⟨hx,hB,hPB,hC,hn⟩ := hx
  have he : ε d ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀
    (by exact_mod_cast (show 1 ≤ d by omega) : (1:ℝ) ≤ d))
  have h1 := frame_error hx hy hd h false
  have h2 : ‖ofMat (frameMat y true - frameMat x true)‖ ≤ ε d / 16 := by
    rw [ofMat_diff,norm_sub_rev]
    exact frame_error hx hy hd h true
  have h3 : ‖ofMat B‖ ≤ 1 := by nlinarith only [hn,sq_nonneg ‖ofMat (frameMat x false)‖]
  obtain ⟨hD,hUD,hDC⟩ := compress hy.2.1 hy.2.2.1 hB
  have h4 := (compression_error hx.2.1 hB hPB h3 (h2.trans (by linarith only [he]))).trans
    (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 3))
  rw [norm_sub_rev] at h4
  refine ⟨_,hD,hUD,hDC.trans hC,?_⟩
  rw [ofMat_sum,ofMat_sum]
  exact norm_total he hn h1 h4

private lemma stable_trace (hd : 0 < d) (hz : 2*ε d ≤ ζ d)
    {R S : MatE d} (hr : ζ d ≤ |directionTrace R - traceCenter d|)
    (he : ‖R-S‖ ≤ ε d) : ζ d / 2 ≤ |directionTrace S - traceCenter d| := by
  have h := (abs_le_of_sq_le_sq (directionTrace_sq_le hd (R-S)) (norm_nonneg _)).trans he
  rw [directionTrace,inner_sub_right] at h
  change |directionTrace R - directionTrace S| ≤ _ at h
  linarith only [hr,h,hz,abs_sub_le (directionTrace R) (directionTrace S) (traceCenter d)]

def badTrace (d j : ℕ) : Set (Cloud d j) :=
  {v | ∃ R : Mat d, R.PosSemidef ∧ ‖ofMat R‖ = 1 ∧
    ζ d ≤ |directionTrace (ofMat R)-traceCenter d| ∧
    ∀ i, |frobInner (rankOneRow (v i)) R| ≤ 10 / √d}

private lemma stable_measurements (hd : 1 ≤ d) {v : Cloud d j} (hv : NormGood v)
    {R S : Mat d} (he : ‖ofMat R-ofMat S‖ ≤ ε d)
    (hr : ∀ i, |frobInner (rankOneRow (v i)) R| ≤ 10 / √d) :
    ∀ i, |frobInner (rankOneRow (v i)) S| ≤ 16 / √d := by
  intro i
  have hu := perturbation hd (v i) (hv i) (ofMat R) (ofMat S) he
  rw [feature_inner,feature_inner,toMat_ofMat,toMat_ofMat] at hu
  have hp := abs_le.mp hu
  have hh := abs_le.mp (hr i)
  have h : (0:ℝ) ≤ 1 / √d := by positivity
  simp only [div_eq_mul_inv] at hp hh h ⊢
  exact abs_le.mpr ⟨by linarith only [hp,hh,h],by linarith only [hp,hh,h]⟩

theorem frame_cover (hd : 32 ≤ d) (hz : 2*ε d ≤ ζ d) {c : ℝ} (hc : 0 < c) (hc0 : c ≤ cap d)
    {v : Cloud d j} (hv : NormGood v) (ht : v ∈ badTrace d j) :
    ∃ J : Finset (Fin d), (J.card:ℝ)*c^2 ≤ 1 ∧
      ∃ x : Frame J, valid x ∧ ∀ y : Frame J, valid y → ‖x-y‖ ≤ radius d →
        v ∈ frameEvent (frameMat y true) (frameMat y false) j := by
  obtain ⟨R,hR,hn,htr,hr⟩ := ht
  obtain ⟨J,hJ,x,B,hx,rfl⟩ := spectral_split hR hn hc
  refine ⟨J,hJ,x,hx.1,fun y hy h => ?_⟩
  obtain ⟨C,hC,hU,hc',hn',he⟩ := stable hx hy hd h
  refine ⟨hv,ofMat C,?_,?_⟩
  · simp only [remainderSet,Set.mem_ofPred_eq,atypical,toMat_ofMat]
    have hh := stable_trace (by omega) hz htr he
    rw [ofMat_sum] at hh
    exact ⟨⟨hC,hn',hh⟩,hU,hc'.trans hc0⟩
  · rw [toMat_ofMat]
    exact stable_measurements (by omega) hv he hr

end EllipsoidFitting.CriticalCLT.Offset
