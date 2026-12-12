import Ellipsoid.CLT.late_concentration
import Ellipsoid.CLT.late_polynomial

/-! # Trace bounds for capped and uncapped late rows -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Late
open TighterWindow Spectral RowVariation GOE GOE.Mixed
variable {d j m : ℕ} {K : SectionCone (MatE d)} {g y x : MatE d}

open Graph.OriginalEstimatesProof
variable {M P : ℕ → ℂ} {L r : ℝ}

lemma pair_estimate {A B C D b : ℂ} {w : ℝ} (ha : ‖A-1/2‖ ≤ w) (hb : ‖B-b^2‖ ≤ w)
    (hc : ‖C-1/2‖ ≤ w) (hd : ‖D-b‖ ≤ w) (hu : ‖D‖ ≤ 20) (hv : ‖b‖ ≤ 20) :
    ‖2*A + B - 2*C - D^2‖ ≤ 45*w := by
  rw [show 2*A + B - 2*C - D^2 = 2*(A-1/2) + (B-b^2) - 2*(C-1/2) - (D-b)*(D+b) by ring]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) le_rfl).trans
  apply (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans
  simp only [norm_mul,Complex.norm_ofNat]
  have he := (norm_add_le D b).trans (add_le_add hu hv)
  linarith only [ha,hb,hc,mul_le_mul hd he (norm_nonneg _) (by linarith [norm_nonneg (D-b)])]

lemma four_estimate {A B C : ℂ} {w : ℝ} (ha : ‖A-2‖ ≤ w) (hb : ‖B-1‖ ≤ w)
    (hc : ‖C‖ ≤ w) (hw : w ≤ 1) : ‖A/2 - 2*B + 1 - C^2‖ ≤ 5*w := by
  rw [show A/2 - 2*B + 1 - C^2 = (A-2)/2 - 2*(B-1) - C^2 by ring]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) le_rfl).trans
  rw [norm_div,norm_mul,Complex.norm_ofNat,norm_pow]
  nlinarith [norm_nonneg C]

lemma ref_bound (n : ℕ) (hn : n ≤ 10) : |GOE.Mixed.reference 0 (-1) n| ≤ 10 := by
  have h1 : 0 ≤ 4/(3*π) := by positivity
  have h2 : 4/(3*π) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [pi_gt_three])
  have h3 : 32/(15*π) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [pi_gt_three])
  have h4 : 0 ≤ 32/(15*π) := by positivity
  interval_cases n <;> norm_num [GOE.Mixed.reference,abs_of_nonneg h1,abs_of_nonneg h4] <;>
    nlinarith

private lemma moment_norm {k n : ℕ} (hl : 1 ≤ L) (hn : n ≤ 10)
    (hm : ‖M n - GOE.Mixed.reference 0 (-1) n‖ ≤ (L^k)⁻¹) : ‖M n‖ ≤ 20 := by
  have he := (norm_sub_norm_le (M n) (GOE.Mixed.reference 0 (-1) n:ℂ)).trans hm
  rw [Complex.norm_real,Real.norm_eq_abs] at he
  have h1 : (L^k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hl)
  linarith only [ref_bound n hn,h1,he]

/-- Both kinds of rows use the same estimates on words with at most two copies
of the direction. The longer words are controlled after multiplication by the radius. -/
lemma control (hl : 10^20 ≤ L) (hr : 0 < r) (hr' : r ≤ (L^23)⁻¹)
    (hm : ∀ n ≤ 10, n ≠ 5 → n ≠ 6 → n ≠ 8 → ‖M n - GOE.Mixed.reference 0 (-1) n‖ ≤ (L^49)⁻¹)
    (h5 : r*‖M 5‖ ≤ 4*(L^23)⁻¹) (h8 : r*‖M 8‖ ≤ 4*(L^23)⁻¹)
    (hp : ∀ n ≤ 4, ‖P n - unitSemicircleMoment n‖ ≤ r^2*(L^23)⁻¹)
    (hs : ‖M 2 - M 0‖ ≤ 10*r*(L^23)⁻¹)
    (ht : ‖M 3 - 2*M 1‖ ≤ 10*r*(L^23)⁻¹) : Control M P r L := by
  have hL : 1 ≤ L := by linarith
  have hL' : 0 < L := by linarith
  have h2 : (L^23)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have h3 : r^2*(L^23)⁻¹ ≤ 1 := (mul_le_of_le_one_right (sq_nonneg _) h2).trans (pow_le_one₀ hr.le (hr'.trans h2))
  have low (n : ℕ) (hn : n ≤ 10 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 8) :=
    hm n hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
  have h₀ := moment_norm hL (n:=0) (by decide) (low 0 (by decide))
  have h₁ := hp 1 (by decide)
  have h₂ := hp 2 (by decide)
  have h₃ := hp 3 (by decide)
  have h₄ := hp 4 (by decide)
  norm_num [semicircle_first,semicircle_second,semicircle_third,semicircle_fourth] at h₁ h₂ h₃ h₄
  refine ⟨hl,hr,hr',h₀,h5,?_,h8,?_,hs,?_,h₁,?_,
    (four_estimate h₄ h₂ h₁ h3).trans_eq (by ring)⟩
  · have h := low 7 (by decide)
    norm_num [GOE.Mixed.reference] at h
    exact h.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (by decide)))
  · have hh' := pair_estimate (A:=M 9) (B:=M 10) (C:=M 4) (D:=M 0) (w:=(L^49)⁻¹)
      (by simpa [GOE.Mixed.reference] using low 9 (by decide))
      (by simpa [GOE.Mixed.reference,base] using low 10 (by decide))
      (by simpa [GOE.Mixed.reference] using low 4 (by decide))
      (by simpa [GOE.Mixed.reference,base] using low 0 (by decide)) h₀ base_norm
    apply hh'.trans
    field_simp
    linarith [le_self_pow₀ hL (by decide : (26:ℕ) ≠ 0)]
  · apply (norm_sub_le _ _).trans
    rw [norm_mul]
    have h := mul_le_mul h₀ h₁ (norm_nonneg _) (by norm_num)
    linarith only [ht,h,mul_le_mul_of_nonneg_right (show r^2 ≤ r by
      nlinarith [hr'.trans h2]) (show 0 ≤ (L^23)⁻¹ by positivity),
      show 0 ≤ r*(L^23)⁻¹ by positivity]
  · apply (norm_sub_le _ _).trans
    rw [norm_div,Complex.norm_ofNat]
    linarith [norm_nonneg (P 3)]

/-- For capped rows the unweighted estimates suffice by the smallness of the radius. -/
lemma control_capped (hl : 10^20 ≤ L) (hr : 0 < r) (hr' : r ≤ (L^23)⁻¹)
    (hr80 : r ≤ (L^80)⁻¹)
    (hm : ∀ n ≤ 10, ‖M n - GOE.Mixed.reference 0 (-1) n‖ ≤ (L^50)⁻¹)
    (hp : ∀ n ≤ 4, ‖P n - unitSemicircleMoment n‖ ≤ r^2*(L^23)⁻¹)
    (hs : ‖M 2 - M 0‖ ≤ 10*r*(L^23)⁻¹)
    (ht : ‖M 3 - 2*M 1‖ ≤ 10*r*(L^23)⁻¹) : Control M P r L := by
  have hL : 1 ≤ L := by linarith
  have hL' : 0 < L := by linarith
  have weighted (n : ℕ) (hn : n ≤ 10) : r*‖M n‖ ≤ 4*(L^23)⁻¹ := by
    apply (mul_le_mul hr80 (moment_norm hL hn (hm n hn)) (norm_nonneg _) (by positivity)).trans
    field_simp
    linarith only [hl,le_self_pow₀ hL (by decide : (57:ℕ) ≠ 0)]
  exact control hl hr hr' (fun i hi _ _ _ => (hm i hi).trans
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (by decide))))
    (weighted 5 (by decide)) (weighted 8 (by decide)) hp hs ht

lemma ordinary_late (hd : 0 < d) (hl : 10^20 ≤ log d) (hr : (d:ℝ)*log d^126 ≤ K.dimension)
    (hg : PurePowers g) (n : ℕ) (hn : n ≤ 4) :
    ‖ordinary (normalized g) n - unitSemicircleMoment n‖ ≤
      (√K.dimension/d)^2*(log d^23)⁻¹ := by
  have hL : 1 ≤ log d := by linarith
  have hL' : 0 < log d := by linarith
  have hK : 0 ≤ K.dimension := le_trans (by positivity) hr
  have hD : 0 < (d:ℝ) := by positivity
  rw [ordinary,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,div_sub' hD.ne',
    abs_div,abs_of_pos hD,div_pow,sq_sqrt hK]
  apply (div_le_div_of_nonneg_right (hg n) hD.le).trans
  have h : 4*(128:ℝ)^n ≤ log d := by
    linarith only [hl,pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 128) hn]
  field_simp
  have he := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (d:ℝ)*log d^24)
  linarith only [he,hr,mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 25 ≤ 126)) hD.le]

lemma score_eqs (K : SectionCone (MatE d)) (g : MatE d) :
    let F := fun n => value (shape n) (normalized g) (scaled (unitProj K g))
    F 2 - F 0 = 3*score K false g/d ∧ F 3 - 2*F 1 = 4*score K true g/d := by
  have hh (X : Mat d) (h : X.IsHermitian) :
      ⟪ofMat X,unitProj K g⟫ = (X*toMat (unitProj K g)).trace := by
    conv => lhs;rhs;rw [← ofMat_toMat (unitProj K g)]
    rw [inner_ofMat,toMat_ofMat,frobInner,(isHermitian_iff_isSymm.mp h).eq]
  have hn := normalized_hermitian g
  have h2 : (secondTest g).IsHermitian :=
    ((hn.pow 2).sub isHermitian_one).smul (IsSelfAdjoint.all _)
  have h3 : (thirdTest g).IsHermitian :=
    ((hn.pow 3).sub (hn.smul (IsSelfAdjoint.all _))).smul (IsSelfAdjoint.all _)
  simp only [score,test,Bool.false_eq_true,ite_false,ite_true,hh _ h2,hh _ h3]
  simp only [value,Bool.false_eq_true,ite_true,ite_false,shape,word,
    mul_one,scaled,secondTest,thirdTest,Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_smul,trace_smul,smul_eq_mul,trace_sub,Real.sqrt_div (Nat.cast_nonneg _),
    pow_succ, pow_zero,← Matrix.mul_assoc]
  constructor <;> ring

lemma from_scores (hd : 0 < d) (K : SectionCone (MatE d)) (g : MatE d)
    (hg : ∀ b, g ∉ miss K b) :
    let M := measured (normalized g) (scaled (unitProj K g))
    let r := √K.dimension/d
    ‖M 2 - M 0‖ ≤ 10*r*(log d^23)⁻¹ ∧ ‖M 3 - 2*M 1‖ ≤ 10*r*(log d^23)⁻¹ := by
  have hp (b) : |score K b g| ≤ 2*(log (d:ℝ)^23)⁻¹*√K.dimension := le_of_not_gt (hg b)
  obtain ⟨h₁,h₂⟩ := score_eqs K g
  have he : 0 ≤ (log (d:ℝ)^23)⁻¹*√K.dimension := by
    linarith only [hp false,abs_nonneg (score K false g)]
  dsimp only [measured]
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    ← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,h₁,h₂]
  constructor
  · rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < (d:ℝ)),abs_of_pos (by norm_num : (0:ℝ)<3),
      div_le_iff₀ (by positivity),mul_right_comm _ _ (d:ℝ),mul_assoc (10:ℝ),div_mul_cancel₀ _ (by positivity)]
    linarith only [hp false,he]
  · rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < (d:ℝ)),abs_of_pos (by norm_num : (0:ℝ)<4),
      div_le_iff₀ (by positivity),mul_right_comm _ _ (d:ℝ),mul_assoc (10:ℝ),div_mul_cancel₀ _ (by positivity)]
    linarith only [hp true,he]

end EllipsoidFitting.CriticalCLT.PilotWidth.Late
