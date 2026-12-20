import Ellipsoid.CLT.fourier_correction

/-!
# Gaussian tails of the monomial tests

Integration by parts along the vertical line extends the Hermite recurrence
through both poles. The positive-part and density formulas anchor it.
All modes of degree at most six in each variable therefore have Gaussian
decay on the positive ray.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
namespace EllipsoidFitting.CriticalCLT.RowVariation

open private RowVariation.ibp from Ellipsoid.CLT.fourier_correction

/-! ## Hermite recurrence with the two poles retained -/

private theorem pole_recurrence (j : ℕ) (s : ℝ) :
    monomialMode (j+2) 0 s = s * monomialMode (j+1) 0 s -
      ((j:ℂ)-1)*monomialMode j 0 s := by
  let F := fun (i : ℕ) (u : ℝ) => leading s u * (line u)^i / (line u)^2
  have hi (i : ℕ) : Integrable (F i) := by simpa [F] using monomialKernel_int i 0 s
  have hd (u : ℝ) : HasDerivAt (F (j+1))
      (Complex.I * (F (j+2) u - s * F (j+1) u + ((j:ℂ)-1)*F j u)) u := by
    have hl : HasDerivAt line Complex.I u := by
      unfold line
      simpa only [Complex.ofReal_one,one_mul] using
        (((hasDerivAt_id' u).ofReal_comp).mul_const Complex.I).const_add 1
    have he := ((hl.mul_const (↑(-s):ℂ)).add ((hl.pow 2).div_const 2)).cexp
    convert (he.mul (hl.pow (j+1))).div (hl.pow 2) (pow_ne_zero _ (line_ne u)) using 1
    · rfl
    simp only [F,leading,Pi.pow_apply,Pi.add_apply,Pi.mul_apply,Nat.cast_add,Nat.cast_one,
      Nat.add_sub_cancel,Complex.ofReal_neg,Nat.cast_ofNat,Nat.reduceSub]
    field_simp [line_ne]
    ring
  have h := RowVariation.ibp (hi (j+2)) (hi (j+1)) (hi j) (s:ℂ) ((j:ℂ)-1) hd
  simp only [monomialMode,pow_zero,mul_one]
  unfold F at h
  linear_combination (2*(π:ℂ))⁻¹ * h

private theorem pole_zero (s : ℝ) : monomialMode 0 0 s = (normalPart (-s):ℂ) := by
  rw [normalPart_integral,Complex.real_smul]
  simp [monomialMode,leading]

private theorem pole_zero_le {s : ℝ} (hs : 1 ≤ s) :
    ‖monomialMode 0 0 s‖ ≤ Real.exp (-(s^2)/2) := by
  have hn : 0 ≤ normalPart (-s) := integral_nonneg fun _ => le_max_right _ _
  rw [pole_zero,Complex.norm_real,Real.norm_of_nonneg hn]
  refine (normalPart_upper s (by linarith : 0 < s)).trans ?_
  refine (mul_le_mul_of_nonneg_right (div_le_self (Real.exp_pos _).le hs) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

private theorem pole_two_le (s : ℝ) :
    ‖monomialMode 2 0 s‖ ≤ Real.exp (-(s^2)/2) := by
  have h : 1 ≤ √(2*π) := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  rw [monomialMode_add_two 0,mode,contour_zero,pow_zero,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ h)

private theorem pole_one_le {s : ℝ} (hs : 2 ≤ s) :
    ‖monomialMode 1 0 s‖ ≤ Real.exp (-(s^2)/2) := by
  have he := pole_recurrence 0 s
  simp only [Nat.cast_zero,zero_sub,neg_one_mul,sub_neg_eq_add] at he
  have h : (s:ℂ)*monomialMode 1 0 s = monomialMode 2 0 s - monomialMode 0 0 s := by
    rw [he,add_sub_cancel_right]
  have hp : 0 < s := by linarith
  apply le_of_mul_le_mul_left _ hp
  rw [show s * ‖monomialMode 1 0 s‖ = ‖monomialMode 2 0 s - monomialMode 0 0 s‖ by
    rw [← h,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]]
  exact (norm_sub_le _ _).trans ((add_le_add (pole_two_le s) (pole_zero_le (by linarith : 1 ≤ s))).trans
    (by rw [← two_mul]; gcongr))

/-! ## Uniform decay for degree at most six in both variables -/

private theorem pole_bound {j : ℕ} {s : ℝ} (hj : j ≤ 6) (hs : 2 ≤ s) :
    ‖monomialMode j 0 s‖ ≤ (s+6)^j * Real.exp (-(s^2)/2) := by
  have hp : 0 < s := by linarith
  have h1 : 1 ≤ s+6 := by linarith
  induction j using Nat.twoStepInduction with
  | zero => simpa using pole_zero_le (by linarith : 1 ≤ s)
  | one =>
    exact (pole_one_le hs).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1))
  | more j ih ih' =>
    have h6 : (j:ℝ)+2 ≤ 6 := by exact_mod_cast hj
    have hc : ‖(j:ℂ)-1‖ ≤ 6 := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_natCast,norm_one]
      linarith
    have hm : ‖monomialMode j 0 s‖ ≤ (s+6)^(j+1)*Real.exp (-(s^2)/2) :=
      (ih (by omega)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ h1 (by omega)) (by positivity))
    rw [pole_recurrence]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih' (by omega)) hp.le)
      (mul_le_mul hc hm (norm_nonneg _) (by norm_num))).trans_eq (by ring)

private theorem monomialMode_mul (j k : ℕ) (s : ℝ) :
    monomialMode j k s = monomialMode j 0 s * (s:ℂ)^k := by
  have he (u : ℝ) : leading s u * (line u)^j * (s:ℂ)^k / (line u)^2 =
      leading s u * (line u)^j / (line u)^2 * (s:ℂ)^k := by ring
  unfold monomialMode
  simp only [he,pow_zero,mul_one,integral_mul_const]
  rw [mul_assoc]

/-- A uniform Gaussian envelope, including the two uncanceled pole orders.
Paper: Lemma 4.10 (Gaussian tail estimate for the polynomial terms). -/
theorem monomialMode_tail {j k : ℕ} {s : ℝ} (hj : j ≤ 6) (hk : k ≤ 6) (hs : 1000 ≤ s) :
    ‖monomialMode j k s‖ ≤ Real.exp (-(s^2)/8) := by
  have hp : 0 < s := by linarith
  have hn (n : ℕ) (h : n ≤ 6) : (s+6)^n ≤ Real.exp (6*(s+6)) := by
    refine (pow_le_pow_right₀ (by linarith : 1 ≤ s+6) h).trans ?_
    rw [show (6:ℝ)*(s+6) = (6:ℕ)*(s+6) by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (s+6)]) _
  have hk' : s^k ≤ Real.exp (6*(s+6)) :=
    (pow_le_pow_left₀ hp.le (by linarith : s ≤ s+6) k).trans (hn k hk)
  rw [monomialMode_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le]
  refine (mul_le_mul ((pole_bound hj (by linarith : 2 ≤ s)).trans
    (mul_le_mul_of_nonneg_right (hn j hj) (by positivity))) hk' (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  nlinarith only [hs,sq_nonneg (s-1000)]

private theorem testSeries_bound (L : List (ℂ × ℕ × ℕ)) {s : ℝ}
    (hL : ∀ c ∈ L, c.2.1 ≤ 6 ∧ c.2.2 ≤ 6) (hs : 1000 ≤ s) :
    ‖testSeries L s‖ ≤ (L.map fun c => ‖c.1‖).sum * Real.exp (-(s^2)/8) := by
  induction L with
  | nil => simp [testSeries]
  | cons c L ih =>
    have hc := hL c (by simp)
    rw [show testSeries (c::L) s = c.1 * monomialMode c.2.1 c.2.2 s + testSeries L s by
      simp [testSeries],List.map_cons,List.sum_cons,add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih (fun t ht => hL t (List.mem_cons_of_mem _ ht))))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (monomialMode_tail hc.1 hc.2 hs) (norm_nonneg _)

theorem testSeries_tail (L : List (ℂ × ℕ × ℕ)) {C s : ℝ}
    (hL : ∀ c ∈ L, c.2.1 ≤ 6 ∧ c.2.2 ≤ 6)
    (hC : (L.map fun c => ‖c.1‖).sum ≤ C) (hs : 1000 ≤ s) :
    ‖testSeries L s‖ ≤ C * Real.exp (-(s^2)/8) :=
  (testSeries_bound L hL hs).trans (mul_le_mul_of_nonneg_right hC (by positivity))

/-- Integrating the Gaussian envelope on the omitted positive ray costs
at most its value at the endpoint. -/
theorem testSeries_integral_tail (L : List (ℂ × ℕ × ℕ)) {C s : ℝ}
    (hL : ∀ c ∈ L, c.2.1 ≤ 6 ∧ c.2.2 ≤ 6)
    (hC : (L.map fun c => ‖c.1‖).sum ≤ C) (hs : 1000 ≤ s) :
    ‖∫ t in Ioi s, testSeries L t‖ ≤ C * Real.exp (-(s^2)/8) := by
  have h0 : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (testSeries_tail L hL hC hs)) (Real.exp_pos _)
  have hi := (integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ) < 0) s).const_mul
    (C*Real.exp (-(s^2)/8+s))
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
    have ht' : s ≤ t := (mem_Ioi.mp ht).le
    refine (testSeries_tail L hL hC (hs.trans ht')).trans ?_
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ h0
    rw [Real.exp_le_exp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (by linarith : 0 ≤ t+s-8)]
  · rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num),neg_div_neg_eq,div_one,
      mul_assoc,← Real.exp_add]
    simp

end EllipsoidFitting.CriticalCLT.RowVariation
