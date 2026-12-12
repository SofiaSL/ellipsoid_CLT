import roadmap.ellipsoid_clt_empirical_rank

/-!
# Scalar stability of the self-consistent equation

The equation is first controlled after multiplication by the empirical
Stieltjes transform. On the fixed rectangle it then bounds the transform
away from zero and allows division.
-/
noncomputable section
open Real Filter Finset
namespace EllipsoidFitting.CriticalCLT.Spectral.Green
variable {d m : ℕ} {w : Fin m → ℝ} {z s t a : ℂ} {η : ℝ}

def bulk (d : ℕ) (w : Fin m → ℝ) (s : ℂ) : ℂ :=
  ∑ i, (w i : ℂ)^2*s/(1-((√d*w i:ℝ):ℂ)*s)

def Stable (F : ℂ → ℂ) : Prop :=
  (∀ s, ‖s‖ ≤ 3 → ‖F s‖ ≤ 6) ∧
  (∀ s t, ‖s‖ ≤ 3 → ‖t‖ ≤ 3 → ‖F s-F t‖ ≤ 4*‖s-t‖)

def Residual (x : Fin d → ℝ) (F : ℂ → ℂ) (η : ℝ) (z : ℂ) : Prop :=
  ‖stieltjes x z‖ ≤ 3 → ‖(z-F (stieltjes x z))*stieltjes x z - 1‖ ≤ η^4/1000

theorem stable_id : Stable id := by
  constructor
  · exact fun s h => le_trans h (by norm_num)
  · intro s t _ _
    simp only [id]
    linarith [norm_nonneg (s-t)]

theorem denom (ha : ‖a‖ ≤ 1/8) (hs : ‖s‖ ≤ 4) : 1/2 ≤ ‖1-a*s‖ := by
  have h := norm_sub_norm_le (1:ℂ) (a*s)
  rw [norm_one,norm_mul] at h
  linarith only [h,mul_le_mul ha hs (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/8)]

theorem fraction_diff (ha : ‖a‖ ≤ 1/8) (hs : ‖s‖ ≤ 4) (ht : ‖t‖ ≤ 4) :
    ‖s/(1-a*s)-t/(1-a*t)‖ ≤ 4*‖s-t‖ := by
  have h₁ := denom ha hs
  have h₂ := denom ha ht
  have hn : 0 < ‖1-a*s‖ := by linarith
  have hn' : 0 < ‖1-a*t‖ := by linarith
  rw [div_sub_div _ _ (norm_pos_iff.mp hn) (norm_pos_iff.mp hn'),
    show s*(1-a*t)-(1-a*s)*t = s-t by ring,norm_div,norm_mul,
    div_le_iff₀ (mul_pos hn hn')]
  have hp := mul_le_mul h₁ h₂ (by norm_num) hn.le
  linarith only [mul_le_mul_of_nonneg_left hp (norm_nonneg (s-t))]

theorem stable_bulk (hw : ∑ i, w i^2 = 1) (ha : ∀ i, |√d*w i| ≤ 1/8) :
    Stable (bulk d w) := by
  have h (i) : ‖((√d*w i:ℝ):ℂ)‖ ≤ 1/8 := by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact ha i
  constructor
  · intro s hs
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, w i ^ 2 * 6 := by
        refine sum_le_sum fun i _ => ?_
        rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have h₀ := denom (h i) (hs.trans (by norm_num))
        rw [div_le_iff₀ (by linarith only [h₀])]
        linarith only [hs,h₀]
      _ = 6 := by rw [← sum_mul,hw,one_mul]
  · intro s t hs ht
    unfold bulk
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, w i ^ 2 * (4*‖s-t‖) := by
        refine sum_le_sum fun i _ => ?_
        rw [mul_div_assoc,mul_div_assoc,← mul_sub,norm_mul,norm_pow,Complex.norm_real,
          Real.norm_eq_abs,sq_abs]
        exact mul_le_mul_of_nonneg_left
          (fraction_diff (h i) (hs.trans (by norm_num)) (ht.trans (by norm_num))) (sq_nonneg _)
      _ = _ := by rw [← sum_mul,hw,one_mul]

theorem stieltjes_dist {u : ℂ} (hη : 0 < η) (hz : η ≤ z.im) (hu : η ≤ u.im)
    (x : Fin d → ℝ) :
    ‖stieltjes x z - stieltjes x u‖ ≤ ‖z-u‖ / η^2 := by
  have h (r : ℝ) {v : ℂ} (hv : η ≤ v.im) : η ≤ ‖v-r‖ :=
    le_trans (by simpa using hv : η ≤ (v-r).im)
      ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  by_cases hd : d = 0
  · simp [hd,stieltjes]; positivity
  rw [stieltjes,stieltjes,← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, ‖z-u‖ / η^2 := by
      refine sum_le_sum fun i _ => ?_
      have h1 := h (x i) hz
      have h2 := h (x i) hu
      rw [inv_sub_inv (norm_pos_iff.mp (hη.trans_le h1)) (norm_pos_iff.mp (hη.trans_le h2)),
        sub_sub_sub_cancel_right,norm_div,norm_mul,norm_sub_rev]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (by rw [sq]; gcongr)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem improve {F : ℂ → ℂ} {x : Fin d → ℝ} {u : ℂ}
    (hF : Stable F) (hη : 0 < η) (hη' : η ≤ 1)
    (hz : η ≤ z.im) (hu : η ≤ u.im) (hn : ‖z‖ ≤ 20)
    (hnear : ‖z-u‖ ≤ η^6/10000)
    (hs : ‖stieltjes x z‖ ≤ 2) (h : Residual x F η u) :
    ‖(stieltjes x z)⁻¹ + F (stieltjes x z) - z‖ ≤ η^4 := by
  let s := stieltjes x z
  let t := stieltjes x u
  have h1 : η^4 ≤ 1 := pow_le_one₀ hη.le hη'
  have h2 : ‖s-t‖ ≤ η^4/10000 := by
    refine (stieltjes_dist hη hz hu _).trans ((div_le_div_of_nonneg_right hnear
      (by positivity)).trans_eq ?_)
    field_simp
  have h3 : ‖z-u‖ ≤ η^4/10000 := hnear.trans
    (div_le_div_of_nonneg_right (pow_le_pow_of_le_one hη.le hη' (by decide)) (by norm_num))
  have ht : ‖t‖ ≤ 3 := by
    have hv : ‖s‖ ≤ 2 := hs
    linarith only [h1,h2,norm_sub_norm_le t s,norm_sub_rev s t,hv]
  have h4 : ‖z-F s‖ ≤ 26 := (norm_sub_le _ _).trans
    (by linarith only [hn,hF.1 s (hs.trans (by norm_num))])
  have h5 : ‖(z-F s)-(u-F t)‖ ≤ 5*(η^4/10000) := by
    rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ?_
    linarith only [h2,h3,hF.2 s t (hs.trans (by norm_num)) ht]
  have h6 : ‖(z-F s)*s-1‖ ≤ η^4/40 := by
    rw [show (z-F s)*s-1 = ((z-F s)*(s-t)+((z-F s)-(u-F t))*t) + ((u-F t)*t-1) by ring]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (h ht)).trans ?_)
    rw [norm_mul,norm_mul]
    linarith only [mul_le_mul h4 h2 (norm_nonneg _) (by norm_num),
      mul_le_mul h5 ht (norm_nonneg _) (by positivity),show 0 ≤ η^4 by positivity]
  have h7 : 1/40 ≤ ‖s‖ := by
    have h8 := norm_sub_norm_le (1:ℂ) ((z-F s)*s)
    rw [norm_sub_rev,norm_one,norm_mul] at h8
    linarith only [h1,h6,h8,mul_le_mul_of_nonneg_right h4 (norm_nonneg s)]
  have h8 : 0 < ‖s‖ := by linarith only [h7]
  change ‖s⁻¹ + F s - z‖ ≤ _
  rw [show s⁻¹ + F s - z = -((z-F s)*s-1)/s by field_simp [norm_pos_iff.mp h8]; ring,
    norm_div,norm_neg,div_le_iff₀ h8]
  linarith only [h6,mul_le_mul_of_nonneg_left h7 (show 0 ≤ η^4 by positivity)]
end EllipsoidFitting.CriticalCLT.Spectral.Green
