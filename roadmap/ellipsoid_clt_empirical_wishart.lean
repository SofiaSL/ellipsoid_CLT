import roadmap.ellipsoid_clt_empirical_rates

/-!
# The signed sample self-consistent equation

Remove a single row without removing its deterministic centering. The
rank-one identity is exact for either sign of the sample coefficient.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
namespace EllipsoidFitting.CriticalCLT.Spectral.Green
open TighterWindow
variable {d m : ℕ} {w : Fin m → ℝ} {v : Fin m → Fin d → ℝ} {z s : ℂ} {η t : ℝ}

def coeff (d : ℕ) (w : Fin m → ℝ) (i : Fin m) := w i / √d
def alpha (d : ℕ) (w : Fin m → ℝ) (i : Fin m) := √d * w i
def W (w : Fin m → ℝ) (v : Fin m → Fin d → ℝ) := (√2/√d) • sampleMatrix w 1 v
def minor (w : Fin m → ℝ) (i : Fin m) (v : Fin m → Fin d → ℝ) :=
  W w v - coeff d w i • vecMulVec (v i) (v i)

theorem W_sym (w : Fin m → ℝ) (v : Fin m → Fin d → ℝ) : (W w v).IsHermitian := by
  rw [IsHermitian,conjTranspose_eq_transpose_of_trivial]
  simp [W,sampleMatrix,transpose_sum,transpose_vecMulVec]

theorem minor_sym (w : Fin m → ℝ) (i : Fin m) (v : Fin m → Fin d → ℝ) :
    (minor w i v).IsHermitian := by
  rw [IsHermitian,conjTranspose_eq_transpose_of_trivial]
  simp [minor,W,sampleMatrix,transpose_sum,transpose_vecMulVec]

theorem W_eq (w : Fin m → ℝ) (v : Fin m → Fin d → ℝ) :
    W w v = ∑ i, coeff d w i • (vecMulVec (v i) (v i) - 1) := by
  unfold W sampleMatrix coeff
  rw [Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [one_smul,smul_smul,show √2/√d*(w i/√2) = w i/√d by
    rw [div_mul_div_comm,mul_comm (√2),mul_div_mul_right _ _ (by positivity)]]

theorem minor_remove (w : Fin m → ℝ) (v : Fin m → Fin d → ℝ) (i) :
    W w v - minor w i v = coeff d w i • vecMulVec (v i) (v i) := by
  rw [minor,sub_sub_cancel]

theorem minor_unchanged (w : Fin m → ℝ) (i) {v' : Fin m → Fin d → ℝ}
    (he : ∀ j, j ≠ i → v' j = v j) : minor w i v' = minor w i v := by
  rw [minor,minor,W_eq,W_eq,← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ (fun j => coeff d w j • (vecMulVec (v j) (v j) - 1)) (mem_univ i)]
  have h := sum_congr (s₁:=univ.erase i) (f:=fun j => coeff d w j •
    (vecMulVec (v' j) (v' j) - (1 : Mat d))) (g:=fun j => coeff d w j •
    (vecMulVec (v j) (v j) - (1 : Mat d))) rfl (fun j hj => by rw [he j (mem_erase.mp hj).1])
  rw [h,smul_sub,smul_sub]
  abel

theorem trace_relation (hd : 0 < d) (hz : 0 < z.im)
    (w : Fin m → ℝ) (v : Fin m → Fin d → ℝ) (hs : s = (resolve (W w v) z).trace / d) :
    z*s-1 = ∑ i, (coeff d w i:ℂ) *
      (quad (col (v i)) (resolve (W w v) z)/d-s) := by
  let R := resolve (W w v) z
  have h := resolve_pencil (W_sym w v) hz
  change R * (z • (1 : CMat d) - embed (W w v)) = 1 at h
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one] at h
  have he := congrArg Matrix.trace h
  rw [trace_sub,trace_smul,smul_eq_mul,trace_one] at he
  simp only [Fintype.card_fin] at he
  have hq : (R * embed (W w v)).trace =
      ∑ i, (coeff d w i : ℂ) * (quad (col (v i)) R - R.trace) := by
    rw [W_eq,map_sum,Finset.mul_sum,trace_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [embed_smul,map_sub,embed_rank,map_one,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,
      trace_smul,smul_eq_mul,trace_sub,rank_trace,quad]
  rw [hq] at he
  subst s
  simp only [← sub_div,← mul_div_assoc,← sum_div]
  change z*R.trace/(d:ℂ)-1 = _
  have hd' : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hd']
  linear_combination he

theorem row_relation (hd : 0 < d) (hz : 0 < z.im)
    (w : Fin m → ℝ) (v : Fin m → Fin d → ℝ) (i : Fin m) :
    let t := quad (col (v i)) (resolve (minor w i v) z) / d
    quad (col (v i)) (resolve (W w v) z) / d = t/(1-(alpha d w i:ℂ)*t) := by
  obtain ⟨h,hne,_⟩ := rank_equation (W_sym w v) (minor_sym w i v) hz (minor_remove w v i)
  have he : (alpha d w i:ℂ)/(d:ℂ) = (coeff d w i:ℂ) := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_div]
    congr 1
    unfold alpha coeff
    field_simp
    rw [sq_sqrt (by positivity),mul_comm]
  dsimp only
  rw [← mul_div_assoc,mul_comm (alpha d w i:ℂ),mul_div_assoc,he,mul_comm _ (coeff d w i:ℂ),
    eq_div_iff hne,div_mul_eq_mul_div,mul_comm _ (1-_),h]

theorem row_error (h : Rates d η t) (hz : η ≤ z.im) (i : Fin m)
    (he : ‖quad (col (v i)) (resolve (minor w i v) z) - (resolve (minor w i v) z).trace‖ ≤
      error d η t) :
    ‖quad (col (v i)) (resolve (minor w i v) z)/d - (resolve (W w v) z).trace/d‖ ≤
      budget d η t := by
  have hu := rank_trace_distance (W_sym w v) (minor_sym _ _ _) (h.pos.trans_le hz)
    (minor_remove w v i)
  rw [norm_sub_rev] at hu
  rw [← sub_div,norm_div,Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he hu)) (by positivity)).trans ?_
  refine le_trans ?_ (le_add_of_nonneg_right (show 0 ≤ 100*t/√d from by have := h.ht; positivity))
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add le_rfl
    (div_le_div₀ (by linarith only [h.tail]) (by linarith only [h.tail]) h.pos hz)

theorem bulk_relation (hd : 0 < d) (ha : ∀ i, |√d*w i| ≤ 1/8) (hs : ‖s‖ ≤ 3) :
    bulk d w s * s = ∑ i, (coeff d w i:ℂ) * (s/(1-(alpha d w i:ℂ)*s)-s) := by
  unfold bulk
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have he : (coeff d w i:ℂ) * (alpha d w i:ℂ) = (w i:ℂ)^2 := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_pow]
    congr 1
    unfold coeff alpha
    field_simp
  have h1 : ‖(alpha d w i:ℂ)‖ ≤ 1/8 := by rw [Complex.norm_real,Real.norm_eq_abs]; exact ha i
  have hn := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
    (denom h1 (hs.trans (by norm_num))))
  change (w i:ℂ)^2*s/(1-(alpha d w i:ℂ)*s)*s = _
  rw [← he]
  field_simp [hn]
  ring

theorem sample_residual (h : Rates d η t) (hz : η ≤ z.im)
    (ha : ∀ i, |√d*w i| ≤ 1/8) (hl : ∑ i, |coeff d w i| ≤ log d ^ 500)
    (he : ∀ i, ‖quad (col (v i)) (resolve (minor w i v) z) - (resolve (minor w i v) z).trace‖ ≤
      error d η t) :
    Residual (sampleSpectrum w v) (bulk d w) η z := by
  intro hs
  let s := stieltjes (sampleSpectrum w v) z
  have hz' := h.pos.trans_le hz
  have hs' : s = (resolve (W w v) z).trace / d := (scaled_trace (sample_sym w 1 v) hz').symm
  change ‖(z-bulk d w s)*s-1‖ ≤ _
  rw [sub_mul,sub_right_comm,trace_relation h.hd hz' w v hs',bulk_relation h.hd ha hs,
    ← sum_sub_distrib]
  have hbound (i) : ‖(coeff d w i:ℂ) * (quad (col (v i)) (resolve (W w v) z)/d-s) -
      (coeff d w i:ℂ) * (s/(1-(alpha d w i:ℂ)*s)-s)‖ ≤
        |coeff d w i| * (4*budget d η t) := by
    let y := quad (col (v i)) (resolve (minor w i v) z)/d
    have hi : ‖y-s‖ ≤ budget d η t := by rw [hs']; exact row_error h hz _ (he i)
    have hy : ‖y‖ ≤ 4 := by
      have hh : ‖s‖ ≤ 3 := hs
      linarith only [norm_sub_norm_le y s,hi,h.budget_le,hh]
    have h1 : ‖(alpha d w i:ℂ)‖ ≤ 1/8 := by rw [Complex.norm_real,Real.norm_eq_abs]; exact ha i
    rw [← mul_sub,sub_sub_sub_cancel_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      row_relation h.hd hz']
    exact mul_le_mul_of_nonneg_left ((fraction_diff h1 hy (hs.trans (by norm_num))).trans
      (mul_le_mul_of_nonneg_left hi (by norm_num))) (abs_nonneg _)
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => hbound i)).trans ?_)
  rw [← Finset.sum_mul]
  have hb := h.budget_nonneg
  refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans (le_trans ?_ h.step)
  rw [le_div_iff₀ h.pos]
  have hp : 0 < log d := by linarith only [h.loglarge]
  linarith only [mul_le_mul_of_nonneg_left h.small
    (show 0 ≤ log d ^ 500 * budget d η t by positivity),
    show 0 ≤ log d ^ 500 * budget d η t by positivity]

end EllipsoidFitting.CriticalCLT.Spectral.Green
