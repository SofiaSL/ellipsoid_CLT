import roadmap.ellipsoid_clt_score_level

/-!
# Score in the common reference direction

All three levels use the same testing vector. The affine offset of a
trace-one equation contributes a single scalar error term.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Matrix Finset
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral
variable {d n m : ℕ} {X : Mat d} {x : ℝ}

def probe (S : MatE d) (z : Cloud d m) :=
  ofMat (sampleMatrix (fun i => -test S (z i)) 1 z)

def value (S : MatE d) (z : Cloud d m) (X : Mat d) :=
  ⟪probe S z,unit X - S⟫

theorem probe_base (S : MatE d) (z : Cloud d m) :
    ⟪probe S z,S⟫ = -tested S z := by
  rw [probe,sample_pair,tested,← sum_neg_distrib]
  simp only [test,neg_mul,sq]

theorem probe_slice (S : MatE d) (z : Cloud d m) (hX : X.trace = 1) :
    (∑ i, -test S (z i) * (z i ⬝ᵥ (X *ᵥ z i) - 1)) =
      √2 * ‖ofMat X‖ * (value S z X - tested S z) := by
  have hn := norm_pos hX
  rw [value,inner_sub_right,probe_base,sub_neg_eq_add,add_sub_cancel_right,unit,
    real_inner_smul_right,probe,sample_pair,← mul_assoc,mul_assoc (√2) ‖ofMat X‖,
    mul_inv_cancel₀ hn.ne',mul_one,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [testRow,toMat_ofMat,hX,one_mul]
  field_simp

def factor (d : ℕ) := √2 * traceCenter d / √d

def weights (S : MatE d) (z : Cloud d m) (e : Fin m → Fin n) (j : Fin n) :=
  ∑ i, if e i = j then factor d * (-test S (z i)) else 0

def correction (S : MatE d) (z : Cloud d m) (x : ℝ) :=
  -(factor d) * (∑ i, test S (z i)) * ((4+x)/d)

private theorem expand_score (S : MatE d) (z : Cloud d m) (e : Fin m → Fin n)
    (v : Cloud d n) (hv : ∀ i, v (e i) = z i) (x : ℝ) (X : Mat d) :
    sliceScore v (weights S z e) x X =
    factor d * (∑ i, -test S (z i) * (z i ⬝ᵥ (X *ᵥ z i) - 1)) + correction S z x := by
  simp only [sliceScore,weights,sum_mul]
  rw [sum_comm]
  simp only [ite_mul,zero_mul,sum_ite_eq,Finset.mem_univ,ite_true,hv,correction,mul_sum,sum_mul,
    ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem calibration (X : Mat d) : sliceSize X = √(d:ℝ)*‖ofMat X‖ := by
  rw [sliceSize,Real.sqrt_mul (by positivity),← norm_sq_ofMat,Real.sqrt_sq (norm_nonneg _)]

theorem score_eq (hd : 0 < d) (S : MatE d) (z : Cloud d m) (e : Fin m → Fin n)
    (v : Cloud d n) (hv : ∀ i, v (e i) = z i) (x : ℝ) (hX : X.trace = 1) :
    sliceScore v (weights S z e) x X = traceCenter d * sliceSize X *
      (2*(value S z X-tested S z)/d) + correction S z x := by
  rw [expand_score S z e v hv,probe_slice S z hX,calibration,factor]
  congr 1
  field_simp
  rw [sq_sqrt (by positivity),sq_sqrt (by positivity)]
  ring

private theorem sum_bound (h : Large d) (hm : m = lastBlockSize d)
    (S : MatE d) (z : Cloud d m) (ht : |tested S z-m| ≤ slack d) :
    |∑ i, test S (z i)| ≤ 2*m := by
  have hp : 100*(d:ℝ) ≤ m := by exact_mod_cast h.many.trans hm.ge
  have hh : tested S z ≤ 4*m := by
    linarith only [hp,(abs_le.mp ht).2,h.slack_dim,Nat.cast_nonneg (α:=ℝ) d]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin m => (1:ℝ)) (fun i => test S (z i))
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hc
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  exact hc.trans ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq (by ring))

theorem correction_le (h : Large d) (hm : m = lastBlockSize d)
    (S : MatE d) (z : Cloud d m) (ht : |tested S z-m| ≤ slack d)
    (hc : |traceCenter d| ≤ 2) (hx : |x| ≤ 1) :
    |correction S z x| ≤ 1/log d := by
  have hd := h.hd
  have hp := h.pos
  have h1 : |4+x| ≤ 5 := by linarith only [abs_add_le 4 x,hx,show |(4:ℝ)|=4 by norm_num]
  have h2 : √(2:ℝ) ≤ 2 := sqrt_le_iff.mpr (by norm_num)
  have hb := (sum_bound h hm S z ht).trans
    (mul_le_mul_of_nonneg_left ((show (m:ℝ) ≤ lastBlockSize d by exact_mod_cast hm.le).trans h.upper) zero_le_two)
  rw [correction,abs_mul,abs_mul,abs_neg,factor,abs_div,abs_mul,abs_of_nonneg (sqrt_nonneg _),
    abs_of_nonneg (sqrt_nonneg _),abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)]
  refine (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul h2 hc (abs_nonneg _)
    (by norm_num)) (sqrt_nonneg _)) hb (abs_nonneg _) (by positivity))
    (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)) (by positivity) (by positivity)).trans ?_
  have h3 : 40*log d^1001 ≤ √d := by
    refine le_trans ?_ ((pow_le_pow_right₀ h.one (by decide : (1002:ℕ) ≤ 10000)).trans h.gap)
    rw [pow_succ _ 1001,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [h.big]) (by positivity)
  field_simp
  linarith only [h3]

end EllipsoidFitting.CriticalCLT.Offset.Score
