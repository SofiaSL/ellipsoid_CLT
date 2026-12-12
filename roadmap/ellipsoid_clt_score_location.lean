import roadmap.ellipsoid_clt_score_calibration

/-!
# Calibration of the square root of a fixed-level dimension
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow
variable {d n : ℕ} {v : Cloud d n} {x B ε δ : ℝ}

theorem Large.huge (h : Large d) {i j : ℕ} (hij : i < j) :
    10^20*log d^i ≤ log d^j := by
  refine le_trans ?_ (pow_le_pow_right₀ h.one hij)
  rw [pow_succ (log d) i,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [h.big])
    (pow_nonneg h.pos.le _)

theorem deficit_small (h : Large d) (hv : |pilotSurplusRV v| ≤ log d) (hx : |x| ≤ 1) :
    |levelDeficit v x| ≤ 2*log d := by
  have ha : x^2 ≤ 1 := by rw [← sq_abs];exact pow_le_one₀ (abs_nonneg _) hx
  apply (abs_add_le _ _).trans
  rw [abs_neg,abs_of_nonneg (mul_nonneg (div_nonneg kappa_pos.le
    (show (0:ℝ) ≤ 4 by norm_num)) (sq_nonneg _))]
  linarith only [mul_le_mul_of_nonneg_left ha kappa_pos.le,hv,h.big,kappa_lt_one_fifth]

def Close (d : ℕ) (δ : ℝ) := |(lastBlockSize d:ℝ)-δ| ≤ 3*d*log d

theorem close_of_location (h : Scales d ε) (hb : |B| ≤ 2*log d)
    (hl : |((lastBlockSize d:ℝ)-δ)/d-B| ≤ ε) : Close d δ := by
  have hd := h.hd
  have hv : |((lastBlockSize d:ℝ)-δ)/d| ≤ 3*log d := by
    linarith only [hl,hb,h.small,h.one,abs_sub_abs_le_abs_sub (((lastBlockSize d:ℝ)-δ)/d) B]
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d),div_le_iff₀ (by positivity)] at hv
  unfold Close
  linarith only [hv]

theorem Close.both (hc : Close d δ) (h : Large d) :
    (lastBlockSize d:ℝ)/2 ≤ δ ∧ δ ≤ 2*(lastBlockSize d:ℝ) := by
  have hh := h.huge (show (1:ℕ)<1000 by decide)
  rw [pow_one] at hh
  unfold Close at hc
  constructor <;> linarith only [h.lower,(abs_le.mp hc).1,(abs_le.mp hc).2,
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) d),
    Nat.cast_nonneg (α:=ℝ) (lastBlockSize d)]

theorem Close.pos (hc : Close d δ) (h : Large d) : 0 < δ :=
  lt_of_lt_of_le (by have := h.mpos; positivity) (hc.both h).1

theorem Close.high (hc : Close d δ) (h : Large d) : 4*d*log d^178 ≤ δ := by
  have hh := h.huge (show (178:ℕ)<1000 by decide)
  linarith only [h.lower,(hc.both h).1,
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) d),
    Nat.cast_nonneg (α:=ℝ) (lastBlockSize d)]

theorem Close.upper (hc : Close d δ) (h : Large d) : √δ ≤ 2*√(lastBlockSize d) := by
  apply sqrt_le_iff.mpr
  rw [mul_pow,sq_sqrt (by positivity)]
  exact ⟨by positivity,by linarith only [(hc.both h).2,Nat.cast_nonneg (α:=ℝ) (lastBlockSize d)]⟩

theorem Close.cost (hc : Close d δ) (h : Large d) :
    (√(lastBlockSize d)-√δ)^2 ≤ d/log d := by
  let r : ℝ := lastBlockSize d
  have hr : 0 < r := by unfold r;have := h.mpos;positivity
  have hd := h.hd
  have hp := h.pos
  have hh : (3*d*log d)^2 ≤ d/log d*r := by
    have hl := h.huge (by decide : (3:ℕ)<1000)
    have h₁ : 9*(d:ℝ)*log d^3 ≤ r := by
      unfold r
      linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) d),h.lower,hr]
    field_simp
    linarith only [h₁]
  apply le_of_mul_le_mul_right _ hr
  calc
    _ ≤ (√r-√δ)^2 * (√r+√δ)^2 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact (sq_sqrt hr.le).symm.le.trans (pow_le_pow_left₀ (by positivity)
          (le_add_of_nonneg_right (sqrt_nonneg _)) _)
    _ = |r-δ|^2 := by rw [← mul_pow,show (√r-√δ)*(√r+√δ) = (√r)^2-(√δ)^2 by ring,sq_sqrt hr.le,sq_sqrt (hc.pos h).le,sq_abs]
    _ ≤ (3*d*log d)^2 := pow_le_pow_left₀ (abs_nonneg _) hc _
    _ ≤ _ := hh

theorem Level.of_dimension (h : Scales d ε) (hb : |B| ≤ 2*log d)
    (hl : |((lastBlockSize d:ℝ)-δ)/d-B| ≤ ε) (hw : Width (translated v x) (√δ)) :
    Level v x B ε := by
  have hc := close_of_location h hb hl
  refine ⟨√δ,sqrt_nonneg _,hc.upper h.toLarge,hw,?_⟩
  have hd := h.hd
  have he : |(lastBlockSize d:ℝ)-δ-B*d| ≤ ε*d := by
    rw [show (lastBlockSize d:ℝ)-δ-B*d = (((lastBlockSize d:ℝ)-δ)/d-B)*d by
      rw [sub_mul,div_mul_cancel₀ _ (by positivity)],abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)]
    exact mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)
  have hm : (√(lastBlockSize d)-√δ)^2 ≤ ε*d := (hc.cost h.toLarge).trans (by
    rw [div_eq_mul_one_div,mul_comm ε];exact mul_le_mul_of_nonneg_left h.precise (by positivity))
  rw [sub_sq,sq_sqrt (by positivity),sq_sqrt (hc.pos h.toLarge).le] at hm
  have hn := sq_nonneg (√(lastBlockSize d)-√δ)
  rw [sub_sq,sq_sqrt (by positivity),sq_sqrt (hc.pos h.toLarge).le] at hn
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,hm,hn,
    mul_nonneg h.eps.le (Nat.cast_nonneg (α:=ℝ) d)]

end EllipsoidFitting.CriticalCLT.Offset.Score
