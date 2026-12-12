import roadmap.ellipsoid_clt_row_polynomial

/-!
# Conditional covariance estimates for a central tilt

A single resolvent identity controls the change caused by the direction.
The pure covariance trace already satisfies the semicircle cancellation,
so the scalar correction may be estimated at the full cutoff time.
-/

noncomputable section
open Real Matrix Set
open scoped Matrix Matrix.Norms.L2Operator
namespace EllipsoidFitting.CriticalCLT.Spectral
open RowVariation

variable {d : ℕ} {U Y S : CMat d} {y p η q : ℝ}

/-! ## The Neumann inverse and its trace -/

def neumann (M : CMat d) := ∑' n : ℕ, M^n

theorem neumann_bound (hd : 0 < d) {M : CMat d} (hm : ‖M‖ ≤ 1/2) : ‖neumann M‖ ≤ 2 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hs := summable_geometric_of_norm_lt_one (show ‖M‖ < 1 by linarith)
  refine (hs.hasSum.norm_le_of_bounded
    (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    (fun n => (norm_pow_le M n).trans (pow_le_pow_left₀ (norm_nonneg _) hm n))).trans_eq ?_
  norm_num

theorem neumann_variation {M : CMat d} (hm : ‖M‖ < 1) (hy : ‖M+Y‖ < 1) :
    neumann (M+Y)-neumann M = neumann (M+Y)*Y*neumann M := by
  have ha : neumann (M+Y) * (1 - (M+Y)) = 1 := geom_series_mul_neg _ hy
  have hb : (1-M) * neumann M = 1 := mul_neg_geom_series _ hm
  calc
    _ = neumann (M+Y) * ((1-M) - (1-(M+Y))) * neumann M := by
      rw [Matrix.mul_sub,Matrix.sub_mul,ha,Matrix.one_mul,Matrix.mul_assoc,hb,Matrix.mul_one]
    _ = _ := by rw [show (1-M)-(1-(M+Y)) = Y by abel]

namespace ProbeData

variable (h : ProbeData U Y y p η)
include h

theorem inverse_bound : ‖neumann (probeShift U y + Y)‖ ≤ 2 :=
  neumann_bound h.hd (h.total_bound.trans h.radius.le)

theorem inverse_difference : ‖neumann (probeShift U y + Y) - neumann (probeShift U y)‖ ≤ 4*‖Y‖ := by
  have hm := probeShift_small h.op h.tiny_tilt
  rw [neumann_variation (hm.trans (by norm_num))
    ((h.total_bound.trans_lt h.radius).trans (by norm_num))]
  exact (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right h.inverse_bound (norm_nonneg _)))
    (neumann_bound h.hd hm.le) (norm_nonneg _) (by positivity)).trans_eq (by ring))

theorem inverse_mean :
    ‖(neumann (probeShift U y + Y)).trace - radialCenter d‖ ≤ 200*p*√d := by
  have hp := h.ppos
  have hd := h.dim
  have hD : 4 ≤ (d:ℝ) := by exact_mod_cast h.dimension
  have hb : (d:ℝ)*(4*‖Y‖) ≤ 160*p*√d := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.test (by norm_num : (0:ℝ) ≤ 4))
      hd.le).trans_eq ?_
    field_simp
    rw [sq_sqrt hd.le]
    ring
  have hc : ‖(d:ℂ)-radialCenter d‖ ≤ 1 := by
    rw [radialCenter,← Complex.ofReal_natCast,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,sub_add_cancel_left,abs_neg,
      abs_of_nonneg (sub_nonneg.mpr ((div_le_one hd).mpr hD))]
    exact sub_le_self _ (by positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (neumann (probeShift U y)).trace _).trans ?_
  rw [← trace_sub]
  refine (add_le_add ((norm_trace_le _).trans
    ((mul_le_mul_of_nonneg_left h.inverse_difference hd.le).trans hb))
    ((norm_sub_le_norm_sub_add_norm_sub _ (d:ℂ) _).trans
      (add_le_add (inverse_trace_bound h.op h.tiny_tilt h.pure) hc))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h.root hp.le,h.hp]

end ProbeData

/-! ## Converting covariance tests to bounds on the scalar integral -/

theorem scalar_bounds_of_trace (h : ProbeScale d p η) (hs : ‖S‖ ≤ 2)
    (ht : ‖S.trace-radialCenter d‖ ≤ 200*p*√d) (hq : |q| *√d ≤ p*η) :
    ScalarBounds S q (radialCenter d) p (p^20*η) := by
  have hp := h.ppos
  have he := h.pos
  have hd := h.dim
  have hu : 200*p^2*|q| *√d ≤ p^20*η := by
    have hb : 200*p^3 ≤ p^20 := by
      rw [show (20:ℕ) = 17+3 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right ((by norm_num : (200:ℝ) ≤ 32000^17).trans
        (pow_le_pow_left₀ (by norm_num) h.large _)) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg p),
      mul_le_mul_of_nonneg_right hb he.le]
  have hv : 4*p*|q| *√d ≤ p^20*η := by
    linarith only [hu,mul_le_mul_of_nonneg_right h.hp (show 0 ≤ p*|q| *√d by positivity),
      show 0 ≤ p*|q| *√d by positivity]
  have ha (s : ℝ) (hs' : s ∈ Icc (-p) p) : ‖scalarArg S q s‖*√d ≤ p^20*η := by
    rw [scalarArg,norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left (abs_le.mpr hs') (by positivity : 0 ≤ 2*|q|))
      hs (norm_nonneg _) (by positivity)) (Real.sqrt_nonneg _)).trans (by linarith only [hv])
  refine ⟨h.hp,h.small,?_,?_,?_,?_⟩
  · rw [scalarFirst,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (abs_nonneg _)) hp.le).trans
      (by linarith only [hu])
  · rw [scalarSecond,norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    have ht' := (norm_trace_le (S^2)).trans (mul_le_mul_of_nonneg_left
      ((norm_pow_le' S (by decide : 0 < (2:ℕ))).trans
        (pow_le_pow_left₀ (norm_nonneg _) hs 2)) hd.le)
    have hh := pow_le_pow_left₀ (by positivity) hv 2
    rw [mul_pow,sq_sqrt hd.le] at hh
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht' (sq_nonneg _))
      (sq_nonneg _)).trans ?_
    linarith only [hh,show 0 ≤ p^2*|q|^2*d by positivity]
  · intro s hs'
    exact (le_mul_of_one_le_right (norm_nonneg _) h.root).trans_lt
      ((ha s hs').trans_lt (h.small.trans_lt (by norm_num)))
  intro s hs'
  have hh := pow_le_pow_left₀ (by positivity) (ha s hs') 3
  rw [mul_pow,pow_succ (√d) 2,sq_sqrt hd.le] at hh
  refine le_trans ?_ hh
  rw [mul_comm (d:ℝ)]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hd.le h.root) (by positivity)

theorem scale_tilt (hd : 0 < d) (T : ℝ) :
    |rowScale d*T| *√d ≤ |tilt d T| := by
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have hs : 1 ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)];norm_num
  unfold RowVariation.rowScale tilt
  rw [abs_mul,abs_of_pos (by positivity : 0 < (√2*d)⁻¹),abs_div,abs_neg,
    abs_of_pos (by positivity : 0 < √d)]
  field_simp
  rw [Real.sq_sqrt hD.le]
  rw [mul_comm |T|]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hD.le hs) (abs_nonneg _)

end EllipsoidFitting.CriticalCLT.Spectral
