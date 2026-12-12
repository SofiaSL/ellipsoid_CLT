import roadmap.ellipsoid_clt_row_refined
import roadmap.ellipsoid_clt_mixed_projection
import roadmap.ellipsoid_clt_fourier_correction

/-!
# Propagating the short-word bounds through the signed polynomial

An error of size L⁻⁵⁰⁰ can be amplified by at most four factors of
the integration length. For the square of the cubic term one first
simplifies its reference value, so only one factor carries this loss.
-/

noncomputable section
open Real
namespace EllipsoidFitting.CriticalCLT.GOE.Mixed

structure Close (L : ℝ) (k : ℕ) (x y : ℂ) : Prop where
  large : 20 ≤ L
  left : ‖x‖ ≤ L^k
  right : ‖y‖ ≤ L^k
  err : ‖x-y‖ ≤ L^k*(L^500)⁻¹

namespace Close
variable {x y u v : ℂ} {i j k : ℕ} {L : ℝ}

theorem same (hL : 20 ≤ L) (h : ‖x‖ ≤ L^k) : Close L k x x := by
  have hp : 0 < L := by linarith
  exact ⟨hL,h,h,by rw [sub_self,norm_zero]; positivity⟩

theorem const (hL : 20 ≤ L) (h : ‖x‖ ≤ 20) : Close L 1 x x :=
  same hL (by rw [pow_one]; exact h.trans hL)

theorem weaken (h : Close L i x y) (hi : i ≤ j) : Close L j x y := by
  have hp := h.large
  have hl : 1 ≤ L := by linarith
  have he := pow_le_pow_right₀ hl hi
  exact ⟨hp,h.left.trans he,h.right.trans he,
    h.err.trans (mul_le_mul_of_nonneg_right he (by positivity))⟩

theorem neg (h : Close L i x y) : Close L i (-x) (-y) := by
  refine ⟨h.large,by simpa using h.left,by simpa using h.right,?_⟩
  rw [neg_sub_neg,norm_sub_rev]
  exact h.err

theorem add (h : Close L i x y) (g : Close L j u v) : Close L (max i j + 1) (x+u) (y+v) := by
  have he := h.weaken (le_max_left i j)
  have hf := g.weaken (le_max_right i j)
  have hl := h.large
  have hp : 0 < L := by linarith
  have hb : L^(max i j)+L^(max i j) ≤ L^(max i j+1) := by
    rw [pow_succ,← mul_two];gcongr;linarith
  refine ⟨hl,(norm_add_le _ _).trans ((add_le_add he.left hf.left).trans hb),
    (norm_add_le _ _).trans ((add_le_add he.right hf.right).trans hb),?_⟩
  rw [show x+u-(y+v) = (x-y)+(u-v) by abel]
  refine (norm_add_le _ _).trans ((add_le_add he.err hf.err).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem sub (h : Close L i x y) (g : Close L j u v) : Close L (max i j + 1) (x-u) (y-v) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add g.neg

theorem mul (h : Close L i x y) (g : Close L j u v) : Close L (i+j+1) (x*u) (y*v) := by
  have hl := h.large
  have hp : 1 ≤ L := by linarith
  have hm : L^i*L^j ≤ L^(i+j+1) := by rw [← pow_add];exact pow_le_pow_right₀ hp (by omega)
  refine ⟨hl,(norm_mul_le _ _).trans ((mul_le_mul h.left g.left (norm_nonneg _) (by positivity)).trans hm),
    (norm_mul_le _ _).trans ((mul_le_mul h.right g.right (norm_nonneg _) (by positivity)).trans hm),?_⟩
  rw [show x*u-y*v = (x-y)*u+y*(u-v) by ring]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul h.err g.left (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul h.right g.err (norm_nonneg _) (by positivity)))).trans ?_)
  rw [pow_succ L (i+j),pow_add L i j]
  linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ L by linarith)
    (show 0 ≤ L^i*L^j*(L^500)⁻¹ by positivity)]

theorem sq (h : Close L i x y) : Close L (i+i+1) (x^2) (y^2) := by
  rw [_root_.sq,_root_.sq];exact h.mul h

theorem cube (h : Close L i x y) : Close L (i+i+1+i+1) (x^3) (y^3) := by
  rw [pow_succ,pow_succ];exact h.sq.mul h

theorem fourth (h : Close L i x y) : Close L (i+i+1+(i+i+1)+1) (x^4) (y^4) := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,pow_mul];exact h.sq.sq

theorem div (h : Close L i x y) (u : ℂ) (hu : 1 ≤ ‖u‖) : Close L i (x/u) (y/u) := by
  refine ⟨h.large,?_,?_,?_⟩
  · rw [norm_div]; exact (div_le_self (norm_nonneg _) hu).trans h.left
  · rw [norm_div]; exact (div_le_self (norm_nonneg _) hu).trans h.right
  · rw [← sub_div,norm_div]; exact (div_le_self (norm_nonneg _) hu).trans h.err

theorem small (h : Close L i x y) (hi : i ≤ 500) : ‖x-y‖ ≤ 1 := by
  have hl : 1 ≤ L := by linarith [h.large]
  exact h.err.trans (by rw [← div_eq_mul_inv,div_le_one (by positivity)]
                        exact pow_le_pow_right₀ hl hi)

theorem measured (hl : 20 ≤ L) (he : ‖x-y‖ ≤ (L^500)⁻¹) (h : Close L i y u) :
    Close L (i+1) x u := by
  have hp : 1 ≤ L := by linarith
  have hx : Close L 0 (x-y) 0 := by
    have hy : (L^500)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp)
    exact
      (show Close L 0 (x-y) 0 from ⟨hl,by rw [pow_zero];exact he.trans hy,
        by simp,by simpa using he⟩)
  simpa using hx.add h

theorem square_error (h : Close L i x y) (hi : i ≤ 500) (hy : ‖y‖ ≤ L^k) :
    ‖x^2-y^2‖ ≤ L^(i+k+1)*(L^500)⁻¹ := by
  have hl := h.large
  have hp : 1 ≤ L := by linarith
  have ht : ‖x+y‖ ≤ L^k*L := by
    refine (norm_add_le _ _).trans ?_
    linarith only [norm_le_norm_sub_add x y,h.small hi,hy,one_le_pow₀ (n:=k) hp,
      mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ L^k)]
  rw [sq_sub_sq,norm_mul]
  exact (mul_le_mul ht h.err (norm_nonneg _) (by positivity)).trans_eq
    (by rw [pow_succ,pow_add];ring)

end Close
def ideal (c h : ℂ) : ℕ → ℂ
  | 0 => c
  | 1 => h/2
  | 2 => h^2*(8/5*c) + (1-h^2)*c
  | 3 => h
  | 4 => 1/2
  | 5 => 8/5*c
  | 6 => 1
  | 7 => h*(8/5*c)
  | 8 => h
  | 9 => h^2 + (1-h^2)/2
  | _ => h^2 + (1-h^2)*c^2

theorem ideal_close {L : ℝ} {c a h : ℂ} (hc : ‖c‖ ≤ 20) (hh : Close L 1 a h)
    {n : ℕ} (hn : n ≤ 10) : Close L 12 (ideal c a n) (ideal c h n) := by
  have hl := hh.large
  have h0 := Close.const hl hc
  have h1 := Close.const (x:=1) hl (by norm_num)
  have h2 := Close.const (x:=(8:ℂ)/5) hl (by rw [norm_div];norm_num)
  have h3 := h2.mul h0
  have h4 := h1.sub hh.sq
  interval_cases n
  · exact h0.weaken (by decide)
  · exact (hh.div 2 (by norm_num)).weaken (by decide)
  · exact ((hh.sq.mul h3).add (h4.mul h0)).weaken (by decide)
  · exact hh.weaken (by decide)
  · exact (h1.div 2 (by norm_num)).weaken (by decide)
  · exact h3.weaken (by decide)
  · exact h1.weaken (by decide)
  · exact (hh.mul h3).weaken (by decide)
  · exact hh.weaken (by decide)
  · exact (hh.sq.add (h4.div 2 (by norm_num))).weaken (by decide)
  · exact (hh.sq.add (h4.mul h0.sq)).weaken (by decide)

def base : ℝ := 4/(3*π)

theorem base_norm : ‖(base:ℂ)‖ ≤ 20 := by
  rw [Complex.norm_real,Real.norm_eq_abs,base,abs_of_nonneg (by positivity),
    div_le_iff₀ (by positivity)]
  linarith [Real.pi_gt_three]

theorem ideal_reference {a b : ℝ} (hab : a^2+b^2=1) {n : ℕ} (hn : n ≤ 10) :
    (reference a (-b) n:ℂ) = ideal base a n := by
  have he : (-b)^2 = 1-a^2 := by linarith
  have hf : 32/(15*π) = 8/5*base := by unfold base;ring

  have hb : 4/(3*π) = base := rfl
  interval_cases n <;> simp only [reference,ideal,he,hf,hb] <;> push_cast <;> ring

theorem close_radius {L r a : ℝ} (hl : 20 ≤ L) (ha : |a| ≤ 1)
    (hr : |r-a/2| ≤ (L^500)⁻¹) : Close L 1 a (2*r) := by
  have hp : 1 ≤ L := by linarith
  have hu := hr.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hp))
  have he : |a-2*r| = 2*|r-a/2| := by
    rw [show a-2*r = -(2*(r-a/2)) by ring,abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨hl,by rw [Complex.norm_real,Real.norm_eq_abs,pow_one];linarith,?_,?_⟩
  · rw [← Complex.ofReal_ofNat,← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,pow_one]
    linarith only [ha,hl,hu,he,abs_sub_abs_le_abs_sub (2*r) a,abs_sub_comm a (2*r)]
  · rw [← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,pow_one,he]
    exact mul_le_mul (by linarith) hr (abs_nonneg _) (by positivity)

open Matrix TighterWindow Spectral Graph.OriginalEstimatesProof

def measured {d : ℕ} (X Y : Mat d) (n : ℕ) : ℂ := value (shape n) X Y

def ordinary {d : ℕ} (X : Mat d) (n : ℕ) : ℂ := ((X^n).trace/(d:ℝ) : ℝ)

set_option maxRecDepth 16384 in
theorem mixed_close {L r a b : ℝ} {d : ℕ} {X Y : Mat d} (hl : 20 ≤ L) (ha : |a| ≤ 1)
    (hab : a^2+b^2=1) (hr : |r-a/2| ≤ (L^500)⁻¹)
    (hv : ∀ n ≤ 10, |value (shape n) X Y - reference a (-b) n| < (L^500)⁻¹)
    (n : ℕ) (hn : n ≤ 10) :
    Close L 13 (measured X Y n) (ideal base (2*r) n) := by
  refine Close.measured hl ?_ (ideal_close base_norm (close_radius hl ha hr) hn)
  rw [measured,← ideal_reference hab hn,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (hv n hn).le

set_option maxRecDepth 16384 in
private theorem pure_error {L D : ℝ} (hL : 10000000000 ≤ L) (hD : 0 < D)
    (hp : L^502 ≤ D) {n : ℕ} (hn : n ≤ 4) :
    4*L*128^n/D ≤ (L^500)⁻¹ := by
  have hl : 0 < L := by linarith
  have he : 4*(128:ℝ)^n ≤ L :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hn)
      (by norm_num : (0:ℝ) ≤ 4)).trans (by linarith)
  rw [div_le_iff₀ hD,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact le_trans (by rw [show 4*L*128^n*L^500 = 4*128^n*L^501 by ring,
    show L^502 = L*L^501 by ring];exact mul_le_mul_of_nonneg_right he (by positivity)) hp

theorem ordinary_close {d : ℕ} {g : MatE d} (hd : 0 < d) (hl : 10000000000 ≤ log d)
    (hp : log d ^ 502 ≤ (d:ℝ)) (hg : PurePowers g) (n : ℕ) (hn : n ≤ 4) :
    Close (log d) 13 (ordinary (normalized g) n) (unitSemicircleMoment n) := by
  have hL : 20 ≤ log d := by linarith
  have hD : 0 < (d:ℝ) := by positivity
  have he : ‖ordinary (normalized g) n - (unitSemicircleMoment n:ℂ)‖ ≤ (log (d:ℝ)^500)⁻¹ := by
    rw [ordinary,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,div_sub' hD.ne',
      abs_div,abs_of_pos hD]
    exact (div_le_div_of_nonneg_right (hg n) hD.le).trans (pure_error hl hD hp hn)
  have ht : ‖(unitSemicircleMoment n:ℂ)‖ ≤ 20 := by
    interval_cases n <;> norm_num [semicircle_zero,semicircle_first,semicircle_second,
      semicircle_third,semicircle_fourth]
  exact (Close.measured hL he (Close.const hL ht)).weaken (by decide)

end EllipsoidFitting.CriticalCLT.GOE.Mixed
