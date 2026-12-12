import roadmap.ellipsoid_clt_empirical_inverse

/-!
# Empirical spectral transport by a scalar equation

A model is a probability distribution on the small real poles of the rational
part of the inverse Stieltjes transform. It includes the zero pole distribution,
which gives the ordinary semicircle equation. A sign reversal reflects the
spectrum and the poles simultaneously.
-/
noncomputable section
open Real Finset Filter
open scoped Topology ComplexConjugate
namespace EllipsoidFitting.CriticalCLT.Spectral.Transport
variable {d m : ℕ} {η : ℝ}

structure Model (m : ℕ) where
  mass : Fin m → ℝ
  pole : Fin m → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1
  small : ∀ i, |pole i| ≤ 1/8

namespace Model
variable (M : Model m)

def part (s : ℂ) := ∑ i, (M.mass i : ℂ) * s / (1 - (M.pole i : ℂ)*s)
def K (s : ℂ) := s⁻¹ + M.part s
def q := ∑ i, M.mass i * M.pole i
def p := ∑ i, M.mass i * M.pole i ^ 2

lemma p_nonneg : 0 ≤ M.p := sum_nonneg fun i _ => mul_nonneg (M.nonneg i) (sq_nonneg _)

lemma pole_le (i : Fin m) : ‖(M.pole i : ℂ)‖ ≤ 1/8 := by
  simpa only [Complex.norm_real,Real.norm_eq_abs] using M.small i

lemma sum_mass : ∑ i, (M.mass i : ℂ) = 1 := by exact_mod_cast M.total

lemma sum_mul (z : ℂ) : ∑ i, (M.mass i : ℂ) * z = z := by
  rw [← Finset.sum_mul,M.sum_mass,one_mul]

private lemma div_im (s : ℂ) (i : Fin m) :
    ((M.mass i : ℂ)*s/(1-(M.pole i : ℂ)*s)).im =
      M.mass i * (s.im / ‖1-(M.pole i : ℂ)*s‖^2) := by
  rw [Complex.div_im,Complex.normSq_eq_norm_sq]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re]
  ring

theorem barrier {s : ℂ} (hs : ‖s‖ = 2) (hi : s.im < 0) : (M.K s).im ≤ 0 := by
  have h₁ : (M.part s).im ≤ s.im/4 := by
    unfold part
    rw [Complex.im_sum]
    calc
      _ ≤ ∑ i, M.mass i * (s.im/4) := by
        refine sum_le_sum fun i _ => ?_
        rw [M.div_im]
        refine mul_le_mul_of_nonneg_left ?_ (M.nonneg i)
        have hh := Green.denom (M.pole_le i) (hs.le.trans (by norm_num))
        have hu : ‖1-(M.pole i : ℂ)*s‖ ≤ 2 := by
          apply (norm_sub_le _ _).trans
          rw [norm_one,norm_mul,hs]
          linarith [M.pole_le i]
        rw [div_le_div_iff₀ (by have : 0 < ‖1-(M.pole i : ℂ)*s‖ := by linarith
                                positivity) (by norm_num)]
        nlinarith only [mul_le_mul_of_nonpos_left
          (pow_le_pow_left₀ (norm_nonneg _) hu 2) hi.le]
      _ = _ := by rw [← Finset.sum_mul,M.total,one_mul]
  rw [K,Complex.add_im,Complex.inv_im,Complex.normSq_eq_norm_sq,hs]
  linarith
end Model

def point (x y : ℝ) : ℂ := x + y*Complex.I

@[simp] lemma point_im (x y : ℝ) : (point x y).im = y := by simp [point]
@[simp] lemma point_re (x y : ℝ) : (point x y).re = x := by simp [point]

theorem nonzero {z : ℂ} (hz : 0 < z.im) (a : ℝ) : z - (a:ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem stieltjes_im (hd : 0 < d) (x : Fin d → ℝ) {z : ℂ} (hz : 0 < z.im) :
    (stieltjes x z).im < 0 := by
  have := Fin.pos_iff_nonempty.mp hd
  have he : stieltjes x z = (∑ i, (z - (x i:ℂ))⁻¹) / ((d:ℝ):ℂ) := by
    simp [stieltjes]
  rw [he,Complex.div_ofReal_im,Complex.im_sum]
  apply div_neg_of_neg_of_pos _ (by positivity)
  refine sum_neg (fun i _ => ?_) univ_nonempty
  rw [Complex.inv_im,Complex.sub_im,Complex.ofReal_im,sub_zero]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hz) (Complex.normSq_pos.mpr (nonzero hz _))

theorem stieltjes_norm (hd : 0 < d) (x : Fin d → ℝ) {z : ℂ} (hz : 0 < z.im) :
    ‖stieltjes x z‖ ≤ 1/z.im := by
  rw [stieltjes,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  apply (sum_le_sum (fun i _ => Green.kernel_norm hz (x i))).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem stieltjes_continuous (x : Fin d → ℝ) {z : ℂ} (hz : 0 < z.im) :
    ContinuousAt (stieltjes x) z := by
  unfold stieltjes
  apply ContinuousAt.div_const
  change Tendsto (fun t : ℂ => ∑ i, (t-(x i:ℂ))⁻¹) (𝓝 z) _
  exact tendsto_finsetSum _ (fun i _ => (continuousAt_id.sub continuousAt_const).inv₀ (nonzero hz (x i)))

theorem bootstrap (hd : 0 < d) {x : Fin d → ℝ} {M : Model m} (h : Empirical x M.K η (η^4))
    (hη : 0 < η) (hη' : η ≤ 1/2) {z : ℂ} (hy : η ≤ z.im) (hu : z.im ≤ 10) (hx : |z.re| ≤ 10) :
    ‖stieltjes x z‖ < 2 := by
  let f := fun y : ℝ => ‖stieltjes x (point z.re y)‖
  have hf : ContinuousOn f (Set.Icc z.im 10) := by
    intro y hy'
    have he : 0 < (point z.re y).im := by rw [point_im]; exact (hη.trans_le hy).trans_le hy'.1
    exact ((stieltjes_continuous x he).norm.comp (show ContinuousAt (point z.re) y by
      unfold point;fun_prop)).continuousWithinAt
  have hi : f 10 ≤ 2 := by
    apply (stieltjes_norm hd x (by simp : 0 < (point z.re 10).im)).trans
    rw [point_im];norm_num
  by_contra! hm
  have h0 : 2 ≤ f z.im := by simpa [f,point,Complex.re_add_im] using hm
  obtain ⟨y,hy',hy₀⟩ := intermediate_value_Icc' hu hf (show (2:ℝ) ∈ Set.Icc (f 10) (f z.im) from ⟨hi,h0⟩)
  have hp : η ≤ (point z.re y).im := by rw [point_im]; exact hy.trans hy'.1
  have hb := M.barrier hy₀ (stieltjes_im hd x (hη.trans_le hp))
  have he := h _ hp (by rw [point_im];exact hy'.2) (by rwa [point_re]) hy₀.le
  have h₁ := (Complex.abs_im_le_norm _).trans he
  rw [Complex.sub_im] at h₁
  have h₂ : η^4 < η := by
    nlinarith only [hη,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη.le hη' 3) hη.le]
  linarith only [hp,hb,(abs_le.mp h₁).1,h₂]

end EllipsoidFitting.CriticalCLT.Spectral.Transport
