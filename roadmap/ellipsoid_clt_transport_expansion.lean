import roadmap.ellipsoid_clt_transport_model

/-!
# The polynomial transport at both spectral edges

At an unperturbed semicircle root, the residual of the deformed equation
vanishes to first order at either edge. This extra factor of the imaginary
part controls the error in the smoothed distribution function.
-/
noncomputable section
open Real Finset Filter
open scoped Topology ComplexConjugate
namespace EllipsoidFitting.CriticalCLT.Spectral.Transport
variable {d m : ℕ} {η r x : ℝ} {M : Model m} {s : ℂ}


structure Small (M : Model m) (r : ℝ) : Prop where
  pos : 0 < r
  tiny : r ≤ 1/10^15
  first : |M.q| ≤ r
  second : M.p ≤ r
  tail : ∑ i, M.mass i * |M.pole i|^3 ≤ r^2

def c₂ (x : ℝ) := (x^2-1)/3
def c₃ (x : ℝ) := (x^3-2*x)/4
def move (M : Model m) (x : ℝ) := x + M.q*c₂ x + M.p*c₃ x

def height (x : ℝ) := √(1-(x/2)^2)
def root (x : ℝ) := point (x/2) (-height x)

lemma height_nonneg (x : ℝ) : 0 ≤ height x := sqrt_nonneg _

lemma height_sq (hx : |x| ≤ 2) : height x ^ 2 = 1-(x/2)^2 := by
  rw [height,sq_sqrt]
  obtain ⟨hx1,hx2⟩ := abs_le.mp hx
  nlinarith

@[simp] lemma root_im (x : ℝ) : (root x).im = -height x := by simp [root]
@[simp] lemma root_re (x : ℝ) : (root x).re = x/2 := by simp [root]

lemma root_norm (hx : |x| ≤ 2) : ‖root x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,root_re,root_im]
  linarith only [height_sq hx]

lemma root_mul (hx : |x| ≤ 2) : root x * conj (root x) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,root_norm hx]; norm_num

lemma root_add (x : ℝ) : root x + conj (root x) = (x:ℂ) := by
  apply Complex.ext <;> simp

lemma root_gap (x : ℝ) : ‖root x - conj (root x)‖ = 2*height x := by
  rw [show root x - conj (root x) = ((-2 * height x : ℝ):ℂ) * Complex.I from by
    apply Complex.ext <;> simp; ring,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg (height_nonneg _)]
  norm_num

lemma root_c₂ (hx : |x| ≤ 2) :
    root x ^ 2 - c₂ x = (root x - conj (root x))*(2*root x + conj (root x))/3 := by
  unfold c₂
  push_cast
  rw [← root_add x]
  linear_combination -(root_mul hx)/3

lemma root_c₃ (hx : |x| ≤ 2) :
    root x ^ 3 - c₃ x = (root x - conj (root x))*
      (3*root x^2 + 2*root x*conj (root x) + conj (root x)^2)/4 := by
  unfold c₃
  push_cast
  rw [← root_add x]
  linear_combination -(root x+conj (root x))*(root_mul hx)/2

theorem cancellation (M : Model m) (hx : |x| ≤ 2) :
    ((move M x:ℂ)*root x - (M.q:ℂ)*root x^3/3 - (M.p:ℂ)*root x^4/4).im =
      ((x:ℂ)*root x).im := by
  have h2 : (c₂ x:ℂ)*root x - root x^3/3 = (x:ℂ)/3 := by
    unfold c₂; push_cast
    rw [← root_add x]
    linear_combination (2*root x+conj (root x))*(root_mul hx)/3
  have h3 : (c₃ x:ℂ)*root x - root x^4/4 = ((x:ℂ)^2-1)/4 := by
    unfold c₃; push_cast
    rw [← root_add x]
    linear_combination (3*root x^2+3*root x*conj (root x)+conj (root x)^2-1)*(root_mul hx)/4
  have he : (move M x:ℂ)*root x - (M.q:ℂ)*root x^3/3 - (M.p:ℂ)*root x^4/4 =
      (x:ℂ)*root x + (M.q:ℂ)*(x:ℂ)/3 + (M.p:ℂ)*((x:ℂ)^2-1)/4 := by
    unfold move; push_cast
    linear_combination (M.q:ℂ)*h2+(M.p:ℂ)*h3
  rw [he]
  simp [sq]

def remainder (M : Model m) (s : ℂ) := M.part s - s - (M.q:ℂ)*s^2 - (M.p:ℂ)*s^3

lemma remainder_eq (M : Model m) (hs : ‖s‖ ≤ 2) :
    remainder M s = ∑ i, (M.mass i : ℂ)*(M.pole i : ℂ)^3*s^4 / (1-(M.pole i : ℂ)*s) := by
  unfold remainder Model.part Model.q Model.p
  push_cast
  conv_lhs => arg 1; arg 1; arg 2; rw [← M.sum_mul s]
  rw [Finset.sum_mul,Finset.sum_mul,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have hh := Green.denom (M.pole_le i) (hs.trans (by norm_num))
  have hn : 1-(M.pole i : ℂ)*s ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [eq_div_iff hn,sub_mul,sub_mul,sub_mul,div_mul_cancel₀ _ hn]
  ring

theorem remainder_le (h : Small M r) (hs : ‖s‖ ≤ 2) : ‖remainder M s‖ ≤ 32*r^2 := by
  rw [remainder_eq M hs]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left h.tail (by norm_num : (0:ℝ) ≤ 32))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have hh := Green.denom (M.pole_le i) (hs.trans (by norm_num))
  rw [norm_div,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (M.nonneg i),div_le_iff₀ (by linarith)]
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg s) hs 4)
    (mul_nonneg (M.nonneg i) (pow_nonneg (abs_nonneg (M.pole i)) 3))
  linarith only [h1,mul_le_mul_of_nonneg_left hh (mul_nonneg (M.nonneg i)
    (pow_nonneg (abs_nonneg (M.pole i)) 3))]

private lemma approx₂ (hx : |x| ≤ 2) (hs : ‖s‖ ≤ 2) :
    ‖s^2-c₂ x‖ ≤ 3*‖s-root x‖ + 2*height x := by
  apply (norm_sub_le_norm_sub_add_norm_sub (s^2) (root x ^ 2) _).trans
  apply add_le_add
  · rw [sq_sub_sq,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_add_le s (root x)).trans (by rw [root_norm hx]; linarith)
  · rw [root_c₂ hx,norm_div,norm_mul,root_gap]
    have h1 := norm_add_le (2*root x) (conj (root x))
    rw [norm_mul,root_norm hx, RCLike.norm_conj,root_norm hx] at h1
    norm_num at h1 ⊢
    nlinarith only [mul_le_mul_of_nonneg_left h1 (height_nonneg x)]

private lemma approx₃ (hx : |x| ≤ 2) (hs : ‖s‖ ≤ 2) :
    ‖s^3-c₃ x‖ ≤ 7*‖s-root x‖ + 3*height x := by
  apply (norm_sub_le_norm_sub_add_norm_sub (s^3) (root x ^ 3) _).trans
  apply add_le_add
  · rw [show s^3 - root x^3 = (s^2+s*root x+root x^2)*(s-root x) by ring,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_add_le _ _) le_rfl).trans
    rw [norm_pow,norm_mul,norm_pow,root_norm hx]
    nlinarith [norm_nonneg s]
  · rw [root_c₃ hx,norm_div,norm_mul,root_gap, mul_assoc (2:ℂ),root_mul hx]
    have hu : ‖3*root x^2+2*1+conj (root x)^2‖ ≤ 6 := by
      apply (norm_add_le _ _).trans
      apply (add_le_add (norm_add_le _ _) le_rfl).trans
      norm_num [norm_mul,norm_pow,root_norm hx]
    have h2 := mul_le_mul_of_nonneg_left hu (height_nonneg x)
    norm_num at h2 ⊢
    linarith only [h2]

theorem nearby (h : Small M r) (hx : |x| ≤ 2) (hs : ‖s‖ ≤ 2)
    (nz : s ≠ 0) (hη : 0 ≤ η) (hu : η ≤ r^2) :
    ‖M.K s - point (move M x) η - (s-root x)*(s-conj (root x))/s‖ ≤
      33*r^2 + 10*r*‖s-root x‖ + 5*r*height x := by
  have hf : (s-root x)*(s-conj (root x))/s = s⁻¹ + s - x := by
    rw [div_eq_iff nz,← root_add x,add_sub_right_comm]
    have hi := congrArg (fun z : ℂ => z+(s*s-s*(root x + conj (root x)))) (inv_mul_cancel₀ nz)
    linear_combination root_mul hx - hi
  have he : M.K s - point (move M x) η - (s-root x)*(s-conj (root x))/s =
      remainder M s - η*Complex.I + (M.q:ℂ)*(s^2 - c₂ x) + (M.p:ℂ)*(s^3-c₃ x) := by
    rw [hf,Model.K,point,move,remainder]
    push_cast
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  apply (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl).trans
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hη]
  have hp := h.pos
  have h₂ := mul_le_mul h.first (approx₂ hx hs) (norm_nonneg _) hp.le
  have h₃ := mul_le_mul (show |M.p| ≤ r by rw [abs_of_nonneg M.p_nonneg]; exact h.second)
    (approx₃ hx hs) (norm_nonneg _) hp.le
  linarith only [remainder_le h hs,hu,h₂,h₃]

lemma move_le (h : Small M r) (hx : |x| ≤ 2) : |move M x| ≤ 10 := by
  have h2 : |c₂ x| ≤ 2 := by
    unfold c₂
    exact abs_le.mpr (by constructor <;> nlinarith [sq_abs x,abs_nonneg x])
  have h3 : |c₃ x| ≤ 3 := by
    unfold c₃
    have hp := pow_le_pow_left₀ (abs_nonneg _) hx 3
    rw [← abs_pow] at hp
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp hp).1,(abs_le.mp hp).2,
      (abs_le.mp hx).1,(abs_le.mp hx).2])
  unfold move
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul,abs_mul,abs_of_nonneg M.p_nonneg]
  linarith only [hx,mul_le_mul h.first h2 (abs_nonneg _) h.pos.le,
    mul_le_mul h.second h3 (abs_nonneg _) h.pos.le,h.tiny]

theorem root_close (h : Small M r) (hx : |x| ≤ 2) (hs : ‖s‖ ≤ 2) (hi : s.im < 0)
    (hη : 0 < η) (hu : η ≤ r^2) (hη' : η ≤ 1)
    (he : ‖M.K s - point (move M x) η‖ ≤ η^4) : ‖s-root x‖ ≤ 64*r := by
  have hn : s ≠ 0 := by intro h; simp [h] at hi
  have h₁ : ‖s-root x‖ ≤ ‖s-conj (root x)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,
      root_im]
    nlinarith [height_nonneg x]
  have h₂ : height x ≤ ‖s-conj (root x)‖ := by
    have h3 := Complex.abs_im_le_norm (s-conj (root x))
    rw [Complex.sub_im,Complex.conj_im,root_im] at h3
    linarith [(abs_le.mp h3).1]
  have he' : η^4 ≤ r^2 := (pow_le_of_le_one hη.le hη' (by decide : (4:ℕ) ≠ 0)).trans hu
  have hb := nearby h hx hs hn hη.le hu
  have h4 := norm_sub_norm_le ((s-root x)*(s-conj (root x))/s) (M.K s - point (move M x) η)
  rw [norm_sub_rev _ (M.K s - point (move M x) η),norm_div,norm_mul] at h4
  have hr := h.pos
  have h₅ : ‖s-root x‖*‖s-conj (root x)‖/‖s‖ ≤ 34*r^2+15*r*‖s-conj (root x)‖ := by
    linarith only [he,he',hb,h4,mul_le_mul_of_nonneg_left h₁ hr.le,mul_le_mul_of_nonneg_left h₂ hr.le]
  have h₆ := ((div_le_iff₀ (norm_pos_iff.mpr hn)).mp h₅).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))
  by_contra! hnot
  nlinarith only [h₆,mul_le_mul_of_nonneg_right hnot.le (norm_nonneg (s-conj (root x))),
    mul_lt_mul_of_pos_left (hnot.trans_le h₁) hr,sq_pos_of_pos hr]

theorem near_derivative (h : Small M r) (hx : |x| ≤ 2) (hc : ‖s-root x‖ ≤ 64*r)
    (hη : 0 ≤ η) (hu : η ≤ r^2) :
    ‖M.K s - point (move M x) η‖ ≤ 10000*r*(r+height x) := by
  have hp := h.pos
  have hv := height_nonneg x
  have h1 := norm_sub_norm_le s (root x)
  have h2 := norm_sub_norm_le (root x) s
  rw [norm_sub_rev,root_norm hx] at h2
  rw [root_norm hx] at h1
  have hs : ‖s‖ ≤ 2 := by linarith [h.tiny]
  have hl : 1/2 ≤ ‖s‖ := by linarith [h.tiny]
  have hh : 0 < ‖s‖ := by linarith
  have hn := norm_pos_iff.mp hh
  have h₁ := nearby h hx hs hn hη hu
  have h₃ : ‖s-conj (root x)‖ ≤ 64*r + 2*height x :=
    (norm_sub_le_norm_sub_add_norm_sub _ (root x) _).trans (add_le_add hc (root_gap x).le)
  have h₄ : ‖(s-root x)*(s-conj (root x))/s‖ ≤ 2*(64*r)*(64*r+2*height x) := by
    rw [norm_div,norm_mul,div_le_iff₀ hh]
    linarith only [mul_le_mul hc h₃ (norm_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*(64*r)*(64*r+2*height x))]
  have h₅ := norm_sub_norm_le (M.K s - point (move M x) η) ((s-root x)*(s-conj (root x))/s)
  linarith only [h₁,h₄,h₅,mul_le_mul_of_nonneg_left hc hp.le,sq_nonneg r,mul_nonneg hp.le hv]

end EllipsoidFitting.CriticalCLT.Spectral.Transport
