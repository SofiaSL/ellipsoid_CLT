import Ellipsoid.CLT.transport_potential

/-! # Ellipsoid clt transport phase -/

noncomputable section
open Real Finset Filter
open scoped Topology ComplexConjugate
namespace EllipsoidFitting.CriticalCLT.Spectral.Transport
variable {d m : ℕ} {η r x : ℝ} {M : Model m} {s : ℂ}

variable {a g : Fin d → ℝ} {z : ℂ}

def logAvg (a : Fin d → ℝ) (z : ℂ) := (∑ i, Complex.log (z - a i)) / d
def phase (a : Fin d → ℝ) (η x : ℝ) := (logAvg a (point x η)).im
def diff (a : Fin d → ℝ) (z : ℂ) : ℂ := (∑ i, -(1/(z - (a i:ℂ))^2)) / (d:ℂ)

lemma log_deriv (a : Fin d → ℝ) (hz : 0 < z.im) :
    HasDerivAt (logAvg a) (stieltjes a z) z := by
  unfold logAvg stieltjes
  apply HasDerivAt.div_const
  refine HasDerivAt.fun_sum (fun i _ => ?_)
  simpa only [one_div] using ((hasDerivAt_id' z).sub_const (a i:ℂ)).clog
    (Or.inr (by simpa using hz.ne'))

lemma st_deriv (a : Fin d → ℝ) (hz : 0 < z.im) :
    HasDerivAt (stieltjes a) (diff a z) z := by
  unfold stieltjes diff
  apply HasDerivAt.div_const
  refine HasDerivAt.fun_sum (fun i _ => ?_)
  have hh := ((hasDerivAt_id' z).sub_const (a i:ℂ)).inv (nonzero hz _)
  rw [neg_div] at hh
  exact hh

lemma diff_norm (hd : 0 < d) (a : Fin d → ℝ) (hz : 0 < z.im) :
    ‖diff a z‖ ≤ (1/z.im)^2 := by
  rw [diff,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  have hu (i : Fin d) : ‖-(1/(z - (a i:ℂ))^2)‖ ≤ (1/z.im)^2 := by
    rw [norm_neg,one_div,← inv_pow,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (Green.kernel_norm hz _) 2
  apply (sum_le_sum (fun i _ => hu i)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

def discrepancy (M : Model m) (a : Fin d → ℝ) (z : ℂ) :=
  logAvg a z - potential M z (stieltjes a z)

lemma discrepancy_deriv (hd : 0 < d) (hz : 0 < z.im) (hs : ‖stieltjes a z‖ ≤ 2) :
    HasDerivAt (discrepancy M a) ((M.K (stieltjes a z)-z)*diff a z) z := by
  have h := st_deriv a hz
  have hu := (primitive_deriv M hs).comp z h
  have hl := h.clog (Or.inr (stieltjes_im hd a hz).ne)
  convert (log_deriv a hz).sub ((((hasDerivAt_id' z).mul h).sub hl).sub hu) using 1
  · rfl
  rw [Model.K]
  ring

lemma line_deriv {f : ℂ → ℂ} {w : ℂ} (hf : HasDerivAt f w (point x η)) :
    HasDerivAt (fun y => (f (point y η)).im) w.im x := by
  have ht := hf.comp_of_eq (x:ℂ) ((hasDerivAt_id' (x:ℂ)).add_const ((η:ℂ)*Complex.I)) rfl
  rw [mul_one] at ht
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ ht.comp_ofReal

lemma phase_deriv (a : Fin d → ℝ) (hη : 0 < η) (x : ℝ) :
    HasDerivAt (phase a η) (stieltjes a (point x η)).im x :=
  line_deriv (log_deriv _ (by simpa))

structure Law (M : Model m) (a : Fin d → ℝ) (η r : ℝ) : Prop extends Small M r where
  dim : 0 < d
  eta : 0 < η
  fine : η ≤ r^6
  law : Empirical a M.K η (η^4)

namespace Law
variable (h : Law M a η r)
include h

lemma coarse : η ≤ r^2 :=
  h.fine.trans (pow_le_pow_of_le_one h.pos.le (by linarith [h.tiny]) (by decide))

lemma half : η ≤ 1/2 := h.coarse.trans (by nlinarith [h.pos,h.tiny])

lemma bound (hx : |x| ≤ 10) : ‖stieltjes a (point x η)‖ ≤ 2 :=
  (bootstrap h.dim h.law h.eta h.half (by simp) (by rw [point_im];linarith [h.half])
    (by rwa [point_re])).le

lemma equation (hx : |x| ≤ 10) :
    ‖M.K (stieltjes a (point x η)) - point x η‖ ≤ η^4 :=
  h.law _ (by simp) (by rw [point_im];linarith [h.half]) (by rwa [point_re]) (h.bound hx)

lemma variation {y : ℝ} (hx : |x| ≤ 10) (hy : |y| ≤ 10) :
    |(discrepancy M a (point x η)).im - (discrepancy M a (point y η)).im| ≤ 20*η^2 := by
  let S := Set.Icc (-10:ℝ) 10
  have hu (t : ℝ) (ht : t ∈ S) := abs_le.mpr ht
  have hh (t : ℝ) (ht : t ∈ S) :=
    line_deriv (discrepancy_deriv (M := M) h.dim
      (by simpa using h.eta : 0 < (point t η).im) (h.bound (hu t ht)))
  have he (t : ℝ) (ht : t ∈ S) :
      ‖((M.K (stieltjes a (point t η))-point t η)*diff a (point t η)).im‖ ≤ η^2 := by
    rw [Real.norm_eq_abs]
    apply (Complex.abs_im_le_norm _).trans
    rw [norm_mul]
    apply (mul_le_mul (h.equation (hu t ht)) (diff_norm h.dim a (by simpa using h.eta))
      (norm_nonneg _) (by positivity)).trans
    rw [point_im];have := h.eta; field_simp; exact le_rfl
  have hb := (convex_Icc (-10:ℝ) 10).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hh t ht).hasDerivWithinAt) he (abs_le.mp hy) (abs_le.mp hx)
  simp only [Real.norm_eq_abs] at hb
  exact hb.trans (by rw [mul_comm (20:ℝ)];gcongr; linarith [abs_sub x y])

lemma root_control (hx : |x| ≤ 2) :
    ‖stieltjes a (point (move M x) η) - root x‖ ≤ 64*r :=
  root_close h.toSmall hx (h.bound (move_le h.toSmall hx))
    (stieltjes_im h.dim a (by simpa using h.eta)) h.eta h.coarse
    (by linarith [h.half]) (h.equation (move_le h.toSmall hx))

lemma control (hx : |x| ≤ 2) (hl : -2 < x) :
    |phase a η (move M x) - base x η - (discrepancy M a (point (move M x) η)).im| ≤
    700000*r^2*(r+height x) := by
  unfold phase discrepancy
  rw [Complex.sub_im,show ∀ t b u : ℝ, t-b-(t-u) = u-b by intros;ring]
  exact near_potential h.toSmall hx hl (stieltjes_im h.dim a (by simpa using h.eta))
    (h.bound (move_le h.toSmall hx)) (h.root_control hx) h.eta.le h.coarse

theorem increment (hx : |x| ≤ 2) (hl : -2 < x) :
    |phase a η (move M x) - phase a η (move M 2) - (base x η - base 2 η)| ≤
    1500000*r^2*(r+height x) := by
  have ht : |(2:ℝ)| ≤ 2 := by norm_num
  have h₁ := abs_le.mp (h.control hx hl)
  have h₂ := abs_le.mp (h.control ht (by norm_num))
  rw [show height 2 = 0 by norm_num [height]] at h₂
  have h₃ := abs_le.mp (h.variation (move_le h.toSmall hx) (move_le h.toSmall ht))
  have h₄ := pow_le_pow_left₀ h.eta.le h.coarse 2
  have h₅ := pow_le_pow_of_le_one h.pos.le (show r ≤ 1 by linarith [h.tiny])
    (by decide : 3 ≤ 4)
  have h₆ := mul_nonneg (sq_nonneg r) (height_nonneg x)
  have h₇ : 0 ≤ r^3 := by have := h.pos; positivity
  apply abs_le.mpr; constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄,h₅,h₆,h₇]

end Law

def zeroModel : Model 1 := ⟨fun _ => 1,fun _ => 0,by simp,by simp,by norm_num⟩

@[simp] lemma zero_move (x : ℝ) : move zeroModel x = x := by
  simp [move,Model.q,Model.p,zeroModel]

lemma zero_law (h : Law M a η r) (hg : Empirical g (fun s => s⁻¹+s) η (η^4)) :
    Law zeroModel g η r := by
  refine ⟨⟨h.pos,h.tiny,?_,?_,?_⟩,h.dim,h.eta,h.fine,?_⟩
  · simpa [Model.q,zeroModel] using h.pos.le
  · simpa [Model.p,zeroModel] using h.pos.le
  · simp [zeroModel,sq_nonneg]
  · have he : zeroModel.K = fun s => s⁻¹+s := by
      funext s;simp [Model.K,Model.part,zeroModel]
    rwa [he]

lemma phase_eq (a : Fin d → ℝ) (η x : ℝ) :
    phase a η x = (∑ i, (point x η - a i).arg) / d := by
  unfold phase logAvg
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_im,Complex.im_sum]
  simp [Complex.log_im]

lemma phase_nonneg (a : Fin d → ℝ) (hη : 0 < η) (x : ℝ) : 0 ≤ phase a η x := by
  rw [phase_eq]
  exact div_nonneg (sum_nonneg fun i _ => Complex.arg_nonneg_iff.mpr
    (by simpa using hη.le)) (by positivity)

lemma arg_bound {t : ℝ} (ht : 0 < t) (hz : 0 ≤ z.im) (hr : t ≤ z.re) :
    z.arg ≤ z.im/t := by
  have hp := ht.trans_le hr
  have hh := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp))
  calc
    _ = arctan (tan z.arg) := (arctan_tan hh.1 hh.2).symm
    _ ≤ _ := by
      rw [Complex.tan_arg]
      exact (arctan_le_self (div_nonneg hz hp.le)).trans
        (div_le_div_of_nonneg_left hz ht hr)

lemma arg_lower {t : ℝ} (ht : 0 < t) (hz : 0 < z.im) (hr : z.re ≤ -t) :
    π - z.im/t ≤ z.arg := by
  have hh := arg_bound (z := conj (-z)) ht (by simpa using hz.le) (by simp; linarith)
  have hne : (-z).arg ≠ π :=
    ne_of_lt ((Complex.arg_neg_iff.mpr (by simpa)).trans pi_pos)
  rw [Complex.arg_conj,ite_eq_right hne,Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz,
    Complex.conj_im,Complex.neg_im,neg_neg] at hh
  linarith

lemma upper_count {t : ℝ} (hd : 0 < d) (hη : 0 < η) (ht : 0 < t) (S : Finset (Fin d))
    (hg : ∀ i ∉ S, t ≤ x - g i) : phase g η x ≤ S.card*π/d + η/t := by
  rw [phase_eq,div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ i, ((if i ∈ S then π else 0) + η/t) := by
      refine sum_le_sum fun i _ => ?_
      split
      · exact (Complex.arg_le_pi _).trans (le_add_of_nonneg_right (by positivity))
      · simpa using arg_bound (z := point x η - g i) ht (by simpa using hη.le)
          (by simpa using hg i (by assumption))
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,show univ.filter (· ∈ S) = S by ext;simp]
      simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      field_simp

lemma lower_count {t : ℝ} (hd : 0 < d) (hη : 0 < η) (ht : 0 < t) (S : Finset (Fin d))
    (hg : ∀ i ∈ S, x - g i ≤ -t) : S.card*π/d - η/t ≤ phase g η x := by
  rw [phase_eq,le_div_iff₀ (by positivity)]
  calc
    _ = ∑ i, ((if i ∈ S then π else 0) - η/t) := by
      rw [sum_sub_distrib,← sum_filter,show univ.filter (· ∈ S) = S by ext;simp]
      simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      field_simp
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      split
      · simpa using arg_lower (z := point x η - g i) ht (by simpa using hη)
          (by simpa using hg i (by assumption))
      · exact (sub_nonpos.mpr (by positivity)).trans (Complex.arg_nonneg_iff.mpr
          (by simpa using hη.le))

lemma anchor (h : Law zeroModel g η r) (hu : ∀ i, |g i| ≤ 2+η) :
    phase g η 2 ≤ 5*r^3 := by
  have hr := h.pos
  have hh : r^3 ≤ 1 := pow_le_one₀ hr.le (by linarith [h.tiny])
  have hs : 0 < r^3 := by positivity
  have he : η ≤ r^3 := h.fine.trans (pow_le_pow_of_le_one hr.le (by linarith [h.tiny]) (by decide))
  have h₀ : phase g η (2+2*r^3) ≤ r^3 := by
    have hb := upper_count (g:=g) (x:=2+2*r^3) h.dim h.eta hs ∅ (fun i _ => by
      linarith [(le_abs_self _).trans (hu i)])
    rw [card_empty,Nat.cast_zero,zero_mul,zero_div,zero_add] at hb
    exact hb.trans ((div_le_iff₀ hs).mpr (by rw [← pow_add];exact h.fine))
  have hv := (convex_Icc (2:ℝ) (2+2*r^3)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (phase_deriv g h.eta t).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm _).trans (h.bound (abs_le.mpr
        ⟨by linarith [ht.1],by linarith [ht.2]⟩)))
    (Set.right_mem_Icc.mpr (by linarith)) (Set.left_mem_Icc.mpr (by linarith))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (by linarith : 2-(2+2*r^3) ≤ 0)] at hv
  linarith [(le_abs_self _).trans hv]

theorem compare (h : Law M a η r) (hg : Law zeroModel g η r) (hu : ∀ i, |g i| ≤ 2+η)
    (hx : |x| ≤ 2) (hl : -2 < x) :
    phase g η x - 4000000*r^2*(r+height x) ≤ phase a η (move M x) := by
  have h₁ := (abs_le.mp (h.increment hx hl)).1
  have h₂ := (abs_le.mp (hg.increment hx hl)).2
  rw [zero_move,zero_move] at h₂
  have hr := h.pos
  linarith only [h₁,h₂,phase_nonneg a h.eta (move M 2),anchor hg hu,
    mul_nonneg (sq_nonneg r) (height_nonneg x),show 0 < r^3 by positivity]

end EllipsoidFitting.CriticalCLT.Spectral.Transport
