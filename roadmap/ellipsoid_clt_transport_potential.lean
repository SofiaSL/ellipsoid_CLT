import roadmap.ellipsoid_clt_transport_expansion

/-!
# A primitive for each of the rational inverse equations

We differentiate in the Stieltjes variable. Stationarity removes the
derivative of the empirical root up to the error in its scalar equation.
-/
noncomputable section
open Real Finset Filter
open scoped Topology ComplexConjugate
namespace EllipsoidFitting.CriticalCLT.Spectral.Transport
variable {d m : ℕ} {η r x : ℝ} {M : Model m} {s : ℂ}


def single (a : ℝ) (s : ℂ) : ℂ :=
  if a = 0 then s^2/2 else -(Complex.log (1-(a:ℂ)*s)+(a:ℂ)*s)/(a:ℂ)^2

def primitive (M : Model m) (s : ℂ) : ℂ :=
  ∑ i, (M.mass i:ℂ) * single (M.pole i) s

def errorTerm (M : Model m) (s : ℂ) : ℂ :=
  primitive M s - s^2/2 - (M.q:ℂ)*s^3/3 - (M.p:ℂ)*s^4/4

def potential (M : Model m) (z s : ℂ) := z*s - Complex.log s - primitive M s

lemma denom_pos {a : ℝ} (ha : |a| ≤ 1/8) (hs : ‖s‖ ≤ 2) :
    0 < (1-(a:ℂ)*s).re := by
  rw [Complex.sub_re,Complex.one_re]
  have h := Complex.re_le_norm ((a:ℂ)*s)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at h
  linarith only [h,mul_le_mul ha hs (norm_nonneg s) (by norm_num : (0:ℝ) ≤ 1/8)]

lemma single_deriv {a : ℝ} (ha : |a| ≤ 1/8) (hs : ‖s‖ ≤ 2) :
    HasDerivAt (single a) (s/(1-(a:ℂ)*s)) s := by
  by_cases h0 : a = 0
  · subst a
    unfold single; simp only [ite_true,Complex.ofReal_zero,zero_mul,sub_zero,div_one]
    convert ((hasDerivAt_id' s).pow 2).div_const 2 using 1
    norm_num
  · have hn : (a:ℂ) ≠ 0 := by exact_mod_cast h0
    have hz := denom_pos ha hs
    have h₁ : 1-(a:ℂ)*s ≠ 0 := fun h => by rw [h] at hz; simp at hz
    have h₂ := (hasDerivAt_id' s).const_mul (a:ℂ)
    have h₃ := (h₂.const_sub 1).clog (Or.inl hz)
    unfold single; simp only [ite_eq_right h0]
    convert ((h₃.add h₂).neg.div_const ((a:ℂ)^2)) using 1
    simp only [mul_one]
    rw [div_eq_div_iff h₁ (pow_ne_zero _ hn),neg_mul,add_mul,div_mul_cancel₀ _ h₁]
    ring

lemma primitive_deriv (M : Model m) (hs : ‖s‖ ≤ 2) :
    HasDerivAt (primitive M) (M.part s) s := by
  have he := HasDerivAt.fun_sum (u := univ) (fun i (_ : i ∈ univ) =>
    (single_deriv (M.small i) hs).const_mul (M.mass i:ℂ))
  unfold primitive Model.part
  simp only [mul_div_assoc]
  exact he

lemma error_deriv (M : Model m) (hs : ‖s‖ ≤ 2) :
    HasDerivAt (errorTerm M) (remainder M s) s := by
  have h := hasDerivAt_id' s
  convert (((primitive_deriv M hs).sub ((h.pow 2).div_const 2)).sub
    (((h.pow 3).const_mul (M.q:ℂ)).div_const 3)).sub
      (((h.pow 4).const_mul (M.p:ℂ)).div_const 4) using 1
  · rfl
  unfold remainder
  norm_num
  ring

lemma potential_deriv (M : Model m) (z : ℂ) (hs : ‖s‖ ≤ 2) (hp : s ∈ Complex.slitPlane) :
    HasDerivAt (potential M z) (z-M.K s) s := by
  convert (((hasDerivAt_id' s).const_mul z).sub
    ((hasDerivAt_id' s).clog hp)).sub (primitive_deriv M hs) using 1
  · rfl
  rw [Model.K,one_div];ring

private lemma single_real {a y : ℝ} (ha : |a| ≤ 1/8) (hy : ‖(y:ℂ)‖ ≤ 2) :
    (single a (y:ℂ)).im = 0 := by
  by_cases h : a = 0
  · simp [h,single,sq]
  have hh : 0 < 1-a*y := by simpa using denom_pos ha hy
  simp only [single,ite_eq_right h,← Complex.ofReal_mul,← Complex.ofReal_sub,← Complex.ofReal_one,
    ← Complex.ofReal_pow,← Complex.ofReal_log hh.le,← Complex.ofReal_add,← Complex.ofReal_neg,
    ← Complex.ofReal_div,Complex.ofReal_im]

lemma error_real (M : Model m) {y : ℝ} (hy : ‖(y:ℂ)‖ ≤ 2) :
    (errorTerm M (y:ℂ)).im = 0 := by
  have hh : (primitive M (y:ℂ)).im = 0 := by
    simp only [primitive,Complex.im_sum,Complex.mul_im,Complex.ofReal_im,zero_mul,
      add_zero,single_real (M.small _) hy,mul_zero,sum_const_zero]
  simp [errorTerm,hh,← Complex.ofReal_pow]

private lemma segment_norm {a b c : ℂ} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R)
    (hc : c ∈ segment ℝ a b) : ‖c‖ ≤ R := by
  have h := (convex_closedBall (0:ℂ) R).segment_subset
    (x:=a) (by simpa [Metric.mem_closedBall] using ha)
    (y:=b) (by simpa [Metric.mem_closedBall] using hb) hc
  simpa [Metric.mem_closedBall] using h

lemma error_im (h : Small M r) (hx : |x| ≤ 2) :
    |(errorTerm M (root x)).im| ≤ 32*r^2*height x := by
  let y := ((root x).re:ℂ)
  have hy : ‖y‖ ≤ 2 := by
    rw [show y = _ from rfl,Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((root_norm hx).le.trans (by norm_num))
  have hnorm {z : ℂ} (hz : z ∈ segment ℝ y (root x)) : ‖z‖ ≤ 2 :=
    segment_norm hy ((root_norm hx).le.trans (by norm_num)) hz
  have he := (convex_segment y (root x)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (error_deriv M (hnorm hz)).hasDerivWithinAt)
    (fun z hz => remainder_le h (hnorm hz)) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hh := (Complex.abs_im_le_norm _).trans he
  have hd : ‖root x-y‖ = height x := by
    rw [show root x - y = ((-height x:ℝ):ℂ)*Complex.I by
      apply Complex.ext <;> simp [y],norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_neg,abs_of_nonneg (height_nonneg x)]
  rwa [hd,Complex.sub_im,error_real M hy,sub_zero] at hh

def base (x η : ℝ) := (point x η * root x - Complex.log (root x) - root x^2/2).im

lemma at_root (h : Small M r) (hx : |x| ≤ 2) :
    |(potential M (point (move M x) η) (root x)).im - base x η| ≤ 32*r^2*height x := by
  have he : potential M (point (move M x) η) (root x) -
      (point x η * root x - Complex.log (root x) - root x^2/2) =
      ((move M x:ℂ)*root x - (M.q:ℂ)*root x^3/3 - (M.p:ℂ)*root x^4/4) -
      (x:ℂ)*root x - errorTerm M (root x) := by
    unfold potential point errorTerm; ring
  rw [base,← Complex.sub_im,he,Complex.sub_im,Complex.sub_im,cancellation M hx,
    sub_self,zero_sub,abs_neg]
  exact error_im h hx

lemma near_potential (h : Small M r) (hx : |x| ≤ 2) (hl : -2 < x)
    (hi : s.im < 0) (hs : ‖s‖ ≤ 2) (hc : ‖s-root x‖ ≤ 64*r)
    (hη : 0 ≤ η) (hu : η ≤ r^2) :
    |(potential M (point (move M x) η) s).im - base x η| ≤ 700000*r^2*(r+height x) := by
  have hr : root x ∈ Complex.slitPlane := by
    rcases lt_or_ge 0 x with h | h
    · left; rw [root_re];linarith
    · right; rw [root_im]
      have hq := height_sq hx
      intro he
      nlinarith
  have hsegment {z : ℂ} (hz : z ∈ segment ℝ (root x) s) : z ∈ Complex.slitPlane := by
    obtain ⟨u,v,hu,hv,he,rfl⟩ := hz
    rcases hv.eq_or_lt with hv | hv
    · simp [← hv,show u = 1 by linarith,hr]
    · right
      simp only [Complex.add_im,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,root_im]
      exact ne_of_lt (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hu
        (neg_nonpos.mpr (height_nonneg _))) (mul_neg_of_pos_of_neg hv hi))
  have hnorm {z : ℂ} (hz : z ∈ segment ℝ (root x) s) : ‖z‖ ≤ 2 :=
    segment_norm ((root_norm hx).le.trans (by norm_num)) hs hz
  have hclose {z : ℂ} (hz : z ∈ segment ℝ (root x) s) : ‖z-root x‖ ≤ 64*r := by
    rw [← dist_eq_norm,← Metric.mem_closedBall]
    exact (convex_closedBall (root x) (64*r)).segment_subset
      (Metric.mem_closedBall_self (by linarith [h.pos]))
      (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])) hz
  let w := point (move M x) η
  have he := (convex_segment (root x) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (potential_deriv M w (hnorm hz) (hsegment hz)).hasDerivWithinAt)
    (fun z hz => (norm_sub_rev _ _).le.trans (near_derivative h hx (hclose hz) hη hu))
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hb := (Complex.abs_im_le_norm _).trans (he.trans
    (mul_le_mul_of_nonneg_left hc (by have := h.pos; have := height_nonneg x; positivity)))
  rw [Complex.sub_im] at hb
  apply (abs_sub_le _ (potential M w (root x)).im _).trans
  apply (add_le_add hb (at_root h hx)).trans
  nlinarith only [show 0 ≤ r^3 by have := h.pos; positivity,
    mul_nonneg (sq_nonneg r) (height_nonneg x)]
