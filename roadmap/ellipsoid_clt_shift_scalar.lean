import roadmap.ellipsoid_clt_shift_geometry

/-!
# Scalar comparison for the shifted energy

The reciprocal velocity admits a supporting line. This turns the
first-order transport term into the previous energy by convexity.
Only a squared deviation of the support remains.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral RowVariation
variable {d L δ r R a q b : ℝ}

structure Regime (d L δ r : ℝ) : Prop where
  dim : 1 ≤ d
  large : 10^20 ≤ L
  upper : r ≤ d^2
  late : d*L^900 ≤ r
  band : |δ-r| ≤ d*L^70

namespace Regime

variable (h : Regime d L δ r)
include h

theorem log1 : 1 ≤ L := by linarith only [h.large]
theorem log0 : 0 < L := lt_of_lt_of_le zero_lt_one h.log1
theorem pos : 0 < d := lt_of_lt_of_le zero_lt_one h.dim

theorem high : 100*d*L^126 ≤ r := by
  refine le_trans ?_ h.late
  rw [show 900 = 774+126 by decide,pow_add,← mul_assoc,mul_comm 100 d]
  have := h.pos
  have := h.log0
  gcongr
  exact (show 100 ≤ L by linarith only [h.large]).trans (le_self_pow₀ h.log1 (by decide))

theorem rdim : d ≤ r := by
  have he := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=126) h.log1) h.pos.le
  linarith only [h.high,he,h.pos]

theorem rpos : 0 < r := h.pos.trans_le h.rdim

theorem between : r/2 ≤ δ ∧ δ ≤ 2*r := by
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.log1
    (show 70 ≤ 126 by decide)) h.pos.le
  constructor <;> linarith only [h.high,he,(abs_le.mp h.band).1,(abs_le.mp h.band).2,h.rpos]

theorem width : d*L^126 ≤ δ := by linarith only [h.high,h.between.1,h.rpos]

theorem dpos : 0 < δ := by linarith only [h.between.1,h.rpos]

theorem big : L+10 ≤ √δ/100 := by
  have hp := h.log0
  have hl := (pow_le_pow_right₀ h.log1 (show 3 ≤ 126 by decide)).trans
    ((le_mul_of_one_le_left (by positivity) h.dim).trans h.width)
  have h1 : 100*(L+10) ≤ √δ := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hl,h.large,mul_le_mul_of_nonneg_right h.large (sq_nonneg L),
      sq_nonneg (L-10)]
  linarith

theorem tiny : √δ/L^31 ≤ √δ/100 := by
  have hl : 100 ≤ L^31 := le_trans (by linarith only [h.large] : 100 ≤ L)
    (le_self_pow₀ h.log1 (by decide))
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hl

theorem velocity (hq : q ∈ Icc (0:ℝ) 1)
    (hn : |R - √(1+q^2)*√δ| ≤ 2*(L+10)+q*(√δ/L^31))
    (hv : R^2-a ≤ q*(√δ+(L+10)+√δ/L^31)*R) :
    0 < R ∧ R ≤ 3*√δ ∧ R*√δ ≤ 10*a ∧ 0 < a ∧ R^2 ≤ 18*r := by
  have hh : q+1/3 ≤ √(1+q^2) := Real.le_sqrt_of_sq_le (by linarith only [hq.2])
  have hu : √(1+q^2) ≤ 2 := by
    rw [sqrt_le_iff];exact ⟨by norm_num,by nlinarith only [hq.1,hq.2]⟩
  have hs := Real.sqrt_pos.mpr h.dpos
  have h1 := mul_le_mul_of_nonneg_right hh hs.le
  have h2 := mul_le_mul_of_nonneg_right hu hs.le
  have h3 := mul_le_of_le_one_left (by have := h.log0; positivity : 0 ≤ √δ/L^31) hq.2
  have h4 : R ≤ 3*√δ := by linarith only [h2,h3,h.big,h.tiny,(abs_le.mp hn).2,hs]
  have h5 : q*√δ + √δ/4 ≤ R := by linarith only [h1,h3,h.big,h.tiny,(abs_le.mp hn).1,hs]
  have h6 : 0 < R := by linarith only [hs,h5,mul_nonneg hq.1 hs.le]
  have h7 : q*(√δ+(L+10)+√δ/L^31)+√δ/10 ≤ R := by
    linarith only [h5,h3,hs,h.tiny,h.big,mul_le_of_le_one_left
      (show 0 ≤ L+10 by linarith only [h.log0]) hq.2]
  have h8 : R*√δ ≤ 10*a := by linarith only [hv,mul_le_mul_of_nonneg_right h7 h6.le]
  refine ⟨h6,h4,h8,by linarith only [h8,mul_pos hs h6],?_⟩
  have hu' := pow_le_pow_left₀ h6.le h4 2
  rw [mul_pow,sq_sqrt h.dpos.le] at hu'
  linarith only [hu',h.between.2]

theorem deviation (hn : |R - √(1+q^2)*√δ| ≤ 2*(L+10)+q*(√δ/L^31))
    (hq : q ∈ Icc (0:ℝ) 1) :
    (R-√(1+q^2)*√r)^2 ≤ 100*d*L^70 + 8*q^2*r/L^62 := by
  have hs : (√δ-√r)^2 ≤ |δ-r| := by
    have hu := Real.sq_sqrt h.dpos.le
    have hv := Real.sq_sqrt h.rpos.le
    rcases le_total δ r with h'|h'
    · have he := mul_le_mul_of_nonneg_left (sqrt_le_sqrt h') (sqrt_nonneg δ)
      nlinarith only [hu,hv,he,neg_le_abs (δ-r)]
    have he := mul_le_mul_of_nonneg_left (sqrt_le_sqrt h') (sqrt_nonneg r)
    nlinarith only [hu,hv,he,le_abs_self (δ-r)]
  have he : (√(1+q^2)*(√δ-√r))^2 ≤ 2*(d*L^70) := by
    rw [mul_pow,sq_sqrt (by positivity)]
    exact mul_le_mul (by nlinarith only [hq.1,hq.2]) (hs.trans h.band) (sq_nonneg _)
      (by norm_num)
  have hf : (q*(√δ/L^31))^2 ≤ 2*q^2*r/L^62 := by
    have := h.log0
    rw [mul_pow,div_pow,sq_sqrt h.dpos.le,← pow_mul,← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_left h.between.2 (sq_nonneg q)]) (by positivity)
  have hg : (L+10)^2 ≤ 4*(d*L^70) := by
    have hh := (pow_le_pow_right₀ h.log1 (show 2 ≤ 70 by decide)).trans
      (le_mul_of_one_le_left (by have := h.log0;positivity) h.dim)
    nlinarith only [hh,h.large,sq_nonneg (L-10)]
  have hu := pow_le_pow_left₀ (abs_nonneg _) hn 2
  rw [sq_abs] at hu
  rw [show 8*q^2*r/L^62 = 4*(2*q^2*r/L^62) by ring]
  nlinarith only [hu,he,hf,hg,sq_nonneg (2*(L+10)-q*(√δ/L^31)),
    sq_nonneg ((R - √(1+q^2)*√δ)-√(1+q^2)*(√δ-√r)),show 0 ≤ d*L^70 by
      have := h.log0;have := h.pos;positivity]

end Regime

/-! ## The tangent inequality -/

private theorem reciprocal (hr : 0 < r) (ha : 0 < a) :
    1+q^2 + R^2/r - (1+q^2)*a/r - (R-√(1+q^2)*√r)^2/r ≤ R^2/a := by
  field_simp
  have hs := sq_nonneg (R*√r - a*√(1+q^2))
  nlinarith only [hs,Real.sq_sqrt hr.le,Real.sq_sqrt (by positivity : 0 ≤ 1+q^2),
    congrArg (fun z => R^2*z) (Real.sq_sqrt hr.le),
    congrArg (fun z => a^2*z) (Real.sq_sqrt (by positivity : 0 ≤ 1+q^2)),
    congrArg (fun z => a*z) ((mul_pow √(1+q^2) √r 2).trans
      (by rw [sq_sqrt (by positivity),sq_sqrt hr.le] : _ = (1+q^2)*r))]

private theorem coefficient (hr : 1 ≤ r) (hq : q ∈ Icc (0:ℝ) 1)
    (ha : 0 < a) (hR : R^2 ≤ 18*r) :
    (1+q^2/r)*((1+q^2)*(R^2-a)/r - q^2*(1+q^2)+q^2*(1+q^2)^2/(4*r))
      - q^2/r*R^2 + (1+q^2)^2 ≤
    1+q^2 + R^2/r - (1+q^2)*a/r + 40/r := by
  have hp : 0 < r := by linarith
  have h1 : 0 ≤ q^2 := sq_nonneg _
  have h2 : q^2 ≤ 1 := pow_le_one₀ hq.1 hq.2
  have h3 : 1+q^2 ≤ 2 := by linarith
  have h4 : 1+q^2/r ≤ 2 := by linarith [div_le_self h1 hr]
  have hb : q^2*(1+q^2)*(R^2-a) ≤ 36*r :=
    (mul_le_mul_of_nonneg_left (by linarith : R^2-a ≤ 18*r) (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 (by positivity) (by norm_num))
        (by positivity)).trans_eq (by ring))
  have hc : (1+q^2/r)*q^2*(1+q^2)^2 ≤ 8 := by
    refine (mul_le_mul (mul_le_mul h4 h2 h1 (by norm_num))
      (pow_le_pow_left₀ (by positivity) h3 2) (sq_nonneg _) (by norm_num)).trans (by norm_num)
  have he : 0 ≤ q^2*q^2*(1+q^2)/r := by positivity
  have hf := div_le_div_of_nonneg_right hb (sq_nonneg r)
  have hg := div_le_div_of_nonneg_right hc (by positivity : 0 ≤ 4*r)
  rw [show 36*r/r^2 = 36/r by field_simp] at hf
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,← inv_pow] at he hf hg ⊢
  linarith only [he,hf,hg,show 0 < r⁻¹ by positivity]

private theorem transport (hr : 1 ≤ r) (hq : q ∈ Icc (0:ℝ) 1)
    (ha : 0 < a) (hR : R^2 ≤ 18*r)
    (hb : R^2 - (1+q^2)*(R^2-a)/r ≤ b) :
    R^2 - R^2/a - (r-1)*(1+q^2) ≤ (1+q^2/r)*(b-r*(1+(prev r q)^2)) +
      (R-√(1+q^2)*√r)^2/r + 40/r := by
  have hp : 0 < r := by linarith
  have hx : r*(1+(prev r q)^2) =
      r*(1+q^2) - q^2*(1+q^2) + q^2*(1+q^2)^2/(4*r) := by
    unfold prev
    field_simp
    ring
  rw [hx]
  have h1 := reciprocal (q:=q) (R:=R) hp ha
  have h2 := coefficient hr hq ha hR
  have h3 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+q^2/r by positivity)
  have h4 : q^2/r*(r*(1+q^2)) = q^2*(1+q^2) := by field_simp
  linarith only [h1,h2,h3,h4]

private theorem absorb_cost (h : Regime d L δ r) (q : ℝ) :
    (100*d*L^70+8*q^2*r/L^62)/r + 40/r + d*L^42/δ + 1/d ≤
      d*L^90/r + q^2/L^60 := by
  have hL := h.log0
  have hr := h.rpos
  have hd := h.pos
  have hδ := h.dpos
  have h1 : d*L^42/δ ≤ 2*d*L^70/r := by
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) h.between.1).trans
    field_simp
    exact one_le_pow₀ h.log1
  have h2 : 1/d ≤ d/r := by field_simp;exact h.upper
  have h3 : 8*q^2/L^62 ≤ q^2/L^60 := by
    rw [show 62 = 2+60 by decide,pow_add]
    have h8 : 8 ≤ L^2 := by nlinarith only [h.large]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right h8 (sq_nonneg q)]
  have h4 : 102*d*L^70+40+d ≤ d*L^90 := by
    have hu : 150*L^70 ≤ L^90 := by
      rw [show 90 = 20+70 by decide,pow_add]
      gcongr
      exact (by linarith only [h.large] : 150 ≤ L).trans (le_self_pow₀ h.log1 (by decide))
    linarith only [mul_le_mul_of_nonneg_left hu hd.le,h.dim,
      mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=70) h.log1) hd.le]
  rw [add_div,show (8*q^2*r/L^62)/r = 8*q^2/L^62 by field_simp]
  have h5 := div_le_div_of_nonneg_right h4 hr.le
  simp only [div_eq_mul_inv] at h1 h2 h3 h5 ⊢
  linarith only [h1,h2,h3,h5]


section Matrix

variable {n m l : ℕ} {K : SectionCone (MatE n)} {p : Pair n} {v : Fin m → Fin n → ℝ}

theorem regime (hd : 1 ≤ n) (hl : 10^20 ≤ log n) (hr : (n:ℝ)*log n^900 ≤ D n l)
    (hb : |offset l v| ≤ band n) :
    Regime n (log n) (prefixCone v l).dimension (D n l) := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast hd
  refine ⟨hn,hl,?_,hr,hb⟩
  rw [D,haarCenter]
  nlinarith only [hn,Nat.cast_nonneg (α:=ℝ) l]

theorem previous (K : SectionCone (MatE n)) (i s : Bool) (p : Pair n) (q r : ℝ) :
    let z := probe i s q p
    ‖K.proj z‖^2 - (1+q^2)*(‖K.proj z‖^2-⟪p.1,K.proj z⟫)/r ≤
      K.energy (probe i s (prev r q) p) := by
  intro z
  have he := K.inner_proj z
  conv_lhs at he => lhs;rw [show z = p.1 + q • Z i s p.2 by rfl]
  rw [inner_add_left,real_inner_smul_left] at he
  have hx : probe i s (prev r q) p = z + (-(q*(1+q^2)/(2*r))) • Z i s p.2 := by
    rw [probe,prev,sub_smul,sub_eq_add_neg,← add_assoc,neg_smul]
    rfl
  have h := (K.energy_error z ((-(q*(1+q^2)/(2*r))) • Z i s p.2)).1
  rw [real_inner_smul_right,real_inner_comm,K.energy_eq z,← hx] at h
  rw [show ‖K.proj z‖^2-⟪p.1,K.proj z⟫ = q*⟪Z i s p.2,K.proj z⟫ by linarith only [he]]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev] at h ⊢
  linarith only [h]

theorem typical_ineq (hd : 4 ≤ n) (h : Regime n (log n) (prefixCone v l).dimension r)
    (ht : Typical (prefixCone v l) q p) (hq : q ∈ Icc (0:ℝ) 1) (i s : Bool) :
    let K := prefixCone v l
    K.energy (probe i s q p) ≤ 18*r ∧
    K.energy (probe i s q p) - proxy K i s q p - (r-1)*(1+q^2) ≤
      (1+q^2/r)*(K.energy (probe i s (prev r q) p)-r*(1+(prev r q)^2)) +
        n*log (n:ℝ)^90/r + q^2/log (n:ℝ)^60 - 1/n := by
  intro K
  obtain ⟨hn,hv⟩ := near_support hd h.large h.width ht hq i s
  obtain ⟨h1,h2,h3,h4,h5⟩ := h.velocity hq hn hv
  have h6 := proxy_low v l i s q p hd (by linarith only [h.large]) h.width ht.1 ht.2.1 h1 h2 h3
  rw [K.energy_eq] at h6
  have h7 := transport (h.dim.trans h.rdim) hq h4 h5 (previous K i s p q r)
  have h8 := div_le_div_of_nonneg_right (h.deviation hn hq) h.rpos.le
  rw [K.energy_eq]
  exact ⟨h5,by linarith only [h6,h7,h8,absorb_cost h q]⟩

end Matrix

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
