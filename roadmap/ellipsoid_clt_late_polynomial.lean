import roadmap.ellipsoid_clt_mixed_polynomial

/-!
# Cancellation at small projection radius

The angular polynomials have apparent poles up to order four. Grouping
the trace words isolates the two centered single-direction moments and
the three centered two-direction moments before taking norms.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Late
open TighterWindow Spectral RowVariation GOE GOE.Mixed
variable {d j m : ℕ} {K : SectionCone (MatE d)} {g y x : MatE d}

variable {M P : ℕ → ℂ} {L r : ℝ} {s v : ℂ}

structure Control (M P : ℕ → ℂ) (r L : ℝ) : Prop where
  large : 10^20 ≤ L
  pos : 0 < r
  small : r ≤ (L^23)⁻¹
  m0 : ‖M 0‖ ≤ 20
  m5 : ‖M 5‖ ≤ 20
  m6 : ‖M 6‖ ≤ 20
  m7 : ‖M 7‖ ≤ (L^23)⁻¹
  m8 : ‖M 8‖ ≤ 20
  pair : ‖2*M 9 + M 10 - 2*M 4 - M 0^2‖ ≤ (L^23)⁻¹
  second : ‖M 2 - M 0‖ ≤ 10*r*(L^23)⁻¹
  third : ‖M 3 - 2*M 1 - M 0*P 1‖ ≤ 40*r*(L^23)⁻¹
  p1 : ‖P 1‖ ≤ r^2*(L^23)⁻¹
  p3 : ‖P 3/3 - P 1‖ ≤ 2*r^2*(L^23)⁻¹
  p4 : ‖P 4/2 - 2*P 2 + 1 - P 1^2‖ ≤ 5*r^2*(L^23)⁻¹

def third (M P : ℕ → ℂ) (s v : ℂ) :=
  2*s*M 0 + 2*v*P 1 + s^3*M 5/3 + s^2*v*M 7 + s*v^2*(M 2-M 0) + v^3*(P 3/3-P 1)

def fourth (M P : ℕ → ℂ) (s v : ℂ) :=
  s^4*M 6/2 + 2*s^3*v*M 8 + s^2*v^2*(2*M 9 + M 10 - 2*M 4 - M 0^2) +
    2*s*v^3*(M 3 - 2*M 1 - M 0*P 1) + v^4*(P 4/2 - 2*P 2 + 1 - P 1^2)

lemma collect_third (M P : ℕ → ℂ) (w s t v : ℂ) (hw : w^2=2) (ht : t^2=2*v^2) :
    2*w*blend1 s v M P + w*blend3 s v M P/3 - t^2*blend1 s v M P/w =
    w * third M P s v := by
  have hn : w ≠ 0 := by intro h; simp [h] at hw
  have hi : w⁻¹ = w/2 := by field_simp;rw [hw]
  rw [ht,div_eq_mul_inv _ w,hi]
  unfold blend1 blend3 third;ring

lemma collect_fourth (M P : ℕ → ℂ) (s t v : ℂ) (ht : t^2=2*v^2) :
    blend4 s v M P/2 - t^2*blend2 s v M P + t^4/4 - t^2*(blend1 s v M P)^2/2 =
    fourth M P s v := by
  rw [show t^4 = (t^2)^2 by ring,ht]
  unfold blend1 blend2 blend4 fourth;ring

namespace Control
variable (h : Control M P r L)
include h

lemma one : 1 ≤ L := by linarith only [h.large]
lemma le_one : r ≤ 1 := h.small.trans (inv_le_one_of_one_le₀ (one_le_pow₀ h.one))

lemma third_le (hs : ‖s‖ ≤ 40*L) (hv : ‖v‖ ≤ 20*L/r) :
    ‖Late.third M P s v‖ ≤ 10^8*L^3*(L^23)⁻¹/r := by
  have hp := h.pos
  have hl : 0 < L := by linarith only [h.one]
  unfold Late.third
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  apply (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans
  apply (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl).trans
  apply (add_le_add (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl)
    le_rfl) le_rfl) le_rfl).trans
  rw [norm_div]
  simp only [norm_mul,norm_pow,Complex.norm_ofNat]
  calc
    _ ≤ 2*(40*L)*20 + 2*(20*L/r)*(r^2*(L^23)⁻¹) + (40*L)^3*20/3 +
        (40*L)^2*(20*L/r)*(L^23)⁻¹ + (40*L)*(20*L/r)^2*(10*r*(L^23)⁻¹) +
        (20*L/r)^3*(2*r^2*(L^23)⁻¹) := by
      have := h.m0;have := h.m5;have := h.m7;have := h.p1;have := h.second;have := h.p3
      gcongr
    _ ≤ _ := by
      field_simp
      have h1 : L^23*r ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (by rw [one_div];exact h.small)
      have h2 : r^2 ≤ 1 := pow_le_one₀ hp.le h.le_one
      nlinarith only [h1,h2,mul_le_mul_of_nonneg_left h1 (sq_nonneg L),
        one_le_pow₀ h.one (n:=2)]

lemma fourth_le (hs : ‖s‖ ≤ 40*L) (hv : ‖v‖ ≤ 20*L/r) :
    ‖fourth M P s v‖ ≤ 10^9*L^4*(L^23)⁻¹/r^2 := by
  have hp := h.pos
  have hl : 0 < L := by linarith only [h.one]
  unfold fourth
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  apply (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans
  apply (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl).trans
  rw [norm_div]
  simp only [norm_mul,norm_pow,Complex.norm_ofNat]
  calc
    _ ≤ (40*L)^4*20/2 + 2*(40*L)^3*(20*L/r)*20 +
        (40*L)^2*(20*L/r)^2*(L^23)⁻¹ + 2*(40*L)*(20*L/r)^3*(40*r*(L^23)⁻¹) +
        (20*L/r)^4*(5*r^2*(L^23)⁻¹) := by
      have := h.m6;have := h.m8;have := h.pair;have := h.third;have := h.p4
      gcongr
    _ ≤ _ := by
      field_simp
      have h1 : L^23*r ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (by rw [one_div];exact h.small)
      nlinarith only [h1,mul_le_mul_of_nonneg_right h1 hp.le,h.le_one]

end Control

lemma signed_bound {z y : ℂ} (hl : 20 ≤ L) (hz : ‖z‖ ≤ L^2) (hy : ‖y‖ ≤ L^2) :
    ‖signedPolynomial beta 4 z y‖ ≤ L^44 := by
  have h2 := Close.const (x:=2) hl (by norm_num)
  have h8 := Close.const (x:=8) hl (by norm_num)
  have hu := Close.same hl hz
  have ht := Close.same hl hy
  have h1 := (h2.mul hu.sq).mul (hu.sub (h2.mul ht)).sq
  have h2 := ((h8.mul (Close.const hl beta_norm).sq).mul hu.sq).mul ht.sq
  have h3 := (Close.same hl (GOE.Mixed.cubic_bound hl hz hy)).sq.div 2 (by norm_num)
  have hh := (((h1.sub h2).add h3).weaken (j:=44) (by decide)).right
  simpa only [signedPolynomial,cubic,Complex.ofReal_ofNat] using hh

lemma sum_cost (hl : 10^20 ≤ L) (hr : 0 < r) (hr' : r ≤ (L^80)⁻¹) :
    10^9*L^4*(L^23)⁻¹/r^2 + (20*(10^8*L^3*(L^23)⁻¹/r))^2/2 + L^44 ≤
      1/(L^18*r^2) := by
  have hh : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hu : L^80*r ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (by rw [one_div];exact hr')
  have h1 : 10^9*L^4*(L^23)⁻¹/r^2 ≤ 1/(3*(L^18*r^2)) := by
    field_simp;linarith
  have h2 : (20*(10^8*L^3*(L^23)⁻¹/r))^2/2 ≤ 1/(3*(L^18*r^2)) := by
    field_simp
    linarith [le_self_pow₀ hh (by decide : (22:ℕ) ≠ 0)]
  have h3 : L^44 ≤ 1/(3*(L^18*r^2)) := by
    field_simp
    have he : 3*L^62 ≤ L^160 := by
      rw [show (160:ℕ)=98+62 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right (by linarith [le_self_pow₀ hh (by decide : (98:ℕ) ≠ 0)])
        (by positivity)
    have hf := pow_le_pow_left₀ (by positivity) hu 2
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg r),hf]
  exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)

lemma algebra (h : Control M P r L) (hr : r ≤ (L^80)⁻¹) {z y : ℂ}
    (hz : ‖z‖ ≤ 2*L) (hy : ‖y‖ ≤ L^2) (T : ℝ) (ht : |T| ≤ L/r)
    {X Y : Mat d} (hM : M = measured X Y) (hP : P = ordinary X) {A : CMat d}
    (he : A = ((√2:ℂ)*z) • Complex.ofRealHom.mapMatrix Y +
      (-((√2:ℂ)/2*T)) • Complex.ofRealHom.mapMatrix X) :
    ‖angularR A T + (angularP A T)^2/2 - signedPolynomial beta 4 z y‖ ≤ 1/(L^18*r^2) := by
  have hl : 20 ≤ L := by linarith only [h.large]
  have hp : 0 < L := by linarith
  have hr' := h.pos
  let s := (√2:ℂ)*z
  let v := -((√2:ℂ)/2*T)
  have hv : (T:ℂ)^2 = 2*v^2 := by
    unfold v;rw [neg_sq,mul_pow,div_pow,root_sq];ring
  have hs : ‖s‖ ≤ 40*L := by
    rw [show s = _ from rfl,norm_mul]
    linarith only [mul_le_mul root_norm hz (norm_nonneg _) (by norm_num)]
  have hu : ‖v‖ ≤ 20*L/r := by
    unfold v
    rw [norm_neg,norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_real T,Real.norm_eq_abs]
    rw [mul_div_assoc]
    exact mul_le_mul (by linarith [GOE.Mixed.root_norm]) ht (abs_nonneg _) (by norm_num)
  have he₁ : tau A = blend1 s v M P := by rw [he,hM,hP,← blend1_eq,pow_one]
  have he₂ : tau (A^2) = blend2 s v M P := by rw [he,hM,hP,← blend2_eq]
  have he₃ : tau (A^3) = blend3 s v M P := by rw [he,hM,hP,← blend3_eq]
  have he₄ : tau (A^4) = blend4 s v M P := by rw [he,hM,hP,← blend4_eq]
  rw [angularR,angularP,he₁,he₂,he₃,he₄,collect_third M P _ _ _ _ root_sq hv,
    collect_fourth M P _ _ _ hv]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_div,Complex.norm_ofNat,norm_pow,norm_mul]
  have hq := mul_le_mul GOE.Mixed.root_norm (h.third_le hs hu) (norm_nonneg _) (by norm_num)
  exact (add_le_add (add_le_add (h.fourth_le hs hu)
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq 2) (by norm_num)))
    (signed_bound hl (hz.trans (by nlinarith : 2*L ≤ L^2)) hy)).trans (sum_cost h.large h.pos hr)

end EllipsoidFitting.CriticalCLT.PilotWidth.Late
