import roadmap.ellipsoid_clt_level_free_probe

/-!
# Late polynomial with relaxed pure-direction moments

A term with three copies of the direction is allowed one reciprocal
radius, and the term with four copies is allowed two. The logarithmic
gain offsets the remaining factors from the contour integral.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral GOE GOE.Mixed PilotWidth.Late
open RowVariation (line line_norm_sq signedPolynomial tau CMat angularR)
open PilotWidth (offset band cutoffTime probeRadius)
open private Offset.large_log Offset.log_eventually from roadmap.ellipsoid_clt_offset_pilot
open private GOE.Mixed.tail_rate from roadmap.ellipsoid_clt_mixed_projection
variable {d m j : ℕ} {a L r : ℝ} {K : SectionCone (MatE d)} {g : MatE d}
  {M P : ℕ → ℂ} {s v : ℂ}


open Graph.OriginalEstimatesProof
open private Level.thirdAt Level.collect_level Level.signed_level from roadmap.ellipsoid_clt_level_late

structure Guard (M P : ℕ → ℂ) (r L : ℝ) : Prop where
  large : 10^20 ≤ L
  pos : 0 < r
  small : r ≤ (L^23)⁻¹
  m0 : ‖M 0‖ ≤ 20
  m5 : ‖M 5‖ ≤ (L^23)⁻¹/r
  m6 : ‖M 6‖ ≤ (L^23)⁻¹/r^2
  m7 : ‖M 7‖ ≤ (L^23)⁻¹
  m8 : ‖M 8‖ ≤ 4*((L^23)⁻¹/r)
  pair : ‖2*M 9 + M 10 - 2*M 4 - M 0^2‖ ≤ (L^23)⁻¹
  second : ‖M 2 - M 0‖ ≤ 10*r*(L^23)⁻¹
  third : ‖M 3 - 2*M 1 - M 0*P 1‖ ≤ 40*r*(L^23)⁻¹
  p1 : ‖P 1‖ ≤ r^2*(L^23)⁻¹
  p3 : ‖P 3/3 - P 1‖ ≤ 2*r^2*(L^23)⁻¹
  p4 : ‖P 4/2 - 2*P 2 + 1 - P 1^2‖ ≤ 5*r^2*(L^23)⁻¹

namespace Guard
variable (h : Guard M P r L)
include h

lemma one : 1 ≤ L := by linarith only [h.large]
lemma le_one : r ≤ 1 := h.small.trans (inv_le_one_of_one_le₀ (one_le_pow₀ h.one))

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
    _ ≤ (40*L)^4*((L^23)⁻¹/r^2)/2 + 2*(40*L)^3*(20*L/r)*(4*((L^23)⁻¹/r)) +
        (40*L)^2*(20*L/r)^2*(L^23)⁻¹ + 2*(40*L)*(20*L/r)^3*(40*r*(L^23)⁻¹) +
        (20*L/r)^4*(5*r^2*(L^23)⁻¹) := by
      have := h.m6;have := h.m8;have := h.pair;have := h.third;have := h.p4
      gcongr
    _ ≤ _ := by
      field_simp
      have h1 : L^23*r ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (by rw [one_div];exact h.small)
      nlinarith only [h1,mul_le_mul_of_nonneg_right h1 hp.le,h.le_one]

end Guard

lemma guard (hl : 10^20 ≤ L) (hr : 0 < r) (hr' : r ≤ (L^23)⁻¹)
    (hm : ∀ n ≤ 10, Low n → ‖M n - GOE.Mixed.reference 0 (-1) n‖ ≤ (L^49)⁻¹)
    (h5 : ‖M 5‖ ≤ (L^23)⁻¹/r) (h6 : ‖M 6‖ ≤ (L^23)⁻¹/r^2)
    (h8 : ‖M 8‖ ≤ 4*((L^23)⁻¹/r))
    (hp : ∀ n ≤ 4, ‖P n - unitSemicircleMoment n‖ ≤ r^2*(L^23)⁻¹)
    (hs : ‖M 2 - M 0‖ ≤ 10*r*(L^23)⁻¹)
    (ht : ‖M 3 - 2*M 1‖ ≤ 10*r*(L^23)⁻¹) : Guard M P r L := by
  have hL : 1 ≤ L := by linarith
  have hL' : 0 < L := by linarith
  have h1 : (L^49)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have h2 : (L^23)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have h3 : r^2*(L^23)⁻¹ ≤ 1 := (mul_le_of_le_one_right (sq_nonneg _) h2).trans (pow_le_one₀ hr.le (hr'.trans h2))
  have hh (n : ℕ) (hn : n ≤ 10) (hi : Low n) : ‖M n‖ ≤ 20 := by
    have he := (norm_sub_norm_le (M n) (GOE.Mixed.reference 0 (-1) n:ℂ)).trans (hm n hn hi)
    rw [Complex.norm_real,Real.norm_eq_abs] at he
    linarith only [ref_bound n hn,h1,he]
  have h₀ := hh 0 (by decide) (by unfold Low;decide)
  have h₁ := hp 1 (by decide)
  have h₂ := hp 2 (by decide)
  have h₃ := hp 3 (by decide)
  have h₄ := hp 4 (by decide)
  norm_num [semicircle_first,semicircle_second,semicircle_third,semicircle_fourth] at h₁ h₂ h₃ h₄
  refine ⟨hl,hr,hr',h₀,h5,h6,?_,h8,?_,hs,?_,h₁,?_,
    (four_estimate h₄ h₂ h₁ h3).trans_eq (by ring)⟩
  · have h := hm 7 (by decide) (by unfold Low;decide)
    norm_num [GOE.Mixed.reference] at h
    exact h.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (by decide)))
  · have hh' := pair_estimate (A:=M 9) (B:=M 10) (C:=M 4) (D:=M 0) (w:=(L^49)⁻¹)
      (by simpa [GOE.Mixed.reference] using hm 9 (by decide) (by unfold Low;decide))
      (by simpa [GOE.Mixed.reference,base] using hm 10 (by decide) (by unfold Low;decide))
      (by simpa [GOE.Mixed.reference] using hm 4 (by decide) (by unfold Low;decide))
      (by simpa [GOE.Mixed.reference,base] using hm 0 (by decide) (by unfold Low;decide)) h₀ base_norm
    apply hh'.trans
    field_simp
    linarith [le_self_pow₀ hL (by decide : (26:ℕ) ≠ 0)]
  · apply (norm_sub_le _ _).trans
    rw [norm_mul]
    have h := mul_le_mul h₀ h₁ (norm_nonneg _) (by norm_num)
    linarith only [ht,h,mul_le_mul_of_nonneg_right (show r^2 ≤ r by
      nlinarith [hr'.trans h2]) (show 0 ≤ (L^23)⁻¹ by positivity),
      show 0 ≤ r*(L^23)⁻¹ by positivity]
  · apply (norm_sub_le _ _).trans
    rw [norm_div,Complex.norm_ofNat]
    linarith [norm_nonneg (P 3)]

private lemma third_at_le (ha : |a| ≤ L) (h : Guard M P r L) (hs : ‖s‖ ≤ 40*L) (hv : ‖v‖ ≤ 20*L/r) :
    ‖Level.thirdAt a M P s v‖ ≤ 10^8*L^3*(L^23)⁻¹/r := by
  have hp := h.pos
  have hl : 0 < L := by linarith only [h.one]
  unfold Level.thirdAt
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  apply (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans
  apply (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl).trans
  apply (add_le_add (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl)
    le_rfl) le_rfl) le_rfl).trans
  rw [norm_div]
  simp only [norm_mul,norm_pow,Complex.norm_ofNat]
  calc
    _ ≤ L*(40*L)*20 + L*(20*L/r)*(r^2*(L^23)⁻¹) + (40*L)^3*((L^23)⁻¹/r)/3 +
        (40*L)^2*(20*L/r)*(L^23)⁻¹ + (40*L)*(20*L/r)^2*(10*r*(L^23)⁻¹) +
        (20*L/r)^3*(2*r^2*(L^23)⁻¹) := by
      have hu : ‖(a:ℂ)/2‖ ≤ L := by rw [norm_div,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs];linarith
      have := h.m0;have := h.m5;have := h.m7;have := h.p1;have := h.second;have := h.p3
      gcongr
    _ ≤ _ := by
      field_simp
      have h1 : L^23*r ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (by rw [one_div];exact h.small)
      have h2 : r^2 ≤ 1 := pow_le_one₀ hp.le h.le_one
      nlinarith only [h.one,h1,h2,mul_le_mul_of_nonneg_left h1 (sq_nonneg L),mul_le_mul_of_nonneg_left h2 hl.le,
        mul_le_mul_of_nonneg_left h1 hl.le,
        one_le_pow₀ h.one (n:=2),sq_nonneg (L-1)]

lemma level_algebra (ha : |a| ≤ L) (h : Guard M P r L) (hr : r ≤ (L^80)⁻¹) {z y : ℂ}
    (hz : ‖z‖ ≤ 2*L) (hy : ‖y‖ ≤ L^2) (T : ℝ) (ht : |T| ≤ L/r)
    {X Y : Mat d} (hM : M = measured X Y) (hP : P = ordinary X) {A : CMat d}
    (he : A = ((√2:ℂ)*z) • Complex.ofRealHom.mapMatrix Y +
      (-((√2:ℂ)/2*T)) • Complex.ofRealHom.mapMatrix X) :
    ‖angularR A T + (angularP a A T)^2/2 - signedPolynomial beta a z y‖ ≤ 1/(L^18*r^2) := by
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
  rw [angularR,angularP,linearTerm,RowVariation.angularP,he₁,he₂,he₃,he₄,Level.collect_level a M P _ _ _ _ root_sq hv,
    collect_fourth M P _ _ _ hv]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_div,Complex.norm_ofNat,norm_pow,norm_mul]
  have hq := mul_le_mul GOE.Mixed.root_norm (third_at_le ha h hs hu) (norm_nonneg _) (by norm_num)
  exact (add_le_add (add_le_add (h.fourth_le hs hu)
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq 2) (by norm_num)))
    (Level.signed_level ha hl (hz.trans (by nlinarith : 2*L ≤ L^2)) hy)).trans (sum_cost h.large h.pos hr)

end EllipsoidFitting.CriticalCLT.Level.Free
