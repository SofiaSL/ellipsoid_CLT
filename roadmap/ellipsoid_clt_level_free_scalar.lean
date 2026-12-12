import roadmap.ellipsoid_clt_level_free_average

/-!
# Scalar transport costs for uncapped projections

The fourth power of the directional perturbation yields a quadratic
cost in the transport parameter. A smaller shift accommodates the
logarithmic factor in the signed estimate.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral
open PilotWidth (cutoffTime offset band inverseWidth probeRadius)
open PilotWidth.Shift (Regime D Pair clipped unit_mem support_attain ordinary prev)
variable {d m l : ℕ} {a r q : ℝ} {v : Fin m → Fin d → ℝ}
  {K C : SectionCone (MatE d)}

section Scalar
variable {d L κ δ R V T : ℝ}

private theorem fourth_sum (x y : ℝ) : (x+y)^4 ≤ 8*x^4+8*y^4 := by
  have h : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith only [sq_nonneg (x-y)]
  nlinarith only [pow_le_pow_left₀ (sq_nonneg _) h 2,sq_nonneg (x^2-y^2)]

private theorem scaled_cost (h : Regime d L κ r) (hl : d*L^890 ≤ δ) (hq : 0 ≤ q) :
    (L^36*√(d/δ) + √q/L^39)^4 ≤ 8*(d/δ)+8*q^2/L^156 := by
  have hd := h.pos
  have hL := h.log0
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hl
  apply (fourth_sum _ _).trans
  apply add_le_add
  · rw [mul_pow,show √(d/δ)^4 = (d/δ)^2 by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt (by positivity)],← pow_mul]
    field_simp
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.log1 (show 144 ≤ 890 by decide)) hd.le).trans hl
  rw [div_pow,show √q^4 = q^2 by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt hq],← pow_mul,← mul_div_assoc]

private theorem segment_cost (h : Regime d L κ r) (hl : d*L^890 ≤ δ) (hu : δ ≤ d^2)
    (hq : 0 ≤ q) (hz : 0 < R) (hv : 0 < V) (ht : 0 < T) (hr : R*T ≤ 3*L)
    (htv : L ≤ 10*(V*T)) (htail : exp (-(L^2/32000)) ≤ 1/d) :
    2*(L^40*((√(d/δ))^2+(L^36*√(d/δ) + √q/L^39)^4)*(R*T) +
      (R/V)*(2*exp (-(V*T)^2/2)/(V*T)^2)) ≤ d*L^44/δ + 48*q^2/L^115 := by
  have hd := h.pos
  have hL := h.log0
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hl
  have h1 : 1 ≤ V*T := by linarith only [htv,h.large]
  have h2 : exp (-(V*T)^2/2) ≤ 1/d := by
    apply le_trans _ htail
    rw [exp_le_exp]
    nlinarith only [pow_le_pow_left₀ hL.le htv 2,sq_nonneg (V*T)]
  have h3 : 2*exp (-(V*T)^2/2)/(V*T)^2 ≤ 2*(d/δ) :=
    (div_le_self (by positivity) (one_le_pow₀ h1)).trans (mul_le_mul_of_nonneg_left
      (h2.trans (by field_simp;exact hu)) (by norm_num))
  have h4 : R/V ≤ 30 :=
    (div_le_iff₀ hv).mpr (le_of_mul_le_mul_right (by linarith only [htv,hr]) ht)
  rw [Real.sq_sqrt (by positivity)]
  apply le_trans (b:=2*(L^40*(d/δ + (8*(d/δ)+8*q^2/L^156))*(3*L) + 30*(2*(d/δ))))
  · have hs := scaled_cost h hl hq
    gcongr
  rw [show 2*(L^40*(d/δ + (8*(d/δ)+8*q^2/L^156))*(3*L) + 30*(2*(d/δ))) =
    (54*L^41+120)*d/δ + 48*q^2/L^115 by field_simp;ring]
  have he : 54*L^41 + 120 ≤ L^44 := by
    linarith only [mul_le_mul_of_nonneg_right h.large (show 0 ≤ L^41 by positivity),
      one_le_pow₀ h.log1 (n:=41),pow_le_pow_right₀ h.log1 (show 42 ≤ 44 by decide)]
  rw [mul_comm _ d]
  gcongr

private theorem deviation (h : Regime d L κ r) (hδ : 0 < δ) (hb : |δ-r| ≤ 2*(d*L^70))
    (hup : δ ≤ 2*r) (hn : |R - √(1+q^2)*√δ| ≤ 2*(L+10)+q*(√δ/L^79))
    (hq : q ∈ Icc (0:ℝ) 1) :
    (R-√(1+q^2)*√r)^2 ≤ 100*d*L^70 + 8*q^2*r/L^158 := by
  have hs : (√δ-√r)^2 ≤ |δ-r| := by
    have hu := Real.sq_sqrt hδ.le
    have hv := Real.sq_sqrt h.rpos.le
    rcases le_total δ r with h'|h'
    · have he := mul_le_mul_of_nonneg_left (sqrt_le_sqrt h') (sqrt_nonneg δ)
      nlinarith only [hu,hv,he,neg_le_abs (δ-r)]
    have he := mul_le_mul_of_nonneg_left (sqrt_le_sqrt h') (sqrt_nonneg r)
    nlinarith only [hu,hv,he,le_abs_self (δ-r)]
  have he : (√(1+q^2)*(√δ-√r))^2 ≤ 2*(2*(d*L^70)) := by
    rw [mul_pow,sq_sqrt (by positivity)]
    exact mul_le_mul (by nlinarith only [hq.1,hq.2]) (hs.trans hb) (sq_nonneg _)
      (by norm_num)
  have hf : (q*(√δ/L^79))^2 ≤ 2*q^2*r/L^158 := by
    have := h.log0
    rw [mul_pow,div_pow,sq_sqrt hδ.le,← pow_mul,← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_left hup (sq_nonneg q)]) (by positivity)
  have hg : (L+10)^2 ≤ 4*(d*L^70) := by
    have hh := (pow_le_pow_right₀ h.log1 (show 2 ≤ 70 by decide)).trans
      (le_mul_of_one_le_left (by have := h.log0;positivity) h.dim)
    nlinarith only [hh,h.large,sq_nonneg (L-10)]
  have hu := pow_le_pow_left₀ (abs_nonneg _) hn 2
  rw [sq_abs] at hu
  rw [show 8*q^2*r/L^158 = 4*(2*q^2*r/L^158) by ring]
  nlinarith only [hu,he,hf,hg,sq_nonneg (2*(L+10)-q*(√δ/L^79)),
    sq_nonneg ((R - √(1+q^2)*√δ)-√(1+q^2)*(√δ-√r)),show 0 ≤ d*L^70 by
      have := h.log0;have := h.pos;positivity]

theorem absorb_cost (h : Regime d L κ r) (hdim : r/2 ≤ δ) (q : ℝ) :
    (100*d*L^70+8*q^2*r/L^158)/r + 40/r + (d*L^44/δ + 48*q^2/L^115) + 1/d ≤
      d*L^90/r + q^2/L^112 := by
  have hL := h.log0
  have hr := h.rpos
  have hd := h.pos
  have hδ : 0 < δ := by linarith
  have h1 : d*L^44/δ ≤ 2*d*L^70/r := by
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hdim).trans
    field_simp
    exact one_le_pow₀ h.log1
  have h2 : 1/d ≤ d/r := by field_simp;exact h.upper
  have h3 : 8*q^2/L^158 + 48*q^2/L^115 ≤ q^2/L^112 := by
    have h8 : 56 ≤ L^3 := (by linarith only [h.large] : 56 ≤ L).trans
      (le_self_pow₀ h.log1 (by decide))
    apply le_trans (b:=8*q^2/L^115 + 48*q^2/L^115)
    · exact add_le_add_left (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ h.log1 (show 115 ≤ 158 by decide))) _
    rw [← add_div,show (115:ℕ)=3+112 by decide,pow_add,← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h8 (sq_nonneg q)]
  have h4 : 102*d*L^70+40+d ≤ d*L^90 := by
    have hu : 150*L^70 ≤ L^90 := by
      rw [show 90 = 20+70 by decide,pow_add]
      gcongr
      exact (by linarith only [h.large] : 150 ≤ L).trans (le_self_pow₀ h.log1 (by decide))
    linarith only [mul_le_mul_of_nonneg_left hu hd.le,h.dim,
      mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=70) h.log1) hd.le]
  rw [add_div,show (8*q^2*r/L^158)/r = 8*q^2/L^158 by field_simp]
  have h5 := div_le_div_of_nonneg_right h4 hr.le
  simp only [div_eq_mul_inv] at h1 h2 h3 h5 ⊢
  linarith only [h1,h2,h3,h5]


end Scalar

theorem previous (K : SectionCone (MatE d)) (i s : Bool) (p : Pair d) (q r : ℝ) :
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

end EllipsoidFitting.CriticalCLT.Level.Free
