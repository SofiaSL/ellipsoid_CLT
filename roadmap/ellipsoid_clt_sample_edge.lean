import roadmap.ellipsoid_clt_sample_threshold
import roadmap.ellipsoid_clt_inward

/-!
# The two exterior signed sample edges

The linear Gaussian comparison has an explicit optimum. Its mean is
the rational spectral transform at one, with a fourth-order expansion
whose remainder is controlled by the maximum pole.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
namespace EllipsoidFitting.CriticalCLT.Spectral.Signed
open TighterWindow SupportAlignment
variable {d m : ℕ} {w : Fin m → ℝ} {t η a : ℝ}

private theorem ratio_small {x : ℝ} (hx : |x| ≤ 1/8) :
    |ratio x| ≤ 2*|x| := by
  have h : 1/2 ≤ 1-x := by linarith only [(abs_le.mp hx).2]
  rw [ratio,abs_div,abs_of_pos (by linarith only [h] : 0 < 1-x),
    div_le_iff₀ (by linarith only [h])]
  linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg x)]

private theorem ratio_mean {x : ℝ} (ha : 0 < a) (hs : 8*a ≤ 1/8) (hx : |x| ≤ 8*a) :
    ratio x ≤ x+x^2+x^3+x^4+16*a*x^4 := by
  have hu := (abs_le.mp hx).2
  have h : 1/2 ≤ 1-x := by linarith only [hu,hs]
  have hv : x ≤ 16*a*(1-x) := by
    linarith only [hu,mul_le_mul_of_nonneg_left h ha.le]
  rw [ratio,div_le_iff₀ (by linarith only [h])]
  linarith only [mul_le_mul_of_nonneg_right hv (show 0 ≤ x^4 by positivity)]

private theorem upper_tail (hd : 0 < d) (ht : 1 ≤ t) (hs : ∀ i, |w i| ≤ 1/8)
    (hw : ∑ i, w i^2 = (d:ℝ)) :
    (stdGaussianOn (Auxiliary m d)).real
      {y | (d:ℝ) + (∑ i, ratio (w i)) + 10*√d*t ≤ optimum w y} ≤ 2*exp (-t) := by
  have ht' : 0 ≤ t := by linarith
  have hu : ∑ i, ratio (w i) ^2 ≤ (2*√d)^2 := by
    rw [mul_pow,sq_sqrt (by positivity),← hw,Finset.mul_sum]
    exact sum_le_sum fun i _ => (sq_le_sq.mpr ((ratio_small (hs i)).trans (le_abs_self _))).trans_eq
      (by rw [mul_pow,sq_abs])
  have hv : ∀ i, |ratio (w i)| ≤ 1 := fun i => by linarith only [ratio_small (hs i),hs i]
  let f := fun i => ratio (w i)
  have h1 := weightedChiSq_upper_tail f (by positivity) (by norm_num) hu hv ht'
  have h2 := chiSq_upper_tail d ht'
  let μ := stdGaussianOn (Auxiliary m d)
  have hl : MeasurePreserving left μ (stdGaussianPi m) := measurePreserving_comp_inl
  have hr : MeasurePreserving right μ (stdGaussianPi d) := measurePreserving_comp_inr
  have h3 (E) : μ.real (left ⁻¹' E) ≤ (stdGaussianPi m).real E :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hl.measure_preimage_le E)
  have h4 (E) : μ.real (right ⁻¹' E) ≤ (stdGaussianPi d).real E :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hr.measure_preimage_le E)
  rw [two_mul]
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    ((measureReal_union_le _ _).trans (add_le_add ((h3 _).trans h1) ((h4 _).trans h2)))
  intro y hy
  by_contra hn
  have hs' : weightedChiSq f (left y) < 2*(2*√d)*√t + 2*1*t :=
    lt_of_not_ge fun h => hn (.inl h)
  have hr' : chiSq d (right y) < d + 2*√(d*t) + 2*t :=
    lt_of_not_ge fun h => hn (.inr h)
  rw [sqrt_mul (by positivity)] at hr'
  simp only [weightedChiSq,f,mul_sub,mul_one,sum_sub_distrib] at hs'
  change (d:ℝ) + (∑ i, ratio (w i)) + 10*√d*t ≤
    chiSq d (right y) + ∑ i, ratio (w i) * left y i ^2 at hy
  have ha : √t ≤ t := sqrt_le_iff.mpr ⟨ht',le_self_pow₀ ht (by decide)⟩
  have hb : 1 ≤ √d := one_le_sqrt.mpr (by exact_mod_cast hd)
  linarith only [hs',hr',hy,mul_le_mul_of_nonneg_left ha (sqrt_nonneg d),
    mul_le_mul_of_nonneg_right hb ht']

def scaled (d : ℕ) (w : Fin m → ℝ) (i : Fin m) := √d * w i

theorem scaled_energy (d : ℕ) (hw : ∑ i, w i ^ 2 = 1) :
    ∑ i, scaled d w i ^ 2 = (d:ℝ) := by
  simp only [scaled,mul_pow,sq_sqrt (Nat.cast_nonneg _),← Finset.mul_sum,hw,mul_one]

theorem scaled_bound (hs : Transport.Scales d a) (hw : ∑ i, w i^2 = 1)
    (ha : ∀ i, |√d*w i| ≤ 8*a) :
    (∑ i, ratio (scaled d w i)) ≤ (∑ i, scaled d w i) +
    d * (1 + cubic (√d) w + fourth (√d) w + 16*a*fourth (√d) w) := by
  have h3 : ∑ i, scaled d w i ^3 = d * cubic (√d) w := by
    rw [cubic,Finset.mul_sum]
    exact sum_congr rfl fun i _ => by
      rw [scaled,mul_pow,pow_succ (√d) 2,sq_sqrt (by positivity),mul_assoc]
  have h4 : ∑ i, scaled d w i ^4 = d * fourth (√d) w := by
    rw [fourth,Finset.mul_sum]
    exact sum_congr rfl fun i _ => by
      rw [scaled,mul_pow,show (4:ℕ)=2+2 by decide,pow_add (√d),sq_sqrt (by positivity),
        mul_assoc]
  have he := sum_le_sum (s:=univ) (fun i _ => ratio_mean hs.pos hs.flat
    (show |scaled d w i| ≤ 8*a from ha i))
  simp only [sum_add_distrib,← Finset.mul_sum,scaled_energy d hw,h3,h4] at he
  linarith only [he]

attribute [local irreducible] Transport.rate in
theorem shifted_tail (hs : Transport.Scales d a) (h : Green.Rates d (Transport.rate d) t)
    (hw : ∑ i, w i^2 = 1) (ha : ∀ i, |√d*w i| ≤ 8*a) :
    (pilotLawMeasure d m).real (exceed d (scaled d w)
      ((∑ i, scaled d w i)+d*(2+cubic (√d) w+fourth (√d) w+Transport.deviation d w a^2))) ≤
      4*exp (-t) := by
  have hp := (light_moments hw ha).2.1
  have hd := hs.hd
  have ht := h.ht
  have hu (i) : |scaled d w i| ≤ 1/8 := (ha i).trans hs.flat
  have hv (i) : scaled d w i < 1 := by linarith only [(abs_le.mp (hu i)).2]
  have hη := h.pos
  have he : 10*√d*t ≤ d * unitScale d ^ 2 := by
    have h1 : 100*t/√d ≤ Transport.rate d := by
      have hh : 100*t/√d ≤ Green.budget d (Transport.rate d) t :=
        le_add_of_nonneg_left (by unfold Green.error; positivity)
      refine (hh.trans h.budget_small).trans ?_
      have hp := pow_le_pow_of_le_one h.pos.le h.small (show (1:ℕ) ≤ 4 by decide)
      rw [pow_one] at hp
      linarith only [hp,hη]
    have h2 : Transport.rate d ≤ unitScale d ^ 2 := hs.fine.trans
      (pow_le_pow_of_le_one hs.scale.le (by linarith only [hs.small,hs.bound]) (by decide))
    have h3 := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp
      (h1.trans h2)) (sqrt_nonneg d)
    rw [mul_assoc _ (√d),← sq,sq_sqrt (by positivity)] at h3
    linarith only [h3,mul_nonneg (sqrt_nonneg d) ht]
  have hh := Transport.radius_lower (q:=cubic (√d) w) hs.pos hp hs.scale
  refine le_trans (threshold hd hv _) ((mul_le_mul_of_nonneg_left
    ((measureReal_mono ?_ (measure_ne_top _ _)).trans
      (upper_tail hd h.tail hu (scaled_energy d hw))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy ⊢
  refine le_trans ?_ hy
  unfold Transport.deviation
  linarith only [scaled_bound hs hw ha,he,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) d)]
end EllipsoidFitting.CriticalCLT.Spectral.Signed
