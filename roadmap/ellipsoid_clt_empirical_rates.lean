import roadmap.ellipsoid_clt_empirical_inverse
import roadmap.ellipsoid_clt_empirical_quadratic
import roadmap.ellipsoid_clt_separator_sparse

/-!
# A uniform parameter mesh and the logarithmic rates

A mesh of spacing 1/d in the two coordinates suffices. Only the trace
needs interpolation, since its approximate scalar equation is stable
with a dimension-free constant.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset Matrix
namespace EllipsoidFitting.CriticalCLT.Spectral.Green
open TighterWindow
variable {d : ℕ} {η t : ℝ}

def budget (d : ℕ) (η t : ℝ) := ((error d η t + 100*t/η)/d + 100*t/√d)

structure Rates (d : ℕ) (η t : ℝ) : Prop where
  large : (1000:ℝ) ≤ d
  loglarge : 1 ≤ log d
  pos : 0 < η
  small : η ≤ 1
  tail : 1 ≤ t
  prob : exp (-t) ≤ 1/(d:ℝ)^100
  mesh : 2/(d:ℝ) ≤ η^6/10000
  step : 100 * log d ^ 500 * budget d η t / η ≤ η^4/1000

theorem Rates.hd (h : Rates d η t) : 0 < d := by
  exact_mod_cast (show (0:ℝ) < d by linarith only [h.large])

theorem Rates.ht (h : Rates d η t) : 0 ≤ t := by linarith only [h.tail]

theorem Rates.budget_nonneg (h : Rates d η t) : 0 ≤ budget d η t := by
  have ht := h.ht
  have hp := h.pos
  unfold budget error
  positivity

theorem Rates.budget_small (h : Rates d η t) : budget d η t ≤ η^4/1000 := by
  refine le_trans ?_ h.step
  rw [le_div_iff₀ h.pos,mul_comm (budget _ _ _)]
  apply mul_le_mul_of_nonneg_right _ h.budget_nonneg
  linarith only [h.small,one_le_pow₀ (n:=500) h.loglarge]

theorem Rates.budget_le (h : Rates d η t) : budget d η t ≤ 1 := h.budget_small.trans
  (by linarith only [pow_le_one₀ (n:=4) h.pos.le h.small])

private theorem cost_bound {p : ℝ} (hD : 1 ≤ (d:ℝ)) (hp : 1 ≤ p)
    (hη : 0 < η) (hη' : η ≤ 1) :
    budget d η (100*p) ≤ 30000*p/(√d * η) := by
  have h1 : 0 < (d:ℝ) := by linarith
  have h2 : 0 < p := by linarith
  have h3 := one_le_sqrt.mpr hD
  have hv : √(100*p) ≤ 100*p := sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀
    (by linarith only [hp]) (by decide)⟩
  have hq : error d η (100*p) + 100*(100*p)/η ≤ 20000*√d*p/η := by
    unfold error
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hv (sqrt_nonneg d),
      mul_le_mul_of_nonneg_right h3 h2.le,h2]
  have hu : 20000*√d*p/η/d = 20000*p/(√d*η) := by
    field_simp
    rw [sq_sqrt h1.le]
  apply le_trans (add_le_add (div_le_div_of_nonneg_right hq h1.le) le_rfl)
  rw [hu]
  field_simp
  linarith only [hη']

theorem rates (k : ℕ) : ∀ᶠ d : ℕ in atTop, Rates d (log d ^ k)⁻¹ (100 * log d) := by
  filter_upwards [eventually_ge_atTop 1000,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1,
    Separator.eventually_log_gap 3000000000 (501+6*k) 0] with d hd hp hs
  change 1 ≤ log d at hp
  have hd' : (1000:ℝ) ≤ d := by exact_mod_cast hd
  have hD : 1 ≤ (d:ℝ) := by linarith
  have h : (0:ℝ) < d := by linarith
  have hp0 : 0 < log d := by linarith
  have hη : 0 < (log d ^ k)⁻¹ := by positivity
  have hη' : (log d ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp)
  rw [pow_zero,div_one,div_le_iff₀ (by positivity),one_mul] at hs
  refine ⟨hd',hp,hη,hη',by linarith,?_,?_,?_⟩
  · have hx := Real.exp_nat_mul (log d) 100
    rw [exp_log h] at hx
    norm_num only [Nat.cast_ofNat] at hx
    rw [exp_neg,one_div,hx]
  · have hu := (pow_le_pow_right₀ hp (show k*6 ≤ 501+6*k by omega))
    have hv : √d ≤ (d:ℝ) := sqrt_le_iff.mpr ⟨h.le,le_self_pow₀ hD (by decide)⟩
    rw [inv_pow,← pow_mul]
    field_simp
    linarith only [hs,hu,hv,show 0 ≤ log d ^ (k*6) by positivity]
  · refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (cost_bound hD hp hη hη') (by positivity)) hη.le).trans ?_
    field_simp
    rw [show 501+6*k = k*6+501 by omega,pow_add,pow_mul] at hs
    linarith only [hs]

theorem Rates.tiny (h : Rates d η t) :
    ((2*(10*(d:ℝ))+1)^2) * (100*d^2*exp (-t)) ≤ 1/(d:ℝ)^14 := by
  have hd := h.large
  have hD : (0:ℝ)<d := by linarith
  have hh : 2*(10*(d:ℝ))+1 ≤ (d:ℝ)^2 := by nlinarith only [hd]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hh 2)
    (mul_le_mul_of_nonneg_left h.prob (by positivity)) (by positivity) (by positivity)).trans ?_
  have hv : 100 ≤ (d:ℝ)^80 := (show 100 ≤ (d:ℝ) by linarith only [hd]).trans
    (le_self_pow₀ (by linarith only [hd]) (by decide))
  field_simp
  exact hv

theorem mesh_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x : Ω → Fin d → ℝ} {F : ℂ → ℂ} (h : Rates d η t) (hF : Stable F)
    (hp : ∀ z : ℂ, η ≤ z.im → μ.real {v | ¬ Residual (x v) F η z} ≤ 100*d^2*exp (-t)) :
    μ.real {v | ¬ Empirical (x v) (fun s => s⁻¹ + F s) η (η^4)} ≤ 1/(d:ℝ)^14 := by
  let A := grid (1/d) (10*d)
  let p (q : ℝ × ℝ) := (q.1:ℂ) + (max η q.2 : ℝ)*Complex.I
  let E (q) := {v | ¬ Residual (x v) F η (p q)}
  have hu (q) : η ≤ (p q).im := by simp [p]
  have hc : ((A ×ˢ A).card:ℝ) ≤ (2*(10*(d:ℝ))+1)^2 := by
    rw [card_product,← sq]
    exact_mod_cast Nat.pow_le_pow_left (grid_card _ _) 2
  have hd := h.hd
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    ((measureReal_biUnion_finset_le (A ×ˢ A) E).trans
    ((sum_le_sum fun q _ => hp _ (hu q)).trans ?_))
  · intro v hv
    by_contra hn
    apply hv
    intro z hz hz' hr hs
    have him := abs_of_nonneg (h.pos.le.trans hz)
    have hh : (↑(10*d):ℝ)*(1/d) = 10 := by push_cast; field_simp
    obtain ⟨a,ha,ha',_⟩ := grid_round (by positivity : 0 < 1/(d:ℝ)) (hr.trans_eq hh.symm)
    obtain ⟨b,hb,hb',_⟩ := grid_round (by positivity : 0 < 1/(d:ℝ))
      ((him.le.trans hz').trans_eq hh.symm)
    have hq : Residual (x v) F η (p (a,b)) := by
      by_contra hw
      exact hn (Set.mem_iUnion₂.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,hw⟩)
    refine improve hF h.pos h.small hz (hu _) ((Complex.norm_le_abs_re_add_abs_im _).trans
      (by linarith only [hr,hz',him])) ?_ hs hq
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_trans ?_ h.mesh)
    simp only [p,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      mul_zero,mul_one,sub_zero,zero_add,add_zero]
    rw [show 2/(d:ℝ) = 1/d + 1/d by ring]
    rcases le_total η b with h|h
    · rw [max_eq_right h]
      linarith only [ha',hb']
    · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr hz)]
      linarith only [ha',(abs_le.mp hb').2,h]
  · rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans h.tiny
end EllipsoidFitting.CriticalCLT.Spectral.Green
