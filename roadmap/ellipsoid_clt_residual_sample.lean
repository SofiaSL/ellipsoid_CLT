import roadmap.ellipsoid_clt_residual
import roadmap.ellipsoid_clt_sampling

/-!
# Empirical moments of a block of independent quadratic measurements

Chebyshev controls the centered second, third and fourth sample moments.
Two different cutoffs bound the maximum and the total squared contribution
of the measurements above a smaller level.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Finset Filter Set
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.SupportAlignment

variable {d m : ℕ}

private lemma eval_int {f : (Fin d → ℝ) → ℝ} (hf : Integrable f (standardPointLaw d))
    (i : Fin m) :
    (∫ v, f (v i) ∂pilotLawMeasure d m) = ∫ g, f g ∂standardPointLaw d := by
  have hp := measurePreserving_eval (fun _ : Fin m => standardPointLaw d) i
  rw [← hp.map_eq] at hf ⊢
  exact (integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable).symm

private lemma sum_bound (s : Finset (Fin m)) {f : (Fin d → ℝ) → ℝ}
    (hm : Measurable f) (hi : Integrable (fun g => (f g)^2) (standardPointLaw d))
    {B T : ℝ} (hb : (∫ g, (f g)^2 ∂standardPointLaw d) ≤ B) (ht : 0 < T) :
    (pilotLawMeasure d m).real {v |
      T ≤ |(∑ i ∈ s, f (v i)) - s.card * ∫ g, f g ∂standardPointLaw d|} ≤
        s.card * B / T^2 := by
  let X := fun i (v : Fin m → Fin d → ℝ) => f (v i)
  let μ := pilotLawMeasure d m
  have hf := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi
  have hx (i : Fin m) : MemLp (X i) 2 μ :=
    hf.comp_measurePreserving (measurePreserving_eval _ i)
  have hind : iIndepFun X μ := iIndepFun_pi (μ := fun _ : Fin m => standardPointLaw d)
    (X := fun _ => f) (fun _ => hm.aemeasurable)
  have hv : variance (∑ i ∈ s, X i) μ ≤ s.card * B := by
    rw [IndepFun.variance_sum (fun i _ => hx i) (fun _ _ _ _ hij => hind.indepFun hij)]
    calc
      _ ≤ ∑ _i ∈ s, B := by
        refine sum_le_sum fun i _ => (variance_le_expectation_sq (hx i).aestronglyMeasurable).trans ?_
        exact (eval_int hi i).le.trans hb
      _ = _ := by simp
  have hs : MemLp (∑ i ∈ s, X i) 2 μ := memLp_finsetSum' _ (fun i _ => hx i)
  have he : (∫ v, (∑ i ∈ s, X i) v ∂μ) = s.card * ∫ g, f g ∂standardPointLaw d := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hx i).integrable (by norm_num))]
    simp only [X, eval_int (hf.integrable (by norm_num)), sum_const, nsmul_eq_mul, μ]
  have h := meas_ge_le_variance_div_sq hs ht
  rw [he] at h
  simp only [Finset.sum_apply, X] at h
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hb
  exact hb.trans
    (div_le_div_of_nonneg_right hv (sq_nonneg _))

variable {A : Mat d}

theorem residual_meas (A : Mat d) : Measurable (residual A) := by
  unfold residual Matrix.mulVec dotProduct
  fun_prop

theorem UnitCap.sample (ha : UnitCap A) (s : Finset (Fin m)) (j : ℕ)
    {T : ℝ} (ht : 0 < T) :
    (pilotLawMeasure d m).real {v |
      T ≤ |(∑ i ∈ s, residual A (v i)^j) - s.card * ∫ g, residual A g ^ j ∂standardPointLaw d|} ≤
        s.card * (4*(j:ℝ))^(2*j) / T^2 := by
  apply sum_bound s ((residual_meas A).pow_const j) _ _ ht
  · simp_rw [← pow_mul, Nat.mul_comm j]
    exact residual_int _ _
  · simp_rw [← pow_mul, Nat.mul_comm j]
    exact ha.even j

theorem UnitCap.maximum (ha : UnitCap A) (hd : 0 < d) (s : Finset (Fin m))
    {t : ℝ} (ht : 0 ≤ t) (hu : 20*t ≤ √d) :
    (pilotLawMeasure d m).real {v | ∃ i ∈ s, 3*t ≤ |residual A (v i)|} ≤
      s.card * (2 * exp (-(t^2))) := by
  let E := {g | 3*t ≤ |residual A g|}
  have he : MeasurableSet E := measurableSet_le measurable_const (residual_meas A).abs
  let F := fun i : Fin m => (fun v : Fin m → Fin d → ℝ => v i) ⁻¹' E
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ((measureReal_biUnion_finset_le s F).trans ?_)
  · rintro v ⟨i,hi,h⟩
    exact Set.mem_iUnion₂.mpr ⟨i,hi,h⟩
  calc
    _ ≤ ∑ _i ∈ s, 2 * exp (-(t^2)) := by
      refine sum_le_sum fun i _ => ?_
      have hp := measurePreserving_eval (fun _ : Fin m => standardPointLaw d) i
      exact (hp.measureReal_preimage he.nullMeasurableSet).le.trans (ha.tail hd ht hu)
    _ = _ := by simp

/-- Squared residual carried by rows above the cutoff, using an indicator
to avoid choosing a random index set in the probability bound. -/
def excess (t z : ℝ) := if 3*t ≤ |z| then z^2 else 0

private lemma exp_decay {x : ℝ} (hx : 8 ≤ log x) (h : 0 < x) :
    exp (-(log x ^ 2)) ≤ 1/x^8 := by
  rw [one_div, ← Real.exp_log h, Real.log_exp, ← Real.exp_nat_mul, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  norm_num
  nlinarith

private lemma rare_point {L : ℝ} (hl : 0 < L) (t x : ℝ) :
    excess t x ≤ x^4 / L^4 + L^4 * (if 3*t ≤ |x| then 1 else 0) := by
  unfold excess
  split
  · field_simp
    nlinarith [sq_nonneg (x^2 - L^4), sq_nonneg (L^4)]
  · rw [mul_zero, add_zero]
    positivity

private lemma rare (ha : UnitCap A) (hd : 0 < d) {L : ℝ} (hl : 0 < L)
    (ht : 8 ≤ log L) (hu : 20*log L ≤ √d) :
    (∀ g, 0 ≤ excess (log L) (residual A g)) ∧
    Integrable (fun g => excess (log L) (residual A g)) (standardPointLaw d) ∧
    (∫ g, excess (log L) (residual A g) ∂standardPointLaw d) ≤ (8^4+2) / L^4 := by
  let t := log L
  let μ := standardPointLaw d
  let E := {g | 3*t ≤ |residual A g|}
  have he : MeasurableSet E := measurableSet_le measurable_const (residual_meas A).abs
  have hi : Integrable (fun g => excess t (residual A g)) μ :=
    (residual_int A 2).indicator he
  refine ⟨fun g => by unfold excess; split <;> positivity, hi, ?_⟩
  have hii : Integrable (E.indicator (1 : (Fin d → ℝ) → ℝ)) (standardPointLaw d) :=
    (integrable_const _).indicator he
  have hi' := ((residual_int A 4).div_const (L^4)).fun_add (hii.const_mul (L^4))
  have h (g : Fin d → ℝ) := rare_point hl t (residual A g)
  apply (integral_mono hi hi' h).trans
  have hE : μ.real E ≤ 2 * (1/L^8) :=
    (ha.tail hd (by linarith : 0 ≤ log L) hu).trans
      (mul_le_mul_of_nonneg_left (exp_decay ht hl) (by norm_num))
  unfold μ
  rw [integral_add ((residual_int A 4).div_const (L^4)) (hii.const_mul (L^4)),
    integral_div, integral_const_mul, integral_indicator_one he]
  have h4 : (∫ g, residual A g ^ 4 ∂μ) ≤ 8^4 := by
    convert ha.even 2 using 1; norm_num
  apply (add_le_add (div_le_div_of_nonneg_right h4 (by positivity : 0 ≤ L^4))
    (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ L^4))).trans
  exact le_of_eq (by field_simp)

theorem UnitCap.discard (ha : UnitCap A) (hd : 0 < d) {L : ℝ} (hl : 0 < L)
    (ht : 8 ≤ log L) (hu : 20*log L ≤ √d) (s : Finset (Fin m)) (hs : 0 < s.card) :
    (pilotLawMeasure d m).real {v | s.card / L^3 ≤ ∑ i ∈ s, excess (log L) (residual A (v i))}
      ≤ (8^4+2)/L := by
  let f := fun g => excess (log L) (residual A g)
  obtain ⟨hn,hi,he⟩ := rare ha hd hl ht hu
  have hs' : Integrable (fun v => ∑ i ∈ s, f (v i)) (pilotLawMeasure d m) :=
    integrable_finsetSum s fun i _ =>
      (measurePreserving_eval (fun _ : Fin m => standardPointLaw d) i).integrable_comp_of_integrable hi
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (s.card:ℝ) / L^3)
  apply (mul_meas_ge_le_integral_of_nonneg
    (.of_forall (fun v => sum_nonneg fun i _ => hn (v i))) hs' _).trans
  have hi1 (i : Fin m) : Integrable (fun v => f (v i)) (pilotLawMeasure d m) :=
    (measurePreserving_eval (fun _ : Fin m => standardPointLaw d) i).integrable_comp_of_integrable hi
  rw [integral_finsetSum s (fun i _ => hi1 i)]
  simp_rw [f, eval_int hi]
  rw [sum_const, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg s.card)).trans
  exact le_of_eq (by ring)

/-- Empirical conditions used for the uniform pairing. -/
def Typical (s : Finset (Fin m)) (L p : ℝ) (z : Fin m → ℝ) : Prop :=
  |(∑ i ∈ s, z i^2) - s.card| ≤ s.card / L^2 ∧
  |∑ i ∈ s, z i^3| ≤ s.card / L ∧
  (∑ i ∈ s, z i^4) ≤ (8^4+1)*s.card ∧
  (∀ i ∈ s, |z i| ≤ 3*p) ∧
  (∑ i ∈ s, excess (log L) (z i)) ≤ s.card/L^3

def risk (r L D : ℝ) :=
  (8^4+12^6+16^8)*L^4/r + r*(2*(1/D^8)) + (8^4+2)/L

private lemma combine_risk {r L D : ℝ} (hr : 0 < r) (hl : 0 < L) (hd : 0 < D)
    (hp : 8 ≤ log D) :
    r*(4*(2:ℕ))^(2*2)/(r/L^2)^2 + (r*(4*(3:ℕ))^(2*3)/(r/L^2)^2 +
      (r*(4*(4:ℕ))^(2*4)/(r/L^2)^2 +
      (r*(2*exp (-(log D^2))) + (8^4+2)/L))) ≤ risk r L D := by
  unfold risk
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_decay hp hd)
    (by norm_num : (0:ℝ) ≤ 2)) hr.le
  push_cast
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) ht

private lemma five_events {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S S₁ S₂ S₃ S₄ S₅ : Set Ω} {a b c d e : ℝ} (h₁ : μ.real S₁ ≤ a) (h₂ : μ.real S₂ ≤ b)
    (h₃ : μ.real S₃ ≤ c) (h₄ : μ.real S₄ ≤ d) (h₅ : μ.real S₅ ≤ e)
    (h : ∀ v, v ∉ S₁ → v ∉ S₂ → v ∉ S₃ → v ∉ S₄ → v ∉ S₅ → v ∉ S) :
    μ.real S ≤ a + (b + (c + (d + e))) := by
  apply le_trans _ (add_le_add h₁ (add_le_add h₂ (add_le_add h₃ (add_le_add h₄ h₅))))
  apply le_trans _ ((measureReal_union_le S₁ _).trans (add_le_add (le_refl _)
    ((measureReal_union_le S₂ _).trans (add_le_add (le_refl _)
      ((measureReal_union_le S₃ _).trans (add_le_add (le_refl _) (measureReal_union_le _ _)))))))
  refine measureReal_mono ?_
  intro v hv
  by_contra hn
  simp only [Set.mem_union,not_or] at hn
  exact h v hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2 hv

private lemma signed_sample {r L D x y : ℝ} (hr : 0 < r) (hl : 2 ≤ L) (hd : 160*L ≤ √D)
    (hy : |y| ≤ 80/√D) (hx : |x-r*y| < r/L^2) : |x| ≤ r/L := by
  have hp : 0 < L := by linarith
  have hd' : 0 < √D := by linarith
  have h₁ : r/L^2 ≤ r/(2*L) := div_le_div_of_nonneg_left hr.le (by positivity) (by nlinarith)
  have h₂ : |r*y| ≤ r/(2*L) := by
    rw [abs_mul, abs_of_pos hr, div_eq_mul_one_div r]
    apply mul_le_mul_of_nonneg_left (hy.trans _) hr.le
    rw [div_le_div_iff₀ hd' (by positivity)]
    linarith
  have h₃ := (abs_sub_abs_le_abs_sub x (r*y)).trans hx.le
  linarith [show r/L = 2*(r/(2*L)) by ring]

/-- One bound for arbitrary deterministic blocks and every fixed test in the cap.
Paper: Completing a narrow pilot cone, Section 5, equation (10). -/
theorem UnitCap.typical (h : UnitCap A) (hd : 0 < d) (s : Finset (Fin m))
    (hs : 0 < s.card) {L : ℝ} (hl : 2 ≤ L) (hL : 8 ≤ log L) (hp : 8 ≤ log d)
    (hu : 20*log d ≤ √d) (hu' : 160*L ≤ √d) :
    (pilotLawMeasure d m).real {v | ¬Typical s L (log d) (fun i => residual A (v i))} ≤
      risk s.card L d := by
  have hl' : 0 < L := by linarith
  have ht : 0 < (s.card:ℝ)/L^2 := by positivity
  have he : 20*log L ≤ √d := by linarith [Real.log_le_sub_one_of_pos hl']
  apply le_trans _ (combine_risk (by positivity) hl' (by positivity) hp)
  refine five_events (h.sample s 2 ht) (h.sample s 3 ht) (h.sample s 4 ht)
    (h.maximum hd s (by linarith) hu) (h.discard hd hl' hL he s hs) ?_
  intro v h₂ h₃ h₄ hm he'
  simp only [Set.mem_ofPred_eq, not_le, not_not, not_exists, not_and] at *
  rw [h.variance, mul_one] at h₂
  refine ⟨h₂.le, signed_sample (by positivity) hl hu' (h.third hd) h₃, ?_,
    fun i hi => (hm i hi).le, he'.le⟩
  have h4 : (∫ g, residual A g ^ 4 ∂standardPointLaw d) ≤ 8^4 := by
    convert h.even 2 using 1; norm_num
  have hc := div_le_self (Nat.cast_nonneg (α := ℝ) s.card)
    (one_le_pow₀ (by linarith : 1 ≤ L) (n := 2))
  linarith only [(abs_lt.mp h₄).2, mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg s.card), hc]

end EllipsoidFitting.CriticalCLT.SupportAlignment
