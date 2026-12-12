import roadmap.ellipsoid_clt_tangent
import roadmap.ellipsoid_clt_resampling
import roadmap.ellipsoid_clt_angular_tail

/-!
# Lower tail of the projected rank-one row

Radial normalization bounds the Gaussian derivative of the projection energy. The spherical
fourth moment controls its mean uniformly over traceless symmetric subspaces.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix EllipsoidFitting.Graph.RemainingScaffold
open scoped BigOperators

namespace EllipsoidFitting.CriticalCLT

/-! ## Differential bound and Gaussian concentration -/

section Concentration

/-- Squared Frobenius norm of the coordinates of a rank-one row on a family of probes. -/
def rankOneProjectionEnergy {d h : ℕ} (E : Fin h → Mat d) (x : Fin d → ℝ) : ℝ :=
  ∑ j, (x ⬝ᵥ (E j *ᵥ x))^2

/-- Radial normalization of the projected energy with a globally bounded derivative. -/
def normalizedProjectionEnergy {d h : ℕ} (E : Fin h → Mat d) (x : Fin d → ℝ) : ℝ :=
  rankOneProjectionEnergy E x / ((d:ℝ) + radiusSq x)^2

private theorem energy_bessel {d h : ℕ} (E : Fin h → Mat d)
    (ho : ∀ i j, frobInner (E i) (E j) = if i = j then 1 else 0)
    (x y : Fin d → ℝ) :
    (∑ j, (Roadmap.bf (E j) x y)^2) ≤ radiusSq x * radiusSq y := by
  let A := vecMulVec x y
  have hb (j) : frobInner A (E j) = Roadmap.bf (E j) x y := by
    simp only [frobInner_eq_sum, A, vecMulVec_apply, Roadmap.bf]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hn : frobInner A A = radiusSq x * radiusSq y := by
    simp only [frobInner_eq_sum, A, vecMulVec_apply, radiusSq]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hc := frobBasisProjection_contract E ho A
  simpa only [frobBasisProjection_normSq E ho, hb, hn] using hc

/-- Projection cannot increase the Frobenius norm of a rank-one row. -/
theorem rankOneProjectionEnergy_le_radius_sq {d h : ℕ} (E : Fin h → Mat d)
    (ho : ∀ i j, frobInner (E i) (E j) = if i = j then 1 else 0) (x : Fin d → ℝ) :
    rankOneProjectionEnergy E x ≤ (radiusSq x)^2 := by
  simp only [rankOneProjectionEnergy, ← qf_eq_dot_mulVec, Roadmap.qf, sq]
  simpa only [sq] using energy_bessel E ho x x

private theorem energy_line {d h : ℕ} (E : Fin h → Mat d) (hs : ∀ i, (E i).IsSymm)
    (x v : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => rankOneProjectionEnergy E (x + t • v))
      (4 * ∑ j, Roadmap.qf (E j) x * Roadmap.bf (E j) x v) 0 := by
  have hq (j) : HasDerivAt (fun t : ℝ => Roadmap.qf (E j) (x+t • v))
      (2 * Roadmap.bf (E j) x v) 0 := by
    let A : Fin d → Fin d → ℝ := fun i k => E j i k
    have he : (fun t : ℝ => Roadmap.qf A (x+t • v)) = fun t =>
        Roadmap.qf A x + t * (2 * Roadmap.bf A x v) + t^2 * Roadmap.qf A v := by
      funext t
      simp only [Roadmap.qf, Roadmap.bf_add_left, Roadmap.bf_add_right,
        Roadmap.bf_smul_left, Roadmap.bf_smul_right]
      rw [Roadmap.bf_comm A (fun i k => (hs j).apply k i) v x]
      ring
    change HasDerivAt (fun t : ℝ => Roadmap.qf A (x+t • v)) _ 0
    rw [he]
    simpa [Pi.add_def, Pi.pow_def, A] using ((((hasDerivAt_id (0:ℝ)).mul_const (2 * Roadmap.bf A x v)).const_add
      (Roadmap.qf A x)).add (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (Roadmap.qf A v)))
  simp only [rankOneProjectionEnergy, ← qf_eq_dot_mulVec, Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro j _
  convert (hq j).pow 2 using 1
  simp
  ring

private theorem radius_line {d : ℕ} (x v : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => radiusSq (x+t • v)) (2 * ∑ j, x j * v j) 0 := by
  simp only [radiusSq, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply HasDerivAt.fun_sum
  intro j _
  convert ((((hasDerivAt_id (0:ℝ)).mul_const (v j)).const_add (x j)).pow 2) using 1 <;> simp [Pi.pow_def]
  ring

private theorem normalized_energy_contDiff {d h : ℕ} (hd : 0 < d) (E : Fin h → Mat d) :
    ContDiff ℝ 1 (normalizedProjectionEnergy E) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  change ContDiff ℝ 1 (fun x : Fin d → ℝ => rankOneProjectionEnergy E x / ((d:ℝ)+ radiusSq x)^2)
  refine ContDiff.div (f := fun x : Fin d → ℝ => rankOneProjectionEnergy E x) (g := fun x => ((d:ℝ)+radiusSq x)^2) ?_ ?_ ?_
  · simp only [rankOneProjectionEnergy, dotProduct, Matrix.mulVec]
    fun_prop
  · unfold radiusSq
    fun_prop
  · intro x
    have hr : 0 ≤ radiusSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity

private theorem energy_deriv_bound {d h : ℕ} (hd : 0 < d) (E : Fin h → Mat d)
    (hs : ∀ i, (E i).IsSymm) (ho : ∀ i j, frobInner (E i) (E j) = if i = j then 1 else 0)
    (x v : Fin d → ℝ) :
    |fderiv ℝ (normalizedProjectionEnergy E) x v| ≤
      (8 / Real.sqrt d) * Real.sqrt (radiusSq v) := by
  let S := rankOneProjectionEnergy E x
  let R := radiusSq x
  let D := (d:ℝ) + R
  let V := Real.sqrt (radiusSq v)
  let U := Real.sqrt R
  let T := ∑ j, Roadmap.qf (E j) x * Roadmap.bf (E j) x v
  let b := ∑ j, x j * v j
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD : 0 < D := add_pos_of_pos_of_nonneg hd' hR
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS' : S ≤ R^2 := rankOneProjectionEnergy_le_radius_sq E ho x
  have hT : |T| ≤ R * (U * V) := by
    have ht := Roadmap.abs_sum_mul_le (fun j => Roadmap.qf (E j) x)
      (fun j => Roadmap.bf (E j) x v)
    refine ht.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) hR)
    · have h := Real.sqrt_le_sqrt hS'
      simpa only [S, rankOneProjectionEnergy, ← qf_eq_dot_mulVec, Real.sqrt_sq hR] using h
    · simpa only [U, V, R, Real.sqrt_mul (show 0 ≤ radiusSq x from hR)] using Real.sqrt_le_sqrt (energy_bessel E ho x v)
  have hb : |b| ≤ U * V := Roadmap.abs_sum_mul_le x v
  have hderiv : fderiv ℝ (normalizedProjectionEnergy E) x v =
      4*T / D^2 - (4*S*b)/D^3 := by
    have h := ((normalized_energy_contDiff hd E).differentiable (by norm_num) x).lineDeriv_eq_fderiv (v := v)
    rw [← h, lineDeriv]
    have hDline := ((radius_line x v).const_add (d:ℝ)).pow 2
    have hh := (energy_line E hs x v).div hDline (by simpa only [Pi.pow_apply, zero_smul, add_zero, D, R] using (pow_ne_zero 2 hD.ne'))
    change deriv (fun t : ℝ => rankOneProjectionEnergy E (x+t • v) / ((d:ℝ) + radiusSq (x+t • v))^2) 0 = _
    rw [show deriv (fun t : ℝ => rankOneProjectionEnergy E (x+t • v) / ((d:ℝ) + radiusSq (x+t • v))^2) 0 = _ from hh.deriv]
    simp only [S, T, b, D, R, Pi.pow_apply, zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [(show (d:ℝ) + radiusSq x ≠ 0 from hD.ne')]
    ring
  rw [hderiv]
  have hRD : R ≤ D := by dsimp [D]; linarith
  have hUSD : U * Real.sqrt d ≤ D := by
    dsimp [U, D]
    nlinarith [sq_nonneg (Real.sqrt R - Real.sqrt d), Real.sq_sqrt hR,
      Real.sq_sqrt hd'.le, Real.sqrt_nonneg R, Real.sqrt_nonneg (d:ℝ)]
  have hUSD' : U / D ≤ 1 / Real.sqrt d := (div_le_div_iff₀ hD (Real.sqrt_pos.mpr hd')).mpr
    (by simpa using hUSD)
  calc
    _ ≤ |4*T / D^2| + |4*S*b / D^3| := abs_sub _ _
    _ ≤ 4 * (D * (U * V)) / D^2 + (4*D^2*(U*V)) / D^3 := by
      simp only [abs_div, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 4 by norm_num),
        abs_of_nonneg hS, abs_of_pos (pow_pos hD _)]
      gcongr
      · exact hT.trans (mul_le_mul_of_nonneg_right hRD (mul_nonneg hU hV))
      · exact hS'.trans (pow_le_pow_left₀ hR hRD 2)
    _ = 8 * (U / D) * V := by field_simp; ring
    _ ≤ 8 * (1 / Real.sqrt d) * V := by gcongr
    _ = _ := by ring

/-- The normalized rank-one projection concentrates below its mean at Gaussian rate in dimension. -/
theorem normalizedProjectionEnergy_lower_tail {d h : ℕ} (hd : 0 < d) (E : Fin h → Mat d)
    (hs : ∀ i, (E i).IsSymm) (ho : ∀ i j, frobInner (E i) (E j) = if i = j then 1 else 0)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (standardPointLaw d).real {x | ε ≤ (∫ y, normalizedProjectionEnergy E y ∂standardPointLaw d) -
      normalizedProjectionEnergy E x} ≤ Real.exp (-2 * ε^2 / (Real.pi^2 * (8 / Real.sqrt d)^2)) := by
  have hF := normalized_energy_contDiff hd E
  have h := Roadmap.gaussian_lipschitz_tail hF.neg
    (L := 8 / Real.sqrt d) (by positivity) (fun x v => by
      rw [fderiv_fun_neg, neg_apply, abs_neg]
      exact energy_deriv_bound hd E hs ho x v) ε hε
  simpa only [standardPointLaw, Graph.GaussianQuadratic.standardGaussian, Pi.neg_apply, integral_neg, neg_sub_neg] using h

end Concentration

/-! ## Spherical and radial means -/

section ProjectionMean

private lemma mean_radial_fraction {d : ℕ} (hd : 64 ≤ d) :
    1/18 ≤ ∫ x, (radiusSq x / ((d:ℝ) + radiusSq x))^2 ∂standardPointLaw d := by
  let μ := standardPointLaw d
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hR (x : Fin d → ℝ) : 0 ≤ radiusSq x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let A := {x : Fin d → ℝ | radiusSq x ≤ (d:ℝ)/2}
  have hA : MeasurableSet A := measurableSet_le (by unfold radiusSq; fun_prop) measurable_const
  have hsmall : μ.real A ≤ 1/2 := by
    have h := radiusSq_lower_tail (h := d) (by omega) ((d:ℝ)/2) (by positivity)
    rw [show (d:ℝ) - d/2 = d/2 by ring,
      show -(((d:ℝ)/2)^2/(8*d)) = -(d:ℝ)/32 by field_simp; ring] at h
    refine h.trans ?_
    rw [neg_div, Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have := Real.add_one_le_exp ((d:ℝ)/32)
    have : (64:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hprob : 1/2 ≤ μ.real Aᶜ := by
    rw [measureReal_compl hA, probReal_univ]
    linarith
  have hmeas : Measurable (fun x : Fin d → ℝ => (radiusSq x / ((d:ℝ) + radiusSq x))^2) := by
    unfold radiusSq; fun_prop
  have hint : Integrable (fun x : Fin d → ℝ => (radiusSq x / ((d:ℝ) + radiusSq x))^2) μ := by
    apply Integrable.of_bound hmeas.aestronglyMeasurable 1
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hr0 := hR x
    have hr : radiusSq x / ((d:ℝ) + radiusSq x) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    exact (sq_le_one_iff₀ (by positivity)).mpr hr
  calc
    (1:ℝ)/18 ≤ μ.real Aᶜ * (1/9) := by linarith
    _ = ∫ x, Aᶜ.indicator (fun _ => (1:ℝ)/9) x ∂μ := by
      rw [integral_indicator_const _ hA.compl, smul_eq_mul]
    _ ≤ _ := by
      apply integral_mono ((integrable_const _).indicator hA.compl) hint
      intro x
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_notMem (show x ∉ Aᶜ from fun h => h hx)]
        positivity
      · rw [Set.indicator_of_mem (show x ∈ Aᶜ from hx)]
        have hge : (d:ℝ)/2 ≤ radiusSq x := (lt_of_not_ge hx).le
        have hpos : 0 < (d:ℝ) + radiusSq x := by linarith
        have hfrac : 1/3 ≤ radiusSq x / ((d:ℝ) + radiusSq x) :=
          (le_div_iff₀ hpos).mpr (by linarith)
        nlinarith [sq_nonneg (radiusSq x / ((d:ℝ) + radiusSq x) - 1/3)]

/-- The squared projected energy, divided by the squared sum of the dimension and the
squared radius, has a mean bounded below uniformly over the choice of traceless subspace. -/
theorem normalizedProjectionEnergy_mean_lower {d h : ℕ} (hd : 64 ≤ d) (E : Fin h → Mat d)
    (hs : ∀ j, (E j).IsSymm) (ht : ∀ j, (E j).trace = 0)
    (ho : ∀ i j, frobInner (E i) (E j) = if i = j then 1 else 0) :
    (h:ℝ) / (18 * (d:ℝ)^2) ≤ ∫ x, normalizedProjectionEnergy E x ∂standardPointLaw d := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hcontinuous : Continuous (rankOneProjectionEnergy E) := by
    unfold rankOneProjectionEnergy dotProduct Matrix.mulVec
    fun_prop
  have hdir : (∫ x, rankOneProjectionEnergy E (unitDir x) ∂standardPointLaw d) =
      2 * h / ((d:ℝ) * (d+2)) := by
    unfold rankOneProjectionEnergy
    rw [integral_finsetSum _ (fun j _ => integrable_unitDir_test
      (fun u => (u ⬝ᵥ (E j *ᵥ u))^2) (by fun_prop))]
    simp_rw [sq, mean_unitDir_quadratic_mul (by omega : 0 < d) _ _ (hs _) (hs _) (ht _) (ht _)]
    simp [ho]
    ring
  let weight (r : ℝ) := (r / ((d:ℝ) + r))^2
  have hrad : Measurable (@radiusSq d) := by unfold radiusSq; fun_prop
  have hw : Measurable weight := by unfold weight; fun_prop
  have hi := (indep_unitDir_radiusSq (by omega : 0 < d)).comp hcontinuous.measurable hw
  have hprod := hi.integral_fun_mul_eq_mul_integral (hcontinuous.measurable.comp
    measurable_unitDir).aestronglyMeasurable (hw.comp hrad).aestronglyMeasurable
  have he (x : Fin d → ℝ) :
      normalizedProjectionEnergy E x = rankOneProjectionEnergy E (unitDir x) * weight (radiusSq x) := by
    have hR : 0 ≤ radiusSq x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hhom (c : ℝ) (u : Fin d → ℝ) :
        rankOneProjectionEnergy E (c • u) = c^4 * rankOneProjectionEnergy E u := by
      unfold rankOneProjectionEnergy
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    unfold normalizedProjectionEnergy
    nth_rw 1 [← sqrt_radiusSq_smul_unitDir x]
    rw [hhom, show Real.sqrt (radiusSq x)^4 = (radiusSq x)^2 by
      rw [show (4:ℕ) = 2*2 by norm_num, pow_mul, Real.sq_sqrt hR]]
    unfold weight
    rw [div_pow]
    ring
  simp only [Function.comp_apply] at hprod
  simp_rw [he]
  rw [hprod, hdir]
  have hweight := mean_radial_fraction hd
  calc
    _ ≤ (2 * h / ((d:ℝ) * (d + 2))) * (1/18) := by
      have htwo : (2:ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
      field_simp
      nlinarith [mul_nonneg (Nat.cast_nonneg h) (mul_nonneg hd'.le (sub_nonneg.mpr htwo))]
    _ ≤ _ := mul_le_mul_of_nonneg_left hweight (by positivity)

end ProjectionMean

/-! ## Small projected energy -/

section LowerTail

/-- In a sufficiently large traceless symmetric subspace, the probability that a Gaussian
rank-one row has at most one thirty-sixth of the dimension in projected energy is at most
the inverse fourth power of the ambient dimension. -/
theorem trueProjectionEnergy_lower_tail {d h : ℕ} (hd : 64 ≤ d) (hh : 0 < h)
    (E : Fin h → Mat d) (hs : ∀ i, (E i).IsSymm) (ht : ∀ i, (E i).trace = 0)
    (ho : ∀ i j, frobInner (E i) (E j) = if i = j then 1 else 0)
    (hexp : 4 * Real.log d ≤ 2 * ((h:ℝ)/(36*(d:ℝ)^2))^2 /
      (Real.pi^2*(8/Real.sqrt d)^2)) :
    (rowNoiseLaw d).real {w | rankOneProjectionEnergy E w.1 ≤ (h:ℝ)/36} ≤ 1/(d:ℝ)^4 := by
  let ε := (h:ℝ) / (36 * (d:ℝ)^2)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hh' : 0 < (h:ℝ) := by exact_mod_cast hh
  let A := {x | rankOneProjectionEnergy E x ≤ (h:ℝ)/36}
  have hA : MeasurableSet A := by
    apply measurableSet_le _ measurable_const
    unfold rankOneProjectionEnergy dotProduct Matrix.mulVec
    fun_prop
  have hp : MeasurePreserving (Prod.fst : RowNoise d → Fin d → ℝ)
      (rowNoiseLaw d) (standardPointLaw d) := measurePreserving_fst
  have hmean := normalizedProjectionEnergy_mean_lower hd E hs ht ho
  have hmass := normalizedProjectionEnergy_lower_tail (by omega : 0 < d) E hs ho ε
    (by dsimp [ε]; positivity)
  change (rowNoiseLaw d).real (Prod.fst ⁻¹' A) ≤ _
  rw [measureReal_def, hp.measure_preimage hA.nullMeasurableSet]
  refine (measureReal_mono (μ := standardPointLaw d) (s₂ := {x | ε ≤
    (∫ y, normalizedProjectionEnergy E y ∂standardPointLaw d) - normalizedProjectionEnergy E x})
    ?_).trans (hmass.trans ?_)
  · intro x hx
    have hR : 0 ≤ radiusSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle : normalizedProjectionEnergy E x ≤ ε := by
      unfold normalizedProjectionEnergy ε
      calc
        _ ≤ ((h:ℝ)/36) / ((d:ℝ) + radiusSq x)^2 :=
          div_le_div_of_nonneg_right hx (sq_nonneg _)
        _ ≤ ((h:ℝ)/36) / (d:ℝ)^2 := div_le_div_of_nonneg_left (by positivity)
          (by positivity) (pow_le_pow_left₀ hd'.le (by linarith) 2)
        _ = _ := by ring
    change ε ≤ _
    have he : 2 * ε = (h:ℝ) / (18 * (d:ℝ)^2) := by unfold ε; ring
    linarith
  · calc
      _ ≤ Real.exp (-(4 * Real.log d)) := by
        apply Real.exp_le_exp.mpr
        simpa only [ε, neg_mul, neg_div] using neg_le_neg hexp
      _ = _ := by
        have hlog : Real.log ((d:ℝ)^4) = 4 * Real.log d := by
          simp only [Real.log_pow, Nat.cast_ofNat]
        rw [← hlog, Real.exp_neg, Real.exp_log (by positivity), one_div]

open Filter Topology in
/-- Every fixed positive fraction of the ambient quadratic dimension eventually
meets the logarithmic cutoff for concentration of the rank-one projection. -/
theorem eventually_trueProjection_cutoff (c : ℝ) (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, ∀ h : ℕ, c * (d:ℝ)^2 ≤ h →
      4 * Real.log d ≤
        2 * ((h:ℝ) / (36 * (d:ℝ)^2))^2 / (Real.pi^2 * (8 / Real.sqrt d)^2) := by
  have ht : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hsmall := (ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_lt_const
    (show (0:ℝ) < (c/36)^2 / (128 * Real.pi^2) by positivity)
  filter_upwards [hsmall, eventually_ge_atTop (1:ℕ)] with d hd hd1
  intro h hh
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hroot : 0 < Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr hd0
  have hc' : c/36 ≤ (h:ℝ)/(36*(d:ℝ)^2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hd' := (div_lt_iff₀ hd0).mp hd
  calc
    4 * Real.log d ≤ 2 * (c/36)^2 * d / (Real.pi^2 * 64) := by
      calc
        _ ≤ 4 * ((c/36)^2 / (128 * Real.pi^2) * d) := by linarith
        _ = _ := by ring
    _ = 2 * (c/36)^2 / (Real.pi^2 * (8/Real.sqrt d)^2) := by
      field_simp [hroot.ne', Real.pi_ne_zero]
      rw [Real.sq_sqrt hd0.le]
      ring
    _ ≤ _ := by gcongr

end LowerTail

end EllipsoidFitting.CriticalCLT
