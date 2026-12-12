import graph.mp.inverse
import graph.lifted_inverse_energy_event

/-!
# Long cap label room

This module collects the following parts, each in its own section:

- `lifted_inverse_eventual`: Logarithmic inverse accuracy after the actual constraint lift
- `long_cap_label_room`: Finite label room at the enlarged MP cap
-/

/-! ## `lifted_inverse_eventual` -/

section

/-! # Logarithmic inverse accuracy after the actual constraint lift

This transfer compares a polynomial of A with A inverse. It does not
identify centeredGram, traceFreeGram, or the original gramMatrix with one
another. A subsequent genuine rank-one inverse comparison is still needed
before applying this estimate to corrPrimal.
-/

open Filter MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.MPInverse
open VerticalInverse

noncomputable def mpLongInverseCap (κ : ℝ) (d N : ℕ) : ℕ :=
  max N (Nat.ceil (κ*Real.log (d : ℝ)))

noncomputable def mpLiftedInverseError {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (L : ℕ) (A : Mat m) (H : Mat d) : Mat d :=
  liftMap v (aeval A (mpInversePolynomial γ L) *ᵥ constraintMap v H)-
    liftMap v (A⁻¹ *ᵥ constraintMap v H)

/-- A logarithmic polynomial approximation survives both actual maps.
Only failure of its actual spectral band and an explicitly bounded Gaussian
sample-energy event remain on the right-hand side. -/
theorem eventually_mp_lifted_inverse_error_failure_le (κ : ℝ) (hκ : 640≤κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N : ℕ) (γ R : ℝ)
      (A : (Fin m → Fin d → ℝ) → Mat m) (H : (Fin m → Fin d → ℝ) → Mat d),
      1/4≤γ → γ≤3/4 → 0≤ R → (m : ℝ)≤(d : ℝ)^2/2 →
      gaussianSample d m {v | QFBound (H v) R ∧ ¬QFBound
        (mpLiftedInverseError v γ (mpLongInverseCap κ d N) (A v) (H v))
        (16*(1+R)/(d : ℝ)^2)}≤
        gaussianSample d m {v | ¬QFBound (A v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ))}+
          ENNReal.ofReal (1/(8*(d : ℝ)^2)) := by
  filter_upwards [eventually_mp_inverse_tail_at_long_cap κ hκ,eventually_ge_atTop (1 : ℕ)]
    with d hcap hd
  intro m N γ R A H hγ hγ1 hR hm
  have hdpos : 0< d := by omega
  have hd0 : (d : ℝ)≠0 := by exact_mod_cast hdpos.ne'
  have hη0 : (0 : ℝ)≤1/(d : ℝ)^10 := by positivity
  have htail : 200*((mpLongInverseCap κ d N+2 : ℕ) : ℝ)*
      (15/16 : ℝ)^(mpLongInverseCap κ d N)≤1/(d : ℝ)^10 := by
    have hh := hcap N
    rw [show (-10 : ℝ)=-(10 : ℝ) by norm_num,Real.rpow_neg (Nat.cast_nonneg d)] at hh
    simpa only [mpLongInverseCap,one_div,Real.rpow_ofNat] using hh
  have hpoint (v : Fin m → Fin d → ℝ) (hH : QFBound (H v) R)
      (hA : QFBound (A v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)))
      (he : sampleSquaredNormSum v≤4*(d : ℝ)^4) :
      QFBound (mpLiftedInverseError v γ (mpLongInverseCap κ d N) (A v) (H v))
        (16*(1+R)/(d : ℝ)^2) := by
    have hnorm := (mpInversePolynomial_matrix_error hγ hγ1 hA (mpLongInverseCap κ d N)).2.trans htail
    have hb := lifted_matrix_error_qfBound v hH hR hη0
      (aeval (A v) (mpInversePolynomial γ (mpLongInverseCap κ d N))-(A v)⁻¹)
      (fun i j => (abs_entry_le_l2_opNorm _ i j).trans hnorm)
    have hsq := pow_le_pow_left₀ (sampleSquaredNormSum_nonneg v) he 2
    have hEq : mpLiftedInverseError v γ (mpLongInverseCap κ d N) (A v) (H v)=
        liftMap v ((aeval (A v) (mpInversePolynomial γ (mpLongInverseCap κ d N))-
          (A v)⁻¹) *ᵥ constraintMap v (H v)) := by
      simp only [mpLiftedInverseError,Matrix.sub_mulVec,map_sub]
    rw [hEq]
    apply hb.mono
    calc
      _ ≤ (1/(d : ℝ)^10)*R*(4*(d : ℝ)^4)^2 :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg hη0 hR)
      _ = 16*R/(d : ℝ)^2 := by field_simp [hd0]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith : 16*R≤16*(1+R)) (sq_nonneg _)
  have hsub : {v | QFBound (H v) R ∧ ¬QFBound
      (mpLiftedInverseError v γ (mpLongInverseCap κ d N) (A v) (H v)) (16*(1+R)/(d : ℝ)^2)} ⊆
      {v | ¬QFBound (A v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ))} ∪
        {v | 4*(d : ℝ)^4< sampleSquaredNormSum v} := by
    intro v hv
    by_cases hA : QFBound (A v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ))
    · by_cases he : 4*(d : ℝ)^4< sampleSquaredNormSum v
      · exact Or.inr he
      · exact False.elim (hv.2 (hpoint v hv.1 hA (le_of_not_gt he)))
    · exact Or.inl hA
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (sampleSquaredNormSum_tail_four_dimension_four hdpos hm)))

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `long_cap_label_room` -/

section

/-! # Finite label room at the enlarged MP cap

The target logarithmic source budget implies a dimension budget at the
actual maximum/ceiling inverse cap. The enlarged budget is bounded by d,
which supplies finite coordinate and sample labels; it is not asserted
to remain below log d.
-/

open Filter Topology
namespace EllipsoidFitting.Graph.MPInverse

/-- The enlarged auxiliary graph budget is still a fixed multiple of log d. -/
theorem mpLongInverseCap_budget_le_log {κ : ℝ} (hκ : 0≤κ) {d N Dv : ℕ}
    (hd : 1≤ d) (hbudget : ((Dv+3*N+7 : ℕ) : ℝ)≤ Real.log (d : ℝ)) :
    ((Dv+3*mpLongInverseCap κ d N+7 : ℕ) : ℝ)≤
      (3*κ+1)*Real.log (d : ℝ)+3 := by
  have hdR : (1 : ℝ)≤ d := by exact_mod_cast hd
  have hlog : 0≤ Real.log (d : ℝ) := Real.log_nonneg hdR
  have hceil : (Nat.ceil (κ*Real.log (d : ℝ)) : ℝ)≤κ*Real.log (d : ℝ)+1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hκ hlog)).le
  have hmax : mpLongInverseCap κ d N≤ N+Nat.ceil (κ*Real.log (d : ℝ)) := by
    dsimp only [mpLongInverseCap]
    omega
  have hmaxR : (mpLongInverseCap κ d N : ℝ)≤
      (N : ℝ)+(Nat.ceil (κ*Real.log (d : ℝ)) : ℝ) := by exact_mod_cast hmax
  push_cast at hbudget ⊢
  nlinarith

/-- Uniformly over every target source/cap satisfying its original log budget,
the actual inverse cutoff has enough finite coordinate labels. -/
theorem eventually_mpLongInverseCap_label_room (κ : ℝ) (hκ : 0≤κ) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv : ℕ,
      ((Dv+3*N+7 : ℕ) : ℝ)≤ Real.log (d : ℝ) →
      Dv+3*mpLongInverseCap κ d N+7≤ d := by
  have hlog : Tendsto (fun d : ℕ => Real.log (d : ℝ)/(d : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hthree : Tendsto (fun d : ℕ => (3 : ℝ)/(d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun d : ℕ =>
      ((3*κ+1)*Real.log (d : ℝ)+3)/(d : ℝ)) atTop (𝓝 0) := by
    convert (hlog.const_mul (3*κ+1)).add hthree using 1
    · funext d
      ring
    · simp
  filter_upwards [hsmall.eventually_le_const (by norm_num : (0 : ℝ)<1),
    eventually_ge_atTop (1 : ℕ)] with d hsmall hd N Dv hbudget
  have hdpos : (0 : ℝ)< d := by exact_mod_cast (show 0< d by omega)
  have hdim : (3*κ+1)*Real.log (d : ℝ)+3≤ d :=
    by simpa only [one_mul] using (div_le_iff₀ hdpos).mp hsmall
  have hraw := (mpLongInverseCap_budget_le_log hκ hd hbudget).trans hdim
  exact_mod_cast hraw

/-- A source vertex bound then supplies both coordinate and sample labels. -/
theorem eventually_mpLongInverseCap_source_label_room (κ : ℝ) (hκ : 0≤κ) :
    ∀ᶠ d : ℕ in atTop,∀ m N Dv s : ℕ,
      ((Dv+3*N+7 : ℕ) : ℝ)≤ Real.log (d : ℝ) → s ≤ Dv → d ≤ m →
      s + 3*mpLongInverseCap κ d N + 7 ≤ d ∧ s + 3*mpLongInverseCap κ d N + 7 ≤ m := by
  filter_upwards [eventually_mpLongInverseCap_label_room κ hκ] with d hd
  intro m N Dv s hbudget hs hm
  have hroom := hd N Dv hbudget
  constructor <;> omega

end EllipsoidFitting.Graph.MPInverse

end
