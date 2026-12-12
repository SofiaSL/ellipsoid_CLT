import graph.offdiag.gram.marked.tagged_trace_kernel
import graph.offdiag.gram.unscaled_inverse_leading_center
import graph.offdiag.gram.tight_window
import graph.offdiag.gram.actual.inverse_marked_deficit_bound
import graph.offdiag.schur.barecycle_physical_pointing
import graph.multi.walk.marked_gap_long_cap_base_room
import graph.mp.inverse

/-!
# Unscaled inverse mean bias

This module collects the following parts, each in its own section:

- `shifted_deficit_envelope`
- `covariance_shifted_deficit_envelope`
- `unscaled_inverse_mean_bias`
-/

/-! ## `shifted_deficit_envelope` -/

section

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- Extract one true deficit before applying the maximum index bound. -/
theorem deficit_power_le_shifted_max {δ D : ℕ} (hδ : 1  ≤  δ)
    (hD : δ  ≤  D) (P : ℕ) :
    (δ : ℝ)^(P*δ)  ≤  ((2 : ℝ)^P)^δ*(D : ℝ)^(P*(δ-1)) := by
  have htwo : (δ : ℝ)  ≤  (2 : ℝ)^δ := by
    exact_mod_cast (show δ < 2^δ from Nat.lt_two_pow_self).le
  have hmax : (δ : ℝ)  ≤  D := by exact_mod_cast hD
  have he : (δ : ℝ)^δ = (δ : ℝ)*(δ : ℝ)^(δ-1) := by
    calc
      (δ : ℝ)^δ = (δ : ℝ)^((δ-1)+1) :=
        congrArg (fun n : ℕ => (δ : ℝ)^n) (by omega)
      _ = (δ : ℝ)^(δ-1)*(δ : ℝ) := pow_succ _ _
      _ = _ := mul_comm _ _
  have hbase : (δ : ℝ)^δ  ≤  (2 : ℝ)^δ*(D : ℝ)^(δ-1) := by
    rw [he]
    exact mul_le_mul htwo (pow_le_pow_left₀ (Nat.cast_nonneg δ) hmax _)
      (pow_nonneg (Nat.cast_nonneg δ) _) (by positivity)
  have hp := pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg δ) _) hbase P
  simpa only [mul_pow,←pow_mul,Nat.mul_comm δ P,Nat.mul_comm (δ-1) P] using hp

private theorem shifted_deficit_dimension_identity {d : ℕ} (hd : 0 < d)
    (Z Y : ℝ) (n : ℕ) :
    (d : ℝ)^(2-((n+1 : ℕ) : ℤ))*Z^(n+1)*Y^n =
      Z*(d : ℝ)*(Z*Y/(d : ℝ))^n := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have he : (d : ℝ)^(2-((n+1 : ℕ) : ℤ)) =
      (d : ℝ)*((d : ℝ)⁻¹)^n := by
    rw [show (2 : ℤ)-((n+1 : ℕ) : ℤ)=1-(n : ℤ) by omega,
      zpow_sub₀ hdR.ne',zpow_one,zpow_natCast,div_eq_mul_inv,inv_pow]
  rw [he,pow_succ,div_eq_mul_inv,mul_pow,mul_pow]
  ring

/-- A dimension-paid finite positive-deficit envelope is order d with a
constant first term, even when its maximum supported deficit grows. -/
theorem finite_shifted_deficit_envelope_le {d D : ℕ} (hd : 0 < d)
    {C : ℝ} (hC : 0  ≤  C) (P : ℕ)
    (hsmall : ((2 : ℝ)^P*C)*(D : ℝ)^P/(d : ℝ)  ≤  1/2) :
    (∑ δ ∈ Finset.range D,if δ=0 then (0 : ℝ) else
      (d : ℝ)^(2-(δ : ℤ))*C^δ*(δ : ℝ)^(P*δ))  ≤ 
      2*((2 : ℝ)^P*C)*(d : ℝ) := by
  let Z : ℝ := (2 : ℝ)^P*C
  let r : ℝ := Z*(D : ℝ)^P/(d : ℝ)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hZ : 0  ≤  Z := mul_nonneg (by positivity) hC
  have hr0 : 0  ≤  r := div_nonneg (mul_nonneg hZ (pow_nonneg (Nat.cast_nonneg D) _)) hdR.le
  have hr : r  ≤  1/2 := hsmall
  have hterm (δ : ℕ) (hδ : 1  ≤  δ) (hδD : δ  ≤  D) :
      (d : ℝ)^(2-(δ : ℤ))*C^δ*(δ : ℝ)^(P*δ)  ≤ 
        Z*(d : ℝ)*r^(δ-1) := by
    have hp := deficit_power_le_shifted_max hδ hδD P
    calc
      _  ≤  (d : ℝ)^(2-(δ : ℤ))*C^δ*
          (((2 : ℝ)^P)^δ*(D : ℝ)^(P*(δ-1))) :=
        mul_le_mul_of_nonneg_left hp (mul_nonneg (zpow_nonneg hdR.le _) (pow_nonneg hC _))
      _ = (d : ℝ)^(2-(δ : ℤ))*Z^δ*((D : ℝ)^P)^(δ-1) := by
        dsimp only [Z]
        rw [mul_pow,pow_mul]
        ring
      _ = Z*(d : ℝ)*r^(δ-1) := by
        have he := shifted_deficit_dimension_identity hd Z ((D : ℝ)^P) (δ-1)
        simpa only [show δ-1+1=δ by omega,r] using he
  cases D with
  | zero => simp only [Finset.range_zero,Finset.sum_empty];positivity
  | succ D =>
    calc
      _  ≤  ∑ δ ∈ Finset.range (D+1),if δ=0 then (0 : ℝ) else
          Z*(d : ℝ)*r^(δ-1) := by
        apply Finset.sum_le_sum
        intro δ hmem
        by_cases hz : δ=0
        · simp only [hz,ite_true,le_refl]
        · simp only [hz,ite_false]
          exact hterm δ (by omega) (by have hh:=Finset.mem_range.mp hmem;omega)
      _ = Z*(d : ℝ)*(∑ n ∈ Finset.range D,r^n) := by
        rw [Finset.sum_range_succ']
        simp only [ite_true,add_zero,show ∀n : ℕ,n+1≠0 by omega,
          ite_false,Nat.add_sub_cancel]
        rw [Finset.mul_sum]
      _  ≤  Z*(d : ℝ)*(1-r)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (MPForcedRecurrence.finite_geometric_mass_le hr0 (by linarith) _) (mul_nonneg hZ hdR.le)
      _  ≤  Z*(d : ℝ)*2 := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hZ hdR.le)
        rw [←one_div]
        apply (div_le_iff₀ (by linarith : 0 < 1-r)).mpr
        linarith
      _ = _ := by dsimp only [Z];ring

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `covariance_shifted_deficit_envelope` -/

section

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- The literal two-trace palette pays its first positive deficit once.
The full supported range has no extraneous degree factor. -/
theorem finite_covariance_shifted_deficit_envelope_le
    {d D : ℕ} (hd : 0 < d) {C : ℝ} (hC : 0  ≤  C) (P : ℕ)
    (hsmall : (2 : ℝ)^P*C*(D : ℝ)^P/(d : ℝ)  ≤  1/2) :
    (∑δ∈Finset.range D,if δ=0 then 0 else
      4*(d : ℝ)^(-2-(δ : ℤ))*C^δ*(δ : ℝ)^(P*δ))  ≤ 
        8*((2 : ℝ)^P*C)/(d : ℝ)^3 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hb := finite_shifted_deficit_envelope_le hd hC P hsmall
  have heq :
      (∑δ∈Finset.range D,if δ=0 then 0 else
        4*(d : ℝ)^(-2-(δ : ℤ))*C^δ*(δ : ℝ)^(P*δ)) =
      (4*(d : ℝ)⁻¹^4)*
        (∑δ∈Finset.range D,if δ=0 then 0 else
          (d : ℝ)^(2-(δ : ℤ))*C^δ*(δ : ℝ)^(P*δ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro δ _
    by_cases hδ : δ=0
    · simp only [hδ,ite_true,mul_zero]
    · rw [ite_eq_right hδ,ite_eq_right hδ,
        show (-2-(δ : ℤ))=(-4 : ℤ)+(2-(δ : ℤ)) by ring,
        zpow_add₀ hdR.ne']
      norm_num only [zpow_neg,zpow_ofNat]
      ring
  rw [heq]
  apply (mul_le_mul_of_nonneg_left hb
    (by positivity : 0  ≤  4*(d : ℝ)⁻¹^4)).trans_eq
  field_simp [hdR.ne']
  ring

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `unscaled_inverse_mean_bias` -/

section

open Filter Topology MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

/-- The actual fixed alphabet from the genuine marked inverse family. -/
noncomputable def gramInverseMeanMarkedScale : ℝ :=
  (2 : ℝ)^112*(gramInverseMarkedAlphabet : ℝ)

noncomputable def gramInverseMeanPureConstant : ℝ := (4*(31 : ℝ)^4)*17

@[irreducible] noncomputable def gramInverseMeanBiasConstant : ℝ :=
  38+4*gramInverseMeanMarkedScale+2*gramInverseMeanPureConstant

private theorem meanMarked_scale_nonneg : 0  ≤  gramInverseMeanMarkedScale := by
  unfold gramInverseMeanMarkedScale
  positivity

private theorem meanMarked_scale_ge_one : 1  ≤  gramInverseMeanMarkedScale := by
  have hC : 0 < gramInverseMarkedAlphabet := by
    unfold gramInverseMarkedAlphabet
    positivity
  have hCR : (1 : ℝ)  ≤  gramInverseMarkedAlphabet := by
    exact_mod_cast (Nat.succ_le_of_lt hC)
  have hp : (1 : ℝ)  ≤  (2 : ℝ)^112 := by norm_num
  have hh := mul_le_mul hp hCR (by norm_num : (0 : ℝ)  ≤  1) (by positivity)
  simpa only [one_mul,gramInverseMeanMarkedScale] using hh

/-- The complete finite marked family is signed-resummed BEFORE abs.
The shifted deficit pays its first positive term once, without a degree
factor on that first term. -/
theorem gramNormalizedIndependentPositiveInverseMoment_abs_le
    {d m : ℕ} (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (L D : ℕ)
    (hsmall : gramInverseMeanMarkedScale*(D : ℝ)^112/(d : ℝ)  ≤  1/2) :
    |2*(d : ℝ)⁻¹^2*
      gramActualIndependentPositiveStripMoment D d m γ (mpInversePolynomial γ L)|  ≤ 
      4*gramInverseMeanMarkedScale/(d : ℝ) := by
  have hdN : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdN
  have hactual := gramActualIndependentPositiveStripMoment_inverse_abs_le
    D d m hd hm hcal hγ hγ1 L
  have henvelope := finite_shifted_deficit_envelope_le (d:=d) (D:=D) hdN
    (C:=(gramInverseMarkedAlphabet : ℝ)) (Nat.cast_nonneg _) 112 hsmall
  have hbound := hactual.trans henvelope
  rw [abs_mul,abs_of_nonneg (show (0 : ℝ)  ≤  2*(d : ℝ)⁻¹^2 by positivity)]
  have hh := mul_le_mul_of_nonneg_left hbound
    (show (0 : ℝ)  ≤  2*(d : ℝ)⁻¹^2 by positivity)
  apply hh.trans_eq
  unfold gramInverseMeanMarkedScale
  field_simp [hdR.ne']
  ring

/-- Pure and complete marked sectors are combined by the exact original
positive-defect family identity; no selected image or coefficient norm. -/
theorem gramFinitePositiveDefectPolynomialMoment_normalized_inverse_abs_le
    {d m : ℕ} (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (L : ℕ)
    (hsmall : gramInverseMeanMarkedScale*
      (((2*(mpInversePolynomial γ L).natDegree+3 : ℕ) : ℝ))^112/(d : ℝ)  ≤  1/2) :
    |2*(d : ℝ)⁻¹^2*
      gramFinitePositiveDefectPolynomialMoment d m (mpInversePolynomial γ L)|  ≤ 
      4*gramInverseMeanMarkedScale/(d : ℝ)+
        2*gramInverseMeanPureConstant/(d : ℝ)^2 := by
  have hpure := gramActualPurePositiveInverseMoment_abs_le hd hm hcal hγ hγ1 L
  have hmarked := gramNormalizedIndependentPositiveInverseMoment_abs_le
    hd hm hcal hγ hγ1 L (2*(mpInversePolynomial γ L).natDegree+3) hsmall
  rw [gramFinitePositiveDefectPolynomialMoment_eq_complete_independent
    d m (by omega : 1 < d) hcal,mul_add]
  calc
    _  ≤  |2*(d : ℝ)⁻¹^2*
        gramActualPurePositivePolynomialMoment d m (mpInversePolynomial γ L)|+
        |2*(d : ℝ)⁻¹^2*
          gramActualIndependentPositiveStripMoment (2*(mpInversePolynomial γ L).natDegree+3)
            d m γ (mpInversePolynomial γ L)| := abs_add_le _ _
    _  ≤  (2*(d : ℝ)⁻¹^2)*gramInverseMeanPureConstant+
        4*gramInverseMeanMarkedScale/(d : ℝ) := by
      apply add_le_add _ hmarked
      rw [abs_mul,abs_of_nonneg (show (0 : ℝ)  ≤  2*(d : ℝ)⁻¹^2 by positivity)]
      exact mul_le_mul_of_nonneg_left hpure (by positivity)
    _ = _ := by simp only [div_eq_mul_inv,inv_pow];ring

/-- The full expected RANDOM ordinary Gram center, tested by the actual
unscaled inverse p_(gamma,L). The only finite side condition is a concrete
ratio on its own exact supported positive-defect cutoff. -/
theorem integral_schurRandomTraceCenter_inverse_bias_le
    {d m : ℕ} (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (L : ℕ)
    (hsmall : gramInverseMeanMarkedScale*
      (((2*(mpInversePolynomial γ L).natDegree+3 : ℕ) : ℝ))^112/(d : ℝ)  ≤  1/2) :
    |(∫v : Fin m→ Fin d→ℝ,
        schurRandomTraceCenter v (mpInversePolynomial γ L) ∂gaussianSample d m)-γ/(1-γ)|  ≤ 
      1024*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L+6*(6/7 : ℝ)^(L+1)+
        (32+4*gramInverseMeanMarkedScale)/(d : ℝ)+
          2*gramInverseMeanPureConstant/(d : ℝ)^2 := by
  have hlead := gramFiniteLeadingPolynomialMoment_unscaled_inverse_center_bound
    hd hm hcal hγ hγ1 L
  have hdefect := gramFinitePositiveDefectPolynomialMoment_normalized_inverse_abs_le
    hd hm hcal hγ hγ1 L hsmall
  have hmean :
      (∫v : Fin m→ Fin d→ℝ,
        schurRandomTraceCenter v (mpInversePolynomial γ L) ∂gaussianSample d m)=
      2*(d : ℝ)⁻¹^2*
        (gramFiniteLeadingPolynomialMoment d m (mpInversePolynomial γ L)+
          gramFinitePositiveDefectPolynomialMoment d m (mpInversePolynomial γ L)) := by
    unfold schurRandomTraceCenter
    rw [integral_const_mul,integral_offdiagGram_polynomial_trace_eq,
      offdiagGramPolynomialWickMoment_eq_finite_leading_add_defect]
  rw [hmean]
  calc
    _ = |(2*(d : ℝ)⁻¹^2*
        gramFiniteLeadingPolynomialMoment d m (mpInversePolynomial γ L)-γ/(1-γ))+
        2*(d : ℝ)⁻¹^2*
          gramFinitePositiveDefectPolynomialMoment d m (mpInversePolynomial γ L)| := by
      congr 1
      ring
    _  ≤  |2*(d : ℝ)⁻¹^2*
        gramFiniteLeadingPolynomialMoment d m (mpInversePolynomial γ L)-γ/(1-γ)|+
        |2*(d : ℝ)⁻¹^2*
          gramFinitePositiveDefectPolynomialMoment d m (mpInversePolynomial γ L)| := abs_add_le _ _
    _  ≤  _ := by
      have hh := add_le_add hlead hdefect
      convert hh using 1
      ring

theorem meanBias_geometric_tail_comparison (L : ℕ) :
    1024*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L+6*(6/7 : ℝ)^(L+1)  ≤ 
      6*(200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L) := by
  have hρ : (0 : ℝ)  ≤  (15/16 : ℝ)^L := by positivity
  have hsmall : (6/7 : ℝ)^(L+1)  ≤  (15/16 : ℝ)^L := by
    calc
      _ = (6/7 : ℝ)^L*(6/7 : ℝ) := pow_succ _ _
      _  ≤  (6/7 : ℝ)^L := mul_le_of_le_one_right (by positivity) (by norm_num)
      _  ≤  _ := pow_le_pow_left₀ (by norm_num) (by norm_num) L
  have hL : (1 : ℝ)  ≤  ((L+2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1  ≤  L+2)
  have hmul := mul_le_mul_of_nonneg_right hL hρ
  nlinarith only [hsmall,hmul,hρ]

/-- Eventual uniform FULL mean bias at the ACTUAL logarithmic/max cap.
The lower cutoff is essential: shorter inverse cutoffs are not asserted
to have vanishing bias. The original source budget is kept unchanged. -/
theorem eventually_integral_schurRandomTraceCenter_inverse_long_cap_bias_le
    (κ : ℝ) (hκ : 640  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N Dv : ℕ) (γ : ℝ),
      0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4  ≤  γ → γ  ≤  3/4 →
      ((Dv+3*N+7 : ℕ) : ℝ)  ≤  Real.log (d : ℝ) →
      |(∫v : Fin m→ Fin d→ℝ,
        schurRandomTraceCenter v (mpInversePolynomial γ (mpLongInverseCap κ d N))
          ∂gaussianSample d m)-γ/(1-γ)|  ≤ 
        gramInverseMeanBiasConstant/(d : ℝ) := by
  let K : ℝ := 2*κ+7
  let Z : ℝ := gramInverseMeanMarkedScale
  have hZ : 0  ≤  Z := meanMarked_scale_nonneg
  have hZ1 : 1  ≤  Z := meanMarked_scale_ge_one
  have hratio := eventually_log_degree_polynomial_ratio_le_half K Z 112 hZ
  have hlog : ∀ᶠ d : ℕ in atTop,1  ≤  Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hratio,hlog,eventually_mp_inverse_tail_at_long_cap κ hκ,
    eventually_ge_atTop (2000 : ℕ)] with d hratio hlog htail hd m N Dv γ hm hcal hγ hγ1 hbudget
  let L := mpLongInverseCap κ d N
  let D := 2*(mpInversePolynomial γ L).natDegree+3
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdR1 : (1 : ℝ)  ≤  d := by exact_mod_cast (show 1  ≤  d by omega)
  have hκ0 : 0  ≤  κ := by linarith only [hκ]
  have hcap : (L : ℝ)  ≤  (κ+2)*Real.log (d : ℝ) :=
    mpLongInverseCap_le_log_multiple_of_budget hκ0 hlog hbudget
  have hdegree := mpInversePolynomial_natDegree_le γ L
  have hDlog : (D : ℝ)  ≤  K*Real.log (d : ℝ) := by
    have hdegreeR : ((mpInversePolynomial γ L).natDegree : ℝ)  ≤  L := by
      exact_mod_cast hdegree
    dsimp only [D,K]
    push_cast
    nlinarith only [hdegreeR,hcap,hlog]
  have hratioD := hratio D hDlog
  have hZpow : Z  ≤  Z^112 := by
    simpa only [pow_one] using pow_le_pow_right₀ hZ1 (show 1  ≤  112 by decide)
  have hDpow : (D : ℝ)^112  ≤  ((D : ℝ)+1)^112 :=
    pow_le_pow_left₀ (Nat.cast_nonneg D) (by linarith) 112
  have hnum : Z*(D : ℝ)^112  ≤  (Z*((D : ℝ)+1))^112 := by
    rw [mul_pow]
    exact mul_le_mul hZpow hDpow (pow_nonneg (Nat.cast_nonneg D) _) (pow_nonneg hZ _)
  have hsmall : gramInverseMeanMarkedScale*(D : ℝ)^112/(d : ℝ)  ≤  1/2 :=
    (div_le_div_of_nonneg_right hnum hdR.le).trans hratioD
  have hfull := integral_schurRandomTraceCenter_inverse_bias_le
    hd hm hcal hγ hγ1 L hsmall
  have htailL : 200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L  ≤  (d : ℝ)^(-10 : ℝ) := by
    simpa only [L,mpLongInverseCap] using htail N
  rw [show (-10 : ℝ)=-(10 : ℝ) by norm_num,Real.rpow_neg hdR.le,Real.rpow_ofNat] at htailL
  have hpow : (d : ℝ)  ≤  (d : ℝ)^10 := by
    simpa only [pow_one] using pow_le_pow_right₀ hdR1 (show 1  ≤  10 by decide)
  have ht : 200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L  ≤  (d : ℝ)⁻¹ :=
    htailL.trans (inv_anti₀ hdR hpow)
  have htails := (meanBias_geometric_tail_comparison L).trans
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ)  ≤  6))
  have hpure : 2*gramInverseMeanPureConstant/(d : ℝ)^2  ≤ 
      2*gramInverseMeanPureConstant/(d : ℝ) := by
    apply div_le_div_of_nonneg_left (by unfold gramInverseMeanPureConstant;positivity) hdR
    have hh := mul_le_mul_of_nonneg_left hdR1 hdR.le
    simpa only [mul_one,pow_two] using hh
  calc
    _  ≤  _ := hfull
    _  ≤  6*(d : ℝ)⁻¹+(32+4*gramInverseMeanMarkedScale)/(d : ℝ)+
        2*gramInverseMeanPureConstant/(d : ℝ) := by
      linarith only [htails,hpure]
    _ = _ := by unfold gramInverseMeanBiasConstant;ring

end EllipsoidFitting.Graph.CompressedLiftGram

end
