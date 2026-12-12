import graph.offdiag.schur.root.inverse
import graph.mp.whole_strip_detector_bound
import graph.mp.rescaled_root_coefficient_bessel

/-! INERT73, uncompiled. Uniform original inverse derivative control is
applied to the exact cyclic core functional. The mixed-core length q is
explicit; no defect-funded-length assertion or total mean bound occurs. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

private theorem mixedCore_monic_moment_abs_le {ν B : ℝ}
    (hν : 0<ν) (hB : 0 ≤ B) (p : ℝ[X])
    (hp : mpMomentFunctional ν (p^2) ≤ B^2) (j : ℕ) :
    |mpMomentFunctional ν (p*mpMonicOrthogonal ν j)| ≤ B*(Real.sqrt ν)^j := by
  have hb:=mpMomentFunctional_monic_bessel hν p {j}
  simp only [Finset.sum_singleton] at hb
  have hh : (mpMomentFunctional ν (p*mpMonicOrthogonal ν j))^2 ≤ B^2*ν^j :=
    (div_le_iff₀ (pow_pos hν j)).mp (hb.trans hp)
  have he : ((Real.sqrt ν)^j)^2=ν^j := by
    rw [←pow_mul,Nat.mul_comm j 2,pow_mul,Real.sq_sqrt hν.le]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hB (pow_nonneg (Real.sqrt_nonneg _) _))).mp
  simpa only [sq_abs,mul_pow,he] using hh

/-- The detector-square estimate has a genuine arbitrary-polynomial
version whenever its actual derivative square moment is bounded. -/
theorem mpCorePowerRootFunctional_derivative_square_abs_le
    {ν B : ℝ} {M : ℕ→ℝ} (hν : 0<ν) (hν1 : ν ≤ 1)
    (hM : IsMPMomentRecurrence ν M) (hB : 0 ≤ B) (p : ℝ[X])
    (hp : mpMomentFunctional ν (p.derivative^2) ≤ B^2) (j : ℕ) :
    |(Real.sqrt ν)^j*mpCorePowerRootFunctional M p j| ≤ 2*B := by
  cases j with
  | zero => rw [mpCorePowerRootFunctional_zero,mul_zero,abs_zero];positivity
  | succ r =>
    let s:=Real.sqrt ν
    have hs0 : 0 < s:=Real.sqrt_pos.mpr hν
    have hs1 : s ≤ 1:=Real.sqrt_le_one.mpr hν1
    have hs2 : s^2=ν:=Real.sq_sqrt hν.le
    have ha:=mixedCore_monic_moment_abs_le hν hB p.derivative hp (r+1)
    have hb:=mixedCore_monic_moment_abs_le hν hB p.derivative hp r
    have hbig : |ν^(r+1)*mpCorePowerRootFunctional M p (r+1)| ≤ s^(r+1)*(2*B) := by
      rw [mpCorePowerRootFunctional_compensate hM,mpMonicOrthogonal_cyclic_root_kernel ν r]
      have he : p.derivative*(C ν*(mpMonicOrthogonal ν (r+1)+mpMonicOrthogonal ν r))=
          C ν*(p.derivative*mpMonicOrthogonal ν (r+1)+p.derivative*mpMonicOrthogonal ν r) := by ring
      rw [he,mpMomentFunctional_C_mul,map_add,abs_mul,abs_of_pos hν]
      calc
        _ ≤ ν*(|mpMomentFunctional ν (p.derivative*mpMonicOrthogonal ν (r+1))|+
          |mpMomentFunctional ν (p.derivative*mpMonicOrthogonal ν r)|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) hν.le
        _ ≤ ν*(B*s^(r+1)+B*s^r) :=
          mul_le_mul_of_nonneg_left (add_le_add ha hb) hν.le
        _=B*s^(r+1)*ν+B*s^(r+1)*s := by rw [←hs2,pow_succ];ring
        _ ≤ B*s^(r+1)+B*s^(r+1) := by
          exact add_le_add
            (mul_le_of_le_one_right (mul_nonneg hB (pow_nonneg hs0.le _)) hν1)
            (mul_le_of_le_one_right (mul_nonneg hB (pow_nonneg hs0.le _)) hs1)
        _=s^(r+1)*(2*B):=by ring
    have hn : |ν^(r+1)*mpCorePowerRootFunctional M p (r+1)|=
        s^(r+1)*|s^(r+1)*mpCorePowerRootFunctional M p (r+1)| := by
      rw [←hs2,←pow_mul,show 2*(r+1)=(r+1)+(r+1) by omega,pow_add,
        mul_assoc,abs_mul,abs_of_pos (pow_pos hs0 _)]
    rw [hn] at hbig
    exact (mul_le_mul_iff_right₀ (pow_pos hs0 (r+1))).mp hbig

/-- All coefficients of the actual substituted series are kept signed
until the complete finite functional has been evaluated. -/
theorem mpSeriesRootFunctional_subst_core_derivative_square_abs_le
    {ν B : ℝ} {M : ℕ→ℝ} (hν : 0<ν) (hν1 : ν ≤ 1)
    (hM : IsMPMomentRecurrence ν M) (hB : 0 ≤ B) (p : ℝ[X])
    (hp : mpMomentFunctional ν (p.derivative^2) ≤ B^2)
    (S : PowerSeries ℝ) (L : ℕ) (hL : p.natDegree ≤ L) :
    |mpSeriesRootFunctional p (S.subst (mpCoreTreeSeries M))| ≤ 
      (2*B)*mpSeriesTruncatedNorm (Real.sqrt ν)⁻¹ L S := by
  let s:=Real.sqrt ν
  have hs : 0 < s:=Real.sqrt_pos.mpr hν
  rw [mpSeriesRootFunctional_subst_core M p S L hL]
  calc
    _ ≤ ∑j∈Finset.range (L+1),|PowerSeries.coeff j S*mpCorePowerRootFunctional M p j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑j∈Finset.range (L+1),(2*B)*(|PowerSeries.coeff j S| *(s⁻¹)^j) := by
      apply Finset.sum_le_sum
      intro j _
      have hj:=mpCorePowerRootFunctional_derivative_square_abs_le hν hν1 hM hB p hp j
      have he : PowerSeries.coeff j S*mpCorePowerRootFunctional M p j=
          (PowerSeries.coeff j S*(s⁻¹)^j)*(s^j*mpCorePowerRootFunctional M p j) := by
        have hc : (s⁻¹)^j*s^j=1 := by
          rw [←mul_pow,inv_mul_cancel₀ hs.ne',one_pow]
        calc
          _ = PowerSeries.coeff j S*(((s⁻¹)^j*s^j)*mpCorePowerRootFunctional M p j) := by
            rw [hc,one_mul]
          _ = _ := by ring
      rw [he,abs_mul]
      have hw : |PowerSeries.coeff j S*(s⁻¹)^j|=|PowerSeries.coeff j S| *(s⁻¹)^j := by
        rw [abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hs.le) _)]
      rw [hw]
      exact (mul_le_mul_of_nonneg_left hj (by positivity)).trans_eq (mul_comm _ _)
    _=(2*B)*mpSeriesTruncatedNorm s⁻¹ L S := by
      unfold mpSeriesTruncatedNorm
      rw [Finset.mul_sum]

/-- The exact mixed ordinary core, with no strip resolvent or cutoff
factor: q=c+b. Its dirty factors cost (1-sqrt(nu))^(-b). -/
theorem mpSeriesRootFunctional_mixed_derivative_square_abs_le
    {ν B : ℝ} {M : ℕ→ℝ} (hν : 0<ν) (hν1 : ν < 1)
    (hM : IsMPMomentRecurrence ν M) (hB : 0 ≤ B) (p : ℝ[X])
    (hp : mpMomentFunctional ν (p.derivative^2) ≤ B^2) (c b : ℕ) :
    |mpSeriesRootFunctional p (PowerSeries.X^(c+b)*(mpRecurrenceTailSeries M)^c*
        (mpRecurrenceSeries M)^b)| ≤ 
      (2*B)*(Real.sqrt ν)⁻¹^(c+b)*((1-Real.sqrt ν)⁻¹)^b := by
  let s:=Real.sqrt ν
  have hs : 0 < s:=Real.sqrt_pos.mpr hν
  have hs1 : s < 1:=by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hν.le hν1
  have hs2 : s^2=ν:=Real.sq_sqrt hν.le
  have hprod : ν*s⁻¹=s:=by rw [←hs2,pow_two,mul_assoc,mul_inv_cancel₀ hs.ne',mul_one]
  have hprod2 : ν*(s⁻¹)^2=1:=by rw [←hs2,←mul_pow,mul_inv_cancel₀ hs.ne',one_pow]
  have hsub:=mpWholeStripResolventSeries_eq_subst hM c b 0 0
  simp only [mpWholeStripResolventSeries,pow_zero,mul_one] at hsub
  rw [hsub]
  have hbound:=mpSeriesRootFunctional_subst_core_derivative_square_abs_le
    hν hν1.le hM hB p hp (mpStripResolventCoreSeries ν (c+b) b 0 0)
      p.natDegree le_rfl
  have hnorm:=mpStripResolventCoreSeries_truncatedNorm_le ν s⁻¹ hν.le
    (inv_nonneg.mpr hs.le) (by rw [hprod];exact hs1) (by rw [hprod2])
      (c+b) b 0 0 p.natDegree
  simp only [pow_zero,mul_one,hprod] at hnorm
  exact hbound.trans (by
    calc
      (2*B)*mpSeriesTruncatedNorm s⁻¹ p.natDegree (mpStripResolventCoreSeries ν (c+b) b 0 0)
           ≤ (2*B)*(s⁻¹^(c+b)*((1-s)⁻¹)^b) :=
            mul_le_mul_of_nonneg_left hnorm (by positivity)
      _=_:=by ring)

private theorem mixedCore_rootFunctional_C_mul (p : ℝ[X]) (S : PowerSeries ℝ) (a : ℝ) :
    mpSeriesRootFunctional p (PowerSeries.C a*S)=a*mpSeriesRootFunctional p S := by
  unfold mpSeriesRootFunctional
  simp only [PowerSeries.coeff_C_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Literal rescaling of the cyclic functional, including the original
k rooting multiplier. -/
theorem mpSeriesRootFunctional_rescaled_mixed (p : ℝ[X]) (M : ℕ→ℝ)
    {a : ℝ} (ha : a≠0) (c b : ℕ) :
    a^(c+b)*mpSeriesRootFunctional p
      (PowerSeries.X^(c+b)*(PowerSeries.rescale a (mpRecurrenceTailSeries M))^c*
        (PowerSeries.rescale a (mpRecurrenceSeries M))^b)=
      mpSeriesRootFunctional (p.comp (C a*X))
        (PowerSeries.X^(c+b)*(mpRecurrenceTailSeries M)^c*(mpRecurrenceSeries M)^b) := by
  have he : PowerSeries.rescale a
      (PowerSeries.X^(c+b)*(mpRecurrenceTailSeries M)^c*(mpRecurrenceSeries M)^b)=
      PowerSeries.C (a^(c+b))*
        (PowerSeries.X^(c+b)*(PowerSeries.rescale a (mpRecurrenceTailSeries M))^c*
          (PowerSeries.rescale a (mpRecurrenceSeries M))^b) := by
    simp only [map_mul,map_pow,PowerSeries.rescale_X,mul_pow]
    rw [←map_pow]
    ring
  rw [←mixedCore_rootFunctional_C_mul,←he,mpSeriesRootFunctional_rescale ha p _]

/-- The actual original-aspect inverse supplies the derivative square
bound after genuine finite-feature rescaling; it is not replaced by the
rescaled inverse polynomial. -/
theorem mpInversePolynomial_scaled_derivative_square_le
    {a γ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hdef : 1-a ≤ 1/2000)
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) (hν1 : γ/a ≤ 1) (N : ℕ) :
    mpMomentFunctional (γ/a) (((mpInversePolynomial γ N).comp (C a*X)).derivative^2) ≤ 65536^2 := by
  have hb:=mpMomentFunctional_rescaled_square_le ha ha1 hdef hγ hν1
    (by norm_num : (0 : ℝ) ≤ 65536) (mpInversePolynomial γ N).derivative
    (fun x hx=>mpInversePolynomial_uniform_derivative_eval_bound hγ hγ1 hx N)
  have he : (((mpInversePolynomial γ N).comp (C a*X)).derivative)^2=
      C (a^2)*(((mpInversePolynomial γ N).derivative.comp (C a*X))^2) := by
    rw [Polynomial.derivative_comp,Polynomial.derivative_C_mul_X]
    simp only [map_pow]
    ring
  rw [he,mpMomentFunctional_C_mul]
  calc
    _ ≤ a^2*65536^2:=mul_le_mul_of_nonneg_left hb (sq_nonneg a)
    _ ≤ 1*65536^2:=mul_le_mul_of_nonneg_right (pow_le_one₀ ha.le ha1) (by positivity)
    _=65536^2:=one_mul _

end EllipsoidFitting.Graph.MPInverse

namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse FiniteNoncrossing

/-- A uniform cutoff-free bound on a FIXED actual mixed core. The
explicit c+b=q condition is a length identity, not a defect estimate. -/
theorem gramActualMixedCore_inverse_root_abs_le
    {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (N q c b : ℕ) (_hq : 1 ≤ q) (hcb : c+b=q) (hbq : b ≤ q) :
    |mpSeriesRootFunctional (mpInversePolynomial γ N)
      (PowerSeries.X^q*(gramIndependentGapWeightSeries d m)^c*
        (gramLocalTreeWeightSeries d m)^b)| ≤ 131072*24^q := by
  let a:=gramFiniteFeatureScale d
  let ν:=γ/a
  let s:=Real.sqrt ν
  have hd1 : 1 < d:=by omega
  have he:=gramFiniteFeatureScale_eq_one_sub_inv hd1
  rcases finite_mp_scale_parameters hd hγ hγ1 with ⟨ha,ha1,hdef,hν0,hν1⟩
  rw [←he] at ha ha1 hdef hν0 hν1
  have ha0 : 0 < a:=ha
  have haOne : a ≤ 1:=ha1
  have haHalf : (1/2 : ℝ) ≤ a:=by change (1/2 : ℝ) ≤ gramFiniteFeatureScale d;linarith [hdef]
  have hν : 0<ν:=div_pos (by linarith) ha0
  have hνsmall : ν ≤ 49/64 := by
    apply (div_le_iff₀ ha0).mpr
    change γ ≤ (49/64 : ℝ)*gramFiniteFeatureScale d
    linarith [hγ1,hdef]
  have hs : 0 < s:=Real.sqrt_pos.mpr hν
  have hs7 : s ≤ 7/8:=by apply Real.sqrt_le_iff.mpr;constructor <;> nlinarith [hνsmall]
  have hs2 : s^2=ν:=Real.sq_sqrt hν.le
  have hphys : (a*s)^2=a*γ := by
    rw [mul_pow,hs2]
    dsimp only [ν]
    field_simp [ha0.ne']
  have has : (1/3 : ℝ) ≤ a*s := by
    have hz : 0 ≤ a*s:=mul_nonneg ha0.le hs.le
    have hw : (1/8 : ℝ) ≤ a*γ :=
      (by norm_num : (1/8 : ℝ)=(1/2)*(1/4)).trans_le
        (mul_le_mul haHalf hγ (by norm_num) ha0.le)
    nlinarith [hphys,hw]
  have hinv : (a*s)⁻¹ ≤ 3 := by
    have hh:=one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1/3) has
    norm_num at hh
    simpa only [one_div,mul_inv_rev] using hh
  have hdirty : (1-s)⁻¹ ≤ 8 := by
    have hh:=one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1/8)
      (show (1/8 : ℝ) ≤ 1-s by linarith [hs7])
    norm_num at hh
    simpa only [one_div] using hh
  have hder:=mpInversePolynomial_scaled_derivative_square_le ha0 haOne hdef hγ hγ1
    (hνsmall.trans (by norm_num)) N
  have hbound:=mpSeriesRootFunctional_mixed_derivative_square_abs_le hν
    (hνsmall.trans_lt (by norm_num)) (ncMPMoment_isMPRecurrence ν)
    (by norm_num : (0 : ℝ) ≤ 65536)
    ((mpInversePolynomial γ N).comp (C a*X)) hder c b
  have hcalν : gramFiniteFeatureAspect d m=ν := by
    dsimp only [gramFiniteFeatureAspect,ν,a]
    rw [hcal]
  have hT : gramLocalTreeWeightSeries d m=PowerSeries.rescale a (mpRecurrenceSeries (ncMPMoment ν)) := by
    simpa only [hcalν] using gramLocalTreeWeightSeries_eq_rescale hd1 hm
  have hG : gramIndependentGapWeightSeries d m=PowerSeries.rescale a (mpRecurrenceTailSeries (ncMPMoment ν)) := by
    simpa only [hcalν] using gramIndependentGapWeightSeries_eq_finite_MP_tail hd1 hm
  have hscale:=mpSeriesRootFunctional_rescaled_mixed (mpInversePolynomial γ N)
    (ncMPMoment ν) ha0.ne' c b
  rw [←hT,←hG] at hscale
  rw [hcb] at hscale hbound
  let F:=mpSeriesRootFunctional (mpInversePolynomial γ N)
    (PowerSeries.X^q*(gramIndependentGapWeightSeries d m)^c*(gramLocalTreeWeightSeries d m)^b)
  have hscaled : a^q*|F| ≤ 131072*(s⁻¹)^q*((1-s)⁻¹)^b := by
    rw [←hscale] at hbound
    simpa only [F,s,abs_mul,abs_of_pos (pow_pos ha0 q),
      show (2 : ℝ)*65536=131072 by norm_num] using hbound
  have hfixed : |F| ≤ 131072*((a*s)⁻¹)^q*((1-s)⁻¹)^b := by
    apply (mul_le_mul_iff_right₀ (pow_pos ha0 q)).mp
    calc
      _ ≤ 131072*(s⁻¹)^q*((1-s)⁻¹)^b:=hscaled
      _=_:=by
        have hc : a^q*((a*s)⁻¹)^q=(s⁻¹)^q := by
          rw [←mul_pow,mul_inv,←mul_assoc,mul_inv_cancel₀ ha0.ne',one_mul]
        rw [←hc]
        ring
  calc
    _ ≤ 131072*((a*s)⁻¹)^q*((1-s)⁻¹)^b:=hfixed
    _ ≤ 131072*3^q*8^b:=by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (inv_nonneg.mpr (mul_nonneg ha0.le hs.le)) hinv q) (by norm_num)
      · exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [hs7])) hdirty b
      · exact pow_nonneg (inv_nonneg.mpr (by linarith [hs7] : 0 ≤ 1-s)) b
      · positivity
    _ ≤ 131072*3^q*8^q:=by
      apply mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) hbq) (by positivity)
    _=131072*24^q:=by rw [mul_assoc,←mul_pow];norm_num

end EllipsoidFitting.Graph.CompressedLiftGram
