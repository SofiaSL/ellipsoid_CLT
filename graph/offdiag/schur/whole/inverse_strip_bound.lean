import graph.offdiag.schur.inverse.mixed_geometric_envelope
import graph.offdiag.gram.actual.local_strip_detector

/-! INERT74. The COMPLETE signed clean/dirty resolvent is first changed
to the true core variable. The subcritical norm then has no detector-cutoff
factor. This is an analytic scalar statement, not a native family count. -/
open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

/-- Exact sparse even-geometric coefficient norm; all even positions and
only those positions are reindexed by j=2*k. -/
theorem mpEvenGeometricSeries_truncatedNorm_eq_geometric
    (ν h : ℝ) (hν : 0 ≤ ν) (_hh : 0 ≤ h) (L : ℕ) :
    mpSeriesTruncatedNorm h L (mpEvenGeometricSeries ν)=
      ∑k∈Finset.range (L/2+1),(ν*h^2)^k := by
  have hcoeff (j : ℕ) :
      |PowerSeries.coeff j (mpEvenGeometricSeries ν)| *h^j=
        if 2∣j then (ν*h^2)^(j/2) else 0 := by
    rw [mpEvenGeometricSeries,PowerSeries.coeff_subst_X_pow (by norm_num : 2≠0)]
    split_ifs with hj
    · simp only [mpGeometricSeries,PowerSeries.coeff_mk,Algebra.algebraMap_self_apply,
        abs_of_nonneg (pow_nonneg hν _)]
      rw [mul_pow,←pow_mul,Nat.mul_div_cancel' hj]
    · simp
  unfold mpSeriesTruncatedNorm
  simp_rw [hcoeff]
  rw [←Finset.sum_filter]
  apply Finset.sum_bij (fun j _=>j/2)
  · intro j hj
    have hL:=Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact Finset.mem_range.mpr (by omega)
  · intro i hi j hj hij
    have hdi:2∣i:=(Finset.mem_filter.mp hi).2
    have hdj:2∣j:=(Finset.mem_filter.mp hj).2
    have hei:=Nat.mul_div_cancel' hdi
    have hej:=Nat.mul_div_cancel' hdj
    omega
  · intro k hk
    have hL:=Finset.mem_range.mp hk
    refine ⟨2*k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),⟨k,rfl⟩⟩,?_⟩
    omega
  · intro j _
    rfl

/-- Subcriticality yields the genuine geometric mass, independently of
L. It replaces the old critical (L+1) estimate only when nu*h^2 < 1. -/
theorem mpEvenGeometricSeries_truncatedNorm_subcritical_le
    (ν h : ℝ) (hν : 0 ≤ ν) (hh : 0 ≤ h) (hsub : ν*h^2 < 1) (L : ℕ) :
    mpSeriesTruncatedNorm h L (mpEvenGeometricSeries ν) ≤ (1-ν*h^2)⁻¹ := by
  rw [mpEvenGeometricSeries_truncatedNorm_eq_geometric ν h hν hh L]
  exact MPForcedRecurrence.finite_geometric_mass_le
    (mul_nonneg hν (sq_nonneg h)) hsub (Finset.range (L/2+1))

/-- All four actual core factors remain together before taking their
coefficient norm. The entire clean pole is subcritical. -/
theorem mpStripResolventCoreSeries_truncatedNorm_subcritical_le
    (ν h : ℝ) (hν : 0 ≤ ν) (hh : 0 ≤ h)
    (hνh : ν*h < 1) (hνh2 : ν*h^2 < 1) (ell b s t L : ℕ) :
    mpSeriesTruncatedNorm h L (mpStripResolventCoreSeries ν ell b s t) ≤ 
      h^ell*(1+ν*h)^t*((1-ν*h)⁻¹)^b*((1-ν*h^2)⁻¹)^s := by
  have hpos : mpSeriesTruncatedNorm h L (1+PowerSeries.C ν*PowerSeries.X) ≤ 1+ν*h := by
    calc
      _ ≤ mpSeriesTruncatedNorm h L 1+mpSeriesTruncatedNorm h L (PowerSeries.C ν*PowerSeries.X) :=
        mpSeriesTruncatedNorm_add h hh L _ _
      _ ≤ 1+ν*h := by
        rw [mpSeriesTruncatedNorm_one]
        have he:=mpSeriesTruncatedNorm_C_mul_X_pow h L 1 ν
        simp only [pow_one,abs_of_nonneg hν] at he
        rw [he]
        split_ifs <;> nlinarith
  have hneg : mpSeriesTruncatedNorm h L (mpGeometricSeries (-ν)) ≤ (1-ν*h)⁻¹ := by
    simpa only [abs_neg,abs_of_nonneg hν] using
      mpGeometricSeries_truncatedNorm_le (-ν) h hh
        (by simpa only [abs_neg,abs_of_nonneg hν] using hνh) L
  unfold mpStripResolventCoreSeries
  calc
    _ ≤ ((mpSeriesTruncatedNorm h L (PowerSeries.X^ell)*
        mpSeriesTruncatedNorm h L ((1+PowerSeries.C ν*PowerSeries.X)^t))*
        mpSeriesTruncatedNorm h L ((mpGeometricSeries (-ν))^b))*
        mpSeriesTruncatedNorm h L ((mpEvenGeometricSeries ν)^s) := by
      exact (mpSeriesTruncatedNorm_mul h hh L _ _).trans
        (mul_le_mul_of_nonneg_right ((mpSeriesTruncatedNorm_mul h hh L _ _).trans
          (mul_le_mul_of_nonneg_right (mpSeriesTruncatedNorm_mul h hh L _ _)
            (mpSeriesTruncatedNorm_nonneg h hh L _))) (mpSeriesTruncatedNorm_nonneg h hh L _))
    _ ≤ _ := by
      have h1:=mpSeriesTruncatedNorm_X_pow_le h hh L ell
      have h2:=(mpSeriesTruncatedNorm_pow h hh L _ t).trans
        (pow_le_pow_left₀ (mpSeriesTruncatedNorm_nonneg h hh L _) hpos t)
      have h3:=(mpSeriesTruncatedNorm_pow h hh L _ b).trans
        (pow_le_pow_left₀ (mpSeriesTruncatedNorm_nonneg h hh L _) hneg b)
      have h4:=(mpSeriesTruncatedNorm_pow h hh L _ s).trans
        (pow_le_pow_left₀ (mpSeriesTruncatedNorm_nonneg h hh L _)
          (mpEvenGeometricSeries_truncatedNorm_subcritical_le ν h hν hh hνh2 L) s)
      have h12:=mul_le_mul h1 h2 (mpSeriesTruncatedNorm_nonneg h hh L _) (pow_nonneg hh ell)
      have h123:=mul_le_mul h12 h3 (mpSeriesTruncatedNorm_nonneg h hh L _) (by positivity)
      exact mul_le_mul h123 h4 (mpSeriesTruncatedNorm_nonneg h hh L _) (by positivity)

/-- A geometric bound on the COMPLETE pure core coefficient functional
is applied only after the literal arbitrary-series signed substitution. -/
private theorem wholeInverse_subst_geometric_abs_le
    {ν C τ : ℝ} {M : ℕ→ℝ} (hν : 0<ν) (_hC : 0 ≤ C) (_hτ : 0 ≤ τ)
    (p : ℝ[X]) (S : PowerSeries ℝ)
    (hmode : ∀j,|(Real.sqrt ν)^j*mpCorePowerRootFunctional M p j| ≤ C*τ^j) :
    |mpSeriesRootFunctional p (S.subst (mpCoreTreeSeries M))| ≤ 
      C*mpSeriesTruncatedNorm (τ*(Real.sqrt ν)⁻¹) p.natDegree S := by
  let u:=Real.sqrt ν
  have hu : 0 < u:=Real.sqrt_pos.mpr hν
  rw [mpSeriesRootFunctional_subst_core M p S p.natDegree le_rfl]
  calc
    _ ≤ ∑j∈Finset.range (p.natDegree+1),|PowerSeries.coeff j S*mpCorePowerRootFunctional M p j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑j∈Finset.range (p.natDegree+1),C*(|PowerSeries.coeff j S| *(τ*u⁻¹)^j) := by
      apply Finset.sum_le_sum
      intro j _
      have he : PowerSeries.coeff j S*mpCorePowerRootFunctional M p j=
          (PowerSeries.coeff j S*(u⁻¹)^j)*(u^j*mpCorePowerRootFunctional M p j) := by
        have hc : (u⁻¹)^j*u^j=1 := by
          rw [←mul_pow,inv_mul_cancel₀ hu.ne',one_pow]
        calc
          _ = PowerSeries.coeff j S*(((u⁻¹)^j*u^j)*mpCorePowerRootFunctional M p j) := by
            rw [hc,one_mul]
          _ = _ := by ring
      rw [he,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hu.le) _)]
      calc
        _ ≤ (|PowerSeries.coeff j S| *(u⁻¹)^j)*(C*τ^j):=
          mul_le_mul_of_nonneg_left (hmode j) (by positivity)
        _=_:=by rw [mul_pow];ring
    _=C*mpSeriesTruncatedNorm (τ*u⁻¹) p.natDegree S := by
      unfold mpSeriesTruncatedNorm
      rw [Finset.mul_sum]

end EllipsoidFitting.Graph.MPInverse

namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse FiniteNoncrossing

private theorem wholeInverse_scaled_core_modes
    {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) (N : ℕ) :
    let a:=gramFiniteFeatureScale d
    let ν:=γ/a
    ∀j,|(Real.sqrt ν)^j*mpCorePowerRootFunctional (ncMPMoment ν)
      ((mpInversePolynomial γ N).comp (C a*X)) j| ≤ (4*(31 : ℝ)^4)*(31/32 : ℝ)^j := by
  dsimp only
  let a:=gramFiniteFeatureScale d
  let ν:=γ/a
  let u:=Real.sqrt ν
  rcases finite_mp_scale_parameters hd hγ hγ1 with ⟨ha,_,_,_,_⟩
  rw [←gramFiniteFeatureScale_eq_one_sub_inv (by omega : 1 < d)] at ha
  have hν : 0<ν:=div_pos (by linarith) ha
  have hu : 0 < u:=Real.sqrt_pos.mpr hν
  have hνcal : gramFiniteFeatureAspect d m=ν:=by
    dsimp only [gramFiniteFeatureAspect,ν,a]
    rw [hcal]
  have hG : gramIndependentGapWeightSeries d m=
      PowerSeries.rescale a (mpRecurrenceTailSeries (ncMPMoment ν)) := by
    simpa only [hνcal] using gramIndependentGapWeightSeries_eq_finite_MP_tail (d:=d) (m:=m) (by omega : 1 < d) hm
  have hW : 0 ≤ a*γ:=mul_nonneg ha.le (by linarith)
  have hu2 : u^2=ν:=Real.sq_sqrt hν.le
  have hphys : (a*u)^2=a*γ := by rw [mul_pow,hu2];dsimp only [ν];field_simp [ha.ne']
  have hroot : Real.sqrt (a*γ)=a*u := by
    have hz:=Real.sqrt_nonneg (a*γ)
    have hh:=Real.sq_sqrt hW
    have hp : 0 ≤ a*u:=mul_nonneg ha.le hu.le
    nlinarith
  intro j
  have hscale:=mpSeriesRootFunctional_rescaled_mixed (mpInversePolynomial γ N)
    (ncMPMoment ν) ha.ne' j 0
  simp only [Nat.add_zero,pow_zero,mul_one] at hscale
  rw [←hG] at hscale
  have hk : mpCorePowerRootFunctional (ncMPMoment ν)
      ((mpInversePolynomial γ N).comp (C a*X)) j=
      a^j*mpSeriesRootFunctional (mpInversePolynomial γ N)
        (PowerSeries.X^j*(gramIndependentGapWeightSeries d m)^j) := by
    change mpSeriesRootFunctional ((mpInversePolynomial γ N).comp (C a*X))
      ((mpCoreTreeSeries (ncMPMoment ν))^j)=_
    rw [mpCoreTreeSeries,mul_pow]
    exact hscale.symm
  rw [hk]
  have hmult (F : ℝ) : u^j*(a^j*F)=(Real.sqrt (a*γ))^j*F := by rw [hroot,mul_pow];ring
  rw [hmult]
  have hh:=gramActualMixedCore_inverse_geometric_abs_le hd hm hcal hγ hγ1 N j j 0 (by omega)
  simpa only [pow_zero,mul_one] using hh

/-- Whole actual signed dirty AND clean resolvent, with its genuine
finite-scale normalization. There is no cutoff or variable-length loss.
The positive fixed-core condition is explicit and separate from barecycles. -/
theorem gramActualLocalStrip_inverse_geometric_abs_le
    {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (N c b s t : ℕ) (_hell : 1 ≤ c+b) :
    |(Real.sqrt (gramFiniteFeatureScale d*γ))^(c+b)*
      mpSeriesRootFunctional (mpInversePolynomial γ N)
        (gramActualLocalStripWeightSeries d m γ c b s t)| ≤ 
      (4*(31 : ℝ)^4)*(31/32 : ℝ)^(c+b)*8^b*17^s*2^t := by
  let a:=gramFiniteFeatureScale d
  let ν:=γ/a
  let u:=Real.sqrt ν
  let τ : ℝ:=31/32
  let r:=τ*u⁻¹
  let C0 : ℝ:=4*31^4
  let P:=(mpInversePolynomial γ N).comp (C a*X)
  let F:=mpSeriesRootFunctional (mpInversePolynomial γ N)
    (gramActualLocalStripWeightSeries d m γ c b s t)
  rcases finite_mp_scale_parameters hd hγ hγ1 with ⟨ha,ha1,hdef,_,_⟩
  rw [←gramFiniteFeatureScale_eq_one_sub_inv (by omega : 1 < d)] at ha ha1 hdef
  have hν : 0<ν:=div_pos (by linarith) ha
  have hu : 0 < u:=Real.sqrt_pos.mpr hν
  have hu2 : u^2=ν:=Real.sq_sqrt hν.le
  have hνsmall : ν ≤ 49/64 := by
    apply (div_le_iff₀ ha).mpr
    change γ ≤ (49/64 : ℝ)*gramFiniteFeatureScale d
    linarith [hγ1,hdef]
  have hu7 : u ≤ 7/8:=by apply Real.sqrt_le_iff.mpr;constructor <;> nlinarith [hνsmall]
  have hr : 0 ≤ r:=by dsimp only [r,τ];positivity
  have hνr : ν*r=τ*u := by dsimp only [r];rw [←hu2,pow_two];field_simp [hu.ne']
  have hur : u*r=τ := by
    dsimp only [r]
    calc
      u*(τ*u⁻¹)=τ*(u*u⁻¹) := by ring
      _=τ := by rw [mul_inv_cancel₀ hu.ne',mul_one]
  have hνr2 : ν*r^2=τ^2 := by
    calc
      _=(u*r)^2 := by rw [mul_pow u r 2,hu2]
      _=τ^2 := by rw [hur]
  have hlin : ν*r ≤ 7/8 := by rw [hνr];dsimp only [τ];nlinarith [hu.le,hu7]
  have hsub : ν*r < 1:=by linarith
  have hsub2 : ν*r^2 < 1:=by rw [hνr2];norm_num [τ]
  have hboundary : 1+ν*r ≤ 2:=by linarith
  have hdirty : (1-ν*r)⁻¹ ≤ 8 := by
    have hh:=one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1/8)
      (show (1/8 : ℝ) ≤ 1-ν*r by linarith)
    norm_num at hh
    simpa only [one_div] using hh
  have hclean : (1-ν*r^2)⁻¹ ≤ 17:=by rw [hνr2];norm_num [τ]
  have hnorm:=mpStripResolventCoreSeries_truncatedNorm_subcritical_le ν r hν.le hr
    hsub hsub2 (c+b) b s t P.natDegree
  have hnorm' : mpSeriesTruncatedNorm r P.natDegree (mpStripResolventCoreSeries ν (c+b) b s t) ≤ 
      r^(c+b)*2^t*8^b*17^s := by
    apply hnorm.trans
    have h2:=pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1+ν*r) hboundary t
    have h3:=pow_le_pow_left₀ (inv_nonneg.mpr (by linarith : 0 ≤ 1-ν*r)) hdirty b
    have h4:=pow_le_pow_left₀ (inv_nonneg.mpr (by linarith : 0 ≤ 1-ν*r^2)) hclean s
    have h12:=mul_le_mul (le_rfl : r^(c+b) ≤ r^(c+b)) h2
      (pow_nonneg (by positivity : (0 : ℝ) ≤ 1+ν*r) _) (pow_nonneg hr _)
    have h123:=mul_le_mul h12 h3
      (pow_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ 1-ν*r)) _) (by positivity)
    exact mul_le_mul h123 h4
      (pow_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ 1-ν*r^2)) _) (by positivity)
  have hmode:=wholeInverse_scaled_core_modes hd hm hcal hγ hγ1 N
  have hfunc:=wholeInverse_subst_geometric_abs_le hν (by positivity : 0 ≤ C0)
    (by norm_num : (0 : ℝ) ≤ 31/32) P (mpStripResolventCoreSeries ν (c+b) b s t) hmode
  have hwhole : |mpSeriesRootFunctional P (mpWholeStripResolventSeries ν (ncMPMoment ν) c b s t)| ≤ 
      C0*r^(c+b)*2^t*8^b*17^s := by
    rw [mpWholeStripResolventSeries_eq_subst (ncMPMoment_isMPRecurrence ν)]
    exact hfunc.trans (by
      calc
        C0*mpSeriesTruncatedNorm r P.natDegree (mpStripResolventCoreSeries ν (c+b) b s t)
           ≤ C0*(r^(c+b)*2^t*8^b*17^s):=mul_le_mul_of_nonneg_left hnorm' (by positivity)
        _=_:=by ring)
  have hscale : a^(c+b)*F=mpSeriesRootFunctional P
      (mpWholeStripResolventSeries ν (ncMPMoment ν) c b s t) := by
    dsimp only [F]
    rw [gramActualLocalStripWeightSeries_eq_rescale (by omega) hm hcal,
      gramSeriesRootFunctional_C_mul,mpSeriesRootFunctional_rescale ha.ne' _ _]
    rw [←mul_assoc,←mul_pow,mul_inv_cancel₀ ha.ne',one_pow,one_mul]
  have hscaled : a^(c+b)*|F| ≤ C0*r^(c+b)*2^t*8^b*17^s := by
    rw [←hscale] at hwhole
    have ha0 : 0 < a := ha
    simpa only [abs_mul,abs_of_pos (pow_pos ha0 (c+b))] using hwhole
  have hphys : (a*u)^2=a*γ := by rw [mul_pow,hu2];dsimp only [ν];field_simp [ha.ne']
  have hW : 0 ≤ a*γ:=mul_nonneg ha.le (by linarith)
  have hroot : Real.sqrt (a*γ)=a*u := by
    have hz:=Real.sqrt_nonneg (a*γ)
    have hh:=Real.sq_sqrt hW
    have hp : 0 ≤ a*u:=mul_nonneg ha.le hu.le
    nlinarith
  change |(Real.sqrt (a*γ))^(c+b)*F| ≤ _
  rw [hroot,abs_mul,abs_of_nonneg (pow_nonneg (mul_nonneg ha.le hu.le) _)]
  calc
    _=u^(c+b)*(a^(c+b)*|F|):=by rw [mul_pow];ring
    _ ≤ u^(c+b)*(C0*r^(c+b)*2^t*8^b*17^s):=
      mul_le_mul_of_nonneg_left hscaled (pow_nonneg hu.le _)
    _=C0*(u*r)^(c+b)*8^b*17^s*2^t:=by rw [mul_pow];ring
    _=_:=by rw [hur]

/-- The fixed core pays only an exponential alphabet in its OWN
length. The bound is uniform in inverse degreeN and every strip length. -/
theorem gramActualLocalStrip_inverse_abs_le
    {d m : ℕ} (hd : 2000 ≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (N c b s t : ℕ) (hell : 1 ≤ c+b) :
    |mpSeriesRootFunctional (mpInversePolynomial γ N)
      (gramActualLocalStripWeightSeries d m γ c b s t)| ≤ 
      (4*(31 : ℝ)^4)*24^(c+b)*17^s*2^t := by
  let a:=gramFiniteFeatureScale d
  let ell:=c+b
  let v:=Real.sqrt (a*γ)
  let C0 : ℝ:=4*31^4
  let F:=mpSeriesRootFunctional (mpInversePolynomial γ N)
    (gramActualLocalStripWeightSeries d m γ c b s t)
  rcases finite_mp_scale_parameters hd hγ hγ1 with ⟨ha,_,hdef,_,_⟩
  rw [←gramFiniteFeatureScale_eq_one_sub_inv (by omega : 1 < d)] at ha hdef
  have haHalf : (1/2 : ℝ) ≤ a:=by change (1/2 : ℝ) ≤ gramFiniteFeatureScale d;linarith [hdef]
  have hW : (1/8 : ℝ) ≤ a*γ:=
    (by norm_num : (1/8 : ℝ)=(1/2)*(1/4)).trans_le
      (mul_le_mul haHalf hγ (by norm_num) ha.le)
  have hv : 0 < v:=Real.sqrt_pos.mpr (by linarith [hW])
  have hv3 : (1/3 : ℝ) ≤ v := by
    have hs:=Real.sq_sqrt (show 0 ≤ a*γ by linarith [hW])
    change (1/3 : ℝ) ≤ Real.sqrt (a*γ)
    nlinarith [Real.sqrt_nonneg (a*γ),hs,hW]
  have hi : v⁻¹ ≤ 3 := by
    have h:=one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1/3) hv3
    norm_num at h
    simpa only [one_div] using h
  have hbnd:=gramActualLocalStrip_inverse_geometric_abs_le hd hm hcal hγ hγ1 N c b s t hell
  have hweighted : v^ell*|F| ≤ C0*(31/32 : ℝ)^ell*8^b*17^s*2^t := by
    change |v^ell*F| ≤ C0*(31/32 : ℝ)^ell*8^b*17^s*2^t at hbnd
    simpa only [abs_mul,abs_of_pos (pow_pos hv ell)] using hbnd
  have hpre : |F| ≤ (v⁻¹)^ell*(C0*(31/32 : ℝ)^ell*8^b*17^s*2^t) := by
    have h:=mul_le_mul_of_nonneg_left hweighted (pow_nonneg (inv_nonneg.mpr hv.le) ell)
    have he : (v⁻¹)^ell*(v^ell*|F|)=|F| := by
      rw [←mul_assoc,←mul_pow,inv_mul_cancel₀ hv.ne',one_pow,one_mul]
    rw [he] at h
    exact h
  have hpow:=pow_le_pow_left₀ (inv_nonneg.mpr hv.le) hi ell
  have hτ : (31/32 : ℝ)^ell ≤ 1:=pow_le_one₀ (by norm_num) (by norm_num)
  have h8 : (8 : ℝ)^b ≤ 8^ell:=pow_le_pow_right₀ (by norm_num) (by dsimp only [ell];omega)
  have hfactor : (31/32 : ℝ)^ell*8^b ≤ 8^ell := by
    exact (mul_le_mul hτ h8 (by positivity) (by norm_num)).trans_eq (one_mul _)
  have hrest : C0*(31/32 : ℝ)^ell*8^b*17^s*2^t ≤ C0*8^ell*17^s*2^t := by
    have h:=mul_le_mul_of_nonneg_left hfactor (by positivity : 0 ≤ C0)
    have h':=mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 17^s*2^t)
    convert h' using 1 <;> ring
  calc
    _ ≤ (v⁻¹)^ell*(C0*(31/32 : ℝ)^ell*8^b*17^s*2^t):=hpre
    _ ≤ 3^ell*(C0*8^ell*17^s*2^t):=
      mul_le_mul hpow hrest (by positivity) (by positivity)
    _=C0*24^ell*17^s*2^t:=by
      calc
        _=C0*(3^ell*8^ell)*17^s*2^t:=by ring
        _=_:=by rw [←mul_pow];norm_num

/-- Only the fully empty c=b=s=t=0 whole series is1 and contributes0.
A zero BASE with nonzero strip exponents is not asserted to be empty. -/
theorem gramActualLocalStrip_inverse_fully_empty (γ : ℝ) (N d m : ℕ) :
    mpSeriesRootFunctional (mpInversePolynomial γ N)
      (gramActualLocalStripWeightSeries d m γ 0 0 0 0)=0 := by
  simp only [gramActualLocalStripWeightSeries,Nat.add_zero,pow_zero,mul_one]
  unfold mpSeriesRootFunctional
  apply Finset.sum_eq_zero
  intro k _
  cases k <;> simp [PowerSeries.coeff_one]

end EllipsoidFitting.Graph.CompressedLiftGram
