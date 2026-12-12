import graph.mp.even_cyclic_detector_sum_bound
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Whole strip detector bound

This module collects the following parts, each in its own section:

- `resolvent_truncated_norm`: Polynomial truncated norms for whole resummed strip factors
- `whole_strip_detector_bound`: Whole signed clean and dirty strip resolvents
-/

/-! ## `resolvent_truncated_norm` -/

section

/-! # Polynomial truncated norms for whole resummed strip factors

The clean geometric series is evaluated at its variance radius only
through the detector degree. The dirty inverse is absolutely convergent
there. No individual unbounded strip length is estimated separately.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

private theorem sum_antidiagonal_range_le_rectangle (L : ℕ) (f : ℕ×ℕ → ℝ)
    (hf : ∀a,0 ≤ f a) :
    (∑ n∈Finset.range (L+1),∑ a∈Finset.HasAntidiagonal.antidiagonal n,f a) ≤
      ∑ a∈(Finset.range (L+1))×ˢ(Finset.range (L+1)),f a := by
  have hd : Set.PairwiseDisjoint (↑(Finset.range (L+1)) : Set ℕ)
      (fun n : ℕ => Finset.HasAntidiagonal.antidiagonal n) := by
    intro n hn m hm hne
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact hne ((Finset.HasAntidiagonal.mem_antidiagonal.mp ha).symm.trans (Finset.HasAntidiagonal.mem_antidiagonal.mp hb))
  rw [←Finset.sum_biUnion hd]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    obtain ⟨n,hn,ha⟩:=Finset.mem_biUnion.mp ha
    have hnL:=Finset.mem_range.mp hn
    have hsum:=Finset.HasAntidiagonal.mem_antidiagonal.mp ha
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
  · intro a _ _
    exact hf a

theorem mpSeriesTruncatedNorm_nonneg (h : ℝ) (hh : 0 ≤ h) (L : ℕ) (S : PowerSeries ℝ) :
    0 ≤ mpSeriesTruncatedNorm h L S :=
  Finset.sum_nonneg (fun _j _ => mul_nonneg (abs_nonneg _) (pow_nonneg hh _))

theorem mpSeriesTruncatedNorm_mul (h : ℝ) (hh : 0 ≤ h) (L : ℕ) (S R : PowerSeries ℝ) :
    mpSeriesTruncatedNorm h L (S*R) ≤
      mpSeriesTruncatedNorm h L S*mpSeriesTruncatedNorm h L R := by
  calc
    _ ≤ ∑ n∈Finset.range (L+1),∑ a∈Finset.HasAntidiagonal.antidiagonal n,
        (|PowerSeries.coeff a.1 S| *h^a.1)*(|PowerSeries.coeff a.2 R| *h^a.2) := by
      apply Finset.sum_le_sum
      intro n _
      rw [PowerSeries.coeff_mul]
      calc
        _ ≤ (∑ a∈Finset.HasAntidiagonal.antidiagonal n,|PowerSeries.coeff a.1 S*PowerSeries.coeff a.2 R|)*h^n :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hh _)
        _=_ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a ha
          rw [abs_mul,←Finset.HasAntidiagonal.mem_antidiagonal.mp ha,pow_add]
          ring
    _ ≤ ∑ a∈(Finset.range (L+1))×ˢ(Finset.range (L+1)),
        (|PowerSeries.coeff a.1 S| *h^a.1)*(|PowerSeries.coeff a.2 R| *h^a.2) :=
      sum_antidiagonal_range_le_rectangle L _ (fun a => by positivity)
    _=_ := by
      rw [Finset.sum_product]
      simp only [mpSeriesTruncatedNorm]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]

theorem mpSeriesTruncatedNorm_one (h : ℝ) (L : ℕ) :
    mpSeriesTruncatedNorm h L 1=1 := by
  unfold mpSeriesTruncatedNorm
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [PowerSeries.coeff_one,hj]
  · simp

theorem mpSeriesTruncatedNorm_pow (h : ℝ) (hh : 0 ≤ h) (L : ℕ) (S : PowerSeries ℝ) (n : ℕ) :
    mpSeriesTruncatedNorm h L (S^n) ≤ (mpSeriesTruncatedNorm h L S)^n := by
  induction n with
  | zero => simp only [pow_zero,mpSeriesTruncatedNorm_one,le_refl]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (mpSeriesTruncatedNorm_mul h hh L (S^n) S).trans
      (mul_le_mul_of_nonneg_right ih (mpSeriesTruncatedNorm_nonneg h hh L S))

theorem mpSeriesTruncatedNorm_add (h : ℝ) (hh : 0 ≤ h) (L : ℕ) (S R : PowerSeries ℝ) :
    mpSeriesTruncatedNorm h L (S+R) ≤ mpSeriesTruncatedNorm h L S+mpSeriesTruncatedNorm h L R := by
  unfold mpSeriesTruncatedNorm
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [map_add,←add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hh _)

theorem mpSeriesTruncatedNorm_C_mul_X_pow (h : ℝ) (L j : ℕ) (c : ℝ) :
    mpSeriesTruncatedNorm h L (PowerSeries.C c*PowerSeries.X^j)=
      if j ≤ L then |c| *h^j else 0 := by
  unfold mpSeriesTruncatedNorm
  by_cases hj : j ≤ L
  · rw [ite_eq_left hj,Finset.sum_eq_single j]
    · simp
    · intro x _ hx
      simp [PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow,hx]
    · simp [Finset.mem_range,show j < L+1 by omega]
  · rw [ite_eq_right hj]
    apply Finset.sum_eq_zero
    intro x hx
    have hne : x≠j := by have hh:=Finset.mem_range.mp hx;omega
    simp [PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow,hne]

theorem mpSeriesTruncatedNorm_X_pow_le (h : ℝ) (hh : 0 ≤ h) (L j : ℕ) :
    mpSeriesTruncatedNorm h L (PowerSeries.X^j) ≤ h^j := by
  have hh':=mpSeriesTruncatedNorm_C_mul_X_pow h L j 1
  simp only [map_one,one_mul,abs_one] at hh'
  rw [hh']
  split_ifs
  · exact le_rfl
  · positivity

noncomputable def mpGeometricSeries (c : ℝ) : PowerSeries ℝ :=PowerSeries.mk (fun n=>c^n)
noncomputable def mpEvenGeometricSeries (c : ℝ) : PowerSeries ℝ :=
  (mpGeometricSeries c).subst (PowerSeries.X^2)

theorem mpGeometricSeries_truncatedNorm_le (c h : ℝ) (hh : 0 ≤ h)
    (hc : |c| *h < 1) (L : ℕ) :
    mpSeriesTruncatedNorm h L (mpGeometricSeries c) ≤ (1-|c| *h)⁻¹ := by
  have he : mpSeriesTruncatedNorm h L (mpGeometricSeries c)=
      ∑ j∈Finset.range (L+1),(|c| *h)^j := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [mpGeometricSeries,PowerSeries.coeff_mk,abs_pow,mul_pow]
  rw [he]
  rw [←one_div]
  apply (le_div_iff₀ (sub_pos.mpr hc)).mpr
  rw [geom_sum_mul_neg]
  have hp:=pow_nonneg (mul_nonneg (abs_nonneg c) hh) (L+1)
  simpa only [one_div] using (show 1-(|c| *h)^(L+1) ≤ (1 : ℝ) by linarith)

theorem mpEvenGeometricSeries_truncatedNorm_le (c h : ℝ) (hc : 0 ≤ c) (_hh : 0 ≤ h)
    (hch : c*h^2 ≤ 1) (L : ℕ) :
    mpSeriesTruncatedNorm h L (mpEvenGeometricSeries c) ≤ (L+1 : ℕ) := by
  calc
    _ ≤ ∑ _j∈Finset.range (L+1),(1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [mpEvenGeometricSeries,PowerSeries.coeff_subst_X_pow (by norm_num : 2≠0)]
      split_ifs with hd
      · simp only [mpGeometricSeries,PowerSeries.coeff_mk,Algebra.algebraMap_self_apply,
          abs_of_nonneg (pow_nonneg hc _)]
        have he : c^(j/2)*h^j=(c*h^2)^(j/2) := by
          rw [mul_pow,←pow_mul,Nat.mul_div_cancel' hd]
        rw [he]
        exact pow_le_one₀ (mul_nonneg hc (sq_nonneg h)) hch
      · simp
    _=_ := by simp

/-- The coefficient series after complete clean and dirty path-length
resummation, expressed in the auxiliary core variable. -/
noncomputable def mpStripResolventCoreSeries (ν : ℝ) (q b s t : ℕ) : PowerSeries ℝ :=
  PowerSeries.X^q*(1+PowerSeries.C ν*PowerSeries.X)^t*
    (mpGeometricSeries (-ν))^b*(mpEvenGeometricSeries ν)^s

theorem mpStripResolventCoreSeries_truncatedNorm_le (ν h : ℝ)
    (hν : 0 ≤ ν) (hh : 0 ≤ h) (hνh : ν*h < 1) (hνh2 : ν*h^2 ≤ 1)
    (q b s t L : ℕ) :
    mpSeriesTruncatedNorm h L (mpStripResolventCoreSeries ν q b s t) ≤
      h^q*(1+ν*h)^t*((1-ν*h)⁻¹)^b*((L+1 : ℕ) : ℝ)^s := by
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
      mpGeometricSeries_truncatedNorm_le (-ν) h hh (by simpa [abs_of_nonneg hν] using hνh) L
  have hden : 0 ≤ (1-ν*h)⁻¹ := inv_nonneg.mpr (by linarith)
  unfold mpStripResolventCoreSeries
  calc
    _ ≤ ((mpSeriesTruncatedNorm h L (PowerSeries.X^q)*
        mpSeriesTruncatedNorm h L ((1+PowerSeries.C ν*PowerSeries.X)^t))*
        mpSeriesTruncatedNorm h L ((mpGeometricSeries (-ν))^b))*
        mpSeriesTruncatedNorm h L ((mpEvenGeometricSeries ν)^s) := by
      exact (mpSeriesTruncatedNorm_mul h hh L _ _).trans
        (mul_le_mul_of_nonneg_right ((mpSeriesTruncatedNorm_mul h hh L _ _).trans
          (mul_le_mul_of_nonneg_right (mpSeriesTruncatedNorm_mul h hh L _ _)
            (mpSeriesTruncatedNorm_nonneg h hh L _))) (mpSeriesTruncatedNorm_nonneg h hh L _))
    _ ≤ _ := by
      have h1:=mpSeriesTruncatedNorm_X_pow_le h hh L q
      have h2:=(mpSeriesTruncatedNorm_pow h hh L _ t).trans
        (pow_le_pow_left₀ (mpSeriesTruncatedNorm_nonneg h hh L _) hpos t)
      have h3:=(mpSeriesTruncatedNorm_pow h hh L _ b).trans
        (pow_le_pow_left₀ (mpSeriesTruncatedNorm_nonneg h hh L _) hneg b)
      have h4:=(mpSeriesTruncatedNorm_pow h hh L _ s).trans
        (pow_le_pow_left₀ (mpSeriesTruncatedNorm_nonneg h hh L _)
          (mpEvenGeometricSeries_truncatedNorm_le ν h hν hh hνh2 L) s)
      have h12:=mul_le_mul h1 h2 (mpSeriesTruncatedNorm_nonneg h hh L _) (pow_nonneg hh q)
      have h123:=mul_le_mul h12 h3 (mpSeriesTruncatedNorm_nonneg h hh L _) (by positivity)
      exact mul_le_mul h123 h4 (mpSeriesTruncatedNorm_nonneg h hh L _) (by positivity)

end EllipsoidFitting.Graph.MPInverse

end

/-! ## `whole_strip_detector_bound` -/

section

/-! # Whole signed clean and dirty strip resolvents

All variable strip lengths are resummed before the detector is bounded.
Only the fixed suppressed skeleton exponents enter the non-polynomial
constant. This is a scalar identity and bound, with no graph-family premise.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MPInverse

theorem mpGeometricSeries_mul_one_sub (c : ℝ) :
    mpGeometricSeries c*(1-PowerSeries.C c*PowerSeries.X)=1 := by
  have he:=congrArg (PowerSeries.rescale c) (PowerSeries.mk_one_mul_one_sub_eq_one ℝ)
  simpa [PowerSeries.rescale_mk,mpGeometricSeries,PowerSeries.rescale_X] using he

theorem mpGeometricSeries_subst_mul_one_sub (c : ℝ) (A : PowerSeries ℝ)
    (hA : PowerSeries.HasSubst A) :
    (mpGeometricSeries c).subst A*(1-PowerSeries.C c*A)=1 := by
  let E:=PowerSeries.substAlgHom (R := ℝ) (S := ℝ) hA
  have he:=congrArg E (mpGeometricSeries_mul_one_sub c)
  have hc : E (PowerSeries.C c)=PowerSeries.C c := E.commutes c
  rw [map_mul,map_sub,map_one,map_mul,hc,PowerSeries.substAlgHom_X] at he
  simpa only [E,PowerSeries.coe_substAlgHom] using he

theorem mpEvenGeometricSeries_mul_one_sub (c : ℝ) :
    mpEvenGeometricSeries c*(1-PowerSeries.C c*PowerSeries.X^2)=1 :=
  mpGeometricSeries_subst_mul_one_sub c _ (PowerSeries.HasSubst.X_pow (by norm_num : 2≠0))

private theorem series_right_inverse_eq_inv (A B : PowerSeries ℝ)
    (hA : PowerSeries.constantCoeff A≠0) (hAB : A*B=1) : B=A⁻¹ := by
  calc
    B=(A⁻¹*A)*B := by rw [PowerSeries.inv_mul_cancel A hA,one_mul]
    _=A⁻¹ := by rw [mul_assoc,hAB,mul_one]

theorem mpRecurrenceTailSeries_eq_root_mul_core {γ : ℝ} {M : ℕ → ℝ}
    (hM : IsMPMomentRecurrence γ M) :
    mpRecurrenceTailSeries M=mpRecurrenceSeries M*(1+PowerSeries.C γ*mpCoreTreeSeries M) := by
  rw [mpRecurrenceTailSeries_eq hM]
  simp only [mpRecurrenceSeries_shift hM.1,map_sub,map_one,mpCoreTreeSeries]
  ring

noncomputable def mpWholeStripResolventSeries (γ : ℝ) (M : ℕ → ℝ)
    (c b s t : ℕ) : PowerSeries ℝ :=
  PowerSeries.X^(c+b)*(mpRecurrenceTailSeries M)^c*(mpRecurrenceSeries M)^b*
    ((1-PowerSeries.C γ*PowerSeries.X^2*(mpRecurrenceTailSeries M)^2)⁻¹)^s*
    ((1-PowerSeries.C γ*PowerSeries.X*mpRecurrenceSeries M)⁻¹)^t

/-- Exact scalar change of variable after BOTH complete strip families
have been summed. In particular the dirty resolvent is 1+gamma*T. -/
theorem mpWholeStripResolventSeries_eq_subst {γ : ℝ} {M : ℕ → ℝ}
    (hM : IsMPMomentRecurrence γ M) (c b s t : ℕ) :
    mpWholeStripResolventSeries γ M c b s t=
      (mpStripResolventCoreSeries γ (c+b) b s t).subst (mpCoreTreeSeries M) := by
  let T:=mpCoreTreeSeries M
  have hT0 : PowerSeries.constantCoeff T=0 := by simp [T,mpCoreTreeSeries]
  let E:=PowerSeries.substAlgHom (R := ℝ) (S := ℝ) (PowerSeries.HasSubst.of_constantCoeff_zero' hT0)
  have hE (a : ℝ) : E (PowerSeries.C a)=PowerSeries.C a := E.commutes a
  have hTX : E PowerSeries.X=T := PowerSeries.substAlgHom_X _
  have hT : T=(PowerSeries.X*mpRecurrenceSeries M)*(1+PowerSeries.C γ*T) := by
    have hH : mpRecurrenceTailSeries M=mpRecurrenceSeries M*(1+PowerSeries.C γ*T) :=
      mpRecurrenceTailSeries_eq_root_mul_core hM
    calc
      T=PowerSeries.X*mpRecurrenceTailSeries M := rfl
      _=PowerSeries.X*(mpRecurrenceSeries M*(1+PowerSeries.C γ*T)) :=
        congrArg (fun A : PowerSeries ℝ => PowerSeries.X*A) hH
      _=_ := by ring
  let V:=(mpGeometricSeries (-γ)).subst T
  have hV : V*(1+PowerSeries.C γ*T)=1 := by
    have hv:=mpGeometricSeries_subst_mul_one_sub (-γ) T
      (PowerSeries.HasSubst.of_constantCoeff_zero' hT0)
    simpa only [map_neg,neg_mul,sub_neg_eq_add] using hv
  have hXM : PowerSeries.X*mpRecurrenceSeries M=T*V := by
    calc
      _=(PowerSeries.X*mpRecurrenceSeries M)*((1+PowerSeries.C γ*T)*V) := by
        rw [mul_comm _ V,hV,mul_one]
      _=((PowerSeries.X*mpRecurrenceSeries M)*(1+PowerSeries.C γ*T))*V := by ring
      _=_ := by rw [←hT]
  have hbase : PowerSeries.X^(c+b)*(mpRecurrenceTailSeries M)^c*(mpRecurrenceSeries M)^b=
      T^(c+b)*V^b := by
    have hc : PowerSeries.X^c*(mpRecurrenceTailSeries M)^c=T^c := by
      rw [←mul_pow]
      rfl
    have hb : PowerSeries.X^b*(mpRecurrenceSeries M)^b=(T*V)^b := by
      rw [←mul_pow,hXM]
    rw [pow_add]
    calc
      _=(PowerSeries.X^c*(mpRecurrenceTailSeries M)^c)*
          (PowerSeries.X^b*(mpRecurrenceSeries M)^b) := by ring
      _=T^c*(T*V)^b := by rw [hc,hb]
      _=T^(c+b)*V^b := by rw [pow_add,mul_pow];ring
  have hclean : (1-PowerSeries.C γ*PowerSeries.X^2*(mpRecurrenceTailSeries M)^2)⁻¹=
      E (mpEvenGeometricSeries γ) := by
    have he:=congrArg E (mpEvenGeometricSeries_mul_one_sub γ)
    rw [map_mul,map_sub,map_one,map_mul,map_pow,hE,hTX] at he
    have hden : 1-PowerSeries.C γ*PowerSeries.X^2*(mpRecurrenceTailSeries M)^2=
        1-PowerSeries.C γ*T^2 := by dsimp only [T,mpCoreTreeSeries];ring
    rw [hden]
    symm
    apply series_right_inverse_eq_inv
    · simp [hT0]
    · rw [mul_comm]
      exact he
  have hdirty : (1-PowerSeries.C γ*PowerSeries.X*mpRecurrenceSeries M)⁻¹=
      1+PowerSeries.C γ*T := by
    symm
    apply series_right_inverse_eq_inv
    · simp
    · calc
        _=1+PowerSeries.C γ*T-PowerSeries.C γ*
            ((PowerSeries.X*mpRecurrenceSeries M)*(1+PowerSeries.C γ*T)) := by ring
        _=1 := by rw [←hT];ring
  unfold mpWholeStripResolventSeries
  rw [hbase,hclean,hdirty]
  have hsubst : (mpStripResolventCoreSeries γ (c+b) b s t).subst (mpCoreTreeSeries M)=
      E (mpStripResolventCoreSeries γ (c+b) b s t) := by
    exact (congrFun (PowerSeries.coe_substAlgHom (R := ℝ) (S := ℝ)
      (PowerSeries.HasSubst.of_constantCoeff_zero' hT0))
        (mpStripResolventCoreSeries γ (c+b) b s t)).symm
  rw [hsubst]
  simp only [mpStripResolventCoreSeries,map_mul,map_pow,map_add,map_one,hE,hTX]
  have hEV : E (mpGeometricSeries (-γ))=V :=
    congrFun (PowerSeries.coe_substAlgHom (R := ℝ) (S := ℝ)
      (PowerSeries.HasSubst.of_constantCoeff_zero' hT0)) (mpGeometricSeries (-γ))
  rw [hEV]
  ring

/-- Full variable-length strip sums pay polynomial detector degree per
clean strip and a fixed boundary constant per dirty skeleton port. -/
theorem mpWholeStripResolventSeries_detector_abs_le {γ : ℝ} {M : ℕ → ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hM : IsMPMomentRecurrence γ M)
    (n c b s t L : ℕ) (hL : ((mpOrthogonal γ (n+1))^2).natDegree ≤ L) :
    |mpSeriesRootFunctional ((mpOrthogonal γ (n+1))^2)
        (mpWholeStripResolventSeries γ M c b s t)| ≤
      (8*((n+1 : ℕ) : ℝ)*((L+2*n+2 : ℕ) : ℝ)^4*γ^(n+1))*
        ((Real.sqrt γ)⁻¹^(c+b)*(1+Real.sqrt γ)^t*
          ((1-Real.sqrt γ)⁻¹)^b*((L+1 : ℕ) : ℝ)^s) := by
  let u:=Real.sqrt γ
  have hu : 0 < u := Real.sqrt_pos.2 hγ
  have hu1 : u < 1 := by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hγ.le hγ1
  have hsq : u^2=γ := Real.sq_sqrt hγ.le
  have hprod : γ*u⁻¹=u := by rw [←hsq,pow_two,mul_assoc,mul_inv_cancel₀ hu.ne',mul_one]
  have hprod2 : γ*(u⁻¹)^2=1 := by rw [←hsq,←mul_pow,mul_inv_cancel₀ hu.ne',one_pow]
  rw [mpWholeStripResolventSeries_eq_subst hM]
  have hbase:=mpSeriesRootFunctional_subst_core_detector_abs_le hγ hγ1.le hM n
    (mpStripResolventCoreSeries γ (c+b) b s t) L hL
  have hnorm:=mpStripResolventCoreSeries_truncatedNorm_le γ u⁻¹ hγ.le (inv_nonneg.mpr hu.le)
    (by rw [hprod];exact hu1) (by rw [hprod2]) (c+b) b s t L
  rw [hprod] at hnorm
  exact hbase.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))

end EllipsoidFitting.Graph.MPInverse

end
