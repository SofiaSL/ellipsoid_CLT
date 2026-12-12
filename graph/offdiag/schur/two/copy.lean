import graph.offdiag.schur.cross_clean_inverse
import graph.offdiag.gram.two.trace_one_held_root_kernel
import graph.finite.mp.logarithmic_ratio

/-!
# Copy

This module collects the following parts, each in its own section:

- `copy_clean_endpoint_box`
- `copy_physical_base_funding`
-/

/-! ## `copy_clean_endpoint_box` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

theorem gramActualLocalStripWeightSeries_pure_eq
    (d m : ℕ) (γ : ℝ) (c : ℕ) :
    gramActualLocalStripWeightSeries d m γ c 0 0 0=
      (PowerSeries.X*gramIndependentGapWeightSeries d m)^c := by
  unfold gramActualLocalStripWeightSeries
  simp only [Nat.add_zero,pow_zero,mul_one]
  rw [mul_pow]

theorem oneHeld_original_functional_eq_pure_strip (d m : ℕ) (γ : ℝ)
    (p : Polynomial ℝ) (k : ℕ) :
    mpSeriesCoefficientFunctional p.derivative (TwoTraceLeading.OneHeldRoot.responseSeries d m k)=
      mpSeriesRootFunctional p (gramActualLocalStripWeightSeries d m γ (k+1) 0 0 0) := by
  rw [TwoTraceLeading.OneHeldRoot.polynomial_adjoint_original_root,
    gramActualLocalStripWeightSeries_pure_eq]

noncomputable def cleanEndpointLength {E : Type*} [Fintype E]
    (source target : E  →  Fin 2) (n : E  →  ℕ) (b : Fin 2) : ℕ :=
  ∑e,((if source e=b then 1 else 0)+(if target e=b then 1 else 0))*n e

noncomputable def cleanCrossUnits {E : Type*} [Fintype E]
    (source target : E  →  Fin 2) (n : E  →  ℕ) : ℕ :=
  ∑e,if source e=target e then 0 else n e

theorem cleanEndpointLength_total {E : Type*} [Fintype E]
    (source target : E  →  Fin 2) (n : E  →  ℕ) :
    cleanEndpointLength source target n 0+cleanEndpointLength source target n 1=
      2*(∑e,n e) := by
  unfold cleanEndpointLength
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  generalize hs : source e=s
  generalize ht : target e=t
  fin_cases s <;> fin_cases t <;> simp <;> omega

private theorem purePhysical_shift_bound {d m : ℕ}
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (N c n : ℕ) (hc : 1  ≤  c) :
    |gramPhysicalInverseStripResponse d m γ N (c+n) 0 0 0|  ≤ 
      ((4*(31 : ℝ)^4)*(31/32 : ℝ)^c)*(31/32 : ℝ)^n := by
  have hh:=gramActualLocalStrip_inverse_geometric_abs_le
    hd hm hcal hγ hγ1 N (c+n) 0 0 0 (by omega)
  change |gramPhysicalInverseStripResponse d m γ N (c+n) 0 0 0|  ≤  _ at hh
  apply hh.trans_eq
  simp only [Nat.add_zero,pow_zero,mul_one]
  rw [pow_add]
  ring

/-- Every actual strand costs seventeen; its two endpoints may lie on
one or on two copies. The reciprocal crossing weight stays inside the
signed original response until the actual polynomial evaluations. -/
theorem gramPhysicalInverseStripResponse_all_clean_box_abs_le
    {E : Type*} [Fintype E] (source target : E  →  Fin 2) {d m : ℕ}
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (N0 N1 c0 c1 : ℕ) (hc0 : 1  ≤  c0) (hc1 : 1  ≤  c1)
    {u : ℝ} (hu0 : 0  ≤  u) (hu1 : u  ≤  1) (M : ℕ) :
    |∑f : E  →  Fin (M+1),u^(4*cleanCrossUnits source target (fun e=>(f e).val))*
      gramPhysicalInverseStripResponse d m γ N0
        (c0+cleanEndpointLength source target (fun e=>(f e).val) 0) 0 0 0*
      gramPhysicalInverseStripResponse d m γ N1
        (c1+cleanEndpointLength source target (fun e=>(f e).val) 1) 0 0 0|  ≤ 
    17^Fintype.card E*((4*(31 : ℝ)^4)*(31/32 : ℝ)^c0)*
      ((4*(31 : ℝ)^4)*(31/32 : ℝ)^c1) := by
  let τ : ℝ:=31/32
  let A0:=(4*(31 : ℝ)^4)*τ^c0
  let A1:=(4*(31 : ℝ)^4)*τ^c1
  let total (f : E  →  Fin (M+1)):=∑e,(f e).val
  let shift (f : E  →  Fin (M+1)) (b : Fin 2):=
    cleanEndpointLength source target (fun e=>(f e).val) b
  let crosses (f : E  →  Fin (M+1)):=cleanCrossUnits source target (fun e=>(f e).val)
  have hA0 : 0  ≤  A0:=by dsimp only [A0,τ];positivity
  have hA1 : 0  ≤  A1:=by dsimp only [A1,τ];positivity
  have hterm (f : E  →  Fin (M+1)) :
      |u^(4*crosses f)*gramPhysicalInverseStripResponse d m γ N0 (c0+shift f 0) 0 0 0*
        gramPhysicalInverseStripResponse d m γ N1 (c1+shift f 1) 0 0 0|  ≤ 
      (A0*A1)*(τ^2)^(total f) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hu0 _)]
    have h0:=purePhysical_shift_bound hd hm hcal hγ hγ1 N0 c0 (shift f 0) hc0
    have h1:=purePhysical_shift_bound hd hm hcal hγ hγ1 N1 c1 (shift f 1) hc1
    have hp : u^(4*crosses f)  ≤  1:=pow_le_one₀ hu0 hu1
    calc
      _  ≤  (1*(A0*τ^(shift f 0)))*(A1*τ^(shift f 1)) := by
        exact mul_le_mul (mul_le_mul hp h0 (abs_nonneg _) (by norm_num)) h1
          (abs_nonneg _) (by positivity)
      _ = (A0*A1)*τ^(shift f 0+shift f 1) := by rw [pow_add];ring
      _ = (A0*A1)*τ^(2*total f) := by
        rw [show shift f 0+shift f 1=2*total f from cleanEndpointLength_total source target _]
      _ = _ := by rw [pow_mul]
  have hbox : (∑f : E  →  Fin (M+1),(τ^2)^(total f))  ≤  (17 : ℝ)^Fintype.card E := by
    apply (FiniteUniformAverage.independent_geometric_box_le (E:=E)
      τ (by norm_num [τ] : τ^2 < 1) M).trans
    apply pow_le_pow_left₀ (by norm_num [τ])
    norm_num [τ]
  calc
    _  ≤  ∑f : E  →  Fin (M+1),|u^(4*crosses f)*
        gramPhysicalInverseStripResponse d m γ N0 (c0+shift f 0) 0 0 0*
        gramPhysicalInverseStripResponse d m γ N1 (c1+shift f 1) 0 0 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _  ≤  ∑f : E  →  Fin (M+1),(A0*A1)*(τ^2)^(total f) := Finset.sum_le_sum (fun f _=>hterm f)
    _ = (A0*A1)*(∑f : E  →  Fin (M+1),(τ^2)^(total f)) := (Finset.mul_sum _ _ _).symm
    _  ≤  (A0*A1)*17^Fintype.card E := mul_le_mul_of_nonneg_left hbox (mul_nonneg hA0 hA1)
    _ = _ := by dsimp only [A0,A1,τ];ring

/-- The actual reciprocal anchor count is bounded only AFTER both original
polynomial evaluations, separately for each genuine stream profile. -/
theorem gramPhysicalInverseStripResponse_all_clean_reciprocal_box_abs_le
    {E : Type*} [Fintype E] (source target : E  →  Fin 2) {d m : ℕ}
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (N0 N1 c0 c1 : ℕ) (hc0 : 1  ≤  c0) (hc1 : 1  ≤  c1)
    (anchor : ℕ) (hAnchor : 1  ≤  anchor) (M : ℕ) :
    |∑f : E  →  Fin (M+1),((anchor+4*cleanCrossUnits source target (fun e=>(f e).val) : ℕ) : ℝ)⁻¹*
      gramPhysicalInverseStripResponse d m γ N0
        (c0+cleanEndpointLength source target (fun e=>(f e).val) 0) 0 0 0*
      gramPhysicalInverseStripResponse d m γ N1
        (c1+cleanEndpointLength source target (fun e=>(f e).val) 1) 0 0 0|  ≤ 
    17^Fintype.card E*((4*(31 : ℝ)^4)*(31/32 : ℝ)^c0)*
      ((4*(31 : ℝ)^4)*(31/32 : ℝ)^c1) := by
  let τ : ℝ:=31/32
  let A0:=(4*(31 : ℝ)^4)*τ^c0
  let A1:=(4*(31 : ℝ)^4)*τ^c1
  let total (f : E  →  Fin (M+1)):=∑e,(f e).val
  let shift (f : E  →  Fin (M+1)) (b : Fin 2):=
    cleanEndpointLength source target (fun e=>(f e).val) b
  let crosses (f : E  →  Fin (M+1)):=cleanCrossUnits source target (fun e=>(f e).val)
  have hA0 : 0  ≤  A0:=by dsimp only [A0,τ];positivity
  have hA1 : 0  ≤  A1:=by dsimp only [A1,τ];positivity
  have hterm (f : E  →  Fin (M+1)) :
      |((anchor+4*crosses f : ℕ) : ℝ)⁻¹*gramPhysicalInverseStripResponse d m γ N0 (c0+shift f 0) 0 0 0*
        gramPhysicalInverseStripResponse d m γ N1 (c1+shift f 1) 0 0 0|  ≤ 
      (A0*A1)*(τ^2)^(total f) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have h0:=purePhysical_shift_bound hd hm hcal hγ hγ1 N0 c0 (shift f 0) hc0
    have h1:=purePhysical_shift_bound hd hm hcal hγ hγ1 N1 c1 (shift f 1) hc1
    have hden : (1 : ℝ)  ≤  ((anchor+4*crosses f : ℕ) : ℝ) := by
      exact_mod_cast (show 1  ≤  anchor+4*crosses f by omega)
    have hdenpos : (0 : ℝ) < ((anchor+4*crosses f : ℕ) : ℝ):=by linarith
    have hp : ((anchor+4*crosses f : ℕ) : ℝ)⁻¹  ≤  1 := by
      rw [←one_div]
      apply (div_le_iff₀ hdenpos).mpr
      simpa only [one_mul] using hden
    calc
      _  ≤  (1*(A0*τ^(shift f 0)))*(A1*τ^(shift f 1)) := by
        exact mul_le_mul (mul_le_mul hp h0 (abs_nonneg _) (by norm_num)) h1
          (abs_nonneg _) (by positivity)
      _ = (A0*A1)*τ^(shift f 0+shift f 1) := by rw [pow_add];ring
      _ = (A0*A1)*τ^(2*total f) := by
        rw [show shift f 0+shift f 1=2*total f from cleanEndpointLength_total source target _]
      _ = _ := by rw [pow_mul]
  have hbox : (∑f : E  →  Fin (M+1),(τ^2)^(total f))  ≤  (17 : ℝ)^Fintype.card E := by
    apply (FiniteUniformAverage.independent_geometric_box_le (E:=E)
      τ (by norm_num [τ] : τ^2 < 1) M).trans
    apply pow_le_pow_left₀ (by norm_num [τ])
    norm_num [τ]
  calc
    _  ≤  ∑f : E  →  Fin (M+1),|((anchor+4*crosses f : ℕ) : ℝ)⁻¹*
        gramPhysicalInverseStripResponse d m γ N0 (c0+shift f 0) 0 0 0*
        gramPhysicalInverseStripResponse d m γ N1 (c1+shift f 1) 0 0 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _  ≤  ∑f : E  →  Fin (M+1),(A0*A1)*(τ^2)^(total f) := Finset.sum_le_sum (fun f _=>hterm f)
    _ = (A0*A1)*(∑f : E  →  Fin (M+1),(τ^2)^(total f)) := (Finset.mul_sum _ _ _).symm
    _  ≤  (A0*A1)*17^Fintype.card E := mul_le_mul_of_nonneg_left hbox (mul_nonneg hA0 hA1)
    _ = _ := by dsimp only [A0,A1,τ];ring

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `copy_physical_base_funding` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

theorem gramFiniteFeatureScale_mul_aspect_ge_eighth {d : ℕ}
    (hd : 2000  ≤  d) {γ : ℝ} (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) :
    (1/8 : ℝ)  ≤  gramFiniteFeatureScale d*γ := by
  have h:=finite_mp_scale_parameters hd hγ0 hγ1
  dsimp only at h
  have ha : (1/2 : ℝ)  ≤  1-(d : ℝ)⁻¹ := by linarith [h.2.2.1]
  rw [gramFiniteFeatureScale_eq_one_sub_inv (by omega : 1 < d)]
  have hh:=mul_le_mul ha hγ0 (by norm_num : (0 : ℝ)  ≤  1/4) h.1.le
  norm_num at hh
  exact hh

theorem gramPhysicalInverseBase_le_four {d : ℕ}
    (hd : 2000  ≤  d) {γ : ℝ} (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4) :
    (Real.sqrt (gramFiniteFeatureScale d*γ))⁻¹  ≤  4 := by
  have hW:=gramFiniteFeatureScale_mul_aspect_ge_eighth hd hγ0 hγ1
  have hW0 : 0  ≤  gramFiniteFeatureScale d*γ:=by linarith
  have hs0:=Real.sqrt_nonneg (gramFiniteFeatureScale d*γ)
  have hsq:=Real.sq_sqrt hW0
  have hs : (1/4 : ℝ)  ≤  Real.sqrt (gramFiniteFeatureScale d*γ) := by nlinarith
  have hsp : 0 < Real.sqrt (gramFiniteFeatureScale d*γ):=by linarith
  rw [←one_div]
  apply (div_le_iff₀ hsp).mpr
  linarith

/-- Exact terminal edge and run budgets pay only an exponential alphabet.
Both zero streams and zero free path lengths are included. -/
theorem gramPhysicalTerminal_normalization_le_alphabet {d : ℕ}
    (hd : 2000  ≤  d) {γ : ℝ} (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (δ base N : ℕ) (hbase : base  ≤  640*δ) (hN : N  ≤  640*δ) :
    (Real.sqrt (gramFiniteFeatureScale d*γ))⁻¹^base*(17 : ℝ)^N  ≤ 
      ((68 : ℝ)^640)^δ := by
  have hroot0 : 0  ≤  (Real.sqrt (gramFiniteFeatureScale d*γ))⁻¹:=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hroot:=gramPhysicalInverseBase_le_four hd hγ0 hγ1
  have hb : (Real.sqrt (gramFiniteFeatureScale d*γ))⁻¹^base  ≤  (4 : ℝ)^(640*δ) :=
    (pow_le_pow_left₀ hroot0 hroot base).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ)  ≤  4) hbase)
  have hn : (17 : ℝ)^N  ≤  17^(640*δ) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ)  ≤  17) hN
  apply (mul_le_mul hb hn (by positivity) (by positivity)).trans_eq
  rw [←mul_pow,show (4 : ℝ)*17=68 by norm_num,pow_mul]

/-- Exact physical rescaling AFTER the complete two original polynomial
functionals. Every clean unit contributes two endpoint powers in total. -/
theorem gramOriginalRoot_clean_weight_eq_physical
    {E : Type*} [Fintype E] (source target : E  →  Fin 2) (n : E  →  ℕ)
    {d m : ℕ} (hd : 2000  ≤  d) {γ : ℝ} (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (N0 N1 c0 c1 : ℕ) :
    (gramFiniteFeatureScale d*γ)^(∑e,n e)*
      mpSeriesRootFunctional (mpInversePolynomial γ N0)
        ((PowerSeries.X*gramIndependentGapWeightSeries d m)^
          (c0+cleanEndpointLength source target n 0))*
      mpSeriesRootFunctional (mpInversePolynomial γ N1)
        ((PowerSeries.X*gramIndependentGapWeightSeries d m)^
          (c1+cleanEndpointLength source target n 1))=
    (Real.sqrt (gramFiniteFeatureScale d*γ))⁻¹^(c0+c1)*
      gramPhysicalInverseStripResponse d m γ N0
        (c0+cleanEndpointLength source target n 0) 0 0 0*
      gramPhysicalInverseStripResponse d m γ N1
        (c1+cleanEndpointLength source target n 1) 0 0 0 := by
  let s:=Real.sqrt (gramFiniteFeatureScale d*γ)
  let L0:=c0+cleanEndpointLength source target n 0
  let L1:=c1+cleanEndpointLength source target n 1
  have hW:=gramFiniteFeatureScale_mul_aspect_ge_eighth hd hγ0 hγ1
  have hW0 : 0 < gramFiniteFeatureScale d*γ:=by linarith
  have hs0 : s  ≠  0:=(Real.sqrt_pos.mpr hW0).ne'
  have hdeg : L0+L1=(c0+c1)+2*(∑e,n e) := by
    have hh:=cleanEndpointLength_total source target n
    dsimp only [L0,L1]
    omega
  have hn : s⁻¹^(c0+c1)*s^(L0+L1)=(gramFiniteFeatureScale d*γ)^(∑e,n e) := by
    have hp : s⁻¹^(c0+c1)*s^(c0+c1)=1 := by
      rw [←mul_pow,inv_mul_cancel₀ hs0,one_pow]
    calc
      _=s⁻¹^(c0+c1)*(s^(c0+c1)*s^(2*(∑e,n e))) := by
        rw [hdeg,pow_add s (c0+c1) (2*(∑e,n e))]
      _=(s⁻¹^(c0+c1)*s^(c0+c1))*s^(2*(∑e,n e)) := by ring
      _=s^(2*(∑e,n e)) := by rw [hp,one_mul]
      _=(s^2)^(∑e,n e) := pow_mul s 2 (∑e,n e)
      _=_ := by dsimp only [s];rw [Real.sq_sqrt hW0.le]
  unfold gramPhysicalInverseStripResponse
  simp only [Nat.add_zero,gramActualLocalStripWeightSeries_pure_eq]
  change (gramFiniteFeatureScale d*γ)^(∑e,n e)*
      mpSeriesRootFunctional (mpInversePolynomial γ N0)
        ((PowerSeries.X*gramIndependentGapWeightSeries d m)^L0)*
      mpSeriesRootFunctional (mpInversePolynomial γ N1)
        ((PowerSeries.X*gramIndependentGapWeightSeries d m)^L1)=
    s⁻¹^(c0+c1)*(s^L0*mpSeriesRootFunctional (mpInversePolynomial γ N0)
        ((PowerSeries.X*gramIndependentGapWeightSeries d m)^L0))*
      (s^L1*mpSeriesRootFunctional (mpInversePolynomial γ N1)
        ((PowerSeries.X*gramIndependentGapWeightSeries d m)^L1))
  rw [←hn,pow_add s L0 L1]
  ring

/-- A complete finite box of original-p responses has the actual
reciprocal crossing count. Taking absolute values happens after both
original functionals, and every OPEN or DISTINCT strand costs17. -/
theorem gramOriginalRoot_all_clean_reciprocal_box_abs_le
    {E : Type*} [Fintype E] (source target : E  →  Fin 2)
    {d m : ℕ} (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (N0 N1 c0 c1 : ℕ) (hc0 : 1  ≤  c0) (hc1 : 1  ≤  c1)
    (anchor : ℕ) (hAnchor : 1  ≤  anchor) (M : ℕ) :
    |∑f : E  →  Fin (M+1),
      ((anchor+4*cleanCrossUnits source target (fun e=>(f e).val) : ℕ) : ℝ)⁻¹*
      ((gramFiniteFeatureScale d*γ)^(∑e,(f e).val)*
      mpSeriesRootFunctional (mpInversePolynomial γ N0)
        ((PowerSeries.X*gramIndependentGapWeightSeries d m)^
          (c0+cleanEndpointLength source target (fun e=>(f e).val) 0))*
      mpSeriesRootFunctional (mpInversePolynomial γ N1)
        ((PowerSeries.X*gramIndependentGapWeightSeries d m)^
          (c1+cleanEndpointLength source target (fun e=>(f e).val) 1)))|  ≤ 
    (Real.sqrt (gramFiniteFeatureScale d*γ))⁻¹^(c0+c1)*
      ((17 : ℝ)^Fintype.card E*((4*(31 : ℝ)^4)*(31/32 : ℝ)^c0)*
        ((4*(31 : ℝ)^4)*(31/32 : ℝ)^c1)) := by
  let z:=(Real.sqrt (gramFiniteFeatureScale d*γ))⁻¹^(c0+c1)
  have hz : 0  ≤  z:=by dsimp only [z];positivity
  simp_rw [gramOriginalRoot_clean_weight_eq_physical source target _ hd hγ0 hγ1 N0 N1 c0 c1]
  let a (f : E → Fin (M+1)) : ℝ :=
    ((anchor+4*cleanCrossUnits source target (fun e => (f e).val) : ℕ) : ℝ)⁻¹
  let x (f : E → Fin (M+1)) := gramPhysicalInverseStripResponse d m γ N0
    (c0+cleanEndpointLength source target (fun e => (f e).val) 0) 0 0 0
  let y (f : E → Fin (M+1)) := gramPhysicalInverseStripResponse d m γ N1
    (c1+cleanEndpointLength source target (fun e => (f e).val) 1) 0 0 0
  have hsum : (∑f : E → Fin (M+1),a f*(z*x f*y f))=
      z*(∑f : E → Fin (M+1),a f*x f*y f) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    ring
  change |∑f : E → Fin (M+1),a f*(z*x f*y f)| ≤
    z*((17 : ℝ)^Fintype.card E*((4*(31 : ℝ)^4)*(31/32 : ℝ)^c0)*
      ((4*(31 : ℝ)^4)*(31/32 : ℝ)^c1))
  rw [hsum,abs_mul,abs_of_nonneg hz]
  exact mul_le_mul_of_nonneg_left
    (gramPhysicalInverseStripResponse_all_clean_reciprocal_box_abs_le source target
      hd hm hcal hγ0 hγ1 N0 N1 c0 c1 hc0 hc1 anchor hAnchor M) hz

/-- An actual terminal edge and run budget pays the whole clean box by
one exponential alphabet, independently of either original cutoff. -/
theorem gramOriginalRoot_terminal_clean_box_abs_le
    {E : Type*} [Fintype E] (source target : E  →  Fin 2)
    {d m : ℕ} (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (N0 N1 c0 c1 : ℕ) (hc0 : 1  ≤  c0) (hc1 : 1  ≤  c1)
    (anchor : ℕ) (hAnchor : 1  ≤  anchor) (M δ : ℕ)
    (hbase : c0+c1  ≤  640*δ) (hRun : Fintype.card E  ≤  640*δ) :
    |∑f : E  →  Fin (M+1),
      ((anchor+4*cleanCrossUnits source target (fun e=>(f e).val) : ℕ) : ℝ)⁻¹*
      ((gramFiniteFeatureScale d*γ)^(∑e,(f e).val)*
      mpSeriesRootFunctional (mpInversePolynomial γ N0)
        ((PowerSeries.X*gramIndependentGapWeightSeries d m)^
          (c0+cleanEndpointLength source target (fun e=>(f e).val) 0))*
      mpSeriesRootFunctional (mpInversePolynomial γ N1)
        ((PowerSeries.X*gramIndependentGapWeightSeries d m)^
          (c1+cleanEndpointLength source target (fun e=>(f e).val) 1)))|  ≤ 
      (4*(31 : ℝ)^4)^2*((68 : ℝ)^640)^δ := by
  have h:=gramOriginalRoot_all_clean_reciprocal_box_abs_le source target hd hm hcal
    hγ0 hγ1 N0 N1 c0 c1 hc0 hc1 anchor hAnchor M
  have hτ0 : (0 : ℝ)  ≤  31/32:=by norm_num
  have hτ1 : (31/32 : ℝ)  ≤  1:=by norm_num
  have h0 : (4*(31 : ℝ)^4)*(31/32 : ℝ)^c0  ≤  4*(31 : ℝ)^4 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (pow_le_one₀ hτ0 hτ1 : (31/32 : ℝ)^c0  ≤  1) (by positivity : (0 : ℝ)  ≤  4*31^4)
  have h1 : (4*(31 : ℝ)^4)*(31/32 : ℝ)^c1  ≤  4*(31 : ℝ)^4 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (pow_le_one₀ hτ0 hτ1 : (31/32 : ℝ)^c1  ≤  1) (by positivity : (0 : ℝ)  ≤  4*31^4)
  let z:=(Real.sqrt (gramFiniteFeatureScale d*γ))⁻¹^(c0+c1)
  have hz : 0  ≤  z:=by dsimp only [z];positivity
  calc
    _  ≤  z*((17 : ℝ)^Fintype.card E*((4*(31 : ℝ)^4)*(31/32 : ℝ)^c0)*
        ((4*(31 : ℝ)^4)*(31/32 : ℝ)^c1)) := h
    _  ≤  z*((17 : ℝ)^Fintype.card E*(4*(31 : ℝ)^4)*(4*(31 : ℝ)^4)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left h0 (by positivity)) h1
          (by positivity) (by positivity)) hz
    _ = (4*(31 : ℝ)^4)^2*(z*(17 : ℝ)^Fintype.card E) := by ring
    _  ≤  _ := mul_le_mul_of_nonneg_left
      (gramPhysicalTerminal_normalization_le_alphabet hd hγ0 hγ1 δ
        (c0+c1) (Fintype.card E) hbase hRun) (by positivity)

end EllipsoidFitting.Graph.CompressedLiftGram

end
