import graph.mp.marked_scalar_absorption
import graph.offdiag.gram.marked.source_card_kernel
import graph.offdiag.gram.low_defect_core_kernel
import graph.offdiag.gram.window.marked_signed_reduction
import graph.offdiag.gram.tagged.short_core_mass

/-!
# Tagged trace kernel

This module collects the following parts, each in its own section:

- `deficit_mass_absorption`: Summing the dimension-paid marked scalar envelope
- `low_trace_kernel`: The literal marked low-defect moment has its actual signed core sum
- `short_kernel_budget`: Explicit polynomial budget for the genuine tagged residual family
- `tagged_trace_kernel`: The literal marked signed moment rooted at one surviving tag
-/

/-! ## `deficit_mass_absorption` -/

section

/-! # Summing the dimension-paid marked scalar envelope

The positive-deficit sum is geometric after the whole strip lengths have
already been resummed. This calculation estimates an explicit numerical
envelope and makes no assertion about an unconstructed graph family.
-/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem finite_deficit_polynomial_mass_le_dimension_square {d : ℕ} (hd : 0 < d)
    {X : ℝ} (hX : 0 ≤ X) (P D : ℕ) (hsmall : X^P/(d : ℝ) ≤ 1/2) :
    (∑δ∈Finset.range D,if δ=0 then (0 : ℝ) else
      (d : ℝ)^(2-(δ : ℤ))*X^(P*δ)) ≤ (d : ℝ)^2 := by
  have hdR : (0 : ℝ) < d:=by exact_mod_cast hd
  have hid (δ : ℕ) : (d : ℝ)^(2-(δ : ℤ))*X^(P*δ)=
      (d : ℝ)^2*(X^P/(d : ℝ))^δ := by
    rw [zpow_sub₀ hdR.ne',zpow_natCast,zpow_ofNat,pow_mul,div_pow]
    ring
  have heq : (∑δ∈Finset.range D,if δ=0 then (0 : ℝ) else
      (d : ℝ)^(2-(δ : ℤ))*X^(P*δ))=
      (d : ℝ)^2*(∑δ∈Finset.range D,if δ=0 then (0 : ℝ) else
        (X^P/(d : ℝ))^δ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro δ _
    split_ifs with h
    · simp
    · exact hid δ
  rw [heq]
  have hs:=finite_positive_defect_geometric_mass_le_one
    (div_nonneg (pow_nonneg hX P) hdR.le) hsmall D
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (pow_nonneg hdR.le 2)

 theorem eventually_marked_deficit_polynomial_mass_le (K B : ℝ) (P : ℕ) (hB : 0 ≤ B) :
    ∀ᶠd : ℕ in atTop,∀n D : ℕ,(n : ℝ) ≤ K*Real.log (d : ℝ) →
      (∑δ∈Finset.range D,if δ=0 then (0 : ℝ) else
        (d : ℝ)^(2-(δ : ℤ))*(B*((n : ℝ)+1))^(P*δ)) ≤ (d : ℝ)^2 := by
  filter_upwards [eventually_log_degree_polynomial_ratio_le_half K B P hB,
    eventually_gt_atTop (0 : ℕ)] with d hs hd n D hn
  exact finite_deficit_polynomial_mass_le_dimension_square hd
    (mul_nonneg hB (by positivity)) P D (hs n hn)

 theorem gramMarkedDeficitEnvelope_detector_ratio_le {d n D : ℕ} (hd : 40000 ≤ d)
    (hn : n+1 ≤ d) (hlarge : 5005*Real.log (d : ℝ) ≤ n+1)
    {aγ : ℝ} (hscale : 0 < aγ)
    (hsmall : (2048*((n : ℝ)+1))^184/(d : ℝ) ≤ 1/2) :
    (2048*((n+1 : ℕ) : ℝ)^5*aγ^(n+1)*
      (∑δ∈Finset.range D,if δ=0 then (0 : ℝ) else
        (d : ℝ)^(2-(δ : ℤ))*(2048*((n : ℝ)+1))^(184*δ)))/
      (aγ^(n+1)*(1001/1000 : ℝ)^(2*(n+1))) ≤ 1/(16*(d : ℝ)^2) := by
  have hs:=finite_deficit_polynomial_mass_le_dimension_square (by omega : 0 < d)
    (by positivity : 0 ≤ 2048*((n : ℝ)+1)) 184 D hsmall
  have hp : 0 < aγ^(n+1):=pow_pos hscale _
  have hden : 0 < aγ^(n+1)*(1001/1000 : ℝ)^(2*(n+1)):=by positivity
  calc
    _≤(2048*((n+1 : ℕ) : ℝ)^5*aγ^(n+1)*(d : ℝ)^2)/
        (aγ^(n+1)*(1001/1000 : ℝ)^(2*(n+1))) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs (by positivity)) hden.le
    _=2048*((n+1 : ℕ) : ℝ)^5*(d : ℝ)^2/(1001/1000 : ℝ)^(2*(n+1)) := by
      field_simp

    _≤_:=gramMarkedDetector_scalar_polynomial_ratio_le hd hn (by simpa only [Nat.cast_add,Nat.cast_one] using hlarge)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `low_trace_kernel` -/

section

/-! # The literal marked low-defect moment has its actual signed core sum

The cutoff and nonempty attachment test refer to the original generated
word. The exact marked family bijection transfers both to its actual
all-core terminal. All polynomial coefficients remain signed.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 noncomputable def gramLowDefectMultiplier (D : ℕ) (δ : ℤ) : ℝ :=
  if 0 < δ ∧ δ < (D : ℤ) then 1 else 0

 theorem gramLowDefectMarkedWeight_nested {k : ℕ} (A : GramMinimalConfiguration k) (d m D : ℕ) :
    (if 0 < gramDimensionDeficit A.1 ∧ gramDimensionDeficit A.1 < (D : ℤ) then
      (if (gramIntrinsicCoreAttachments A.1).Nonempty then gramMinimalColorWeight A d m else 0) else 0)=
      gramActualMarkedDeficitWeight d m (gramLowDefectMultiplier D) A := by
  unfold gramActualMarkedDeficitWeight gramLowDefectMultiplier
  by_cases hc : (gramIntrinsicCoreAttachments A.1).Nonempty <;>
    by_cases hd : 0 < gramDimensionDeficit A.1 ∧ gramDimensionDeficit A.1 < (D : ℤ) <;>
      simp only [hc,hd,and_self,ite_true,ite_false,one_mul,zero_mul]

 theorem gramActualMarkedLowTraceMoment_eq_weight (k d m D : ℕ) (hk : k≠0) :
    gramActualMarkedLowTraceMoment k d m D=
      ∑A : GramMinimalConfiguration k,
        gramActualMarkedDeficitWeight d m (gramLowDefectMultiplier D) A := by
  rw [gramActualMarkedLowTraceMoment,ite_eq_right hk]
  apply Finset.sum_congr rfl
  intro A _
  rw [←gramLowDefectMarkedWeight_nested A d m D]
  simp only [Finset.nonempty_iff_ne_empty,←ite_and,and_assoc]

 theorem gramActualMarkedLowTraceMoment_eq_core_slices (k N d m D : ℕ) (hN : k ≤ N) :
    gramActualMarkedLowTraceMoment k d m D=
      ∑r∈Finset.range N,∑A : GramMinimalConfiguration k,
        if GramCoreSourceCardSlice (r+1) A.1 then
          gramActualMarkedDeficitWeight d m (gramLowDefectMultiplier D) A else 0 := by
  by_cases hk : k=0
  · subst k
    rw [gramActualMarkedLowTraceMoment,ite_eq_left rfl]
    symm
    apply Finset.sum_eq_zero
    intro r _
    apply Finset.sum_eq_zero
    intro A _
    rw [ite_eq_right]
    intro hc
    have hb:=Finset.card_le_card (Finset.subset_univ (gramIntrinsicCoreSourcePorts A.1))
    change (gramIntrinsicCoreSourcePorts A.1).card=r+1 at hc
    rw [hc,Finset.card_univ,Fintype.card_fin] at hb
    omega
  · rw [gramActualMarkedLowTraceMoment_eq_weight k d m D hk]
    calc
      _=∑A : GramMinimalConfiguration k,∑r∈Finset.range N,
          if GramCoreSourceCardSlice (r+1) A.1 then
            gramActualMarkedDeficitWeight d m (gramLowDefectMultiplier D) A else 0:=by
        apply Finset.sum_congr rfl
        intro A _
        have h:=gramLowDefectIndicator_eq_core_slices A (by omega) hN D
          (if (gramIntrinsicCoreAttachments A.1).Nonempty then gramMinimalColorWeight A d m else 0)
        simpa only [gramLowDefectMarkedWeight_nested] using h
      _=_:=Finset.sum_comm

 noncomputable def gramActualMarkedCoreCardSliceFunctional (q d m : ℕ) (Φ : ℤ → ℝ)
    (p : ℝ[X]) : ℝ :=
  ∑k∈Finset.range (p.natDegree+1),p.coeff k*
    ∑A : GramMinimalConfiguration k,if GramCoreSourceCardSlice q A.1 then
      gramActualMarkedDeficitWeight d m Φ A else 0

 theorem gramActualMarkedCoreCardSliceFunctional_eq_kernel (q d m : ℕ) (hq : 0 < q)
    (Φ : ℤ → ℝ) (p : ℝ[X]) :
    gramActualMarkedCoreCardSliceFunctional q d m Φ p=
      ∑B : GramActualAllCoreConfiguration q,gramActualMarkedDeficitWeight d m Φ B.val/(q : ℝ)*
        gramActualCoreRootKernelFunctional B.val d m p := by
  unfold gramActualMarkedCoreCardSliceFunctional gramActualCoreRootKernelFunctional
  simp_rw [gramMarkedCoreCardSlice_weighted_kernel_all q _ d m hq Φ]
  calc
    _=∑k∈Finset.range (p.natDegree+1),∑B : GramActualAllCoreConfiguration q,
        gramActualMarkedDeficitWeight d m Φ B.val/(q : ℝ)*
          ((k : ℝ)*p.coeff k*PowerSeries.coeff k
            ((PowerSeries.X : PowerSeries ℝ)^q*gramActualCoreDecorationSeries B.val d m)):=by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro B _
      ring
    _=∑B : GramActualAllCoreConfiguration q,∑k∈Finset.range (p.natDegree+1),
        gramActualMarkedDeficitWeight d m Φ B.val/(q : ℝ)*
          ((k : ℝ)*p.coeff k*PowerSeries.coeff k
            ((PowerSeries.X : PowerSeries ℝ)^q*gramActualCoreDecorationSeries B.val d m)):=Finset.sum_comm
    _=_:=by simp_rw [Finset.mul_sum]

 theorem gramActualMarkedLowPolynomialMoment_eq_core_slice_functionals
    (N d m D : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ N) :
    gramActualMarkedLowPolynomialMoment d m D p=
      ∑r∈Finset.range N,gramActualMarkedCoreCardSliceFunctional (r+1) d m (gramLowDefectMultiplier D) p := by
  unfold gramActualMarkedLowPolynomialMoment gramActualMarkedCoreCardSliceFunctional
  calc
    _=∑k∈Finset.range (p.natDegree+1),∑r∈Finset.range N,
        p.coeff k*∑A : GramMinimalConfiguration k,
          if GramCoreSourceCardSlice (r+1) A.1 then
            gramActualMarkedDeficitWeight d m (gramLowDefectMultiplier D) A else 0:=by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ N:=by have hh:=Finset.mem_range.mp hk;omega
      rw [gramActualMarkedLowTraceMoment_eq_core_slices k N d m D hkn,Finset.mul_sum]
    _=_:=Finset.sum_comm

 theorem gramActualMarkedLowPolynomialMoment_eq_actual_core_kernels (d m D : ℕ) (p : ℝ[X]) :
    gramActualMarkedLowPolynomialMoment d m D p=
      ∑r∈Finset.range p.natDegree,∑B : GramActualAllCoreConfiguration (r+1),
        gramActualMarkedDeficitWeight d m (gramLowDefectMultiplier D) B.val/((r+1 : ℕ) : ℝ)*
          gramActualCoreRootKernelFunctional B.val d m p := by
  rw [gramActualMarkedLowPolynomialMoment_eq_core_slice_functionals p.natDegree d m D p le_rfl]
  apply Finset.sum_congr rfl
  intro r _
  exact gramActualMarkedCoreCardSliceFunctional_eq_kernel (r+1) d m (by omega) _ p

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `short_kernel_budget` -/

section

/-! # Explicit polynomial budget for the genuine tagged residual family

The actual finite family and finite-label weights are already bounded.
A fixed natural complexity of at most 70δ costs a single fixed power of
the detector degree per deficit. No original strip-family identity or
signed moment bound is assumed by this numerical estimate.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramTaggedShortCore_scalar_budget_nat (n δ R : ℕ) (hδ : 1 ≤ δ)
    (hδn : δ ≤ 4*n+4) (hR : R ≤ 70*δ) :
    ((56*δ)*(56*δ+1)*(4*(56*δ+1))^(112*δ))*(64*(2*n+3))^R ≤
      (2048*(n+1))^(184*δ) := by
  let B:=2048*(n+1)
  have hB : 0 < B:=by dsimp [B];omega
  have hbase : 4*(56*δ+1) ≤ B:=by dsimp [B];omega
  have h0 : 56*δ ≤ B:=by omega
  have h1 : 56*δ+1 ≤ B:=by omega
  have hprefix : (56*δ)*(56*δ+1) ≤ B^(2*δ):=by
    calc
      _≤ B*B:=Nat.mul_le_mul h0 h1
      _=B^2:=by ring
      _≤_:=Nat.pow_le_pow_right hB (by omega : 2 ≤ 2*δ)
  have hpow:=Nat.pow_le_pow_left hbase (112*δ)
  have hlast : (64*(2*n+3))^R ≤ B^(70*δ):=by
    apply (Nat.pow_le_pow_left (by dsimp [B];omega : 64*(2*n+3) ≤ B) R).trans
    exact Nat.pow_le_pow_right hB hR
  calc
    _≤(B^(2*δ)*B^(112*δ))*B^(70*δ):=
      Nat.mul_le_mul (Nat.mul_le_mul hprefix hpow) hlast
    _=B^(184*δ):=by rw [←pow_add,←pow_add];congr 1;omega
    _=_:=rfl

 theorem gramTaggedShortCore_scalar_budget (n δ R : ℕ) (hδ : 1 ≤ δ)
    (hδn : δ ≤ 4*n+4) (hR : R ≤ 70*δ) :
    (((56*δ)*(56*δ+1)*(4*(56*δ+1))^(112*δ) : ℕ) : ℝ)*
        (64*((2*n+3 : ℕ) : ℝ))^R ≤ (2048*((n+1 : ℕ) : ℝ))^(184*δ) := by
  exact_mod_cast gramTaggedShortCore_scalar_budget_nat n δ R hδ hδn hR

 theorem gramActualTaggedShortCore_complexity_mass_le (n δ d m : ℕ) (hδ : 1 ≤ δ)
    (hδn : δ ≤ 4*n+4) (hd : 0 < d) (hm : (m : ℝ)/(d : ℝ)^2 ≤ 1)
    (R : GramActualTaggedShortCoreScheme δ → ℕ) (hR : ∀S,R S ≤ 70*δ) :
    (∑S : GramActualTaggedShortCoreScheme δ,gramMinimalColorWeight S.1.2.val d m*
      (64*((2*n+3 : ℕ) : ℝ))^(R S)) ≤
      (d : ℝ)^(2-(δ : ℤ))*(2048*((n+1 : ℕ) : ℝ))^(184*δ) := by
  let C : ℝ:=64*((2*n+3 : ℕ) : ℝ)
  let W : ℝ:=(d : ℝ)^(2-(δ : ℤ))
  have hC : 1 ≤ C:=by dsimp [C];have h : (0 : ℝ) ≤ n:=Nat.cast_nonneg n;push_cast;nlinarith
  have hW : 0 ≤ W:=zpow_nonneg (Nat.cast_nonneg d) _
  have hpoint (S : GramActualTaggedShortCoreScheme δ) :
      gramMinimalColorWeight S.1.2.val d m*C^(R S) ≤ W*C^(70*δ):=
    mul_le_mul (gramActualShortCoreScheme_weight_le hd hm S.1)
      (pow_le_pow_right₀ hC (hR S)) (pow_nonneg (by linarith : 0 ≤ C) _) hW
  have hcard : (Nat.card (GramActualTaggedShortCoreScheme δ) : ℝ) ≤
      (((56*δ)*(56*δ+1)*(4*(56*δ+1))^(112*δ) : ℕ) : ℝ):=by
    exact_mod_cast gramActualTaggedShortCoreScheme_card_le δ
  calc
    _≤∑_S : GramActualTaggedShortCoreScheme δ,W*C^(70*δ):=
      Finset.sum_le_sum (fun S _=>hpoint S)
    _=(Nat.card (GramActualTaggedShortCoreScheme δ) : ℝ)*(W*C^(70*δ)):=by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    _≤((((56*δ)*(56*δ+1)*(4*(56*δ+1))^(112*δ) : ℕ) : ℝ))*(W*C^(70*δ)):=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg hW (pow_nonneg (by linarith : 0 ≤ C) _))
    _=W*((((56*δ)*(56*δ+1)*(4*(56*δ+1))^(112*δ) : ℕ) : ℝ)*C^(70*δ)):=by ring
    _≤ W*(2048*((n+1 : ℕ) : ℝ))^(184*δ):=
      mul_le_mul_of_nonneg_left (gramTaggedShortCore_scalar_budget n δ (70*δ) hδ hδn le_rfl) hW
    _=_:=rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `tagged_trace_kernel` -/

section

/-! # The literal marked signed moment rooted at one surviving tag

The original source count denominator is removed by a true cyclic double
count, preserving coincident tags and periodic configurations. The
resulting finite family has an actual attachment-tagged original root,
which survives genuine clean and dirty strip contractions.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramActualMarkedCoreKernelWeight_sum_all_core (q d m : ℕ) (Φ : ℤ → ℝ) (p : ℝ[X]) :
    (∑A : GramMinimalConfiguration q,gramActualMarkedCoreKernelWeight q d m Φ p A)=
      ∑B : GramActualAllCoreConfiguration q,gramActualMarkedDeficitWeight d m Φ B.val*
        gramActualCoreRootKernelFunctional B.val d m p := by
  calc
    _=∑A : GramMinimalConfiguration q,
        if (∀v : GramIntrinsicDamagedVertex A.1,GramIntrinsicBridgeCore A.1 v) then
          gramActualMarkedDeficitWeight d m Φ A*gramActualCoreRootKernelFunctional A d m p else 0:=by
      apply Finset.sum_congr rfl
      intro A _
      by_cases hf : ∀v : GramIntrinsicDamagedVertex A.1,GramIntrinsicBridgeCore A.1 v <;>
        by_cases hm : (gramIntrinsicCoreAttachments A.1).Nonempty <;>
          simp [gramActualMarkedCoreKernelWeight,gramActualMarkedDeficitWeight,hf,hm]
    _=_:=by
      rw [←Finset.sum_filter]
      exact Finset.sum_subtype _ (p:=fun A : GramMinimalConfiguration q=>
        ∀v : GramIntrinsicDamagedVertex A.1,GramIntrinsicBridgeCore A.1 v)
        (F:=inferInstance) (by simp) _

 theorem gramActualMarkedCoreKernel_sum_eq_tagged (q d m : ℕ) (hq : 0 < q)
    (Φ : ℤ → ℝ) (p : ℝ[X]) :
    (∑B : GramActualAllCoreConfiguration q,gramActualMarkedDeficitWeight d m Φ B.val/(q : ℝ)*
      gramActualCoreRootKernelFunctional B.val d m p)=
      letI : NeZero q:=NeZero.of_pos hq
      ∑X : GramActualTaggedRootConfiguration q,
        gramActualMarkedCoreKernelWeight q d m Φ p X.1/
          (Nat.card (GramIntrinsicTaggedCorePort X.1.1) : ℝ) := by
  calc
    _=(∑B : GramActualAllCoreConfiguration q,gramActualMarkedDeficitWeight d m Φ B.val*
        gramActualCoreRootKernelFunctional B.val d m p)/(q : ℝ):=by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro B _
      ring
    _=(∑A : GramMinimalConfiguration q,gramActualMarkedCoreKernelWeight q d m Φ p A)/(q : ℝ):=by
      rw [gramActualMarkedCoreKernelWeight_sum_all_core]
    _=_:=gramActualMarkedCoreKernel_root_at_tag q d m hq Φ p

 theorem gramActualMarkedLowPolynomialMoment_eq_tagged_core_kernels (d m D : ℕ) (p : ℝ[X]) :
    gramActualMarkedLowPolynomialMoment d m D p=
      ∑r∈Finset.range p.natDegree,
        letI : NeZero (r+1):=NeZero.of_pos (by omega : 0 < r+1)
        ∑X : GramActualTaggedRootConfiguration (r+1),
          gramActualMarkedCoreKernelWeight (r+1) d m (gramLowDefectMultiplier D) p X.1/
            (Nat.card (GramIntrinsicTaggedCorePort X.1.1) : ℝ) := by
  rw [gramActualMarkedLowPolynomialMoment_eq_actual_core_kernels]
  apply Finset.sum_congr rfl
  intro r _
  exact gramActualMarkedCoreKernel_sum_eq_tagged (r+1) d m (by omega) _ p

end EllipsoidFitting.Graph.CompressedLiftGram

end
