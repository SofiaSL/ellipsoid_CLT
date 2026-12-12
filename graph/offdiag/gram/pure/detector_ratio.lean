import graph.offdiag.gram.low_defect_core_kernel
import graph.offdiag.gram.ordered.gap_injective
import graph.offdiag.gram.independent.cycle_detector
import graph.finite.mp.logarithmic_ratio

/-!
# Detector ratio

This module collects the following parts, each in its own section:

- `cycle_family_equiv`: Exact whole original rooted pure-cycle family
- `cycle_trace_functional`: Actual original pure slices have their full signed cycle functional
- `detector_ratio`: The literal pure sector pays an inverse-square probability cost
-/

/-! ## `cycle_family_equiv` -/

section

/-! # Exact whole original rooted pure-cycle family

The actual sorted source rank recovers each highest gap length. Genuine
single-gap joint injection then recovers its independent record and the
entire lower word; induction retains the original bare orientation. Full
original coverage and this injection give a bijection, including periodic
configurations. Its weight identity is for the actual original family.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramAscendingGapArrayInsert_injective (ell r n : ℕ) (hell : 0< ell)
    (hr : r≤2*ell) (C D : GramIndependentGapArray r n) (B R : GramBareCycleConfiguration ell)
    (he : gramAscendingGapArrayInsert r n (by omega) hr C (gramBareCycleBase ell B)=
      gramAscendingGapArrayInsert r n (by omega) hr D (gramBareCycleBase ell R)) : C=D ∧ B=R := by
  induction r generalizing n B R with
  | zero =>
    cases n with
    | zero =>
      have hCD : C=D:=by
        exact @Subsingleton.elim Unit (inferInstance : Subsingleton Unit) C D
      exact ⟨hCD,gramBareCycleBase_injective ell he⟩
    | succ n => exact Empty.elim C
  | succ r ih =>
    have hhead:=gramAscendingGapArrayInsert_equal_head_length ell r n hell hr C D B R he
    rcases C with ⟨c,C,T⟩
    rcases D with ⟨d,D,U⟩
    have hcd : c=d:=Fin.ext hhead
    subst d
    let Q:=gramAscendingGapArrayInsert r (n-c.val) (by omega : 0<2*ell) (by omega) T (gramBareCycleBase ell B)
    let S:=gramAscendingGapArrayInsert r (n-c.val) (by omega : 0<2*ell) (by omega) U (gramBareCycleBase ell R)
    let i : Fin (2*ell+(n-c.val)):=⟨r+(n-c.val),by omega⟩
    have hQ : GramPureRootedSourceSlice ell Q:=gramAscendingGapArrayInsert_pure_root r _
      (by omega) (by omega) T (gramBareCycleBase ell B) ell (gramBareCycleBase_pure_root ell hell B)
    have hS : GramPureRootedSourceSlice ell S:=gramAscendingGapArrayInsert_pure_root r _
      (by omega) (by omega) U (gramBareCycleBase ell R) ell (gramBareCycleBase_pure_root ell hell R)
    have hsQ : i∈gramIntrinsicCoreSourcePorts Q.1 ∧
        OriginalEstimatesProof.nextIndex i∈gramIntrinsicCoreSourcePorts Q.1:=
      gramAscendingGapArrayInsert_adjacent_sources ell r (n-c.val) hell (by omega) T B
    have hsS : i∈gramIntrinsicCoreSourcePorts S.1 ∧
        OriginalEstimatesProof.nextIndex i∈gramIntrinsicCoreSourcePorts S.1:=
      gramAscendingGapArrayInsert_adjacent_sources ell r (n-c.val) hell (by omega) U R
    have hgap : gramOrderedGapInsert (by omega) i c.val C Q=
        gramOrderedGapInsert (by omega) i c.val D S := by
      apply (gramMinimalConfigurationLengthEquiv (by have hc:=c.isLt;omega :
        (2*ell+(n-c.val))+c.val=2*ell+n)).injective
      exact he
    obtain ⟨hC,hQS⟩:=gramOrderedGapInsert_injective_at_source (by omega) i c.val C D Q S
      hQ.1.1 hS.1.1 hsQ.1 hsQ.2 hsS.1 hsS.2 hgap
    obtain ⟨hT,hB⟩:=ih (n-c.val) (by omega) T U B R hQS
    refine ⟨?_,hB⟩
    cases hC
    cases hT
    rfl

 theorem gramAscendingCycleDecode_injective (ell n : ℕ) (hell : 2≤ ell) :
    Function.Injective (gramAscendingCycleDecode ell n hell) := by
  intro C D he
  obtain ⟨hG,hB⟩:=gramAscendingGapArrayInsert_injective ell (2*ell) n (by omega) le_rfl
    C.2 D.2 (gramBareCycleConfigurationOfOrientation ell hell C.1)
    (gramBareCycleConfigurationOfOrientation ell hell D.1) he
  have hπ:=congrArg (gramBareCycleOrientationCode ell hell) hB
  rw [gramBareCycleOrientationCode_ofOrientation,gramBareCycleOrientationCode_ofOrientation] at hπ
  exact Prod.ext hπ hG

 abbrev GramPureRootedConfiguration (ell n : ℕ) :=
  {A : GramMinimalConfiguration (2*ell+n) // GramPureRootedSourceSlice ell A}

 noncomputable instance gramPureRootedConfigurationFintype (ell n : ℕ) :
    Fintype (GramPureRootedConfiguration ell n) := Fintype.ofFinite _

 noncomputable def gramPureRootedCycleEquiv (ell n : ℕ) (hell : 2≤ ell) :
    GramIndependentDecoratedCycle ell n ≃ GramPureRootedConfiguration ell n :=
  Equiv.ofBijective (fun C=>⟨gramAscendingCycleDecode ell n hell C,
    gramAscendingCycleDecode_pure_root ell n hell C⟩)
    ⟨by
      intro C D he
      apply gramAscendingCycleDecode_injective ell n hell
      exact congrArg Subtype.val he,
    by
      intro A
      obtain ⟨C,hC⟩:=exists_gramAscendingCycleDecode ell n hell A.val A.property
      exact ⟨C,Subtype.ext hC⟩⟩

 theorem gramPureRootedConfiguration_weight_sum (ell n : ℕ) (hell : 2≤ ell) (d m : ℕ) :
    (∑ A : GramPureRootedConfiguration ell n,gramMinimalColorWeight A.val d m)=
      PowerSeries.coeff (n+2*ell) (gramIndependentCycleWeightSeries ell d m) := by
  calc
    _=∑ C : GramIndependentDecoratedCycle ell n,
        gramMinimalColorWeight (gramAscendingCycleDecode ell n hell C) d m :=
      ((gramPureRootedCycleEquiv ell n hell).sum_comp
        (fun A : GramPureRootedConfiguration ell n=>gramMinimalColorWeight A.val d m)).symm
    _=_:=gramAscendingCycleDecode_weight_sum ell n hell d m

 theorem gramPureRootedSourceSlice_iff_zero_mem {ell k : ℕ} [NeZero k]
    (A : GramMinimalConfiguration k) :
    GramPureRootedSourceSlice ell A ↔ GramPureCoreSourceSlice ell A.1 ∧
      (0 : Fin k)∈gramIntrinsicCoreSourcePorts A.1 := by
  constructor
  · rintro ⟨hP,r,hr0,hr⟩
    refine ⟨hP,?_⟩
    have he : r=(0 : Fin k):=Fin.ext hr0
    exact he ▸ hr
  · rintro ⟨hP,hr⟩
    exact ⟨hP,⟨0,rfl,hr⟩⟩

 theorem gramPureRootedSourceSlice_weight_sum (ell n : ℕ) (hell : 2≤ ell) (d m : ℕ) :
    (∑ A : GramMinimalConfiguration (2*ell+n),
      if GramPureRootedSourceSlice ell A then gramMinimalColorWeight A d m else 0)=
      PowerSeries.coeff (n+2*ell) (gramIndependentCycleWeightSeries ell d m) := by
  have hslice : (∑ A : GramMinimalConfiguration (2*ell+n),
      if GramPureRootedSourceSlice ell A then gramMinimalColorWeight A d m else 0)=
      ∑ A : GramPureRootedConfiguration ell n,gramMinimalColorWeight A.val d m := by
    rw [←Finset.sum_filter]
    exact Finset.sum_subtype _ (p:=fun A : GramMinimalConfiguration (2*ell+n)=>
      GramPureRootedSourceSlice ell A) (F:=inferInstance) (by simp) _
  exact hslice.trans (gramPureRootedConfiguration_weight_sum ell n hell d m)

 theorem gramPureCoreSourceSlice_weight_coeff (ell n : ℕ) (hell : 2≤ ell) (d m : ℕ) :
    (∑ A : GramMinimalConfiguration (2*ell+n),
      if GramPureCoreSourceSlice ell A.1 then gramMinimalColorWeight A d m else 0)=
      (((2*ell+n : ℕ) : ℝ)/((2*ell : ℕ) : ℝ))*
        PowerSeries.coeff (n+2*ell) (gramIndependentCycleWeightSeries ell d m) := by
  let : NeZero (2*ell+n):=NeZero.of_pos (by omega : 0<2*ell+n)
  rw [gramPureCoreSlice_weight_eq_rooted ell d m (by omega)]
  simp_rw [←gramPureRootedSourceSlice_iff_zero_mem]
  rw [gramPureRootedSourceSlice_weight_sum ell n hell d m]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cycle_trace_functional` -/

section

/-! # Actual original pure slices have their full signed cycle functional

The original configuration sum vanishes below its genuine source count.
At every remaining length the exact family bijection and nonfree root
factor identify the actual slice with the cycle-series coefficient.
Polynomial coefficients retain their signs throughout the identity.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramPureCoreSourceSlice_weight_coeff_all (ell k : ℕ) (hell : 2≤ ell) (d m : ℕ) :
    (∑ A : GramMinimalConfiguration k,
      if GramPureCoreSourceSlice ell A.1 then gramMinimalColorWeight A d m else 0)=
      ((k : ℝ)/((2*ell : ℕ) : ℝ))*PowerSeries.coeff k (gramIndependentCycleWeightSeries ell d m) := by
  by_cases hk : 2*ell≤ k
  · obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le hk
    have h:=gramPureCoreSourceSlice_weight_coeff ell n hell d m
    rw [Nat.add_comm n (2*ell)] at h
    exact h
  · have hleft : (∑ A : GramMinimalConfiguration k,
        if GramPureCoreSourceSlice ell A.1 then gramMinimalColorWeight A d m else 0)=0 := by
      apply Finset.sum_eq_zero
      intro A _
      rw [ite_eq_right]
      intro hA
      have hc:=Finset.card_le_card (Finset.subset_univ (gramIntrinsicCoreSourcePorts A.1))
      rw [hA.2,Finset.card_univ,Fintype.card_fin] at hc
      exact hk hc
    have hright : PowerSeries.coeff k (gramIndependentCycleWeightSeries ell d m)=0 := by
      rw [gramIndependentCycleWeightSeries,PowerSeries.coeff_C_mul,mul_pow,
        PowerSeries.coeff_X_pow_mul',ite_eq_right hk,mul_zero]
    rw [hleft,hright,mul_zero]

 noncomputable def gramActualPureSliceFunctional (ell d m : ℕ) (p : ℝ[X]) : ℝ :=
  ∑ k∈Finset.range (p.natDegree+1),p.coeff k*
    ∑ A : GramMinimalConfiguration k,
      if GramPureCoreSourceSlice ell A.1 then gramMinimalColorWeight A d m else 0

 theorem gramActualPureSliceFunctional_eq_independent (ell d m : ℕ) (hell : 2≤ ell) (p : ℝ[X]) :
    gramActualPureSliceFunctional ell d m p=gramIndependentCycleRootFunctional ell d m p := by
  unfold gramActualPureSliceFunctional gramIndependentCycleRootFunctional
  simp_rw [gramPureCoreSourceSlice_weight_coeff_all ell _ hell d m]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

 theorem gramActualPureSliceFunctional_detector_sum_abs_le (n d m : ℕ)
    (hd : 1 < d) (hm : 0 < m) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (hγ : 0<γ) (hγa : γ≤ gramFiniteFeatureScale d) :
    |∑ r∈Finset.range (n+1),if r=0 then 0 else
      gramActualPureSliceFunctional (r+1) d m
        ((MPInverse.finiteMPOrthogonal (gramFiniteFeatureScale d) γ (n+1))^2)|≤
      8*((n+1 : ℕ) : ℝ)^2*((4*n+4 : ℕ) : ℝ)^4*(gramFiniteFeatureScale d*γ)^(n+1) := by
  have he : (∑ r∈Finset.range (n+1),if r=0 then 0 else
      gramActualPureSliceFunctional (r+1) d m
        ((MPInverse.finiteMPOrthogonal (gramFiniteFeatureScale d) γ (n+1))^2))=
      ∑ r∈Finset.range (n+1),if r=0 then 0 else
      gramIndependentCycleRootFunctional (r+1) d m
        ((MPInverse.finiteMPOrthogonal (gramFiniteFeatureScale d) γ (n+1))^2) := by
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r=0
    · simp only [ite_eq_left hr]
    · rw [ite_eq_right hr,ite_eq_right hr,gramActualPureSliceFunctional_eq_independent (r+1) d m (by omega)]
  rw [he]
  exact gramIndependentCycleRootFunctional_detector_sum_abs_le n d m hd hm hcal hγ hγa

 noncomputable def gramActualPurePositiveTraceMoment (k d m : ℕ) : ℝ :=
  if k=0 then 0 else ∑ A : GramMinimalConfiguration k,
    if 0< gramDimensionDeficit A.1 ∧ gramIntrinsicCoreAttachments A.1=∅
      then gramMinimalColorWeight A d m else 0

 noncomputable def gramActualPurePositivePolynomialMoment (d m : ℕ) (p : ℝ[X]) : ℝ :=
  ∑ k∈Finset.range (p.natDegree+1),p.coeff k*gramActualPurePositiveTraceMoment k d m

 theorem gramActualPurePositiveIndicator_eq_slices {k N : ℕ}
    (A : GramMinimalConfiguration k) (hk : 0< k) (hN : k≤2*(N+1)) (w : ℝ) :
    (if 0< gramDimensionDeficit A.1 ∧ gramIntrinsicCoreAttachments A.1=∅ then w else 0)=
      ∑ r∈Finset.range (N+1),if r=0 then 0 else
        if GramPureCoreSourceSlice (r+1) A.1 then w else 0 := by
  by_cases hP : 0< gramDimensionDeficit A.1 ∧ gramIntrinsicCoreAttachments A.1=∅
  · obtain ⟨ell,hell,hcard⟩:=exists_gramPureCore_source_size A.1 A.2.val A.2.property hk hP.2 hP.1
    have hbound:=Finset.card_le_card (Finset.subset_univ (gramIntrinsicCoreSourcePorts A.1))
    rw [hcard,Finset.card_univ,Fintype.card_fin] at hbound
    let r:=ell-1
    have hrmem : r∈Finset.range (N+1):=Finset.mem_range.mpr (by dsimp [r];omega)
    have hr0 : r≠0:=by dsimp [r];omega
    have hs : GramPureCoreSourceSlice (r+1) A.1:=⟨hP.2,by dsimp [r];omega⟩
    rw [ite_eq_left hP]
    symm
    calc
      _=(if r=0 then 0 else if GramPureCoreSourceSlice (r+1) A.1 then w else 0) := by
        apply Finset.sum_eq_single r
        · intro j _ hjr
          by_cases hj0 : j=0
          · rw [ite_eq_left hj0]
          · rw [ite_eq_right hj0,ite_eq_right]
            intro hj
            have hc:=hj.2
            have he : j=r:=by dsimp [r];omega
            exact hjr he
        · intro hnot
          exact False.elim (hnot hrmem)
      _=w:=by rw [ite_eq_right hr0,ite_eq_left hs]
  · rw [ite_eq_right hP]
    symm
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : r=0
    · rw [ite_eq_left hr]
    · rw [ite_eq_right hr,ite_eq_right]
      intro hs
      have hd:=gramPureCoreSourceSlice_deficit_eq_two (r+1) A (by omega) hs
      exact hP ⟨by omega,hs.1⟩

 theorem gramActualPurePositiveTraceMoment_eq_slices (k N d m : ℕ) (hN : k≤2*(N+1)) :
    gramActualPurePositiveTraceMoment k d m=
      ∑ r∈Finset.range (N+1),if r=0 then 0 else
        ∑ A : GramMinimalConfiguration k,
          if GramPureCoreSourceSlice (r+1) A.1 then gramMinimalColorWeight A d m else 0 := by
  by_cases hk : k=0
  · subst k
    rw [gramActualPurePositiveTraceMoment,ite_eq_left rfl]
    symm
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : r=0
    · rw [ite_eq_left hr]
    · rw [ite_eq_right hr,gramPureCoreSourceSlice_weight_coeff_all (r+1) 0 (by omega) d m]
      simp
  · rw [gramActualPurePositiveTraceMoment,ite_eq_right hk]
    calc
      _=∑ A : GramMinimalConfiguration k,∑ r∈Finset.range (N+1),if r=0 then 0 else
          if GramPureCoreSourceSlice (r+1) A.1 then gramMinimalColorWeight A d m else 0 := by
        apply Finset.sum_congr rfl
        intro A _
        exact gramActualPurePositiveIndicator_eq_slices A (by omega) hN _
      _=∑ r∈Finset.range (N+1),∑ A : GramMinimalConfiguration k,if r=0 then 0 else
          if GramPureCoreSourceSlice (r+1) A.1 then gramMinimalColorWeight A d m else 0 :=
        Finset.sum_comm
      _=_:=by
        apply Finset.sum_congr rfl
        intro r _
        by_cases hr : r=0
        · simp only [ite_eq_left hr,Finset.sum_const_zero]
        · simp only [ite_eq_right hr]

 theorem gramActualPurePositivePolynomialMoment_eq_slices (N d m : ℕ) (p : ℝ[X])
    (hp : p.natDegree≤2*(N+1)) :
    gramActualPurePositivePolynomialMoment d m p=
      ∑ r∈Finset.range (N+1),if r=0 then 0 else gramActualPureSliceFunctional (r+1) d m p := by
  unfold gramActualPurePositivePolynomialMoment
  calc
    _=∑ k∈Finset.range (p.natDegree+1),∑ r∈Finset.range (N+1),if r=0 then 0 else
        p.coeff k*∑ A : GramMinimalConfiguration k,
          if GramPureCoreSourceSlice (r+1) A.1 then gramMinimalColorWeight A d m else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k≤2*(N+1):=by have hh:=Finset.mem_range.mp hk;omega
      rw [gramActualPurePositiveTraceMoment_eq_slices k N d m hk',Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r=0 <;> simp [hr]
    _=∑ r∈Finset.range (N+1),∑ k∈Finset.range (p.natDegree+1),if r=0 then 0 else
        p.coeff k*∑ A : GramMinimalConfiguration k,
          if GramPureCoreSourceSlice (r+1) A.1 then gramMinimalColorWeight A d m else 0 :=
      Finset.sum_comm
    _=_:=by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r=0
      · simp only [ite_eq_left hr,Finset.sum_const_zero]
      · simp only [ite_eq_right hr,gramActualPureSliceFunctional]

 theorem gramActualPurePositiveDetectorMoment_abs_le (n d m : ℕ)
    (hd : 1 < d) (hm : 0 < m) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (hγ : 0<γ) (hγa : γ≤ gramFiniteFeatureScale d) :
    |gramActualPurePositivePolynomialMoment d m
      ((MPInverse.finiteMPOrthogonal (gramFiniteFeatureScale d) γ (n+1))^2)|≤
      8*((n+1 : ℕ) : ℝ)^2*((4*n+4 : ℕ) : ℝ)^4*(gramFiniteFeatureScale d*γ)^(n+1) := by
  have ha : gramFiniteFeatureScale d≠0 := by linarith
  rw [gramActualPurePositivePolynomialMoment_eq_slices n d m _
    (le_of_eq (MPInverse.finiteMPOrthogonal_square_natDegree ha γ (n+1)))]
  exact gramActualPureSliceFunctional_detector_sum_abs_le n d m hd hm hcal hγ hγa

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `detector_ratio` -/

section

/-! # The literal pure sector pays an inverse-square probability cost

The exact signed original-family detector is bounded before normalizing.
The logarithmic detector gain then absorbs its fixed polynomial loss.
-/

open Filter Topology Asymptotics Polynomial
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

 theorem gramActualPurePositiveDetectorMoment_abs_le_degree (n d m : ℕ)
    (hn : 1 ≤ n) (hd : 1 < d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 0 < γ)
    (hγa : γ ≤ gramFiniteFeatureScale d) :
    |gramActualPurePositivePolynomialMoment d m
      ((finiteMPOrthogonal (gramFiniteFeatureScale d) γ n)^2)|≤
      2048*(n : ℝ)^6*(gramFiniteFeatureScale d*γ)^n := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have h:=gramActualPurePositiveDetectorMoment_abs_le j d m hd hm hcal hγ hγa
  simp only [Nat.succ_eq_add_one] at *
  convert h using 1
  push_cast
  ring

 theorem gramPureDetector_log_gain {d n : ℕ} (hd : 1 ≤ d)
    (hn : 5005*Real.log (d : ℝ) ≤ n) :
    (d : ℝ)^10 ≤ (1001/1000 : ℝ)^(2*n) := by
  have hd1 : (1 : ℝ) ≤ d:=by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d:=by linarith
  have hlog:=Real.log_nonneg hd1
  have hgain:=finite_mp_log_detector_gain
  have hgain0 : 0 ≤ Real.log (1001/1000 : ℝ):=by linarith
  have hexp : Real.log (d : ℝ)*10≤
      Real.log (1001/1000 : ℝ)*((2*n : ℕ) : ℝ) := by
    have h1:=mul_le_mul_of_nonneg_right hn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hgain0)
    have h2:=mul_le_mul_of_nonneg_right hgain (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10010) hlog)
    push_cast
    nlinarith only [h1,h2]
  calc
    _=Real.exp (Real.log (d : ℝ)*10):=by
      rw [←Real.rpow_natCast,Real.rpow_def_of_pos hd0]
      norm_num
    _ ≤ Real.exp (Real.log (1001/1000 : ℝ)*((2*n : ℕ) : ℝ)):=Real.exp_le_exp.mpr hexp
    _=_:=by rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1001/1000)]

 theorem gramPureDetector_polynomial_ratio_le {d n : ℕ} (hd : 2000 ≤ d)
    (hn : n ≤ d) (hlarge : 5005*Real.log (d : ℝ) ≤ n) :
    2048*(n : ℝ)^6/(1001/1000 : ℝ)^(2*n) ≤ 1/(16*(d : ℝ)^2) := by
  have hdR : (2000 : ℝ) ≤ d:=by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d:=by linarith
  have hnd : (n : ℝ) ≤ d:=by exact_mod_cast hn
  have hn6:=pow_le_pow_left₀ (Nat.cast_nonneg n) hnd 6
  have hden:=gramPureDetector_log_gain (by omega : 1 ≤ d) hlarge
  have hd2 : (32768 : ℝ) ≤ (d : ℝ)^2:=by nlinarith
  calc
    _ ≤ 2048*(d : ℝ)^6/(d : ℝ)^10:=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn6 (by norm_num))
        (pow_pos hd0 _) hden
    _ ≤ _:=by
      apply (div_le_div_iff₀ (pow_pos hd0 _) (by positivity : (0 : ℝ) < 16*(d : ℝ)^2)).mpr
      have hh:=mul_le_mul_of_nonneg_right hd2 (pow_nonneg hd0.le 8)
      nlinarith only [hh,show (d : ℝ)^2*(d : ℝ)^8=(d : ℝ)^10 by ring]

 theorem gramActualPurePositiveDetector_ratio_le {d m n : ℕ} (hd : 2000 ≤ d)
    (hm : 0 < m) (hn : 1 ≤ n) (hnd : n ≤ d)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hlarge : 5005*Real.log (d : ℝ) ≤ n) :
    |gramActualPurePositivePolynomialMoment d m
      ((finiteMPOrthogonal (gramFiniteFeatureScale d) γ n)^2)|/
      ((gramFiniteFeatureScale d*γ)^n*(1001/1000 : ℝ)^(2*n))≤
      1/(16*(d : ℝ)^2) := by
  have hp:=finite_mp_scale_parameters hd hγ0 hγ1
  have hγ : 0 < γ:=by linarith
  have hγa : γ ≤ gramFiniteFeatureScale d:=by
    have hh:=hp.2.2.1
    change 1-gramFiniteFeatureScale d ≤ 1/2000 at hh
    linarith
  have hA : 0 < (gramFiniteFeatureScale d*γ)^n:=pow_pos (mul_pos hp.1 hγ) _
  have hr : 0 < (1001/1000 : ℝ)^(2*n):=by positivity
  calc
    _ ≤ (2048*(n : ℝ)^6*(gramFiniteFeatureScale d*γ)^n)/
        ((gramFiniteFeatureScale d*γ)^n*(1001/1000 : ℝ)^(2*n)):=
      div_le_div_of_nonneg_right
        (gramActualPurePositiveDetectorMoment_abs_le_degree n d m hn (by omega) hm hcal hγ hγa)
        (mul_pos hA hr).le
    _=2048*(n : ℝ)^6/(1001/1000 : ℝ)^(2*n):=by field_simp
    _ ≤ _:=gramPureDetector_polynomial_ratio_le hd hnd hlarge

 theorem eventually_gramActualPurePositiveDetector_ratio_le (K : ℝ) :
    ∀ᶠ d : ℕ in atTop,∀ (m n : ℕ) (γ : ℝ),0 < m → 1 ≤ n →
      2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4 ≤ γ → γ ≤ 3/4 →
      5005*Real.log (d : ℝ) ≤ n → (n : ℝ) ≤ K*Real.log (d : ℝ) →
      |gramActualPurePositivePolynomialMoment d m
        ((finiteMPOrthogonal (gramFiniteFeatureScale d) γ n)^2)|/
        ((gramFiniteFeatureScale d*γ)^n*(1001/1000 : ℝ)^(2*n))≤
        1/(16*(d : ℝ)^2) := by
  have hsmall:=((Real.isLittleO_log_id_atTop.const_mul_left K).comp_tendsto
    tendsto_natCast_atTop_atTop).eventuallyLE
  filter_upwards [eventually_ge_atTop (2000 : ℕ),hsmall] with d hd hs m n γ hm hn hcal hγ0 hγ1 hl hu
  have hnd : n ≤ d:=by
    have hd0 : (0 : ℝ) ≤ d:=Nat.cast_nonneg d
    have hs' : K*Real.log (d : ℝ) ≤ d:=by
      exact (le_abs_self _).trans (by simpa only [Function.comp_def,id_eq,Real.norm_eq_abs,abs_of_nonneg hd0] using hs)
    exact_mod_cast hu.trans hs'
  exact gramActualPurePositiveDetector_ratio_le hd hm hn hnd hcal hγ0 hγ1 hl

end EllipsoidFitting.Graph.CompressedLiftGram

end
