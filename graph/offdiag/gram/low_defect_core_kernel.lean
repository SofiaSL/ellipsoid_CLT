import graph.offdiag.gram.pure.prefix_decoder_exists
import graph.offdiag.gram.independent.cycle_decoder
import graph.offdiag.gram.core.card_slice_kernel
import graph.offdiag.gram.all.core_normalization_exists
import graph.offdiag.gram.defect_tail_split

/-!
# Low defect core kernel

This module collects the following parts, each in its own section:

- `ascending_cycle_decoder`: Ascending independent cycles cover the complete actual rooted family
- `low_defect_core_kernel`: The literal low-defect polynomial sum over actual all-core kernels
-/

/-! ## `ascending_cycle_decoder` -/

section

/-! # Ascending independent cycles cover the complete actual rooted family

The code retains the original bare orientation and chronological gap
records. Every output is a genuine minimum with actual deficit two and
exact finite weight. The actual original inverse induction proves full
coverage of the rooted pure family. Exact family equality additionally
requires injectivity; no signed original-family sum is inferred here.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramAscendingGapArrayInsert_source_rank (ell r n : ℕ) (hell : 0< ell)
    (hr : r≤2*ell) (C : GramIndependentGapArray r n) (B : GramBareCycleConfiguration ell)
    (hA : GramPureRootedSourceSlice ell
      (gramAscendingGapArrayInsert r n (by omega) hr C (gramBareCycleBase ell B)))
    (j : Fin (2*ell)) :
    (gramPureSourceOrderEmbedding
      (gramAscendingGapArrayInsert r n (by omega) hr C (gramBareCycleBase ell B)) hA j).val=
      gramOrderedGapArraySourceMap r n C j.val := by
  let A:=gramAscendingGapArrayInsert r n (by omega : 0<2*ell) hr C (gramBareCycleBase ell B)
  have hs : gramIntrinsicCoreSourcePorts A.1=
      Finset.univ.image (gramOrderedGapArraySourceEmbedding r n hr C) := by
    rw [gramAscendingGapArrayInsert_source_image r n (by omega) hr C (gramBareCycleBase ell B)
      ell (gramBareCycleBase_pure_root ell hell B),gramBareCycleBase_sources]
  have hf : (fun x=>gramOrderedGapArraySourceEmbedding r n hr C x)=
      gramPureSourceOrderEmbedding A hA := by
    apply Finset.orderEmbOfFin_unique hA.1.2
    · intro x
      rw [hs]
      exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
    · exact gramOrderedGapArraySourceEmbedding_strictMono r n hr C
  exact (congrArg Fin.val (congrFun hf j)).symm

 theorem gramAscendingGapArrayInsert_adjacent_sources (ell r n : ℕ) (hell : 0< ell)
    (hr : r<2*ell) (C : GramIndependentGapArray r n) (B : GramBareCycleConfiguration ell) :
    let A:=gramAscendingGapArrayInsert r n (by omega : 0<2*ell) (by omega) C (gramBareCycleBase ell B)
    let i : Fin (2*ell+n):=⟨r+n,by omega⟩
    i∈gramIntrinsicCoreSourcePorts A.1 ∧
      OriginalEstimatesProof.nextIndex i∈gramIntrinsicCoreSourcePorts A.1 := by
  let A:=gramAscendingGapArrayInsert r n (by omega : 0<2*ell) (by omega) C (gramBareCycleBase ell B)
  let i : Fin (2*ell+n):=⟨r+n,by omega⟩
  have hA : GramPureRootedSourceSlice ell A:=gramAscendingGapArrayInsert_pure_root r n
    (by omega) (by omega) C (gramBareCycleBase ell B) ell (gramBareCycleBase_pure_root ell hell B)
  have hsi (j : Fin (2*ell)) (hj : r≤ j.val) :
      (gramPureSourceOrderEmbedding A hA j).val=j.val+n := by
    rw [gramAscendingGapArrayInsert_source_rank ell r n hell (by omega) C B hA j]
    exact gramOrderedGapArraySourceMap_above r n C j.val hj
  have hi : gramPureSourceOrderEmbedding A hA ⟨r,hr⟩=i:=Fin.ext (hsi ⟨r,hr⟩ le_rfl)
  constructor
  · have hmem : i∈gramIntrinsicCoreSourcePorts A.1 :=
      hi ▸ gramPureSourceOrderEmbedding_mem A hA ⟨r,hr⟩
    exact hmem
  · by_cases hn : r+1<2*ell
    · have he : OriginalEstimatesProof.nextIndex i=gramPureSourceOrderEmbedding A hA ⟨r+1,hn⟩ := by
        apply Fin.ext
        change (r+n+1)%(2*ell+n)=(gramPureSourceOrderEmbedding A hA ⟨r+1,hn⟩).val
        have hnext : (gramPureSourceOrderEmbedding A hA ⟨r+1,hn⟩).val=(r+1)+n :=
          hsi ⟨r+1,hn⟩ (Nat.le_succ r)
        rw [Nat.mod_eq_of_lt (by omega : r+n+1<2*ell+n),hnext]
        omega
      exact he.symm ▸ gramPureSourceOrderEmbedding_mem A hA ⟨r+1,hn⟩
    · obtain ⟨z,hz0,hz⟩:=hA.2
      have he : OriginalEstimatesProof.nextIndex i=z := by
        apply Fin.ext
        change (r+n+1)%(2*ell+n)=z.val
        rw [show r+n+1=2*ell+n by omega,Nat.mod_self,hz0]
      exact he.symm ▸ hz

 theorem gramAscendingGapArrayInsert_equal_head_length (ell r n : ℕ) (hell : 0< ell)
    (hr : r+1≤2*ell) (C D : GramIndependentGapArray (r+1) n)
    (B R : GramBareCycleConfiguration ell)
    (he : gramAscendingGapArrayInsert (r+1) n (by omega) hr C (gramBareCycleBase ell B)=
      gramAscendingGapArrayInsert (r+1) n (by omega) hr D (gramBareCycleBase ell R)) : C.1.val=D.1.val := by
  let F:=gramOrderedGapArraySourceEmbedding (r+1) n hr C
  let G:=gramOrderedGapArraySourceEmbedding (r+1) n hr D
  have hC : gramIntrinsicCoreSourcePorts
      (gramAscendingGapArrayInsert (r+1) n (by omega) hr C (gramBareCycleBase ell B)).1=
        Finset.univ.image F := by
    rw [gramAscendingGapArrayInsert_source_image (r+1) n (by omega) hr C (gramBareCycleBase ell B)
      ell (gramBareCycleBase_pure_root ell hell B),gramBareCycleBase_sources]
  have hD : gramIntrinsicCoreSourcePorts
      (gramAscendingGapArrayInsert (r+1) n (by omega) hr D (gramBareCycleBase ell R)).1=
        Finset.univ.image G := by
    rw [gramAscendingGapArrayInsert_source_image (r+1) n (by omega) hr D (gramBareCycleBase ell R)
      ell (gramBareCycleBase_pure_root ell hell R),gramBareCycleBase_sources]
  have himage : Finset.univ.image F=Finset.univ.image G:=hC.symm.trans
    ((congrArg (fun A : GramMinimalConfiguration (2*ell+n)=>gramIntrinsicCoreSourcePorts A.1) he).trans hD)
  have hc : (Finset.univ.image F).card=2*ell := by
    rw [Finset.card_image_of_injective _ F.injective,Finset.card_univ,Fintype.card_fin]
  have hF : (fun j=>F j)=(Finset.univ.image F).orderEmbOfFin hc:=
    Finset.orderEmbOfFin_unique hc (fun j=>Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
      (gramOrderedGapArraySourceEmbedding_strictMono (r+1) n hr C)
  have hG : (fun j=>G j)=(Finset.univ.image F).orderEmbOfFin hc := by
    apply Finset.orderEmbOfFin_unique hc
    · intro j
      rw [himage]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    · exact gramOrderedGapArraySourceEmbedding_strictMono (r+1) n hr D
  have hval:=congrArg Fin.val (congrFun (hF.trans hG.symm) (⟨r,by omega⟩ : Fin (2*ell)))
  change gramOrderedGapArraySourceMap (r+1) n C r=gramOrderedGapArraySourceMap (r+1) n D r at hval
  rw [gramOrderedGapArraySourceMap_last,gramOrderedGapArraySourceMap_last] at hval
  have hc':=C.1.isLt
  have hd':=D.1.isLt
  omega

 noncomputable def gramAscendingCycleDecode (ell n : ℕ) (hell : 2≤ ell)
    (C : GramIndependentDecoratedCycle ell n) : GramMinimalConfiguration (2*ell+n) :=
  gramAscendingGapArrayInsert (2*ell) n (by omega) le_rfl C.2
    (gramBareCycleBase ell (gramBareCycleConfigurationOfOrientation ell hell C.1))

 theorem gramAscendingCycleDecode_deficit (ell n : ℕ) (hell : 2≤ ell)
    (C : GramIndependentDecoratedCycle ell n) :
    gramDimensionDeficit (gramAscendingCycleDecode ell n hell C).1=2 := by
  rw [gramAscendingCycleDecode,gramAscendingGapArrayInsert_deficit,
    gramBareCycleBase,gramMinimalConfigurationLengthEquiv_deficit]
  exact gramBareCyclePattern_deficit ell (by omega) C.1

 theorem gramAscendingCycleDecode_pure_root (ell n : ℕ) (hell : 2≤ ell)
    (C : GramIndependentDecoratedCycle ell n) :
    GramPureRootedSourceSlice ell (gramAscendingCycleDecode ell n hell C) := by
  unfold gramAscendingCycleDecode
  apply gramAscendingGapArrayInsert_pure_root
  exact gramBareCycleBase_pure_root ell (by omega) _

 theorem gramAscendingCycleDecode_weight (ell n : ℕ) (hell : 2≤ ell)
    (C : GramIndependentDecoratedCycle ell n) (d m : ℕ) :
    gramMinimalColorWeight (gramAscendingCycleDecode ell n hell C) d m=
      gramIndependentDecoratedCycleWeight ell n d m C := by
  rw [gramAscendingCycleDecode,gramAscendingGapArrayInsert_weight,
    gramBareCycleBase,gramMinimalConfigurationLengthEquiv_weight,gramMinimalColorWeight_eq_generated]
  change gramIndependentGapArrayWeight d m (2*ell) n C.2*
    gramGeneratedColorWeight (gramBareCycleRawPairing ell C.1) d m=_
  unfold gramIndependentDecoratedCycleWeight
  ring

 theorem gramAscendingCycleDecode_weight_sum (ell n : ℕ) (hell : 2≤ ell) (d m : ℕ) :
    (∑ C : GramIndependentDecoratedCycle ell n,
      gramMinimalColorWeight (gramAscendingCycleDecode ell n hell C) d m)=
      PowerSeries.coeff (n+2*ell) (gramIndependentCycleWeightSeries ell d m) := by
  calc
    _=∑ C : GramIndependentDecoratedCycle ell n,
        gramMinimalColorWeight (gramIndependentCycleDecode ell n hell C) d m := by
      apply Finset.sum_congr rfl
      intro C _
      rw [gramAscendingCycleDecode_weight,gramIndependentCycleDecode_weight]
    _=_:=gramIndependentCycleDecode_weight_sum ell n hell d m

 theorem exists_gramAscendingCycleDecode (ell n : ℕ) (hell : 2≤ ell)
    (A : GramMinimalConfiguration (2*ell+n)) (hA : GramPureRootedSourceSlice ell A) :
    ∃ C : GramIndependentDecoratedCycle ell n,gramAscendingCycleDecode ell n hell C=A := by
  obtain ⟨G,B,h⟩:=exists_gramAscendingGapArrayInsert ell (2*ell) n (by omega) le_rfl A
    ((gramPureSourcePrefix_full ell n A).mpr hA)
  refine ⟨(gramBareCycleOrientationCode ell hell B,G),?_⟩
  unfold gramAscendingCycleDecode
  rw [gramBareCycleConfiguration_reconstruct ell hell B]
  exact h

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `low_defect_core_kernel` -/

section

/-! # The literal low-defect polynomial sum over actual all-core kernels

Positive deficit has a nonempty actual source set. Exact source-count
partitioning and the already proved actual family bijection reorganize
the original finite-label polynomial moment without changing any sign.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramIntrinsicCoreSourcePorts_card_pos_of_positive_deficit {k : ℕ}
    (A : GramMinimalConfiguration k) (hk : 0 < k) (hδ : 0 < gramDimensionDeficit A.1) :
    0 < (gramIntrinsicCoreSourcePorts A.1).card := by
  obtain ⟨R,_hraw,hs,_hdef⟩:=exists_gramAllCoreNormalizationCode k A.1 A.2.val A.2.property hk hδ
  rw [hs,Finset.card_image_of_injective _ R.terminalSourceEmbedding.injective]
  simpa only [Finset.card_univ,Fintype.card_fin] using R.terminalLength_pos

 theorem gramLowDefectIndicator_eq_core_slices {k N : ℕ} (A : GramMinimalConfiguration k)
    (hk : 0 < k) (hN : k ≤ N) (D : ℕ) (w : ℝ) :
    (if 0 < gramDimensionDeficit A.1 ∧ gramDimensionDeficit A.1 < (D : ℤ) then w else 0)=
      ∑r∈Finset.range N,if GramCoreSourceCardSlice (r+1) A.1 then
        (if 0 < gramDimensionDeficit A.1 ∧ gramDimensionDeficit A.1 < (D : ℤ) then w else 0) else 0 := by
  by_cases hp : 0 < gramDimensionDeficit A.1 ∧ gramDimensionDeficit A.1 < (D : ℤ)
  · have hs:=gramIntrinsicCoreSourcePorts_card_pos_of_positive_deficit A hk hp.1
    have hb:=Finset.card_le_card (Finset.subset_univ (gramIntrinsicCoreSourcePorts A.1))
    simp only [Finset.card_univ,Fintype.card_fin] at hb
    let r:=(gramIntrinsicCoreSourcePorts A.1).card-1
    have hr : r∈Finset.range N:=Finset.mem_range.mpr (by dsimp [r];omega)
    have hc : GramCoreSourceCardSlice (r+1) A.1:=by
      unfold GramCoreSourceCardSlice
      dsimp [r]
      omega
    rw [ite_eq_left hp]
    symm
    calc
      _=(if GramCoreSourceCardSlice (r+1) A.1 then w else 0):=by
        apply Finset.sum_eq_single r
        · intro j _ hj
          rw [ite_eq_right]
          intro hcj
          change (gramIntrinsicCoreSourcePorts A.1).card=j+1 at hcj
          have he : j=r:=by dsimp [r];omega
          exact hj he
        · intro hn
          exact False.elim (hn hr)
      _=w:=ite_eq_left hc
  · simp only [ite_eq_right hp,ite_self,Finset.sum_const_zero]

 theorem gramFiniteLowPositiveDefectTraceMoment_eq_core_slices (k N d m D : ℕ) (hN : k ≤ N) :
    gramFiniteLowPositiveDefectTraceMoment k d m D=
      ∑r∈Finset.range N,∑A : GramMinimalConfiguration k,
        if GramCoreSourceCardSlice (r+1) A.1 then
          (if 0 < gramDimensionDeficit A.1 ∧ gramDimensionDeficit A.1 < (D : ℤ)
            then gramMinimalColorWeight A d m else 0) else 0 := by
  by_cases hk : k=0
  · subst k
    rw [gramFiniteLowPositiveDefectTraceMoment,ite_eq_left rfl]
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
  · rw [gramFiniteLowPositiveDefectTraceMoment,ite_eq_right hk]
    calc
      _=∑A : GramMinimalConfiguration k,∑r∈Finset.range N,
          if GramCoreSourceCardSlice (r+1) A.1 then
            (if 0 < gramDimensionDeficit A.1 ∧ gramDimensionDeficit A.1 < (D : ℤ)
              then gramMinimalColorWeight A d m else 0) else 0:=by
        apply Finset.sum_congr rfl
        intro A _
        exact gramLowDefectIndicator_eq_core_slices A (by omega) hN D _
      _=_:=Finset.sum_comm

 theorem gramFiniteLowPositiveDefectPolynomialMoment_eq_core_slice_functionals
    (N d m D : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ N) :
    gramFiniteLowPositiveDefectPolynomialMoment d m D p=
      ∑r∈Finset.range N,gramActualCoreCardSliceFunctional (r+1) d m
        (fun δ=>if 0 < δ ∧ δ < (D : ℤ) then 1 else 0) p := by
  unfold gramFiniteLowPositiveDefectPolynomialMoment gramActualCoreCardSliceFunctional
  calc
    _=∑k∈Finset.range (p.natDegree+1),∑r∈Finset.range N,
        p.coeff k*∑A : GramMinimalConfiguration k,
          if GramCoreSourceCardSlice (r+1) A.1 then
            (if 0 < gramDimensionDeficit A.1 ∧ gramDimensionDeficit A.1 < (D : ℤ)
              then gramMinimalColorWeight A d m else 0) else 0:=by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ N:=by have hh:=Finset.mem_range.mp hk;omega
      rw [gramFiniteLowPositiveDefectTraceMoment_eq_core_slices k N d m D hkn,Finset.mul_sum]
    _=∑r∈Finset.range N,∑k∈Finset.range (p.natDegree+1),
        p.coeff k*∑A : GramMinimalConfiguration k,
          if GramCoreSourceCardSlice (r+1) A.1 then
            (if 0 < gramDimensionDeficit A.1 ∧ gramDimensionDeficit A.1 < (D : ℤ)
              then gramMinimalColorWeight A d m else 0) else 0:=Finset.sum_comm
    _=_:=by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      apply Finset.sum_congr rfl
      intro A _
      by_cases hs : GramCoreSourceCardSlice (r+1) A.1
      · rw [ite_eq_left hs,ite_eq_left hs]
        split_ifs <;> simp_all
      · simp only [ite_eq_right hs]

 theorem gramFiniteLowPositiveDefectPolynomialMoment_eq_actual_core_kernels
    (d m D : ℕ) (p : ℝ[X]) :
    gramFiniteLowPositiveDefectPolynomialMoment d m D p=
      ∑r∈Finset.range p.natDegree,∑B : GramActualAllCoreConfiguration (r+1),
        (if 0 < gramDimensionDeficit B.val.1 ∧ gramDimensionDeficit B.val.1 < (D : ℤ)
          then gramMinimalColorWeight B.val d m else 0)/((r+1 : ℕ) : ℝ)*
          gramActualCoreRootKernelFunctional B.val d m p := by
  rw [gramFiniteLowPositiveDefectPolynomialMoment_eq_core_slice_functionals
    p.natDegree d m D p le_rfl]
  apply Finset.sum_congr rfl
  intro r _
  rw [gramActualCoreCardSliceFunctional_eq_kernel (r+1) d m (by omega)]
  apply Finset.sum_congr rfl
  intro B _
  split_ifs <;> simp_all

end EllipsoidFitting.Graph.CompressedLiftGram

end
