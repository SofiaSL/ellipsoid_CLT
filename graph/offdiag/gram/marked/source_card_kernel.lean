import graph.offdiag.gram.core.card_slice_kernel
import graph.offdiag.gram.tagged.short_core_mass
import graph.offdiag.gram.actual.marked_core_kernel

/-!
# Source card kernel

This module collects the following parts, each in its own section:

- `kernel_tag_root`: A single genuine attachment tag roots the whole signed core kernel
- `source_card_kernel`: Exact marked source slices retain the whole signed kernel
-/

/-! ## `kernel_tag_root` -/

section

/-! # A single genuine attachment tag roots the whole signed core kernel

Actual cyclic invariance includes the whole signed polynomial functional.
The source-root denominator cancels against nonfree cyclic rooting at a
surviving literal tag. No contraction acquires a new positional address.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem gramIntrinsicCoveredEdges_card_rotate {q : ℕ} (B : GramMinimalConfiguration q) (s : Fin q) :
    (gramIntrinsicCoveredEdges (gramMinimalRotate s B).1).card=(gramIntrinsicCoveredEdges B.1).card := by
  let E : {j : Fin q // j∈gramIntrinsicCoveredEdges (B.1.cyclicReindex (finCycle s))} ≃
      {j : Fin q // j∈gramIntrinsicCoveredEdges B.1}:=
    Equiv.subtypeEquiv (finCycle s)
      (fun j=>gramIntrinsicCoveredEdges_cyclic_mem B.1 (finCycle s) (finCycle_nextIndex s) j)
  change (gramIntrinsicCoveredEdges (B.1.cyclicReindex (finCycle s))).card=
    (gramIntrinsicCoveredEdges B.1).card
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr E

 theorem gramActualCoreDecorationSeries_rotate {q : ℕ} (B : GramMinimalConfiguration q)
    (s : Fin q) (d m : ℕ) :
    gramActualCoreDecorationSeries (gramMinimalRotate s B) d m=gramActualCoreDecorationSeries B d m := by
  unfold gramActualCoreDecorationSeries
  rw [gramIntrinsicCoveredEdges_card_rotate]

 theorem gramActualCoreRootKernelFunctional_rotate {q : ℕ} (B : GramMinimalConfiguration q)
    (s : Fin q) (d m : ℕ) (p : ℝ[X]) :
    gramActualCoreRootKernelFunctional (gramMinimalRotate s B) d m p=
      gramActualCoreRootKernelFunctional B d m p := by
  unfold gramActualCoreRootKernelFunctional
  rw [gramActualCoreDecorationSeries_rotate]

 theorem gramActualAllCore_rotate_iff {q : ℕ} (B : GramMinimalConfiguration q) (s : Fin q) :
    (∀v : GramIntrinsicDamagedVertex (gramMinimalRotate s B).1,
      GramIntrinsicBridgeCore (gramMinimalRotate s B).1 v) ↔
    (∀v : GramIntrinsicDamagedVertex B.1,GramIntrinsicBridgeCore B.1 v) := by
  let E:=gramIntrinsicDamagedVertexCyclicEquiv B.1 (finCycle s) (finCycle_nextIndex s)
  constructor
  · intro h v
    obtain ⟨u,hu⟩:=E.surjective v
    rw [←hu]
    exact (gramIntrinsicBridgeCore_cyclic_iff B.1 (finCycle s) (finCycle_nextIndex s) u).mp (h u)
  · intro h v
    exact (gramIntrinsicBridgeCore_cyclic_iff B.1 (finCycle s) (finCycle_nextIndex s) v).mpr (h (E v))

 theorem gramIntrinsicCoreAttachments_nonempty_rotate_iff {q : ℕ}
    (B : GramMinimalConfiguration q) (s : Fin q) :
    (gramIntrinsicCoreAttachments (gramMinimalRotate s B).1).Nonempty ↔
      (gramIntrinsicCoreAttachments B.1).Nonempty := by
  have hc : (gramIntrinsicCoreAttachments (gramMinimalRotate s B).1).card=
      (gramIntrinsicCoreAttachments B.1).card := by
    change (gramIntrinsicCoreAttachments (B.1.cyclicReindex (finCycle s))).card=
      (gramIntrinsicCoreAttachments B.1).card
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
      Nat.card_congr (gramIntrinsicCoreAttachmentCyclicEquiv B.1 (finCycle s) (finCycle_nextIndex s))
  rw [←Finset.card_pos,←Finset.card_pos,hc]

 noncomputable def gramActualMarkedCoreKernelWeight (q d m : ℕ) (Φ : ℤ → ℝ) (p : ℝ[X])
    (B : GramMinimalConfiguration q) : ℝ :=
  if (∀v : GramIntrinsicDamagedVertex B.1,GramIntrinsicBridgeCore B.1 v) ∧
      (gramIntrinsicCoreAttachments B.1).Nonempty then
    Φ (gramDimensionDeficit B.1)*gramMinimalColorWeight B d m*
      gramActualCoreRootKernelFunctional B d m p else 0

 theorem gramActualMarkedCoreKernelWeight_rotate (q d m : ℕ) (Φ : ℤ → ℝ) (p : ℝ[X])
    (B : GramMinimalConfiguration q) (s : Fin q) :
    gramActualMarkedCoreKernelWeight q d m Φ p (gramMinimalRotate s B)=
      gramActualMarkedCoreKernelWeight q d m Φ p B := by
  have hP := and_congr (gramActualAllCore_rotate_iff B s)
    (gramIntrinsicCoreAttachments_nonempty_rotate_iff B s)
  unfold gramActualMarkedCoreKernelWeight
  by_cases h : (∀v : GramIntrinsicDamagedVertex B.1,GramIntrinsicBridgeCore B.1 v) ∧
      (gramIntrinsicCoreAttachments B.1).Nonempty
  · rw [ite_eq_left h,ite_eq_left (hP.mpr h),gramMinimalRotate_colorWeight,
      gramActualCoreRootKernelFunctional_rotate]
    change Φ (gramDimensionDeficit (B.1.cyclicReindex (finCycle s)))*
      gramMinimalColorWeight B d m*gramActualCoreRootKernelFunctional B d m p= _
    rw [gramDimensionDeficit_cyclicReindex]
  · rw [ite_eq_right h,ite_eq_right (fun h'=>h (hP.mp h'))]

 theorem gramActualMarkedCoreKernelWeight_nonzero_tags (q d m : ℕ) (hq : 0 < q)
    (Φ : ℤ → ℝ) (p : ℝ[X]) (B : GramMinimalConfiguration q)
    (hB : gramActualMarkedCoreKernelWeight q d m Φ p B≠0) :
    0 < Nat.card (GramIntrinsicTaggedCorePort B.1) := by
  have h : (∀v : GramIntrinsicDamagedVertex B.1,GramIntrinsicBridgeCore B.1 v) ∧
      (gramIntrinsicCoreAttachments B.1).Nonempty := by
    by_contra hn
    exact hB (ite_eq_right hn)
  exact gramIntrinsicTaggedCorePort_card_pos B.1 B.2.val
    (congrArg GramWickPattern.coordinate B.2.property) hq h.2

 theorem gramActualMarkedCoreKernel_root_at_tag (q d m : ℕ) (hq : 0 < q)
    (Φ : ℤ → ℝ) (p : ℝ[X]) :
    (∑B : GramMinimalConfiguration q,gramActualMarkedCoreKernelWeight q d m Φ p B)/(q : ℝ)=
      letI : NeZero q:=NeZero.of_pos hq
      ∑X : GramActualTaggedRootConfiguration q,
        gramActualMarkedCoreKernelWeight q d m Φ p X.1/
          (Nat.card (GramIntrinsicTaggedCorePort X.1.1) : ℝ) := by
  let : NeZero q:=NeZero.of_pos hq
  have he:=gram_actual_tagged_invariant_weight_eq_tagged_family
    (gramActualMarkedCoreKernelWeight q d m Φ p)
    (gramActualMarkedCoreKernelWeight_rotate q d m Φ p)
    (gramActualMarkedCoreKernelWeight_nonzero_tags q d m hq Φ p)
  have hq0 : (q : ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hq)
  rw [he]
  exact mul_div_cancel_left₀ _ hq0

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `source_card_kernel` -/

section

/-! # Exact marked source slices retain the whole signed kernel

The mark test is the actual nonempty enriched attachment set. Its
invariance and the actual decoder's attachment equivalences identify the
whole finite marked family, before a polynomial coefficient is bounded.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramCoreCardSlice_invariant_weight_eq_rooted {k : ℕ} [NeZero k]
    (q : ℕ) (hq : 0 < q) (w : GramMinimalConfiguration k → ℝ)
    (hw : ∀(A : GramMinimalConfiguration k) (s : Fin k),w (gramMinimalRotate s A)=w A) :
    (∑A : GramMinimalConfiguration k,if GramCoreSourceCardSlice q A.1 then w A else 0)=
      ((k : ℝ)/(q : ℝ))*∑A : GramMinimalConfiguration k,
        if GramCoreSourceCardSlice q A.1 ∧ (0 : Fin k)∈gramIntrinsicCoreSourcePorts A.1 then w A else 0 := by
  have hc:=gram_actual_cyclic_invariant_weight_root_count
    (gramCoreCardSliceSourceMarks (k:=k) q) (gramCoreCardSliceSourceMarks_cyclic q) w hw
  have he : (q : ℝ)*(∑A : GramMinimalConfiguration k,
      if GramCoreSourceCardSlice q A.1 then w A else 0)=
      (k : ℝ)*∑A : GramMinimalConfiguration k,
        if GramCoreSourceCardSlice q A.1 ∧ (0 : Fin k)∈gramIntrinsicCoreSourcePorts A.1 then w A else 0:=by
    calc
      _=∑A : GramMinimalConfiguration k,(gramCoreCardSliceSourceMarks q A).card*w A:=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro A _
        by_cases h : GramCoreSourceCardSlice q A.1
        · change (gramIntrinsicCoreSourcePorts A.1).card=q at h
          simp only [gramCoreCardSliceSourceMarks,GramCoreSourceCardSlice,h,ite_true]
        · simp only [gramCoreCardSliceSourceMarks,ite_eq_right h,Finset.card_empty,
            Nat.cast_zero,zero_mul,mul_zero]
      _=_:=by
        rw [hc]
        congr 1
        apply Finset.sum_congr rfl
        intro A _
        by_cases h : GramCoreSourceCardSlice q A.1 <;> simp [gramCoreCardSliceSourceMarks,h]
  have hq0 : (q : ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hq)
  apply mul_left_cancel₀ hq0
  rw [he]
  field_simp [hq0]

 noncomputable def gramActualMarkedDeficitWeight {k : ℕ} (d m : ℕ) (Φ : ℤ → ℝ)
    (A : GramMinimalConfiguration k) : ℝ :=
  if (gramIntrinsicCoreAttachments A.1).Nonempty then
    Φ (gramDimensionDeficit A.1)*gramMinimalColorWeight A d m else 0

 theorem gramActualMarkedDeficitWeight_rotate {k : ℕ} (d m : ℕ) (Φ : ℤ → ℝ)
    (A : GramMinimalConfiguration k) (s : Fin k) :
    gramActualMarkedDeficitWeight d m Φ (gramMinimalRotate s A)=gramActualMarkedDeficitWeight d m Φ A := by
  unfold gramActualMarkedDeficitWeight
  by_cases h : (gramIntrinsicCoreAttachments A.1).Nonempty
  · rw [ite_eq_left h,ite_eq_left ((gramIntrinsicCoreAttachments_nonempty_rotate_iff A s).mpr h)]
    exact gramMinimalRotate_deficit_colorWeight Φ A s d m
  · rw [ite_eq_right h,ite_eq_right (fun h'=>h ((gramIntrinsicCoreAttachments_nonempty_rotate_iff A s).mp h'))]

 theorem gramActualRootedCoreConfiguration_marked_kernel (q n d m : ℕ) (hq : 0 < q)
    (Φ : ℤ → ℝ) :
    (∑A : GramActualRootedCoreConfiguration q n,gramActualMarkedDeficitWeight d m Φ A.val)=
      ∑B : GramActualAllCoreConfiguration q,gramActualMarkedDeficitWeight d m Φ B.val*
        PowerSeries.coeff n (gramActualCoreDecorationSeries B.val d m) := by
  have h:=gramActualRootedCoreConfiguration_marked_weighted_kernel q n hq d m
    (fun δ t=>if 0 < t then Φ δ else 0)
  simpa only [gramActualMarkedDeficitWeight,Finset.card_pos,ite_mul,zero_mul] using h

 theorem gramMarkedCoreCardSlice_weighted_kernel (q n d m : ℕ) (hq : 0 < q) (Φ : ℤ → ℝ) :
    (∑A : GramMinimalConfiguration (q+n),if GramCoreSourceCardSlice q A.1 then
      gramActualMarkedDeficitWeight d m Φ A else 0)=
      (((q+n : ℕ) : ℝ)/(q : ℝ))*∑B : GramActualAllCoreConfiguration q,
        gramActualMarkedDeficitWeight d m Φ B.val*
          PowerSeries.coeff n (gramActualCoreDecorationSeries B.val d m) := by
  let : NeZero (q+n):=NeZero.of_pos (by omega : 0 < q+n)
  rw [gramCoreCardSlice_invariant_weight_eq_rooted q hq _
    (gramActualMarkedDeficitWeight_rotate d m Φ)]
  simp_rw [←gramRootedCoreSourceSlice_iff_zero_mem]
  have hs : (∑A : GramMinimalConfiguration (q+n),if GramRootedCoreSourceSlice q A then
      gramActualMarkedDeficitWeight d m Φ A else 0)=
      ∑A : GramActualRootedCoreConfiguration q n,gramActualMarkedDeficitWeight d m Φ A.val := by
    rw [←Finset.sum_filter]
    exact Finset.sum_subtype _ (p:=fun A : GramMinimalConfiguration (q+n)=>
      GramRootedCoreSourceSlice q A) (F:=inferInstance) (by simp) _
  rw [hs,gramActualRootedCoreConfiguration_marked_kernel q n d m hq Φ]

 theorem gramMarkedCoreCardSlice_weighted_kernel_all (q k d m : ℕ) (hq : 0 < q) (Φ : ℤ → ℝ) :
    (∑A : GramMinimalConfiguration k,if GramCoreSourceCardSlice q A.1 then
      gramActualMarkedDeficitWeight d m Φ A else 0)=
      ((k : ℝ)/(q : ℝ))*∑B : GramActualAllCoreConfiguration q,
        gramActualMarkedDeficitWeight d m Φ B.val*
          PowerSeries.coeff k ((PowerSeries.X : PowerSeries ℝ)^q*gramActualCoreDecorationSeries B.val d m) := by
  by_cases hqk : q ≤ k
  · obtain ⟨n,hn⟩:=Nat.exists_eq_add_of_le hqk
    have hk : k=q+n:=by omega
    subst k
    rw [gramMarkedCoreCardSlice_weighted_kernel q n d m hq Φ]
    congr 1
    apply Finset.sum_congr rfl
    intro B _
    rw [PowerSeries.coeff_X_pow_mul']
    simp only [show q ≤ q+n by omega,ite_true,Nat.add_sub_cancel_left]
  · have hl : (∑A : GramMinimalConfiguration k,if GramCoreSourceCardSlice q A.1 then
        gramActualMarkedDeficitWeight d m Φ A else 0)=0:=by
      apply Finset.sum_eq_zero
      intro A _
      rw [ite_eq_right]
      intro hA
      have hb:=Finset.card_le_card (Finset.subset_univ (gramIntrinsicCoreSourcePorts A.1))
      change (gramIntrinsicCoreSourcePorts A.1).card=q at hA
      rw [hA,Finset.card_univ,Fintype.card_fin] at hb
      exact hqk hb
    rw [hl]
    symm
    rw [Finset.sum_eq_zero,mul_zero]
    intro B _
    rw [PowerSeries.coeff_X_pow_mul',ite_eq_right hqk,mul_zero]

end EllipsoidFitting.Graph.CompressedLiftGram

end
