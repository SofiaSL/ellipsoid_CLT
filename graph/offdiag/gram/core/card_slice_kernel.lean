import graph.offdiag.gram.actual.marked_core_kernel
import graph.offdiag.gram.core.source_root_slices

/-! # The whole signed kernel on each actual source-cardinality slice

The genuine arbitrary-core family bijection and nonfree cyclic root
count identify the original slice at every length. Only after this exact
identity is the polynomial functional formed and its sums interchanged.
-/

open Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramRootedCoreSourceSlice_iff_zero_mem {q k : ℕ} [NeZero k]
    (A : GramMinimalConfiguration k) :
    GramRootedCoreSourceSlice q A ↔ GramCoreSourceCardSlice q A.1 ∧
      (0 : Fin k)∈gramIntrinsicCoreSourcePorts A.1 := by
  constructor
  · rintro ⟨hc,z,hz0,hz⟩
    have he : z=(0 : Fin k):=Fin.ext hz0
    exact ⟨hc,he ▸ hz⟩
  · rintro ⟨hc,hz⟩
    exact ⟨hc,0,rfl,hz⟩

 theorem gramRootedCoreSourceSlice_weighted_subtype (q n d m : ℕ) (_hq : 0 < q)
    (Φ : ℤ → ℝ) :
    (∑A : GramMinimalConfiguration (q+n),if GramRootedCoreSourceSlice q A then
      Φ (gramDimensionDeficit A.1)*gramMinimalColorWeight A d m else 0)=
      ∑A : GramActualRootedCoreConfiguration q n,
        Φ (gramDimensionDeficit A.val.1)*gramMinimalColorWeight A.val d m := by
  rw [←Finset.sum_filter]
  exact Finset.sum_subtype _ (p:=fun A : GramMinimalConfiguration (q+n)=>
    GramRootedCoreSourceSlice q A) (F:=inferInstance) (by simp) _

 theorem gramCoreCardSlice_weighted_kernel (q n d m : ℕ) (hq : 0 < q) (Φ : ℤ → ℝ) :
    (∑A : GramMinimalConfiguration (q+n),if GramCoreSourceCardSlice q A.1 then
      Φ (gramDimensionDeficit A.1)*gramMinimalColorWeight A d m else 0)=
      (((q+n : ℕ) : ℝ)/(q : ℝ))*
        ∑B : GramActualAllCoreConfiguration q,
          Φ (gramDimensionDeficit B.val.1)*gramMinimalColorWeight B.val d m*
            PowerSeries.coeff n (gramActualCoreDecorationSeries B.val d m) := by
  let : NeZero (q+n):=NeZero.of_pos (by omega : 0 < q+n)
  rw [gramCoreCardSlice_weight_eq_rooted q d m hq Φ]
  simp_rw [←gramRootedCoreSourceSlice_iff_zero_mem]
  rw [gramRootedCoreSourceSlice_weighted_subtype q n d m hq Φ,
    gramActualRootedCoreConfiguration_weighted_kernel q n hq d m Φ]

 theorem gramCoreCardSlice_weighted_kernel_all (q k d m : ℕ) (hq : 0 < q) (Φ : ℤ → ℝ) :
    (∑A : GramMinimalConfiguration k,if GramCoreSourceCardSlice q A.1 then
      Φ (gramDimensionDeficit A.1)*gramMinimalColorWeight A d m else 0)=
      ((k : ℝ)/(q : ℝ))*
        ∑B : GramActualAllCoreConfiguration q,
          Φ (gramDimensionDeficit B.val.1)*gramMinimalColorWeight B.val d m*
            PowerSeries.coeff k ((PowerSeries.X : PowerSeries ℝ)^q*
              gramActualCoreDecorationSeries B.val d m) := by
  by_cases hqk : q ≤ k
  · obtain ⟨n,hn⟩:=Nat.exists_eq_add_of_le hqk
    have hk : k=q+n:=by omega
    subst k
    rw [gramCoreCardSlice_weighted_kernel q n d m hq Φ]
    congr 1
    apply Finset.sum_congr rfl
    intro B _
    rw [PowerSeries.coeff_X_pow_mul']
    simp only [show q ≤ q+n by omega,ite_true,Nat.add_sub_cancel_left]
  · have hleft : (∑A : GramMinimalConfiguration k,if GramCoreSourceCardSlice q A.1 then
        Φ (gramDimensionDeficit A.1)*gramMinimalColorWeight A d m else 0)=0 := by
      apply Finset.sum_eq_zero
      intro A _
      rw [ite_eq_right]
      intro hA
      have hb:=Finset.card_le_card (Finset.subset_univ (gramIntrinsicCoreSourcePorts A.1))
      change (gramIntrinsicCoreSourcePorts A.1).card=q at hA
      rw [hA,Finset.card_univ,Fintype.card_fin] at hb
      exact hqk hb
    rw [hleft]
    symm
    rw [Finset.sum_eq_zero,mul_zero]
    intro B _
    rw [PowerSeries.coeff_X_pow_mul',ite_eq_right hqk,mul_zero]

 noncomputable def gramActualCoreCardSliceFunctional (q d m : ℕ) (Φ : ℤ → ℝ)
    (p : ℝ[X]) : ℝ :=
  ∑k∈Finset.range (p.natDegree+1),p.coeff k*
    ∑A : GramMinimalConfiguration k,if GramCoreSourceCardSlice q A.1 then
      Φ (gramDimensionDeficit A.1)*gramMinimalColorWeight A d m else 0

 noncomputable def gramActualCoreRootKernelFunctional {q : ℕ} (B : GramMinimalConfiguration q)
    (d m : ℕ) (p : ℝ[X]) : ℝ :=
  ∑k∈Finset.range (p.natDegree+1),(k : ℝ)*p.coeff k*
    PowerSeries.coeff k ((PowerSeries.X : PowerSeries ℝ)^q*gramActualCoreDecorationSeries B d m)

 theorem gramActualCoreCardSliceFunctional_eq_kernel (q d m : ℕ) (hq : 0 < q)
    (Φ : ℤ → ℝ) (p : ℝ[X]) :
    gramActualCoreCardSliceFunctional q d m Φ p=
      ∑B : GramActualAllCoreConfiguration q,
        Φ (gramDimensionDeficit B.val.1)*gramMinimalColorWeight B.val d m/(q : ℝ)*
          gramActualCoreRootKernelFunctional B.val d m p := by
  unfold gramActualCoreCardSliceFunctional gramActualCoreRootKernelFunctional
  simp_rw [gramCoreCardSlice_weighted_kernel_all q _ d m hq Φ]
  calc
    _=∑k∈Finset.range (p.natDegree+1),∑B : GramActualAllCoreConfiguration q,
        Φ (gramDimensionDeficit B.val.1)*gramMinimalColorWeight B.val d m/(q : ℝ)*
          ((k : ℝ)*p.coeff k*
            PowerSeries.coeff k ((PowerSeries.X : PowerSeries ℝ)^q*
              gramActualCoreDecorationSeries B.val d m)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro B _
      ring
    _=∑B : GramActualAllCoreConfiguration q,∑k∈Finset.range (p.natDegree+1),
        Φ (gramDimensionDeficit B.val.1)*gramMinimalColorWeight B.val d m/(q : ℝ)*
          ((k : ℝ)*p.coeff k*
            PowerSeries.coeff k ((PowerSeries.X : PowerSeries ℝ)^q*
              gramActualCoreDecorationSeries B.val d m)) := Finset.sum_comm
    _=_:=by simp_rw [Finset.mul_sum]

end EllipsoidFitting.Graph.CompressedLiftGram
