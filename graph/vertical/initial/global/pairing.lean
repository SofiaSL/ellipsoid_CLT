import graph.vertical.initial.hermite_wick
import graph.overlap.wick_global_pairing

/-! # Actual initial-collision Wick pairings on one global slot set

The global involution preserves the actual numerical sample-coordinate pair.
No within-widget injectivity is imposed. Its slot colors remain the original
Hermite factors, so root coincidences do not create spurious self-contractions.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialWrapHermite

abbrev GlobalSlots {F : Type*} (r : F → ℕ) := Σ x : F,Fin (r x)

abbrev GlobalNumericPairing {F : Type*} (r : F → ℕ) {d m : ℕ}
    (label : F → Fin m × Fin d) :=
  {P : Wick.Pairing (fun x : GlobalSlots r => x.1) //
    Wick.PreservesPartition (fun x : GlobalSlots r => label x.1) P}

private theorem numericSlot_coordinate {F : Type*} (r : F → ℕ) {d m : ℕ}
    (label : F → Fin m × Fin d) (q : Fin m × Fin d)
    (a : NumericSlots r label q) : label a.1=q := by
  have h := a.2.isLt
  unfold numericDegree at h
  split_ifs at h with he
  · exact he
  · omega

/-- A coordinate's original slots are exactly a fiber of the global slot
set, retaining the original factor as the Hermite color. -/
def numericSlotFiberEquiv {F : Type*} (r : F → ℕ) {d m : ℕ}
    (label : F → Fin m × Fin d) (q : Fin m × Fin d) :
    NumericSlots r label q ≃
      Wick.PartitionFiber (fun x : GlobalSlots r => label x.1) q where
  toFun a := ⟨⟨a.1,⟨a.2.val,by
    have h := a.2.isLt
    unfold numericDegree at h
    split_ifs at h
    · exact h
    · omega⟩⟩,numericSlot_coordinate r label q a⟩
  invFun a := ⟨a.val.1,⟨a.val.2.val,by
    simpa only [numericDegree,a.property,ite_true] using a.val.2.isLt⟩⟩
  left_inv a := by
    apply Sigma.ext rfl
    exact heq_of_eq (Fin.ext rfl)
  right_inv a := by
    apply Subtype.ext
    apply Sigma.ext rfl
    exact heq_of_eq (Fin.ext rfl)

/-- The numerical-coordinate Wick witnesses glue into exactly one global
colored involution, and restriction recovers every original witness. -/
noncomputable def numericGlobalPairingEquiv {F : Type*} (r : F → ℕ) {d m : ℕ}
    (label : F → Fin m × Fin d) :
    (∀ q : Fin m × Fin d,NumericPairing r label q) ≃ GlobalNumericPairing r label :=
  (Equiv.piCongrRight (fun q => Wick.slotPairingEquiv (numericSlotFiberEquiv r label q)
    (fun a => a.val.1))).trans
      (Wick.partitionPairingEquiv (fun x : GlobalSlots r => x.1)
        (fun x : GlobalSlots r => label x.1)).symm

/-- Exact single-factor-array expectation as one global pairing count.
The common dimension power is retained even when a coordinate fiber has
odd degree: in that case the actual global pairing count vanishes. -/
theorem integral_numeric_hermite_product_global {F : Type*} [Fintype F]
    {d m : ℕ} (r : F → ℕ) (label : F → Fin m × Fin d) :
    (∫ v : Fin m → Fin d → ℝ,
      (∏ x : F,(sampleHermite d (r x)).eval (v (label x).1 (label x).2))
        ∂gaussianSample d m)=
      (Nat.card (GlobalNumericPairing r label) : ℝ)*
        (d : ℝ)⁻¹^((∑ x : F,r x)/2) := by
  classical
  rw [integral_numeric_hermite_product]
  have hf (q : Fin m × Fin d) :
      (Nat.card (NumericPairing r label q) : ℝ)*
        (d : ℝ)⁻¹^((∑ x : F,numericDegree r label q x)/2)=
      (Nat.card (Wick.Pairing (fun a : Wick.PartitionFiber
        (fun x : GlobalSlots r => label x.1) q => a.val.1)) : ℝ)*
        (d : ℝ)⁻¹^(Fintype.card (Wick.PartitionFiber
          (fun x : GlobalSlots r => label x.1) q)/2) := by
    have hc := Nat.card_congr (Wick.slotPairingEquiv (numericSlotFiberEquiv r label q)
      (fun a => a.val.1))
    change Nat.card (NumericPairing r label q) = _ at hc
    have hs : (∑ x : F,numericDegree r label q x)=Fintype.card
        (Wick.PartitionFiber (fun x : GlobalSlots r => label x.1) q) := by
      simpa only [Fintype.card_sigma,Fintype.card_fin] using
        Fintype.card_congr (numericSlotFiberEquiv r label q)
    rw [hc,hs]
  calc
    _ = ∏ q : Fin m × Fin d,
        (Nat.card (Wick.Pairing (fun a : Wick.PartitionFiber
          (fun x : GlobalSlots r => label x.1) q => a.val.1)) : ℝ)*
          (d : ℝ)⁻¹^(Fintype.card (Wick.PartitionFiber
            (fun x : GlobalSlots r => label x.1) q)/2) :=
      Finset.prod_congr rfl (fun q _ => hf q)
    _ = _ := by
      have hs : Nat.card (GlobalSlots r) = ∑ x : F,r x := by
        rw [Nat.card_eq_fintype_card]
        simp only [GlobalSlots,Fintype.card_sigma,Fintype.card_fin]
      simpa only [GlobalNumericPairing,←Nat.card_eq_fintype_card,hs] using
        Wick.weighted_partitionPairing (fun x : GlobalSlots r => x.1)
          (fun x : GlobalSlots r => label x.1) ((d : ℝ)⁻¹)

/-- Every nonzero actual expectation supplies a global coordinate-preserving
mate involution, rather than an externally assumed survivor. -/
theorem globalNumericPairing_nonempty_of_integral_ne_zero {F : Type*} [Fintype F]
    {d m : ℕ} (r : F → ℕ) (label : F → Fin m × Fin d)
    (h : (∫ v : Fin m → Fin d → ℝ,
      (∏ x : F,(sampleHermite d (r x)).eval (v (label x).1 (label x).2))
        ∂gaussianSample d m) ≠ 0) : Nonempty (GlobalNumericPairing r label) := by
  rw [integral_numeric_hermite_product_global] at h
  have hc : Nat.card (GlobalNumericPairing r label) ≠ 0 := by
    intro hc
    apply h
    simp only [hc,Nat.cast_zero,zero_mul]
  exact (Nat.card_ne_zero.mp hc).1

theorem integral_termProduct_global {d m : ℕ} (τ : FramedShape) (k : Fin 5)
    (a : Fin m) (s : Fin τ.squares ↪ Fin m)
    (c : Fin (τ.interior+2) ↪ Fin d) (i j : Fin d) :
    (∫ v : Fin m → Fin d → ℝ,termProduct τ k v a s c i j ∂gaussianSample d m)=
      (Nat.card (GlobalNumericPairing (degree τ k) (coordinate τ a s c i j)) : ℝ)*
        (d : ℝ)⁻¹^((∑ x : Factor τ,degree τ k x)/2) :=
  integral_numeric_hermite_product_global _ _

end EllipsoidFitting.Graph.InitialWrapHermite
