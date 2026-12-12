import roadmap.critical_gram_pair_fibers
import roadmap.critical_horizontal_pair

/-! # A Gram entry under a linear-in-frequency collision second moment -/

open Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.CriticalGram
open Graph Quantitative Graph.ProperRecursion Graph.OriginalEstimatesProof
open private AbsMean AbsMean.mk AbsMean.le AbsMean.sum AbsMean.add AbsMean.sub pair_poly young_pair from roadmap.critical_horizontal_pair

variable {d m : ℕ}
private abbrev Sample := Fin m → Fin d → ℝ

/-- The second moment of a sum over any set of distinct positive levels. -/
def LevelSumBound (f : DerivationTree →₀ ℝ) (ν : Measure (Sample (d:=d) (m:=m))) (L : ℕ) (U : ℝ) : Prop :=
  ∀ S ⊆ Finset.Icc 1 L, (∫v, let A := ∑j∈S, horizontalRecurrenceLevel f j v
    frobInner A A ∂ν) ≤ S.card*U

/-- For modes `n, n+k` a collision second moment growing linearly in its
index still gives a bound proportional to the product of the two modes. -/
theorem grouped_entry_mean (f : DerivationTree →₀ ℝ) {ν : Measure (Sample (d:=d) (m:=m))}
    (hν : ν≤ gaussianSample d m) {n k L : ℕ} (hn : 1≤ n) (hL : k+2*n≤ L)
    {U E F r : ℝ} (hU : 0≤ U) (hE : 0≤ E) (hr : 0< r) (price : r^2*U+E≤ r*F)
    (idBound : (d:ℝ)*ν.real Set.univ ≤ U) (frame : LevelSumBound f ν L U)
    (collision : ∀j, 1≤ j → j≤ L → (∫v, frobInner (semicircleCollision f j v) (semicircleCollision f j v) ∂ν) ≤ j*E) :
    (∫v, |defect f v n (n+k)| ∂ν) ≤ 4*(n:ℝ)*(n+k)*F := by
  let H := horizontalRecurrenceLevel (d:=d) (m:=m) f
  let C := semicircleCollision (d:=d) (m:=m) f
  let B : ℝ := (n+k:ℕ)*F
  let J := 2*(n+k)
  have pC := semicircleCollision_isPolyFn (d:=d) (m:=m) f
  have test {A : Sample (d:=d) (m:=m) → Mat d} (pA : ∀i l, IsPolyFn (fun v => A v i l))
      (bound : (∫v, frobInner (A v) (A v) ∂ν) ≤ J*U) {j : ℕ} (hj : 1≤ j) (hm : j≤ k+2*n) :
      AbsMean ν (fun v => frobInner (A v) (C j v)) B := by
    have iP := (pair_poly pA (pC j)).integrable.mono_measure hν
    have iA := (pair_poly pA pA).integrable.mono_measure hν
    have iC := (pair_poly (pC j) (pC j)).integrable.mono_measure hν
    refine AbsMean.mk iP ?_
    have hy := integral_mono (iP.abs.const_mul (2*r)) ((iA.const_mul (r^2)).add iC)
      (fun v => young_pair r (A v) (C j v))
    simp only [Pi.add_apply,integral_const_mul,integral_add (iA.const_mul (r^2)) iC] at hy
    have hjJ : (j:ℝ)≤ J := by exact_mod_cast (show j≤ J by dsimp [J]; omega)
    have hc := (collision j hj (hm.trans hL)).trans (mul_le_mul_of_nonneg_right hjJ hE)
    apply le_of_mul_le_mul_left (a:=2*r) _ (by positivity)
    calc
      _ ≤ r^2*((J:ℝ)*U)+(J:ℝ)*E := hy.trans (add_le_add (mul_le_mul_of_nonneg_left bound (sq_nonneg _)) hc)
      _ = (J:ℝ)*(r^2*U+E) := by ring
      _ ≤ (J:ℝ)*(r*F) := mul_le_mul_of_nonneg_left price (Nat.cast_nonneg _)
      _ = _ := by dsimp [J,B]; push_cast; ring
  have testSum (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 L) (hs : S.card ≤ J) {j : ℕ}
      (hj : 1≤ j) (hm : j≤ k+2*n) :
      AbsMean ν (fun v => frobInner (∑i∈S,H i v) (C j v)) B := by
    apply test (A:=fun v => ∑i∈S,H i v) _ ((frame S hS).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hU)) hj hm
    intro i l
    simp only [Matrix.sum_apply]
    exact IsPolyFn.sum _ fun a _ => horizontalRecurrenceLevel_isPolyFn f a i l
  have tr (a : ℕ) (ha : a∈Finset.range n) :
      AbsMean ν (fun v => (C (k+2*(n-1-a)+1) v).trace) B := by
    have h := test (A:=fun _ => (1:Mat d)) (fun _ _ => IsPolyFn.const _) (by
      rw [show (fun _ : Sample (d:=d) (m:=m) => frobInner (1:Mat d) 1)=(fun _ => (d:ℝ)) by simp only [frobInner_one_one],
        integral_const,smul_eq_mul,mul_comm]
      have hJ : (1:ℝ)≤ J := by exact_mod_cast (show 1≤ J by dsimp [J]; omega)
      exact idBound.trans (le_mul_of_one_le_left hU hJ)) (j:=k+2*(n-1-a)+1) (by omega) (by omega)
    simpa only [frobInner_one_left] using h
  have lo (b) (hb : b∈Finset.Icc (k+1) (k+2*n)) := testSum (lowerLevels n k b)
    (fun i hi => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp (lowerLevels_subset n k b hi); omega))
    (by have hc := Finset.card_le_card (lowerLevels_subset n k b); simp only [Nat.card_Icc] at hc; dsimp [J]; omega)
    (j:=b) (by have := Finset.mem_Icc.mp hb; omega) (Finset.mem_Icc.mp hb).2
  have hi (a) (ha : a∈Finset.Icc 1 n) := testSum (upperLevels n k a)
    (fun i hi => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp (upperLevels_subset n k a hi); omega))
    (by have hc := Finset.card_le_card (upperLevels_subset n k a); simp only [Nat.card_Icc] at hc; dsimp [J]; omega)
    (j:=a) (Finset.mem_Icc.mp ha).1 (by have := Finset.mem_Icc.mp ha; omega)
  have sums := AbsMean.le (AbsMean.sub (AbsMean.add (AbsMean.sum _ tr) (AbsMean.sum _ lo)) (AbsMean.sum _ hi))
  simp_rw [defect_eq_collisionDiagonal,collisionDiagonal_grouped]
  apply sums.trans_eq
  simp only [Finset.sum_const,Finset.card_range,Nat.card_Icc,nsmul_eq_mul]
  dsimp only [B]
  have e₁ : k+2*n+1-(k+1)=2*n := by omega
  have e₂ : n+1-1=n := by omega
  simp only [e₁,e₂,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add]
  ring

end EllipsoidFitting.Roadmap.CriticalGram
