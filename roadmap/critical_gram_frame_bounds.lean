import roadmap.critical_gram_frame_entry

/-! # Second moments of sums of distinct horizontal levels -/

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.CriticalGram
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
open private sum_left sum_right from roadmap.critical_chain_orthogonality
open private pair_poly from roadmap.critical_horizontal_pair

variable {d m : ℕ}
private abbrev Smpl := Fin m → Fin d → ℝ

private theorem sum_level_second (f : DerivationTree →₀ ℝ) {ν : Measure (Smpl (d:=d) (m:=m))}
    (hν : ν≤ gaussianSample d m) (S : Finset ℕ) :
    (∫v, let A := ∑i∈S,horizontalRecurrenceLevel f i v
      frobInner A A ∂ν) =
      ∑i∈S, ∑j∈S, ∫v, frobInner (horizontalRecurrenceLevel f i v) (horizontalRecurrenceLevel f j v) ∂ν := by
  let H := horizontalRecurrenceLevel (d:=d) (m:=m) f
  have hi i j := (pair_poly (horizontalRecurrenceLevel_isPolyFn (d:=d) (m:=m) f i)
    (horizontalRecurrenceLevel_isPolyFn f j)).integrable.mono_measure hν
  simp only [sum_left]
  simp only [sum_right]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum S (fun j _ => hi i j))]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum S (fun j _ => hi i j)

/-- Orthogonality in the Gaussian sample gives the starting bound for any
smaller measure, uniformly over arbitrary subsets of the horizon. -/
theorem levelSumBound_of_ordinary (f : DerivationTree →₀ ℝ) {ν : Measure (Smpl (d:=d) (m:=m))}
    (hν : ν≤ gaussianSample d m) {U : ℝ} {L : ℕ}
    (base : ∀j, 1≤ j → j≤ L → (∫v,frobInner (horizontalRecurrenceLevel f j v)
      (horizontalRecurrenceLevel f j v) ∂gaussianSample d m) ≤ U) : LevelSumBound f ν L U := by
  intro S hS
  let H := horizontalRecurrenceLevel (d:=d) (m:=m) f
  let A := fun v => ∑i∈S,H i v
  have pA (i j) : IsPolyFn (fun v => A v i j) := by
    simp only [A, Matrix.sum_apply]
    exact IsPolyFn.sum _ fun a _ => horizontalRecurrenceLevel_isPolyFn f a i j
  apply (integral_mono_measure hν (ae_of_all _ fun v => frobInner_self_nonneg (A v)) (pair_poly pA pA).integrable).trans
  change (∫v, let A := ∑i∈S,horizontalRecurrenceLevel f i v
    frobInner A A ∂gaussianSample d m) ≤ _
  rw [sum_level_second f le_rfl S]
  calc
    _ ≤ ∑i∈S,U := Finset.sum_le_sum (fun i hi => by
      rw [Finset.sum_eq_single i (fun j _ hji => integral_horizontal_frob_of_ne f f hji.symm) (by simp [hi])]
      exact base i (Finset.mem_Icc.mp (hS hi)).1 (Finset.mem_Icc.mp (hS hi)).2)
    _ = _ := by simp

/-- An entry estimate proportional to the product of its indices costs at
most `L³` in the second moment per selected level. -/
theorem levelSumBound_of_entries (f : DerivationTree →₀ ℝ) {ν : Measure (Smpl (d:=d) (m:=m))}
    [IsFiniteMeasure ν] (hν : ν≤ gaussianSample d m) {L : ℕ} {B : ℝ} (hB : 0≤ B)
    (entry : ∀i∈Finset.Icc 1 L, ∀j∈Finset.Icc 1 L, (∫v, |defect f v i j| ∂ν) ≤ (i:ℝ)*j*B) :
    LevelSumBound f ν L ((d:ℝ)*ν.real Set.univ+(L:ℝ)^3*B) := by
  intro S hS
  let H := horizontalRecurrenceLevel (d:=d) (m:=m) f
  have hi i j := (pair_poly (horizontalRecurrenceLevel_isPolyFn (d:=d) (m:=m) f i)
    (horizontalRecurrenceLevel_isPolyFn f j)).integrable.mono_measure hν
  have hentry (i) (hiS : i∈S) (j) (hjS : j∈S) :
      (∫v, frobInner (H i v) (H j v) ∂ν) ≤ (if i=j then (d:ℝ)*ν.real Set.univ else 0)+(L:ℝ)^2*B := by
    have integ : Integrable (fun v => defect f v i j) ν := (hi i j).sub (integrable_const _)
    have hiL : (i:ℝ) ≤ L := by exact_mod_cast (Finset.mem_Icc.mp (hS hiS)).2
    have hjL : (j:ℝ) ≤ L := by exact_mod_cast (Finset.mem_Icc.mp (hS hjS)).2
    have h := ((integral_mono integ integ.abs (fun _ => le_abs_self _)).trans (entry i (hS hiS) j (hS hjS))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul hiL hjL (Nat.cast_nonneg j) (Nat.cast_nonneg L)) hB)
    simp only [defect,integral_sub (hi i j) (integrable_const _),integral_const,smul_eq_mul] at h
    by_cases he : i=j <;> simp only [he,ite_true,ite_false,mul_zero] at h ⊢ <;> dsimp only [H] <;> linarith only [h]
  rw [sum_level_second f hν S]
  have hc : (S.card:ℝ)≤ L := by
    have hh := Finset.card_le_card hS
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using (show (S.card:ℝ)≤(Finset.Icc 1 L).card by exact_mod_cast hh)
  calc
    _ ≤ ∑i∈S, ∑j∈S, ((if i=j then (d:ℝ)*ν.real Set.univ else 0)+(L:ℝ)^2*B) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hentry i hi j hj
    _ = (S.card:ℝ)*((d:ℝ)*ν.real Set.univ+S.card*((L:ℝ)^2*B)) := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      simp [Finset.sum_ite_eq,mul_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg _) hB)).trans_eq (by ring))) (Nat.cast_nonneg _)

end EllipsoidFitting.Roadmap.CriticalGram
