import roadmap.critical_gram_frame_iteration

/-! # Testing the weighted level-sum estimate on the nonlinear activation -/

open Matrix MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.CriticalGram
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
open private frame_entry from roadmap.critical_gram_frame_iteration
open private AbsMean AbsMean.mk AbsMean.le AbsMean.scale AbsMean.sum pair_poly from roadmap.critical_horizontal_pair

/-- The signed nonlinear Gram score retains the squared logarithmic
activation weight when the collision second moment grows like the index. -/
theorem frequency_weighted_gram_score {d m K : ℕ} (f : DerivationTree →₀ ℝ)
    {ν : Measure (Fin m → Fin d → ℝ)} [IsFiniteMeasure ν] (hν : ν≤ gaussianSample d m)
    {r q t U : ℝ} (hr : 0< r) (hq : 0≤ q) (hq' : q≤1/2) (ht : 0≤ t) (hU : 0≤ U)
    (idBound : (d:ℝ)*ν.real Set.univ≤ t) (k : ℕ) (absorbed : q^k*U≤ t)
    (price : 4*(((2^k*(2*(12*K+2)):ℕ):ℝ))^3*r≤ q)
    (base : LevelSumBound f ν (2^k*(2*(12*K+2))) U)
    (mom : ∀j, 1≤ j → j≤2^k*(2*(12*K+2)) → (∫v,frobInner (semicircleCollision f j v)
      (semicircleCollision f j v) ∂ν) ≤ j*(r^2*t)) :
    (∫v, |quadraticDefect f v K| ∂ν) ≤ (weightBound K)^2*(20*r*t) := by
  let D := 12*K+2
  have h := levelSumBound_after_halving f hν hr hq hq' ht hU idBound k (2*D) price base mom
  have hh : LevelSumBound f ν (2*D) (4*t) := fun S hS => (h S hS).trans
    (mul_le_mul_of_nonneg_left (by linarith only [absorbed]) (Nat.cast_nonneg _))
  have hw : 2*D≤2^k*(2*D) := le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow k 2 (by decide))
  have entry := frame_entry f hν hr ht (by linarith only [ht] : t≤4*t) idBound hh
    (fun j hj hl => mom j hj (hl.trans hw))
  let w := fun j : Fin (12*K+2+1) => (j.val:ℝ)*|activationCoefficients K j.val|
  let B := 20*r*t
  have hB : 0≤ B := by dsimp only [B]; positivity
  have hn : 0≤∑j∈modes K,w j := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hm : (∑j∈modes K,w j)≤ weightBound K := activation_first_weighted_abs K
  have member {j} (hj : j∈modes K) : j.val∈Finset.Icc 1 D :=
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_filter.mp hj).2; omega, Nat.le_of_lt_succ j.isLt⟩
  have test (i j : Fin (12*K+2+1)) (hi : i∈modes K) (hj : j∈modes K) :
      AbsMean ν (fun v => (activationCoefficients K i.val*activationCoefficients K j.val)*defect f v i.val j.val)
        (w i*w j*B) := by
    have ii := (pair_poly (horizontalRecurrenceLevel_isPolyFn (d:=d) (m:=m) f i.val)
      (horizontalRecurrenceLevel_isPolyFn f j.val)).integrable.mono_measure hν
    have hi' : Integrable (fun v => defect f v i.val j.val) ν := ii.sub (integrable_const _)
    have v := AbsMean.scale (activationCoefficients K i.val*activationCoefficients K j.val)
      (AbsMean.mk hi' (entry i.val (member hi) j.val (member hj)))
    convert v using 1
    dsimp only [w,B]
    rw [abs_mul]; ring
  have bound := AbsMean.le (AbsMean.sum (modes K) (B:=fun i => ∑j∈modes K,w i*w j*B)
    (fun i hi => AbsMean.sum _ (fun j hj => test i j hi hj)))
  apply bound.trans
  have eq : (∑i∈modes K,∑j∈modes K,w i*w j*B) = (∑i∈modes K,w i)^2*B := by
    simp only [sq,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  rw [eq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hm 2) hB

end EllipsoidFitting.Roadmap.CriticalGram
