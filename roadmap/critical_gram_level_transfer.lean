import roadmap.critical_horizontal_pair

/-! # Weighted diagonal second moments on a doubled recurrence horizon -/

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.CriticalGram
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
open private AbsMean AbsMean.mk AbsMean.int AbsMean.le diagonal_mean_bound gram_mean_bound pair_poly young_pair from roadmap.critical_horizontal_pair

/-- A second-moment bound on the longer interval improves the second moment
of each injective level on the half interval. This also controls the signed
Gram score when all of its indices fit in the interval. The finite measure
can include a weight depending on the complete sample. -/
theorem gram_bound_on_half_horizon {d m L : ℕ} (f : DerivationTree →₀ ℝ)
    {ν : Measure (Fin m → Fin d → ℝ)} [IsFiniteMeasure ν] (hν : ν≤ gaussianSample d m)
    {U E F r : ℝ} (hr : 0< r) (hF : 0≤ F) (price : r^2*U+E≤ r*F)
    (idBound : (d:ℝ)*ν.real Set.univ ≤ U)
    (level : ∀a, 1≤ a → a≤ L → (∫v, frobInner (horizontalRecurrenceLevel f a v) (horizontalRecurrenceLevel f a v) ∂ν) ≤ U)
    (collision : ∀a, 1≤ a → a≤ L → (∫v, frobInner (semicircleCollision f a v) (semicircleCollision f a v) ∂ν) ≤ E) :
    (∀j, 1≤ j → 2*j≤ L → (∫v, frobInner (horizontalRecurrenceLevel f j v) (horizontalRecurrenceLevel f j v) ∂ν) ≤
      (d:ℝ)*ν.real Set.univ+(j:ℝ)^2*F) ∧
    (∀K, 2*(12*K+2)≤ L → (∫v, |quadraticDefect f v K| ∂ν) ≤ (weightBound K)^2*F) := by
  let H := horizontalRecurrenceLevel (d:=d) (m:=m) f
  let C := semicircleCollision (d:=d) (m:=m) f
  have pH a := horizontalRecurrenceLevel_isPolyFn (d:=d) (m:=m) f a
  have pC a := semicircleCollision_isPolyFn (d:=d) (m:=m) f a
  have test {A : (Fin m → Fin d → ℝ) → Mat d} (pA : ∀i j,IsPolyFn (fun v => A v i j))
      (bound : (∫v,frobInner (A v) (A v) ∂ν) ≤ U) {b : ℕ} (hb : 1≤ b) (hb' : b≤ L) :
      AbsMean ν (fun v => frobInner (A v) (C b v)) (F/2) := by
    have hI := (pair_poly pA (pC b)).integrable.mono_measure hν
    have hA := (pair_poly pA pA).integrable.mono_measure hν
    have hC := (pair_poly (pC b) (pC b)).integrable.mono_measure hν
    refine AbsMean.mk hI ?_
    have hy := integral_mono (hI.abs.const_mul (2*r)) ((hA.const_mul (r^2)).add hC)
      (fun v => young_pair r (A v) (C b v))
    simp only [Pi.add_apply,integral_const_mul,integral_add (hA.const_mul (r^2)) hC] at hy
    have ht := hy.trans ((add_le_add (mul_le_mul_of_nonneg_left bound (sq_nonneg r)) (collision b hb hb')).trans price)
    exact le_of_mul_le_mul_left (a:=2*r) (ht.trans_eq (by ring)) (by positivity)
  have tr (b : ℕ) (hb : 1≤ b) (hb' : b≤ L) : AbsMean ν (fun v => (C b v).trace) F := by
    have pI : ∀i j, IsPolyFn (fun _ : Fin m → Fin d → ℝ => (1:Mat d) i j) := fun _ _ => IsPolyFn.const _
    have hi : (∫ _ : Fin m → Fin d → ℝ, frobInner (1:Mat d) 1 ∂ν) ≤ U := by
      simpa only [frobInner_one_one,integral_const,smul_eq_mul,mul_comm] using idBound
    have h := test pI hi hb hb'
    exact AbsMean.mk (by simpa only [frobInner_one_left] using (AbsMean.int h))
      ((by simpa only [frobInner_one_left] using (AbsMean.le h) : (∫v, |(C b v).trace| ∂ν) ≤ F/2).trans (by linarith only [hF]))
  have pair (a b : ℕ) (ha : 1≤ a) (ha' : a≤ L) (hb : 1≤ b) (hb' : b≤ L) :
      AbsMean ν (fun v => frobInner (H a v) (C b v)-frobInner (C a v) (H b v)) F := by
    have h := test (pH a) (level a ha ha') hb hb'
    have g := test (pH b) (level b hb hb') ha ha'
    have eg v : frobInner (C a v) (H b v)=frobInner (H b v) (C a v) := frobInner_comm ..
    simp_rw [eg]
    refine AbsMean.mk ((AbsMean.int h).sub (AbsMean.int g)) ?_
    have e := integral_mono ((AbsMean.int h).sub (AbsMean.int g)).abs ((AbsMean.int h).abs.add (AbsMean.int g).abs)
      (fun v => abs_sub (frobInner (H a v) (C b v)) (frobInner (H b v) (C a v)))
    change (∫v, |frobInner (H a v) (C b v)-frobInner (H b v) (C a v)| ∂ν) ≤
      ∫v, |frobInner (H a v) (C b v)| + |frobInner (H b v) (C a v)| ∂ν at e
    rw [integral_add (AbsMean.int h).abs (AbsMean.int g).abs] at e
    linarith only [e,AbsMean.le h,AbsMean.le g]
  constructor
  · intro j _ hj
    have diag := diagonal_mean_bound f (μ:=ν) (D:=L) (n:=j) (k:=0) hF tr pair (by omega)
    have id (v : Fin m → Fin d → ℝ) : frobInner (H j v) (H j v)=(d:ℝ)+collisionDiagonal f v j 0 := by
      have he := defect_eq_collisionDiagonal f v j 0
      simp only [Nat.add_zero,defect,ite_true] at he
      change frobInner (H j v) (H j v) - d = _ at he
      linarith only [he]
    change (∫v, frobInner (H j v) (H j v) ∂ν) ≤ _
    simp_rw [id]
    rw [integral_add (integrable_const _) (AbsMean.int diag),integral_const,smul_eq_mul,mul_comm (ν.real Set.univ)]
    exact add_le_add le_rfl ((integral_mono (AbsMean.int diag) (AbsMean.int diag).abs (fun v => le_abs_self _)).trans (AbsMean.le diag))
  · intro K hK
    exact (gram_mean_bound f (μ:=ν) K hF (fun j hj hd => tr j hj (hd.trans hK))
      (fun a b ha had hb hbd => pair a b ha (had.trans hK) hb (hbd.trans hK))).2

end EllipsoidFitting.Roadmap.CriticalGram
