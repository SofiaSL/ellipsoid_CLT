import roadmap.critical_stem_transfer
import roadmap.critical_stem_mixture
import roadmap.critical_stem_moment_bounds
import graph.norm.correction

/-! # Mixed moments of the signed backtracking correction

At fixed dimension, the normalized trace moments of the original finite
sum agree asymptotically with the contribution of its longest word.
-/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.Backtrack
open Quantitative EllipsoidFitting.Graph Graph.ProperRecursion Graph.OriginalEstimatesProof

/-- Every mixed entry moment of the signed finite correction agrees
asymptotically with that of the maximal-cost word times its limiting
coefficient. Both sides retain the original Gaussian law at each (m). -/
theorem correction_top_moment_difference {H : Type*} [Fintype H] {d : ℕ} (hd : 0 < d)
    (D j k : ℕ) (l r : H → Fin d) :
    Tendsto (fun m : ℕ => (∫ x : Fin m → Fin d → ℝ, ∏ t,
      HorizontalJoin.backtrackNormCorrection (bareSampleFamily d k D m) (j+2) x (l t) (r t) ∂gaussianSample d m) -
        (limitMultiplier d j k)^(Fintype.card H) * ∫ x : Fin m → Fin d → ℝ,
          ∏ t, normalizedWord (fun _ : Fin (j+1) => Fin.last k) (l t) (r t) x ∂gaussianSample d m)
      atTop (𝓝 0) := by
  classical
  let top : Fin (j+1) → Fin (k+1) := fun _ => Fin.last k
  let X := fun (h : H) (w : Fin (j+1) → Fin (k+1)) (m : ℕ) (x : Fin m → Fin d → ℝ) =>
    normalizedWord w (l h) (r h) x
  obtain ⟨C,hC⟩ := fixed_mixed_limit (Nat.succ_pos j) (fun _ : H => top) l r
  have hh := finite_word_mixture_limit (fun m => gaussianSample d m) top (fun _ w => wordMultiplier d D w)
    (fun _ => limitMultiplier d j k) X (fun _ w => by
      by_cases hw : w = (fun _ => Fin.last k) <;>
        simpa only [top,hw,ite_true,ite_false] using wordMultiplier_tendsto hd D j k w)
    (fun m w => (IsPolyFn.prod Finset.univ (fun h _ => normalized_word_poly (w h) (l h) (r h))).integrable)
    (fun w => fixed_mixed_limit (Nat.succ_pos j) w l r) hC
  simp only [Finset.prod_const,Finset.card_univ] at hh
  have ht := hh.sub (hC.const_mul ((limitMultiplier d j k)^(Fintype.card H)))
  rw [sub_self] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  simp_rw [correction_entry_normalized hd hm]
  rfl

/-- The normalized second trace of the actual finite-label correction. -/
noncomputable def correctionTrace (d k D j m : ℕ) (x : Fin m → Fin d → ℝ) : ℝ :=
  let B := HorizontalJoin.backtrackNormCorrection (bareSampleFamily d k D m) (j+2) x
  (B*Bᵀ).trace/(d : ℝ)

private theorem trace_as_sum (d : ℕ) (B : Mat d) :
    (B*Bᵀ).trace = ∑ e : Fin d × Fin d, (B e.1 e.2)^2 := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, pow_two]

private theorem top_word_normalization (j k d m : ℕ) (x : Fin m → Fin d → ℝ) (l r : Fin d) :
    normalizedWord (fun _ : Fin (j+1) => Fin.last k) l r x =
    (StemComb.Native.word j k).toShape.matrix x l r/(Real.sqrt (m : ℝ))^((j+1)*(k+1)) := by
  rw [normalizedWord,(bareWordCost_eq_iff _).mpr rfl, Nat.mul_comm (k+1) (j+1)]
  congr 2
  exact congrArg FramedShape.toShape (StemComb.Native.word_eq_encoded_tail j k).symm

private theorem bare_correction_poly {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (D j k : ℕ)
    (l r : Fin d) : IsPolyFn (fun x : Fin m → Fin d → ℝ =>
    HorizontalJoin.backtrackNormCorrection (bareSampleFamily d k D m) (j+2) x l r) := by
  apply HorizontalJoin.backtrackNormCorrection_isPolyFn (γ:=aspect d m) hd hm _ _ (by omega)
  unfold aspect
  ring

theorem correctionTrace_poly {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (D j k : ℕ) :
    IsPolyFn (correctionTrace d k D j m) := by
  let B := fun x : Fin m → Fin d → ℝ => HorizontalJoin.backtrackNormCorrection (bareSampleFamily d k D m) (j+2) x
  change IsPolyFn (fun x => (B x * (B x)ᵀ).trace / (d : ℝ))
  simp only [trace_as_sum,div_eq_inv_mul]
  apply IsPolyFn.smul
  apply IsPolyFn.sum
  intro e _
  exact (bare_correction_poly hd hm D j k e.1 e.2).pow 2

/-- The first and second moments of the normalized trace can both be
read from the maximal-cost word by setting (q=1) and (q=2). -/
theorem correctionTrace_moment_difference {d : ℕ} (hd : 0 < d) (D j k q : ℕ) :
    Tendsto (fun m : ℕ => (∫ x, (correctionTrace d k D j m x)^q ∂gaussianSample d m) -
      ((limitMultiplier d j k)^(2*q)/(d : ℝ)^q) *
      ((∫ x, (StemComb.TopMoment.squaredFrobenius j k x)^q ∂gaussianSample d m) /
        (m : ℝ)^(((j+1)*(k+1))*q))) atTop (𝓝 0) := by
  classical
  let E := Fin d × Fin d
  let P := fun (m : ℕ) (e : E) (x : Fin m → Fin d → ℝ) =>
    HorizontalJoin.backtrackNormCorrection (bareSampleFamily d k D m) (j+2) x e.1 e.2
  let Q := fun (m : ℕ) (e : E) (x : Fin m → Fin d → ℝ) =>
    normalizedWord (fun _ : Fin (j+1) => Fin.last k) e.1 e.2 x
  let a := limitMultiplier d j k
  have hp (m) (hm : 0 < m) (e : Fin q → E) : Integrable (fun x => ∏ h, (P m (e h) x)^2) (gaussianSample d m) :=
    (IsPolyFn.prod Finset.univ (fun h _ => (bare_correction_poly hd hm D j k _ _).pow 2)).integrable
  have hq (m) (_ : 0 < m) (e : Fin q → E) : Integrable (fun x => ∏ h, (Q m (e h) x)^2) (gaussianSample d m) :=
    (IsPolyFn.prod Finset.univ (fun h _ => (normalized_word_poly _ _ _).pow 2)).integrable
  have hmixed (e : Fin q → E) := correction_top_moment_difference hd D j k
    (fun h : Fin q × Fin 2 => (e h.1).1) (fun h : Fin q × Fin 2 => (e h.1).2)
  have hdiff := sum_of_squares_moment_difference (gaussianSample d) q P Q (a^(2*q)) hp hq (fun e => by
    simpa only [Fintype.prod_prod_type, Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      Fintype.card_prod,Nat.mul_comm q 2,a,P,Q] using hmixed e)
  have Qsum (m) (x : Fin m → Fin d → ℝ) :
      (∑ e : E, (Q m e x)^2) = StemComb.TopMoment.squaredFrobenius j k x/(m : ℝ)^((j+1)*(k+1)) := by
    simp only [Q,top_word_normalization,div_pow,←Finset.sum_div]
    rw [←pow_mul,Nat.mul_comm ((j+1)*(k+1)) 2,pow_mul,Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [Fintype.sum_prod_type]
    rfl
  have lim := hdiff.div_const ((d : ℝ)^q)
  simp only [zero_div] at lim
  apply lim.congr'
  refine .of_forall fun m => ?_
  simp only [Qsum,div_pow,←pow_mul,integral_div,correctionTrace,trace_as_sum,P,a]
  ring

end EllipsoidFitting.Roadmap.Backtrack
