import graph.polynomial.horizontal.direct
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # First-location fourth trace of a difference of two random collisions

On a fresh physical column the diagonal difference is a Gaussian quadratic
form with a matrix of rank at most twice the dimension. Its deterministic
centering is the difference of the two finite-label covariances.
-/

open Filter MeasureTheory Matrix
open scoped Classical BigOperators NNReal
namespace EllipsoidFitting.Roadmap
open EllipsoidFitting.Graph HorizontalJoin ProperRecursion OriginalEstimatesProof Quantitative
  GaussianLinearHilbertMoment GaussianProductQuadratic PhysicalReceiverMoments ColumnCollision
open private diagonalCoefficient_one centered_mean lower_of_fresh_column diagonal_fourth_le random_poly
  from graph.polynomial.horizontal.direct

private theorem trace_sq_le_rank_frob {m : ℕ} (P : Mat m) (hs : P.IsSymm) :
    P.trace^2 ≤ (P.rank:ℝ)*frobInner P P := by
  let hP := isHermitian_iff_isSymm.mpr hs
  let eigs := hP.eigenvalues
  let I := Finset.univ.filter (fun i => eigs i ≠ 0)
  have hcard : I.card = P.rank := by
    rw [hP.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
  have hsum : ∑ i ∈ I, eigs i = ∑ i, eigs i := Finset.sum_filter_ne_zero _
  have hc := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) eigs
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,hsum,hcard] at hc
  rw [hP.trace_eq_sum_eigenvalues,frobInner,hs.eq,←sq,trace_pow_eq_sum_eigenvalues hP]
  exact hc.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun i _ _ => sq_nonneg (eigs i))) (Nat.cast_nonneg _))

private theorem coefficient_diff_trace_sq {d m : ℕ} (f g : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) (i : Fin d) :
    let P := diagonalCoefficient f 1 v i - diagonalCoefficient g 1 v i
    P.trace^2 ≤ (2*(d:ℝ))*frobInner P P := by
  intro P
  have hP : P.IsSymm := (diagonalCoefficient_isSymm ..).sub (diagonalCoefficient_isSymm ..)
  let B := rowCoefficients f 1 v i
  let D := rowCoefficients g 1 v i
  have he : P = Matrix.fromCols B.transpose (-D.transpose) * Matrix.fromRows B D := by
    rw [Matrix.fromCols_mul_fromRows,Matrix.neg_mul]
    simp only [P,B,D,diagonalCoefficient_one,sub_eq_add_neg]
  have hr : P.rank ≤ 2*d := by
    rw [he]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq (by simp [two_mul]))
  exact (trace_sq_le_rank_frob P hP).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (frobInner_self_nonneg _))

private theorem first_difference_fiber_lower {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (f g : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) (i : Fin d) :
    let c := normTerminalCoefficient (aspect d m) f d m - normTerminalCoefficient (aspect d m) g d m
    c^2/((d:ℝ)+1) ≤ ∫ x, let w := PhysicalColumnLeverage.restoreColumn v i x
      ((randomCollisionPart f 1 w - randomCollisionPart g 1 w) i i)^2 ∂iidGaussian (Fin m) (d:ℝ≥0)⁻¹ := by
  intro c
  let ν : ℝ≥0 := (d:ℝ≥0)⁻¹
  let μ := iidGaussian (Fin m) ν
  let P := diagonalCoefficient f 1 v i - diagonalCoefficient g 1 v i
  let b := (ν:ℝ)*P.trace-c
  let Q := centeredQuadraticVariance ν P
  have hP : P.IsSymm := (diagonalCoefficient_isSymm ..).sub (diagonalCoefficient_isSymm ..)
  have hQ : Integrable Q μ := by
    simpa only [pow_one] using integrable_centeredQuadraticVariance_pow ν P 1
  have hμ : (∫ x, Q x ∂μ) = 0 := centered_mean ν P
  have hI : Integrable (fun x => Q x^2) μ := integrable_centeredQuadraticVariance_pow ν P 2
  have hlin : Integrable (fun x => 2*b*Q x) μ := hQ.const_mul _
  have hsum : Integrable (fun x => Q x^2 + 2*b*Q x) μ := hI.add hlin
  have hquad (x : Fin m → ℝ) :
      ((randomCollisionPart f 1 (PhysicalColumnLeverage.restoreColumn v i x) -
        randomCollisionPart g 1 (PhysicalColumnLeverage.restoreColumn v i x)) i i)^2 =
        Q x^2 + 2*b*Q x + b^2 := by
    rw [Matrix.sub_apply,diagonal_refresh hd hm (by decide) f,diagonal_refresh hd hm (by decide) g]
    simp only [Q,centeredQuadraticVariance,b,P,c,Matrix.sub_mulVec,dotProduct_sub,ite_true]
    ring
  calc
    _ ≤ 2*(ν:ℝ)^2 * frobInner P P + b^2 := by
      have hh := mul_le_mul_of_nonneg_left (coefficient_diff_trace_sq f g v i) (sq_nonneg (ν:ℝ))
      change (ν:ℝ)^2 * P.trace^2 ≤ (ν:ℝ)^2 * ((2*(d:ℝ))*frobInner P P) at hh
      have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
      apply (div_le_iff₀ (by positivity)).mpr
      dsimp only [b]
      apply (mul_le_mul_iff_left₀ hd').mp
      nlinarith only [sq_nonneg ((d:ℝ)*((ν:ℝ)*P.trace-c)+(ν:ℝ)*P.trace),
        mul_le_mul_of_nonneg_left hh (show 0 ≤ (d:ℝ)+1 by positivity)]
    _ = _ := by
      rw [←integral_centeredQuadraticVariance_sq ν P hP]
      symm
      calc
        _ = ∫ x, Q x^2 + 2*b*Q x + b^2 ∂μ := integral_congr_ae (.of_forall hquad)
        _ = _ := by
          rw [integral_add hsum (integrable_const _),integral_add hI hlin,integral_const_mul,hμ]
          simp only [mul_zero,add_zero,integral_const,probReal_univ,one_smul]
          rfl

/-- At the first location the signed difference of the two random operators still has a
fourth-trace floor proportional to the fourth power of their covariance difference. -/
theorem first_random_difference_fourth_lower {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (f g : DerivationTree →₀ ℝ) :
    (d:ℝ)*((normTerminalCoefficient (aspect d m) f d m - normTerminalCoefficient (aspect d m) g d m)^2 /
      ((d:ℝ)+1))^2 ≤ ∫ v : Fin m → Fin d → ℝ, let A := randomCollisionPart f 1 v - randomCollisionPart g 1 v
        ((A*A.transpose)^2).trace ∂gaussianSample d m := by
  let μ := gaussianSample d m
  let A := fun v : Fin m → Fin d → ℝ => randomCollisionPart f 1 v - randomCollisionPart g 1 v
  let b := (normTerminalCoefficient (aspect d m) f d m - normTerminalCoefficient (aspect d m) g d m)^2 /
    ((d:ℝ)+1)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hpoly (i j : Fin d) : IsPolyFn (fun v => A v i j) :=
    by
      obtain ⟨F,hF⟩ := random_poly (m:=m) (by decide : 0<1) f i j
      obtain ⟨G,hG⟩ := random_poly (m:=m) (by decide : 0<1) g i j
      exact ⟨F-G,fun v => by simp only [A,Matrix.sub_apply,hF v,hG v,map_sub]⟩
  have hfour (i : Fin d) : b^2 ≤ ∫ v, A v i i^4 ∂μ := by
    let X := fun v : Fin m → Fin d → ℝ => A v i i
    have h2 : Integrable (fun v => X v^2) μ := ((hpoly i i).pow 2).integrable
    have h4 : Integrable (fun v => X v^4) μ := ((hpoly i i).pow 4).integrable
    have hp : (∫ v, 2*b*X v^2 - b^2 ∂μ) ≤ ∫ v, X v^4 ∂μ :=
      integral_mono ((h2.const_mul (2*b)).sub (integrable_const _)) h4
        (fun v => by nlinarith only [sq_nonneg (X v^2-b)])
    rw [integral_sub (h2.const_mul _) (integrable_const _),integral_const_mul,integral_const,
      probReal_univ,one_smul] at hp
    have hl : b ≤ ∫ v, X v^2 ∂μ := lower_of_fresh_column i _ h2 ((hpoly i i).pow 2).continuous.measurable
      (fun v => first_difference_fiber_lower hd hm f g v i)
    exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_left hl hb]) hp
  have ht : Integrable (fun v => ((A v * (A v).transpose)^2).trace) μ := by
    apply (IsPolyFn.trace_pow (fun i j => ?_) 2).integrable
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact IsPolyFn.sum _ fun k _ => (hpoly i k).mul (hpoly j k)
  calc
    _ = ∑ _i : Fin d, b^2 := by simp [b]
    _ ≤ ∑ i, ∫ v, A v i i^4 ∂μ := Finset.sum_le_sum (fun i _ => hfour i)
    _ = ∫ v, ∑ i, A v i i^4 ∂μ := (integral_finsetSum _ (fun i _ => ((hpoly i i).pow 4).integrable)).symm
    _ ≤ _ := integral_mono (integrable_finsetSum _ (fun i _ => ((hpoly i i).pow 4).integrable)) ht
      (fun v => diagonal_fourth_le (A v))

end EllipsoidFitting.Roadmap
