import proof.ridge.diagonal_target
import proof.ridge.high_moment
import Mathlib.LinearAlgebra.Lagrange
import graph.semicircle.window

/-!
# Ridge

This module collects the following parts, each in its own section:

- `ridge_diag_scale`: Dimensionless scaling of the diagonal-target ridge residual
- `ridge_diag_variance`: Matrix power variance for a two-block diagonal target
- `ridge_extrapolation`: Extrapolating ridge inverses to zero on the spectral window
- `ridge_moment_scale`: Dimensionless scaling for ridge trace moments
- `ridge_moment_recursion`: Moment induction for orthogonally equivariant residuals
- `ridge_moment_row`: A rescaled Efron–Stein row estimate
-/

/-! ## `ridge_diag_scale` -/

section

/-! # Dimensionless scaling of the diagonal-target ridge residual -/

namespace EllipsoidFitting.Roadmap.RidgeMoment
open Graph.RemainingScaffold

/-- Scale the capped residual of a fixed diagonal target at its natural spectral radius. -/
noncomputable def scaledDiag {d m : ℕ} (v : Fin m → Fin d → ℝ) (lam : ℝ) (x : Fin d → ℝ) : Mat d :=
  (lam * Real.sqrt (d:ℝ)) • cappedDiagResidual v lam x

end EllipsoidFitting.Roadmap.RidgeMoment

end

/-! ## `ridge_diag_variance` -/

section

/-! # Matrix power variance for a two-block diagonal target

The diagonal sign symmetries make the mean of every power diagonal. Each diagonal
entry of the mean of an odd power can be estimated using the second power and
the preceding even power. The two block sizes are comparable, so the known
even-power mean bounds retain a factor of inverse dimension.
-/
open Matrix MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.RidgeMoment
open EllipsoidFitting.Graph Graph.RemainingScaffold Graph.RemainingScaffold.ProductVariance
  Graph.ProjectedIdentityRotation Graph.GramRankOne
open private u3_exists_signFlip from proof.ridge.diagonal_target

private theorem diag_power_le {d : ℕ} (A : Mat d) (hs : A.IsSymm) (p : ℕ) (a : Fin d) :
    |(A^(p+1)) a a| ≤ ((A^(2*p)) a a + (A^2) a a)/2 := by
  rw [pow_succ, two_mul, pow_add, sq, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_le_sum
  intro b _
  rw [← hs.apply a b, ← (hs.pow p).apply a b, abs_mul]
  nlinarith only [sq_nonneg (|(A^p) b a| - |A b a|), sq_abs ((A^p) b a), sq_abs (A b a)]

/-- The Frobenius norm of the isotropy term for arbitrary powers follows from
the two-block mean estimates for even powers. -/
theorem pattern_mean_bound {d m : ℕ} (hd : 2 ≤ d) (p : ℕ)
    (F : (Fin m → Fin d → ℝ) → Mat d) (hs : ∀ v, (F v).IsSymm)
    (hmeas : ∀ a b, Measurable (fun v => F v a b)) {K : ℝ} (hK : 0 ≤ K)
    (hbounded : ∀ v a b, |F v a b| ≤ K)
    (hrot : ∀ U : Rotation d,
      conjugate U (Matrix.diagonal (twoValuedPattern d)) = Matrix.diagonal (twoValuedPattern d) →
      ∀ v, F (rotateSample U v) = conjugate U (F v)) :
    let M : ℕ → Mat d := fun k a b => ∫ v, (F v^k) a b ∂gaussianSample d m
    frobInner (M (p+1)) (M (p+1)) ≤ 3/d *
      ((∫ v, (F v^(2*p)).trace ∂gaussianSample d m)^2 + (∫ v, (F v^2).trace ∂gaussianSample d m)^2) := by
  intro M
  have hint (k : ℕ) (a b : Fin d) : Integrable (fun v => (F v^k) a b) (gaussianSample d m) :=
    integrable_bounded (measurable_matrix_power_entries F hmeas k a b)
      (fun v => matrix_power_abs_le hK (hbounded v) k a b)
  have hoff (a b : Fin d) (hab : a ≠ b) : M (p+1) a b = 0 := by
    obtain ⟨U,hU⟩ := u3_exists_signFlip a
    have ht : conjugate U (Matrix.diagonal (twoValuedPattern d)) = Matrix.diagonal (twoValuedPattern d) := by
      ext x y
      rw [hU]
      by_cases hxy : x = y
      · subst y
        simp only [Matrix.diagonal_apply_eq]
        split_ifs <;> ring
      · simp only [Matrix.diagonal_apply_ne _ hxy]
        ring
    have he : conjugate U (M (p+1)) a b = M (p+1) a b := by
      calc _ = ∫ v, conjugate U (F v^(p+1)) a b ∂gaussianSample d m :=
                 (integral_conjugate_entry U _ (hint (p+1)) a b).symm
           _ = ∫ v, (F (rotateSample U v)^(p+1)) a b ∂gaussianSample d m := by
                 simp_rw [hrot U ht, t5_conjugate_pow]
           _ = _ := integral_rotateSample U (fun v => (F v^(p+1)) a b)
    rw [hU] at he
    simp only [ite_true, hab.symm, ite_false] at he
    linarith
  have hentry (a : Fin d) : (M (p+1) a a)^2 ≤ (M (2*p) a a)^2+(M 2 a a)^2 := by
    have h : |M (p+1) a a| ≤ (M (2*p) a a + M 2 a a)/2 := by
      apply abs_integral_le_integral_abs.trans
      calc _ ≤ ∫ v, ((F v^(2*p)) a a + (F v^2) a a)/2 ∂gaussianSample d m :=
                 integral_mono (hint (p+1) a a).abs (((hint (2*p) a a).add (hint 2 a a)).div_const _)
                   (fun v => diag_power_le _ (hs v) p a)
           _ = _ := by rw [integral_div, integral_add (hint (2*p) a a) (hint 2 a a)]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h2
    nlinarith only [h2,sq_nonneg (M (2*p) a a - M 2 a a), sq_nonneg (M (2*p) a a),sq_nonneg (M 2 a a)]
  have hdiag (k : ℕ) : (∑ a, (M k a a)^2) ≤ frobInner (M k) (M k) := by
    rw [frobInner_eq_sum]
    apply Finset.sum_le_sum
    intro a _
    simpa only [sq] using Finset.single_le_sum (f:=fun b => (M k a b)^2)
      (fun b _ => sq_nonneg (M k a b)) (Finset.mem_univ a)
  have h1 := mean_pow_frob_le_of_pattern hd p F hs hmeas K hK hbounded hrot
  have h2 := mean_pow_frob_le_of_pattern hd 1 F hs hmeas K hK hbounded hrot
  have hs0 : frobInner (M (p+1)) (M (p+1)) = ∑ a, (M (p+1) a a)^2 := by
    rw [frobInner_eq_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single a,sq]
    · intro b _ hh; rw [hoff a b hh.symm,zero_mul]
    · simp
  rw [hs0, mul_add]
  calc _ ≤ ∑ a, ((M (2*p) a a)^2+(M 2 a a)^2) := Finset.sum_le_sum (fun a _ => hentry a)
       _ ≤ _ := by
         rw [Finset.sum_add_distrib]
         exact add_le_add ((hdiag _).trans h1) ((hdiag _).trans h2)

theorem variance_power_le_mean {d n : ℕ} (k : ℕ)
    (F : (Fin n → Fin d → ℝ) → Mat d) (G : Fin n → (Fin n → Fin d → ℝ) → Mat d)
    (hF : ∀ v, (F v).IsSymm) (hFm : ∀ a b, Measurable (fun v => F v a b))
    (hGm : ∀ i a b, Measurable (fun v => G i v a b))
    (K : ℝ) (hK : 0 ≤ K) (hFb : ∀ v a b, |F v a b| ≤ K) (hGb : ∀ i v a b, |G i v a b| ≤ K)
    (hdel : ∀ i v z, G i (Function.update v i z) = G i v)
 :
    ∫ v, (F v ^ (2*k)).trace ∂gaussianSample d n ≤
      frobInner (fun a b => ∫ v, (F v ^ k) a b ∂gaussianSample d n)
          (fun a b => ∫ v, (F v ^ k) a b ∂gaussianSample d n) +
        ∑ i, ∫ v, frobInner (F v ^ k - G i v ^ k) (F v ^ k - G i v ^ k)
          ∂gaussianSample d n := by
  have hν : gaussianSample d n = Measure.pi (fun _ : Fin n => gaussianPoint d) := rfl
  let ν := Measure.pi (fun _ : Fin n => gaussianPoint d)
  let L : ℝ := (d : ℝ) * K + 1
  have hL : 0 ≤ L := by positivity
  let A := fun v => F v ^ k
  let H := fun i v => G i v ^ k
  have hA (a b : Fin d) : Measurable (fun v => A v a b) :=
    measurable_matrix_power_entries F hFm k a b
  have hH (i : Fin n) (a b : Fin d) : Measurable (fun v => H i v a b) :=
    measurable_matrix_power_entries (G i) (hGm i) k a b
  have hAb (v : Fin n → Fin d → ℝ) (a b : Fin d) : |A v a b| ≤ L ^ k :=
    matrix_power_abs_le hK (hFb v) k a b
  have hHb (i : Fin n) (v : Fin n → Fin d → ℝ) (a b : Fin d) : |H i v a b| ≤ L ^ k :=
    matrix_power_abs_le hK (hGb i v) k a b
  have hES := matrix_variance_pi_le_deleted (μ := gaussianPoint d) A H hA hH (L ^ k)
    (pow_nonneg hL _) hAb hHb
    (fun i v z => congrArg (fun X : Mat d => X ^ k) (hdel i v z))
  let M : Mat d := fun a b => ∫ v, A v a b ∂ν
  have htrace : (∫ v, frobInner (A v) (A v) ∂ν) = ∫ v, (F v ^ (2*k)).trace ∂ν := by
    apply integral_congr_ae
    refine Filter.Eventually.of_forall (fun v => ?_)
    change frobInner (F v ^ k) (F v ^ k) = (F v ^ (2*k)).trace
    rw [frobInner, Matrix.transpose_pow, (hF v).eq, ← pow_add,
      show k + k = 2*k by ring]
  change (∫ v, frobInner (A v) (A v) ∂ν) - frobInner M M ≤
    ∑ i, ∫ v, frobInner (A v - H i v) (A v - H i v) ∂ν at hES
  rw [htrace] at hES
  rw [hν]
  change (∫ v, (F v ^ (2*k)).trace ∂ν) ≤ frobInner M M +
    ∑ i, ∫ v, frobInner (A v - H i v) (A v - H i v) ∂ν
  linarith only [hES]


end EllipsoidFitting.Roadmap.RidgeMoment

end

/-! ## `ridge_extrapolation` -/

section

/-! # Extrapolating ridge inverses to zero on the spectral window

A fixed number of positive shifts suffices for any prescribed polynomial
approximation order. The weights depend only on that order. In particular
probabilistic ridge estimates can be used at much larger regularization
parameters than a one-shift comparison permits.
-/
open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Roadmap.RidgeExtrapolation
open Graph.RemainingScaffold Graph.MPInverse Graph.GramRankOne

def node {n : ℕ} (i : Fin n) : ℝ := (i.val : ℝ) + 1

noncomputable def weight {n : ℕ} (i : Fin n) : ℝ :=
  (Lagrange.basis Finset.univ node i).eval 0

private theorem monomial {n k : ℕ} (hk : k < n) :
    ∑ i : Fin n, weight i * (node i)^k = (0:ℝ)^k := by
  have hin : Function.Injective (@node n) := by
    intro i j hij
    apply Fin.ext
    unfold node at hij
    exact_mod_cast (add_right_cancel hij)
  have hdeg : ((X : Polynomial ℝ)^k).degree < (Finset.univ : Finset (Fin n)).card := by
    simpa using hk
  have he := congrArg (Polynomial.eval 0)
    (Lagrange.eq_interpolate (f := (X : Polynomial ℝ)^k) hin.injOn hdeg)
  simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_pow, eval_X, eval_mul, eval_C,
    weight, mul_comm] using he.symm

theorem sum_weight {n : ℕ} (hn : 0 < n) : ∑ i : Fin n, weight i = 1 := by
  simpa using monomial hn

private noncomputable def series {m : ℕ} (B : Mat m) (t : ℝ) (n : ℕ) : Mat m :=
  ∑ k ∈ Finset.range n, (-t)^k • B^(k+1)

private theorem expansion {m : ℕ} (G : Mat m) {t : ℝ}
    (hG : IsUnit G.det) (hR : IsUnit (G + t • 1).det) (n : ℕ) :
    (G+t • 1)⁻¹ - series G⁻¹ t n = (-t)^n • (G⁻¹ ^ n * (G+t • 1)⁻¹) := by
  let B := G⁻¹
  let R := (G+t • 1)⁻¹
  have hBR : R - B = (-t) • (B*R) := by
    have he := congrArg (fun M : Mat m => B*M) (Matrix.mul_nonsing_inv _ hR)
    change B*((G+t • 1)*R) = B*1 at he
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add,
      Matrix.mul_smul, ←Matrix.mul_assoc, B, Matrix.nonsing_inv_mul _ hG, Matrix.mul_one] at he
    change R - G⁻¹ = (-t) • (G⁻¹*R)
    rw [neg_smul]
    calc R - G⁻¹ = R - (R + t • (G⁻¹ * R)) := congrArg (fun Z => R-Z) he.symm
         _ = _ := by abel
  induction n with
  | zero => simp [series]
  | succ n ih =>
    change R - series B t n = (-t)^n • (B^n*R) at ih
    change R - series B t (n+1) = (-t)^(n+1) • (B^(n+1)*R)
    rw [series, Finset.sum_range_succ, ←series, ←sub_sub, ih, ←smul_sub, pow_succ B n,
      ←Matrix.mul_sub, hBR, Matrix.mul_smul, smul_smul, ←pow_succ, Matrix.mul_assoc]

private theorem series_sum {m n : ℕ} (hn : 0 < n) (B : Mat m) (t : ℝ) :
    ∑ i : Fin n, weight i • series B (t*node i) n = B := by
  simp only [series, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hsum (k : ℕ) (hk : k ∈ Finset.range n) :
      ∑ i : Fin n, (weight i * (-(t * node i))^k) • B^(k+1) =
        ((-t)^k * (0:ℝ)^k) • B^(k+1) := by
    rw [←Finset.sum_smul, ←monomial (Finset.mem_range.mp hk), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [←neg_mul, mul_pow]
    ring
  rw [Finset.sum_congr rfl hsum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · simp [hn.ne']

noncomputable def errorConstant (n : ℕ) : ℝ :=
  ∑ i : Fin n, |weight i| * (node i)^n * 100^(n+1)

/-- Interpolation at zero cancels each of the first `n-1` powers of the ridge
parameter. The full inverse Gram matrix and all shifted inverses cost at most 100. -/
theorem inverse_error {m n : ℕ} (hn : 0 < n) (G : Mat m) (hg : LoewnerLB G (1/100))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖(∑ i : Fin n, weight i • (G+(t*node i) • 1)⁻¹) - G⁻¹‖ ≤ errorConstant n * t^n := by
  have hpos : (0:ℝ) < 1/100 := by norm_num
  have hG := isUnit_det_of_LoewnerLB hg hpos
  have hB : ‖G⁻¹‖ ≤ 100 := by simpa using norm_inverse_le_of_LoewnerLB hg hpos
  rw [← series_sum hn G⁻¹ t, ←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin n, ‖weight i • (G+(t*node i) • 1)⁻¹ - weight i • series G⁻¹ (t*node i) n‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : Fin n, (|weight i| * (node i)^n * 100^(n+1)) * t^n := by
      apply Finset.sum_le_sum
      intro i _
      have hnode : 0 ≤ node i := by unfold node; positivity
      let s := t*node i
      have hs : 0 ≤ s := mul_nonneg ht hnode
      have hsg : LoewnerLB (G+s • (1 : Mat m)) (1/100) := by
        refine ⟨hg.1.add (Matrix.isSymm_one.smul _), fun x => ?_⟩
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
        exact (hg.2 x).trans (le_add_of_nonneg_right (mul_nonneg hs (by simpa using dotProduct_star_self_nonneg x)))
      have hR : ‖(G+s • 1)⁻¹‖ ≤ 100 := by simpa using norm_inverse_le_of_LoewnerLB hsg hpos
      rw [←smul_sub, expansion G hG (isUnit_det_of_LoewnerLB hsg hpos), norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_neg, abs_of_nonneg hs]
      have hprod := (norm_mul_le (G⁻¹ ^ n) (G+s • 1)⁻¹).trans
        (mul_le_mul ((norm_pow_le' _ hn).trans (pow_le_pow_left₀ (norm_nonneg _) hB n))
          hR (norm_nonneg _) (by positivity))
      calc _ ≤ |weight i| * (s^n * (100^n * 100)) := by gcongr
           _ = _ := by dsimp [s]; rw [mul_pow, pow_succ]; ring
    _ = _ := (Finset.sum_mul ..).symm

/-- Extrapolate the projection of any symmetric matrix with quadratic-form radius one. -/
theorem projected_matrix_error {d m n : ℕ} (hn : 0 < n) (v : Fin m → Fin d → ℝ)
    (hg : LoewnerLB (gramMatrix v) (1/100)) {t : ℝ} (ht : 0 ≤ t) {X : Mat d}
    (hX : QFBound X 1) :
    QFBound ((∑ i : Fin n, weight i • ridgeMap v (t * node i) X) - projPerp v X)
      ((errorConstant n * t^n) * (Graph.VerticalInverse.sampleSquaredNormSum v)^2) := by
  let M := ∑ i : Fin n, weight i • (ridgeGram v (t * node i))⁻¹
  let E := M - (gramMatrix v)⁻¹
  have hE : ‖E‖ ≤ errorConstant n * t^n := inverse_error hn _ hg ht
  have herr := Graph.VerticalInverse.lifted_matrix_error_qfBound v hX zero_le_one
    ((norm_nonneg E).trans hE) E (fun i j => (Graph.VerticalInverse.abs_entry_le_l2_opNorm E i j).trans hE)
  have hsum : (∑ i : Fin n, weight i • ridgeMap v (t * node i) X) =
      X - liftMap v (M *ᵥ constraintMap v X) := by
    simp only [M, ridgeMap_apply, smul_sub, Finset.sum_sub_distrib, ←Finset.sum_smul,
      sum_weight hn, one_smul, Matrix.sum_mulVec, Matrix.smul_mulVec, map_sum, map_smul]
  rw [hsum, projPerp_apply, projS_apply]
  have he : (X - liftMap v (M *ᵥ constraintMap v X)) -
      (X - liftMap v ((gramMatrix v)⁻¹ *ᵥ constraintMap v X)) =
      -(liftMap v (E *ᵥ constraintMap v X)) := by
    simp only [E, Matrix.sub_mulVec, map_sub]
    abel
  rw [he]
  simpa only [mul_one] using herr.neg

/-- Projected identity specialization of the matrix estimate. -/
theorem projected_error {d m n : ℕ} (hn : 0 < n) (v : Fin m → Fin d → ℝ)
    (hg : LoewnerLB (gramMatrix v) (1/100)) {t : ℝ} (ht : 0 ≤ t) :
    QFBound ((∑ i : Fin n, weight i • ridgeResidual v (t * node i)) - projPerp v 1)
      ((errorConstant n * t^n) * (Graph.VerticalInverse.sampleSquaredNormSum v)^2) := by
  have hI : QFBound (1 : Mat d) 1 := ⟨Matrix.isSymm_one, fun x => by
    rw [Matrix.one_mulVec, one_mul, abs_of_nonneg (by simpa using dotProduct_star_self_nonneg x)]⟩
  simpa only [ridgeMap_one] using projected_matrix_error hn v hg ht hI

end EllipsoidFitting.Roadmap.RidgeExtrapolation

end

/-! ## `ridge_moment_scale` -/

section

/-! # Dimensionless scaling for ridge trace moments -/

namespace EllipsoidFitting.Roadmap.RidgeMoment
open Graph.RemainingScaffold

/-- The natural spectral scale of the capped ridge residual. -/
noncomputable def scaled {d m : ℕ} (v : Fin m → Fin d → ℝ) (lam : ℝ) : Mat d :=
  (lam * Real.sqrt (d : ℝ)) • cappedRidgeResidual v lam

end EllipsoidFitting.Roadmap.RidgeMoment

end

/-! ## `ridge_moment_recursion` -/

section

/-! # Moment induction for orthogonally equivariant residuals

Apply the matrix Efron–Stein inequality to a power of the residual. Isotropy
identifies the squared Frobenius norm of its mean in terms of its mean trace.
The argument applies also when this power is odd.
-/
open Matrix MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.RidgeMoment
open EllipsoidFitting.Graph Graph.RemainingScaffold Graph.RemainingScaffold.ProductVariance Graph.GramRankOne
  Graph.CompressedLiftGram Graph.ProjectedIdentityRotation Graph.MPInverse

private theorem isotropic_power_variance {d n : ℕ} (hd : 0 < d) (k : ℕ)
    (F : (Fin n → Fin d → ℝ) → Mat d) (G : Fin n → (Fin n → Fin d → ℝ) → Mat d)
    (hF : ∀ v, (F v).IsSymm) (hFm : ∀ a b, Measurable (fun v => F v a b))
    (hGm : ∀ i a b, Measurable (fun v => G i v a b))
    (K : ℝ) (hK : 0 ≤ K) (hFb : ∀ v a b, |F v a b| ≤ K) (hGb : ∀ i v a b, |G i v a b| ≤ K)
    (hdel : ∀ i v z, G i (Function.update v i z) = G i v)
    (hrot : ∀ (U : Rotation d) v, F (rotateSample U v) = conjugate U (F v)) :
    ∫ v, (F v ^ (2*k)).trace ∂gaussianSample d n ≤
      (∫ v, (F v ^ k).trace ∂gaussianSample d n) ^ 2 / d +
        ∑ i, ∫ v, frobInner (F v ^ k - G i v ^ k) (F v ^ k - G i v ^ k)
          ∂gaussianSample d n := by
  have hν : gaussianSample d n = Measure.pi (fun _ : Fin n => gaussianPoint d) := rfl
  let ν := Measure.pi (fun _ : Fin n => gaussianPoint d)
  let L : ℝ := (d : ℝ) * K + 1
  have hL : 0 ≤ L := by positivity
  let A := fun v => F v ^ k
  let H := fun i v => G i v ^ k
  have hA (a b : Fin d) : Measurable (fun v => A v a b) :=
    measurable_matrix_power_entries F hFm k a b
  have hH (i : Fin n) (a b : Fin d) : Measurable (fun v => H i v a b) :=
    measurable_matrix_power_entries (G i) (hGm i) k a b
  have hAb (v : Fin n → Fin d → ℝ) (a b : Fin d) : |A v a b| ≤ L ^ k :=
    matrix_power_abs_le hK (hFb v) k a b
  have hHb (i : Fin n) (v : Fin n → Fin d → ℝ) (a b : Fin d) : |H i v a b| ≤ L ^ k :=
    matrix_power_abs_le hK (hGb i v) k a b
  have hES := matrix_variance_pi_le_deleted (μ := gaussianPoint d) A H hA hH (L ^ k)
    (pow_nonneg hL _) hAb hHb
    (fun i v z => congrArg (fun X : Mat d => X ^ k) (hdel i v z))
  let M : Mat d := fun a b => ∫ v, A v a b ∂ν
  have hIA (a b : Fin d) : Integrable (fun v => A v a b) ν :=
    integrable_bounded (hA a b) (fun v => hAb v a b)
  have hMS : M.IsSymm := by
    apply Matrix.IsSymm.ext
    intro a b
    exact integral_congr_ae (.of_forall (fun v => ((hF v).pow k).apply a b))
  have hrotA (U : Rotation d) v : A (rotateSample U v) = conjugate U (A v) := by
    simp only [A, hrot, t5_conjugate_pow]
  have hinv (U : Rotation d) : conjugate U M = M := by
    ext a b
    calc
      _ = ∫ v, conjugate U (A v) a b ∂ν := (integral_conjugate_entry U A hIA a b).symm
      _ = ∫ v, A (rotateSample U v) a b ∂ν := by simp_rw [hrotA]
      _ = _ := integral_rotateSample U (fun v => A v a b)
  obtain ⟨c,hM⟩ := invariant_symmetric_matrix_scalar hd M hMS hinv
  have hmeantrace : (∫ v, (A v).trace ∂ν) = M.trace := by
    change (∫ v, ∑ a : Fin d, A v a a ∂ν) = ∑ a : Fin d, ∫ v, A v a a ∂ν
    exact integral_finsetSum _ (fun a _ => integrable_bounded (hA a a) (fun v => hAb v a a))
  have hdc : (∫ v, (A v).trace ∂ν) = (d : ℝ) * c := by
    rw [hmeantrace, hM, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul]
    ring
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmean : frobInner M M = (∫ v, (A v).trace ∂ν) ^ 2 / (d : ℝ) := by
    rw [hM, frobInner_smul_left, frobInner_comm (1 : Mat d) (c • (1 : Mat d)),
      frobInner_smul_left, frobInner_one_one, hdc]
    field_simp
  have htrace : (∫ v, frobInner (A v) (A v) ∂ν) = ∫ v, (F v ^ (2*k)).trace ∂ν := by
    apply integral_congr_ae
    refine Filter.Eventually.of_forall (fun v => ?_)
    change frobInner (F v ^ k) (F v ^ k) = (F v ^ (2*k)).trace
    rw [frobInner, Matrix.transpose_pow, (hF v).eq, ← pow_add,
      show k + k = 2*k by ring]
  change (∫ v, frobInner (A v) (A v) ∂ν) - frobInner M M ≤
    ∑ i, ∫ v, frobInner (A v - H i v) (A v - H i v) ∂ν at hES
  rw [htrace, hmean] at hES
  rw [hν]
  change (∫ v, (F v ^ (2*k)).trace ∂ν) ≤ (∫ v, (A v).trace ∂ν) ^ 2 / (d : ℝ) +
    ∑ i, ∫ v, frobInner (A v - H i v) (A v - H i v) ∂ν
  linarith only [hES]


private theorem trace_lower_abs {d : ℕ} (A : Mat d) (hA : A.IsSymm) {p q : ℕ}
    (hp : p ≤ 2*q) : |(A^p).trace| ≤ (d:ℝ)+(A^(2*q)).trace := by
  let H := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [trace_pow_eq_sum_eigenvalues H, trace_pow_eq_sum_eigenvalues H]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hscalar (x : ℝ) : |x^p| ≤ 1+x^(2*q) := by
    rw [abs_pow, ← Even.pow_abs (even_two_mul q) x]
    rcases le_total |x| 1 with h | h
    · linarith only [pow_le_one₀ (abs_nonneg x) h (n:=p), pow_nonneg (abs_nonneg x) (2*q)]
    · linarith only [pow_le_pow_right₀ h hp]
  exact (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
    hscalar (H.eigenvalues i))).trans_eq (by simp [Finset.sum_add_distrib])

/-- The contribution from refreshing a single row, in dimensionless variables. -/
def RowPowerBound (n : ℕ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ {d m : ℕ}, 0 < d → ∀ {lam : ℝ}, 0 < lam → ∀ i : Fin (m+1),
    (∫ v, frobInner (scaled v lam ^ n - scaled (ridgeDeleteRow v i) lam ^ n)
      (scaled v lam ^ n - scaled (ridgeDeleteRow v i) lam ^ n) ∂gaussianSample d (m+1)) ≤
      B/(d:ℝ)^2 * (1+(∫ w, (scaled w lam ^(2*(n-1))).trace ∂gaussianSample d m))

private theorem scaled_entry_bound {d m : ℕ} {lam : ℝ} (hl : 0 < lam)
    (v : Fin m → Fin d → ℝ) (a b : Fin d) : |scaled v lam a b| ≤ (lam*Real.sqrt d)*128 := by
  simp only [scaled, Matrix.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (mul_nonneg hl.le (Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_left (cappedRidgeResidual_entry_abs_le v hl a b) (by positivity)

private theorem scaled_meas {d m : ℕ} (lam : ℝ) (a b : Fin d) :
    Measurable (fun v : Fin m → Fin d → ℝ => scaled v lam a b) :=
  (measurable_cappedRidgeResidual_entry lam a b).const_mul _

private theorem scaled_integrable {d m : ℕ} {lam : ℝ} (hl : 0 < lam) (k : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ => (scaled v lam ^ k).trace) (gaussianSample d m) := by
  apply integrable_bounded (B := (d:ℝ)*((d:ℝ)*((lam*Real.sqrt d)*128)+1)^k)
  · change Measurable (fun v : Fin m → Fin d → ℝ => ∑ i, (scaled v lam ^ k) i i)
    exact Finset.measurable_fun_sum _ fun i _ => measurable_matrix_power_entries _ (scaled_meas lam) k i i
  · intro v
    exact matrix_trace_abs_le (matrix_power_abs_le (by positivity) (scaled_entry_bound hl v) k)

private theorem scaled_variance {d m : ℕ} (hd : 0 < d) {lam : ℝ} (hl : 0 < lam) (n : ℕ) :
    (∫ v, (scaled v lam^(2*n)).trace ∂gaussianSample d m) ≤
    (∫ v, (scaled v lam^n).trace ∂gaussianSample d m)^2/d +
    ∑ i, ∫ v, frobInner (scaled v lam^n - scaled (ridgeDeleteRow v i) lam^n)
      (scaled v lam^n - scaled (ridgeDeleteRow v i) lam^n) ∂gaussianSample d m := by
  have hdel (i : Fin m) : Measurable (fun v : Fin m → Fin d → ℝ => ridgeDeleteRow v i) := by
    unfold ridgeDeleteRow
    fun_prop
  apply isotropic_power_variance hd n (fun v => scaled v lam) (fun i v => scaled (ridgeDeleteRow v i) lam)
    (fun v => (cappedRidgeResidual_isSymm v lam).smul _) (scaled_meas lam)
    (fun i a b => (scaled_meas lam a b).comp (hdel i)) ((lam*Real.sqrt d)*128)
    (by positivity) (scaled_entry_bound hl) (fun _ _ => scaled_entry_bound hl _)
    (fun _ _ _ => by rw [ridgeDeleteRow_update])
  intro U v
  simp only [scaled, cappedRidgeResidual_rotate, conjugate_smul]

private theorem scaled_trace_two {d m : ℕ} {lam : ℝ} (hl : 0 < lam) (hu : lam ≤ 1) :
    (∫ v, (scaled v lam^2).trace ∂gaussianSample d m) ≤ 8192*(d:ℝ) := by
  have h (v : Fin m → Fin d → ℝ) : (scaled v lam^2).trace ≤ 8192*(d:ℝ) := by
    have hF := cappedRidgeResidual_frob_le v hl
    rw [frobInner, (cappedRidgeResidual_isSymm v lam).eq, ←sq] at hF
    simp only [scaled, _root_.smul_pow, Matrix.trace_smul, smul_eq_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have h1 := pow_le_one₀ hl.le hu (n:=2)
    calc _ ≤ (lam^2*(d:ℝ))*8192 := mul_le_mul_of_nonneg_left hF (by positivity)
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) d)]
  simpa using integral_mono (scaled_integrable hl 2) (integrable_const _) h

/-- Induction on the trace order, uniformly in the number of rows. Deleting a row
preserves the induction hypothesis at the preceding order. -/
theorem scaled_even_of_rows (rows : ∀ n, 2 ≤ n → RowPowerBound n) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d m : ℕ}, 0 < d → (m:ℝ) ≤ (d:ℝ)^2 → ∀ {lam : ℝ},
    0 < lam → lam ≤ 1 → (∫ v, (scaled v lam ^ (2*p)).trace ∂gaussianSample d m) ≤ C*d := by
  induction p, hp using Nat.le_induction with
  | base =>
    exact ⟨8192, by norm_num, fun {_ _} _ _ {_} hl hu => scaled_trace_two hl hu⟩
  | succ p hp ih =>
    obtain ⟨A,hA,hprev⟩ := ih
    obtain ⟨B,hB,hrow⟩ := rows (p+1) (by omega)
    have hA0 := zero_le_one.trans hA
    let C := (1+A)^2 + B*(1+A)
    have hC : 1 ≤ C := by
      dsimp [C]
      nlinarith only [hA, sq_nonneg A, mul_nonneg hB (by linarith : 0 ≤ 1+A)]
    refine ⟨C,hC,?_⟩
    intro d m hd hm lam hl hu
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hd0 := zero_lt_one.trans_le hd1
    have hprev' := hprev hd hm hl hu
    have hmean : |∫ v, (scaled v lam^(p+1)).trace ∂gaussianSample d m| ≤ (1+A)*d := by
      apply (abs_integral_le_integral_abs).trans
      calc _ ≤ ∫ v, (d:ℝ)+(scaled v lam^(2*p)).trace ∂gaussianSample d m := by
                apply integral_mono (scaled_integrable hl (p+1)).abs ((integrable_const _).add (scaled_integrable hl (2*p)))
                exact fun v => trace_lower_abs _ ((cappedRidgeResidual_isSymm v lam).smul _) (by omega)
           _ ≤ _ := by
             rw [integral_add (integrable_const _) (scaled_integrable hl (2*p)), integral_const, probReal_univ, one_smul]
             linarith only [hprev']
    have hmean2 : (∫ v, (scaled v lam^(p+1)).trace ∂gaussianSample d m)^2/d ≤ (1+A)^2*d := by
      rw [div_le_iff₀ hd0]
      have hh := pow_le_pow_left₀ (abs_nonneg _) hmean 2
      rw [sq_abs] at hh
      nlinarith only [hh]
    apply (scaled_variance hd hl (p+1)).trans
    have hsum : (∑ i, ∫ v, frobInner (scaled v lam^(p+1) - scaled (ridgeDeleteRow v i) lam^(p+1))
        (scaled v lam^(p+1) - scaled (ridgeDeleteRow v i) lam^(p+1)) ∂gaussianSample d m) ≤
        B*(1+A)*d := by
      cases m with
      | zero => simpa using (mul_nonneg (mul_nonneg hB (by linarith : 0 ≤ 1+A)) hd0.le)
      | succ m =>
        have hm' : (m:ℝ) ≤ (d:ℝ)^2 := by push_cast at hm; linarith
        have hh := hprev hd hm' hl hu
        have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hrow hd hl (i : Fin (m+1)))
        simp only [Nat.add_sub_cancel, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        apply hsum.trans
        calc _ ≤ (d:ℝ)^2 * (B/(d:ℝ)^2 * ((1+A)*d)) := by
                    apply mul_le_mul hm (mul_le_mul_of_nonneg_left (by linarith only [hh,hd1]) (by positivity))
                    · apply mul_nonneg (by positivity)
                      have hpos : 0 ≤ ∫ v, (scaled v lam^(2*p)).trace ∂gaussianSample d m :=
                        integral_nonneg (fun v => trace_pow_two_mul_nonneg
                          ((cappedRidgeResidual_isSymm v lam).smul (lam*Real.sqrt d)) p)
                      linarith only [hpos]
                    · positivity
             _ = _ := by field_simp
    exact (add_le_add hmean2 hsum).trans_eq (by dsimp [C]; ring)

end EllipsoidFitting.Roadmap.RidgeMoment

end

/-! ## `ridge_moment_row` -/

section

/-! # A rescaled Efron–Stein row estimate

The one-delta term costs two powers of the dimension. Each term with j ≥ 2 deltas costs
j powers, which pays for the same bound. Conditioning on the inserted row then reduces
the remaining trace integral to a sample with one fewer row. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.RidgeMoment
open EllipsoidFitting.Graph Graph.RemainingScaffold Graph.OriginalEstimatesProof
  Graph.RemainingScaffold.ProductVariance
open private row_frob_smul from proof.ridge.row_moments
open private u4_entry_abs_le from proof.ridge.diagonal_target

private theorem scale_ratio {a lam d : ℝ} (ha : a^2 = lam^2*d) (hl : 0< lam)
    (hd : 0< d) {j n : ℕ} (hj : j ≤ n) :
    a^(2*n)/(lam*d)^(2*j) = a^(2*(n-j))/d^j := by
  have hratio : (a/(lam*d))^2 = d⁻¹ := by
    rw [div_pow, ha, mul_pow]; field_simp
  calc _ = a^(2*(n-j))*((a/(lam*d))^2)^j := by
              rw [←pow_mul, div_pow, show 2*n = 2*(n-j)+2*j by omega, pow_add]; ring
       _ = _ := by rw [hratio, inv_pow, div_eq_mul_inv]

private theorem low_power_le {d n j : ℕ} {G : Mat d} (hG : G.IsSymm) (hn : 2 ≤ n)
    (hj : 2 ≤ j) :
    ‖G‖^(2*(n-j)) ≤ 1+(G^(2*(n-1))).trace := by
  have htr := trace_pow_two_mul_nonneg hG (n-1)
  by_cases h1 : 1 ≤ ‖G‖
  · exact (pow_le_pow_right₀ h1 (by omega : 2*(n-j) ≤ 2*(n-1))).trans
      ((norm_even_le_symmetric_trace hG (by omega : 0 < n-1)).trans (by linarith))
  · exact (pow_le_one₀ (norm_nonneg _) (not_le.mp h1).le).trans (by linarith)

private noncomputable def rescale {d : ℕ} (lam : ℝ) (A : Mat d) : Mat d :=
  (lam*Real.sqrt (d:ℝ)) • A

private theorem conditional_bound {n : ℕ} (hn : 2 ≤ n) {C : ℝ} (hC : 1 ≤ C)
    {d m : ℕ} (hd : 0 < d) (v : Fin m → Fin d → ℝ) (i : Fin m) {lam : ℝ} (hl : 0 < lam)
    (F : (Fin m → Fin d → ℝ) → Mat d) (hsym : (F v).IsSymm)
    (h : ∫ z, frobInner (F (Function.update v i z) ^ n -
        F v^n) (F (Function.update v i z)^n -
        F v^n) ∂gaussianPoint d ≤
      C/(lam^2*(d:ℝ)^3) * (F v^(2*(n-1))).trace +
      C* ∑ j ∈ Finset.Icc 2 n, ‖F v‖^(2*(n-j))/(lam*d)^(2*j)) :
    ∫ z, frobInner (rescale lam (F (Function.update v i z))^n-rescale lam (F v)^n)
        (rescale lam (F (Function.update v i z))^n-rescale lam (F v)^n) ∂gaussianPoint d ≤
      (C*(1+((Finset.Icc 2 n).card:ℝ)))/(d:ℝ)^2 * (1+(rescale lam (F v)^(2*(n-1))).trace) := by
  have hdR : (0 : ℝ)< d := by exact_mod_cast hd
  have hd1 : (1 : ℝ)≤ d := by exact_mod_cast hd
  let a := lam*Real.sqrt (d:ℝ)
  have ha : 0< a := mul_pos hl (Real.sqrt_pos_of_pos hdR)
  have ha2 : a^2 = lam^2*(d:ℝ) := by dsimp [a]; rw [mul_pow,Real.sq_sqrt hdR.le]
  let G := F v
  let S := rescale lam (F v)
  have hS : S.IsSymm := hsym.smul a
  have hnorm : ‖S‖ = a*‖G‖ := by
    change ‖a • G‖ = _; rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  have htr : (S^(2*(n-1))).trace = a^(2*(n-1))*(G^(2*(n-1))).trace := by
    change ((a • G)^(2*(n-1))).trace = _
    rw [_root_.smul_pow,Matrix.trace_smul,smul_eq_mul]
  have hdiff (z : Fin d → ℝ) : frobInner (rescale lam (F (Function.update v i z))^n-S^n)
      (rescale lam (F (Function.update v i z))^n-S^n) =
      a^(2*n)*frobInner (F (Function.update v i z)^n-G^n)
        (F (Function.update v i z)^n-G^n) := by
    dsimp only [S,rescale,G,a]
    rw [_root_.smul_pow,_root_.smul_pow,←smul_sub,row_frob_smul,←pow_mul]
    congr 2; omega
  have hfirst : a^(2*n) * (C/(lam^2*(d:ℝ)^3) * (G^(2*(n-1))).trace) =
      C/(d:ℝ)^2*(S^(2*(n-1))).trace := by
    rw [htr,show 2*n=2*(n-1)+2 by omega,pow_add,ha2]; field_simp
  let T := (S^(2*(n-1))).trace
  have hT : 0 ≤ T := trace_pow_two_mul_nonneg hS _
  have hj (j : ℕ) (hj : j ∈ Finset.Icc 2 n) :
      a^(2*n)*(‖G‖^(2*(n-j))/(lam*d)^(2*j)) ≤ (1+T)/(d:ℝ)^2 := by
    obtain ⟨hj1,hjn⟩ := Finset.mem_Icc.mp hj
    calc _ = (a^(2*n)/(lam*d)^(2*j))*‖G‖^(2*(n-j)) := by ring
         _ = ‖S‖^(2*(n-j))/(d:ℝ)^j := by
             rw [scale_ratio ha2 hl hdR hjn,hnorm,mul_pow]; ring
         _ ≤ (1+T)/(d:ℝ)^2 := div_le_div₀ (by linarith) (low_power_le hS hn hj1)
           (by positivity) (pow_le_pow_right₀ hd1 hj1)
  change (∫ z, frobInner (rescale lam (F (Function.update v i z))^n-S^n)
    (rescale lam (F (Function.update v i z))^n-S^n) ∂gaussianPoint d) ≤ _
  simp_rw [hdiff]
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left h (pow_nonneg ha.le _)).trans
  change a^(2*n)*(C/(lam^2*(d:ℝ)^3)*(G^(2*(n-1))).trace+
    C*∑ j ∈ Finset.Icc 2 n, ‖G‖^(2*(n-j))/(lam*d)^(2*j)) ≤ _
  rw [mul_add,hfirst,mul_left_comm (a^(2*n)) C,Finset.mul_sum]
  have hsum := Finset.sum_le_sum hj
  rw [Finset.sum_const,nsmul_eq_mul] at hsum
  calc _ ≤ C/(d:ℝ)^2*(1+T) + C*(((Finset.Icc 2 n).card:ℝ)*((1+T)/(d:ℝ)^2)) :=
             add_le_add (mul_le_mul_of_nonneg_left (by dsimp [T]; linarith) (by positivity))
               (mul_le_mul_of_nonneg_left hsum (by linarith))
       _ = _ := by dsimp [T,S]; ring

/-- Product disintegration at the inserted row for any symmetric, bounded ridge residual
which ignores a zero row. This applies to the identity and to every fixed diagonal target. -/
private theorem refresh_bound {d m n : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    {lam : ℝ} (hl : 0 < lam) (i : Fin (m+1))
    (F : {s : ℕ} → (Fin s → Fin d → ℝ) → Mat d)
    (hsym : ∀ {s} (v : Fin s → Fin d → ℝ), (F v).IsSymm)
    (hFm : ∀ {s} (a b : Fin d), Measurable (fun v : Fin s → Fin d → ℝ => F v a b))
    (K : ℝ) (hK : 0 ≤ K) (hFb : ∀ {s} (v : Fin s → Fin d → ℝ) a b, |F v a b| ≤ K)
    (hzero : ∀ w : Fin m → Fin d → ℝ,
      F (i.insertNth (α := fun _ => Fin d → ℝ) 0 w) = F w)
    {C : ℝ} (hC : 1 ≤ C)
    (hcond : ∀ v : Fin (m+1) → Fin d → ℝ, v i = 0 →
      ∫ z, frobInner (F (Function.update v i z)^n - F v^n)
            (F (Function.update v i z)^n - F v^n) ∂gaussianPoint d ≤
        C/(lam^2*(d:ℝ)^3)*(F v^(2*(n-1))).trace +
        C*∑ j ∈ Finset.Icc 2 n, ‖F v‖^(2*(n-j))/(lam*d)^(2*j)) :
    (∫ v, frobInner (rescale lam (F v)^n - rescale lam (F (ridgeDeleteRow v i))^n)
      (rescale lam (F v)^n - rescale lam (F (ridgeDeleteRow v i))^n) ∂gaussianSample d (m+1)) ≤
    (C*(1+((Finset.Icc 2 n).card:ℝ)))/(d:ℝ)^2 *
      (1+(∫ w, (rescale lam (F w)^(2*(n-1))).trace ∂gaussianSample d m)) := by
  let B := C*(1+((Finset.Icc 2 n).card:ℝ))
  let R := |lam*Real.sqrt (d:ℝ)| *K
  have hR : 0≤ R := mul_nonneg (abs_nonneg _) hK
  have hm {s} (a b : Fin d) :
      Measurable (fun v : Fin s → Fin d → ℝ => rescale lam (F v) a b) :=
    (hFm a b).const_mul _
  have hb {s} (v : Fin s → Fin d → ℝ) (a b : Fin d) :
      |rescale lam (F v) a b| ≤ R := by
    change |(lam*Real.sqrt (d:ℝ))*F v a b| ≤ _
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hFb v a b) (abs_nonneg _)
  let H := fun v : Fin (m+1) → Fin d → ℝ => rescale lam (F v)^n-rescale lam (F (ridgeDeleteRow v i))^n
  let f := fun v => frobInner (H v) (H v)
  have hdelete : Measurable (fun v : Fin (m+1) → Fin d → ℝ => ridgeDeleteRow v i) := by
    unfold ridgeDeleteRow
    fun_prop
  have hpow (a b : Fin d) : Measurable (fun v : Fin (m+1) → Fin d → ℝ => (rescale lam (F v)^n) a b) :=
    measurable_matrix_power_entries _ hm n a b
  have hfm : Measurable f := measurable_frob_self H (fun a b => (hpow a b).sub ((hpow a b).comp hdelete))
  have hHb (v : Fin (m+1) → Fin d → ℝ) (a b : Fin d) : |H v a b| ≤ 2*((d:ℝ)*R+1)^n :=
    (abs_sub _ _).trans ((add_le_add (matrix_power_abs_le hR (hb v) n a b)
      (matrix_power_abs_le hR (hb (ridgeDeleteRow v i)) n a b)).trans_eq (by ring))
  have hfb (v : Fin (m+1) → Fin d → ℝ) : |f v| ≤ (d:ℝ)^2*(2*((d:ℝ)*R+1)^n)^2 :=
    frob_self_abs_le (hHb v)
  let t := fun w : Fin m → Fin d → ℝ => (rescale lam (F w)^(2*(n-1))).trace
  have htm : Measurable t := Finset.measurable_sum _ fun a _ =>
    measurable_matrix_power_entries _ hm _ a a
  have hti : Integrable t (gaussianSample d m) := integrable_bounded htm
    (fun w => matrix_trace_abs_le (matrix_power_abs_le hR (hb w) _))
  calc (∫ v, f v ∂gaussianSample d (m+1)) =
      ∫ w, ∫ z, f (i.insertNth z w) ∂gaussianPoint d ∂gaussianSample d m :=
        integral_pi_insertNth (μ := gaussianPoint d) f hfm hfb i
       _ ≤ ∫ w, B/(d:ℝ)^2*(1+t w) ∂gaussianSample d m := by
         apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => integral_nonneg
           (fun z => frobInner_self_nonneg _)) ((integrable_const (1 : ℝ)).add hti |>.const_mul _)
         refine Filter.Eventually.of_forall fun w => ?_
         let v : Fin (m+1) → Fin d → ℝ := i.insertNth 0 w
         have hz : v i = 0 := by simp [v]
         have hrem : rescale lam (F v) = rescale lam (F w) := congrArg (rescale lam) (hzero w)
         have h := conditional_bound hn hC hd v i hl F (hsym v) (hcond v hz)
         have hdel (z : Fin d → ℝ) : ridgeDeleteRow (i.insertNth z w) i = v := by
           simp [ridgeDeleteRow,v,Fin.update_insertNth]
         simpa only [B,f,H,hdel,t,hrem,v,Fin.update_insertNth,Pi.add_apply] using h
       _ = _ := by
         rw [integral_const_mul, integral_add (integrable_const _) hti, integral_const]
         simp [B,t]

/-- The identity residual, refreshed in any one row. -/
theorem row_bound (n : ℕ) (hn : 2 ≤ n) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ {d m : ℕ}, 0 < d → ∀ {lam : ℝ}, 0 < lam → ∀ i : Fin (m+1),
    (∫ v, frobInner (scaled v lam ^ n - scaled (ridgeDeleteRow v i) lam ^ n)
      (scaled v lam ^ n - scaled (ridgeDeleteRow v i) lam ^ n) ∂gaussianSample d (m+1)) ≤
    B/(d:ℝ)^2 * (1+(∫ w, (scaled w lam ^(2*(n-1))).trace ∂gaussianSample d m)) := by
  obtain ⟨C,hC,h⟩ := integral_rowDelta_pow_diff_le_all n (by omega)
  refine ⟨C*(1+((Finset.Icc 2 n).card:ℝ)),mul_nonneg (by linarith) (by positivity),?_⟩
  intro d m hd lam hl i
  apply refresh_bound hn hd hl i (fun {_} w => cappedRidgeResidual w lam)
    (fun w => cappedRidgeResidual_isSymm w lam) (measurable_cappedRidgeResidual_entry lam)
    128 (by norm_num) (fun w => cappedRidgeResidual_entry_abs_le w hl) _ hC (fun w hz => h hd w i hz hl)
  intro w
  rw [cappedRidgeResidual_removeNth_of_zero _ i (by simp) hl,Fin.removeNth_insertNth]

/-- The same dimensionless row estimate for a fixed diagonal target of Euclidean length at most one. -/
theorem diag_row_bound (n : ℕ) (hn : 2 ≤ n) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ {d m : ℕ}, 0 < d → ∀ {lam : ℝ}, 0 < lam → ∀ x : Fin d → ℝ, x ⬝ᵥ x ≤ 1 →
    ∀ i : Fin (m+1),
    (∫ v, frobInner (scaledDiag v lam x ^ n - scaledDiag (ridgeDeleteRow v i) lam x ^ n)
      (scaledDiag v lam x ^ n - scaledDiag (ridgeDeleteRow v i) lam x ^ n) ∂gaussianSample d (m+1)) ≤
    B/(d:ℝ)^2 * (1+(∫ w, (scaledDiag w lam x ^(2*(n-1))).trace ∂gaussianSample d m)) := by
  obtain ⟨C,hC,h⟩ := integral_diagRowDelta_pow_diff_le_all n
  refine ⟨C*(1+((Finset.Icc 2 n).card:ℝ)),mul_nonneg (by linarith) (by positivity),?_⟩
  intro d m hd lam hl x hx i
  apply refresh_bound hn hd hl i (fun {_} w => cappedDiagResidual w lam x)
    (fun w => cappedDiagResidual_isSymm w lam x) (measurable_cappedDiagResidual_entry lam x)
    1 zero_le_one (fun w => u4_entry_abs_le w hl x hx) _ hC
    (fun w hz => by simpa only [one_div,inv_pow,div_eq_mul_inv,one_mul] using h hd w i hz hl x hx (by omega : 1 ≤ n) le_rfl)
  intro w
  rw [cappedDiagResidual_removeNth_of_zero _ i (by simp) hl x,Fin.removeNth_insertNth]

end EllipsoidFitting.Roadmap.RidgeMoment

end
