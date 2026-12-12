import graph.fresh_boundary_pair_contractions
import graph.h2.covariance
import graph.middle.tail_envelope
import graph.vertical.gaussian.pair_collision_probability
import Mathlib.Analysis.Matrix.Order
import graph.vertical.gaussian.pair_polynomial_integrability
import graph.vertical.finite.forcing

/-!
# Boundary

This module collects the following parts, each in its own section:

- `boundary_covariance`
- `boundary_entry_moment`
- `boundary_forcing`
-/

/-! ## `boundary_covariance` -/

section

open Matrix Polynomial MeasureTheory Filter
open scoped BigOperators Classical Matrix.Norms.L2Operator NNReal ENNReal

namespace EllipsoidFitting.Graph.FreshBoundaryCovariance
open ProperRecursion OriginalEstimatesProof WrapProductBridge PairLinearization
  FreshBoundaryPairContractions H2Covariance GramRankOne GaussianLinearHilbertMoment
  GaussianProductQuadratic MiddleTailSourceVariance
variable {d m : ℕ}

noncomputable def boundaryPairKernel (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => ∑r : Fin m, pairRemainder d (v r i) (v r j)

/-- Precisely the already occupied sample rows in the literal boundary
pair remainder, with the original signed source weights untouched. -/
noncomputable def boundaryPairUsedRows (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => if i=j then 0 else
    ∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
      if boundaryPairMatch τ c i j then
        (∑r ∈ Finset.univ.map s, pairRemainder d (v r i) (v r j)) *
          τ.toShape.labelingWeight v s c else 0

private theorem boundary_matching_weight_sum (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) (hij : i ≠ j) :
    (∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
      if boundaryPairMatch τ c i j then τ.toShape.labelingWeight v s c else 0) =
      τ.toShape.matrix v i j + τ.toShape.matrix v j i := by
  change _ =
    (∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
      if c τ.toShape.left=i ∧ c τ.toShape.right=j then τ.toShape.labelingWeight v s c else 0) +
    (∑s : Fin τ.squares ↪ Fin m, ∑c : Fin (τ.interior+2) ↪ Fin d,
      if c τ.toShape.left=j ∧ c τ.toShape.right=i then τ.toShape.labelingWeight v s c else 0)
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  unfold boundaryPairMatch
  by_cases h₁ : c τ.toShape.left=i ∧ c τ.toShape.right=j
  · have h₂ : ¬(c τ.toShape.left=j ∧ c τ.toShape.right=i) :=
      fun h => hij (h₁.1.symm.trans h.1)
    have ho : (c τ.toShape.left=i ∧ c τ.toShape.right=j) ∨
        (c τ.toShape.left=j ∧ c τ.toShape.right=i) := Or.inl h₁
    rw [ite_eq_left ho, ite_eq_left h₁, ite_eq_right h₂, add_zero]
  · simp only [h₁, false_or, ite_false, zero_add]

/-- An exact actual boundary sector decomposition. The subtraction keeps
its literal used rows and is not a difference-defined error term. -/
theorem boundaryPairRemainder_eq_covariance_sub_used (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) :
    boundaryPairRemainder τ v =
      boundaryPairKernel v ⊙ (τ.toShape.matrix v + (τ.toShape.matrix v)ᵀ) -
        boundaryPairUsedRows τ v := by
  apply Matrix.ext
  intro i j
  by_cases hij : i=j
  · subst j
    simp [boundaryPairRemainder, boundaryPairUsedRows, Matrix.hadamard_apply,
      FramedShape.matrix_diag_eq_zero]
  · have hsum (s : Fin τ.squares ↪ Fin m) :
        (∑r ∈ (Finset.univ.map s)ᶜ, pairRemainder d (v r i) (v r j)) =
        boundaryPairKernel v i j - ∑r ∈ Finset.univ.map s, pairRemainder d (v r i) (v r j) := by
      have h := Finset.sum_compl_add_sum (Finset.univ.map s)
        (fun r => pairRemainder d (v r i) (v r j))
      exact eq_sub_of_add_eq h
    have hpoint (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d) :
        (if boundaryPairMatch τ c i j then
          (∑r ∈ (Finset.univ.map s)ᶜ, pairRemainder d (v r i) (v r j)) *
            τ.toShape.labelingWeight v s c else 0) =
        boundaryPairKernel v i j *
          (if boundaryPairMatch τ c i j then τ.toShape.labelingWeight v s c else 0) -
        (if boundaryPairMatch τ c i j then
          (∑r ∈ Finset.univ.map s, pairRemainder d (v r i) (v r j)) *
            τ.toShape.labelingWeight v s c else 0) := by
      by_cases hb : boundaryPairMatch τ c i j
      · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left hb, hsum, sub_mul]
      · simp only [hb, ite_false, mul_zero, sub_zero]
    simp only [boundaryPairRemainder, boundaryPairUsedRows, ite_eq_right hij,
      Matrix.hadamard_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.sub_apply]
    simp_rw [hpoint]
    simp only [Finset.sum_sub_distrib, ←Finset.mul_sum]
    rw [boundary_matching_weight_sum τ v i j hij]

private theorem qf_shift_posSemidef {A : Mat d} {a : ℝ} (hA : QFBound A a) :
    (a • (1 : Mat d) + A).PosSemidef := by
  refine posSemidef_iff_real.mpr ⟨(isSymm_one.smul a).add hA.1, fun x => ?_⟩
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h := (abs_le.mp (hA.2 x)).1
  linarith

/-- Schur multiplication pays the two actual quadratic-form radii, with
no dimension or Frobenius conversion. -/
theorem qfBound_hadamard {A B : Mat d} {a b : ℝ}
    (hA : QFBound A a) (hB : QFBound B b) : QFBound (A ⊙ B) (a*b) := by
  have hAp := qf_shift_posSemidef hA
  have hAn := qf_shift_posSemidef hA.neg
  have hBp := qf_shift_posSemidef hB
  have hBn := qf_shift_posSemidef hB.neg
  have hp := (hAp.hadamard hBp).add (hAn.hadamard hBn)
  have hn := (hAp.hadamard hBn).add (hAn.hadamard hBp)
  have ep : (a • (1 : Mat d)+A) ⊙ (b • (1 : Mat d)+B) +
      (a • (1 : Mat d)+ -A) ⊙ (b • (1 : Mat d)+ -B) =
      (2 : ℝ) • ((a*b) • (1 : Mat d) + A ⊙ B) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.hadamard_apply, smul_eq_mul, Matrix.one_apply]
    by_cases h : i=j <;> simp only [h, ite_true, ite_false] <;> ring
  have en : (a • (1 : Mat d)+A) ⊙ (b • (1 : Mat d)+ -B) +
      (a • (1 : Mat d)+ -A) ⊙ (b • (1 : Mat d)+B) =
      (2 : ℝ) • ((a*b) • (1 : Mat d) - A ⊙ B) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.hadamard_apply, smul_eq_mul, Matrix.one_apply]
    by_cases h : i=j <;> simp only [h, ite_true, ite_false] <;> ring
  rw [ep] at hp
  rw [en] at hn
  refine ⟨(isHermitian_iff_isSymm.mpr hA.1).hadamard
    (isHermitian_iff_isSymm.mpr hB.1) |>.isSymm, fun x => ?_⟩
  have hp' := (posSemidef_iff_real.mp hp).2 x
  have hn' := (posSemidef_iff_real.mp hn).2 x
  simp only [smul_mulVec, add_mulVec, sub_mulVec, one_mulVec,
    dotProduct_smul, dotProduct_add, dotProduct_sub, smul_eq_mul] at hp' hn'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

noncomputable def columnH2Fluctuation (v : Fin m → Fin d → ℝ) (a : Fin d) : ℝ :=
  ∑r : Fin m, centeredSquareCoordinate v (r,a)

theorem boundaryPairKernel_eq_h2Gram_add_linear (v : Fin m → Fin d → ℝ) :
    boundaryPairKernel v = h2Gram v +
      (Matrix.of fun i j => (columnH2Fluctuation v i + columnH2Fluctuation v j)/(d : ℝ)) := by
  ext i j
  simp only [boundaryPairKernel, pairRemainder, h2Gram_apply, Matrix.add_apply, Matrix.of_apply,
    columnH2Fluctuation, centeredSquareCoordinate, sampleHermite_two,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Finset.sum_add_distrib]
  congr 1
  rw [←Finset.sum_add_distrib, Finset.sum_div]

/-- On the actual offdiagonal source, the covariance mean is exactly zero.
The two linear H₂ branches are retained as diagonal multipliers. -/
theorem boundaryPairKernel_hadamard_eq_centered (v : Fin m → Fin d → ℝ)
    (S : Mat d) (hdiag : ∀i, S i i = 0) :
    boundaryPairKernel v ⊙ S = centeredH2Gram v ⊙ S + (d : ℝ)⁻¹ •
      (Matrix.diagonal (columnH2Fluctuation v)*S + S*Matrix.diagonal (columnH2Fluctuation v)) := by
  rw [boundaryPairKernel_eq_h2Gram_add_linear, centeredH2Gram_eq]
  ext i j
  simp only [Matrix.hadamard_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  by_cases hij : i=j
  · subst j
    simp only [hdiag, mul_zero, zero_mul, add_zero]
  · simp only [ite_eq_right hij, mul_zero, sub_zero]
    ring

private theorem qfBound_of_symmetric_norm {A : Mat d} {a : ℝ}
    (hA : A.IsSymm) (ha : ‖A‖ ≤ a) : QFBound A a := by
  by_cases hd : d=0
  · subst d
    exact ⟨hA, fun x => by simp⟩
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
  have hs : IsSelfAdjoint A := (isHermitian_iff_isSymm.mpr hA).isSelfAdjoint
  have hh : QFBound (cfc (id : ℝ → ℝ) A) a := QFBound_cfc hA fun x hx => by
    simpa only [id_eq, Real.norm_eq_abs] using (spectrum.norm_le_norm_of_mem hx).trans ha
  simpa only [cfc_id ℝ A hs] using hh

/-- A deterministic bound for the genuine unrestricted boundary-pair
sector against the same actual source radius. There is no dimension loss. -/
theorem boundaryPairKernel_hadamard_qfBound (v : Fin m → Fin d → ℝ)
    {S : Mat d} {R eta s : ℝ} (hS : QFBound S R) (hR : 0 ≤ R)
    (hdiag : ∀i, S i i = 0) (hs : 0 ≤ s)
    (hcov : ‖centeredH2Gram v‖ ≤ eta)
    (ht : ∀i, |columnH2Fluctuation v i| ≤ s) :
    QFBound (boundaryPairKernel v ⊙ S) ((eta + 2*(d : ℝ)⁻¹*s)*R) := by
  let D := Matrix.diagonal (columnH2Fluctuation v)
  have hD : ‖D‖ ≤ s := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hs).mpr (fun i => by simpa only [Real.norm_eq_abs] using ht i)
  have hSn := norm_le_of_qfBound hS hR
  have hprod : ‖D*S+S*D‖ ≤ 2*s*R := by
    apply (norm_add_le _ _).trans
    have h₁ := (norm_mul_le D S).trans (mul_le_mul hD hSn (norm_nonneg _) hs)
    have h₂ := (norm_mul_le S D).trans (mul_le_mul hSn hD (norm_nonneg _) hR)
    nlinarith only [h₁, h₂]
  have hsym : (D*S+S*D).IsSymm := by
    change (D*S+S*D)ᵀ = D*S+S*D
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hS.1.eq]
    have hDt : Dᵀ = D := (Matrix.isSymm_diagonal _).eq
    rw [hDt]
    exact add_comm _ _
  have hc := qfBound_hadamard (qfBound_of_symmetric_norm (centeredH2Gram_isSymm v) hcov) hS
  have hp := (qfBound_of_symmetric_norm hsym hprod).smul (d : ℝ)⁻¹
  have hh := hc.add hp
  rw [←boundaryPairKernel_hadamard_eq_centered v S hdiag] at hh
  apply hh.mono
  rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d))]
  ring_nf
  exact le_rfl

theorem boundaryPairRemainder_signed_eq_covariance_sub_used
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    (∑τ ∈ H.support, H τ • boundaryPairRemainder τ v) =
      boundaryPairKernel v ⊙ (evaluateFramed v H + (evaluateFramed v H)ᵀ) -
        ∑τ ∈ H.support, H τ • boundaryPairUsedRows τ v := by
  simp only [boundaryPairRemainder_eq_covariance_sub_used, smul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [←HorizontalMPEvolution.source_sum_eq_evaluateFramed H v]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.hadamard_apply,
    Matrix.add_apply, Matrix.transpose_apply, mul_add, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

/-- Operator bound for the actual centered covariance part of a boundary
collision; it is valid for a correlated source on the same sample. -/
theorem centeredBoundary_hadamard_norm_le (v : Fin m → Fin d → ℝ)
    (S : Mat d) (hS : S.IsSymm) :
    ‖centeredH2Gram v ⊙ S‖ ≤ ‖centeredH2Gram v‖ * ‖S‖ := by
  exact norm_le_of_qfBound
    (qfBound_hadamard (qfBound_of_symmetric_norm (centeredH2Gram_isSymm v) le_rfl)
      (qfBound_of_symmetric_norm hS le_rfl)) (by positivity)

end EllipsoidFitting.Graph.FreshBoundaryCovariance

end

/-! ## `boundary_entry_moment` -/

section

open MeasureTheory Matrix Polynomial
open scoped Classical BigOperators NNReal ENNReal
set_option maxRecDepth 4096
namespace EllipsoidFitting.Graph.FreshBoundaryEntryProbability
open GaussianLinearHilbertMoment GaussianProductQuadratic GaussianCreationMoment
variable {m : ℕ}

noncomputable def scalarH2MomentConstant : ℝ := (4*(64 : ℝ))^128
noncomputable def covarianceMomentConstant : ℝ := scalarH2MomentConstant^2

noncomputable def h2PairCovariance (ν : ℝ≥0) (x y : Fin m → ℝ) : ℝ :=
  ∑r : Fin m,(x r^2-(ν : ℝ))*(y r^2-(ν : ℝ))

noncomputable def h2PairPolynomial (ν : ℝ≥0) : MvPolynomial (Fin m ⊕ Fin m) ℝ :=
  ∑r : Fin m,(MvPolynomial.X (Sum.inl r)^2-MvPolynomial.C (ν : ℝ))*
    (MvPolynomial.X (Sum.inr r)^2-MvPolynomial.C (ν : ℝ))

theorem h2PairPolynomial_eval (ν : ℝ≥0) (x y : Fin m → ℝ) :
    MvPolynomial.eval (Sum.elim x y) (h2PairPolynomial ν)=h2PairCovariance ν x y :=by
  simp only [h2PairPolynomial,h2PairCovariance,map_sum,map_mul,map_sub,map_pow,
    MvPolynomial.eval_X,MvPolynomial.eval_C,Sum.elim_inl,Sum.elim_inr]

theorem integrable_h2PairCovariance_abs128 (ν : ℝ≥0) :
    Integrable (fun p : (Fin m → ℝ)×(Fin m → ℝ)=>|h2PairCovariance ν p.1 p.2|^128)
      ((iidGaussian (Fin m) ν).prod (iidGaussian (Fin m) ν)) :=by
  apply (integrable_pairPolynomial ν ((h2PairPolynomial (m:=m) ν)^(2*64))).congr
  filter_upwards [] with p
  rw [MvPolynomial.eval_pow,h2PairPolynomial_eval]
  change h2PairCovariance ν p.1 p.2^(2*64)=|h2PairCovariance ν p.1 p.2|^(2*64)
  rw [pow_abs_two_mul]

theorem integral_scalar_h2_abs128_le (ν : ℝ≥0) (i : Fin m) :
    (∫x : Fin m → ℝ,|x i^2-(ν : ℝ)|^128 ∂iidGaussian (Fin m) ν)≤
      scalarH2MomentConstant*(ν : ℝ)^128 :=by
  have he (x : Fin m → ℝ) :
      centeredQuadraticVariance ν (Matrix.diagonal (Pi.single i (1 : ℝ))) x=x i^2-(ν : ℝ) :=by
    simp [centeredQuadraticVariance,Matrix.mulVec_diagonal,dotProduct,Pi.single_apply,pow_two]
  have hf : frobInner (Matrix.diagonal (Pi.single i (1 : ℝ)))
      (Matrix.diagonal (Pi.single i (1 : ℝ)))=1 :=by
    simp [frobInner_eq_sum,Matrix.diagonal_apply,Pi.single_apply]
  have h :=integral_abs_centeredQuadraticVariance_even_le ν
    (Matrix.diagonal (Pi.single i (1 : ℝ))) (Matrix.isSymm_diagonal _) 64
  simpa only [he,hf,one_pow,mul_one,scalarH2MomentConstant,Nat.cast_ofNat] using h

theorem integrable_h2Energy_pow64 (ν : ℝ≥0) :
    Integrable (fun x : Fin m → ℝ=>(∑r : Fin m,(x r^2-(ν : ℝ))^2)^64)
      (iidGaussian (Fin m) ν) :=by
  let P : MvPolynomial (Fin m) ℝ :=∑r : Fin m,(MvPolynomial.X r^2-MvPolynomial.C (ν : ℝ))^2
  apply (integrable_iid_polynomial_eval ν (P^64)).congr
  filter_upwards [] with x
  rw [MvPolynomial.eval_pow]
  simp only [P,MvPolynomial.eval_sum,MvPolynomial.eval_pow,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C]

theorem integral_h2Energy_pow64_le (ν : ℝ≥0) :
    (∫x : Fin m → ℝ,(∑r : Fin m,(x r^2-(ν : ℝ))^2)^64 ∂iidGaussian (Fin m) ν)≤
      scalarH2MomentConstant*(ν : ℝ)^128*(m : ℝ)^64 :=by
  have he (x : Fin m → ℝ) (i : Fin m) :
      ((x i^2-(ν : ℝ))^2)^64=|x i^2-(ν : ℝ)|^128 :=by
    rw [show (128 : ℕ)=2*64 by norm_num,pow_abs_two_mul,pow_mul]
  have hi (i : Fin m) : Integrable (fun x : Fin m → ℝ=>((x i^2-(ν : ℝ))^2)^64)
      (iidGaussian (Fin m) ν) :=by
    let P : MvPolynomial (Fin m) ℝ :=(MvPolynomial.X i^2-MvPolynomial.C (ν : ℝ))^2
    apply (integrable_iid_polynomial_eval ν (P^64)).congr
    filter_upwards [] with x
    rw [MvPolynomial.eval_pow]
    simp only [P,MvPolynomial.eval_pow,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C]
  have hm (i : Fin m) : (∫x : Fin m → ℝ,((x i^2-(ν : ℝ))^2)^64 ∂iidGaussian (Fin m) ν)≤
      scalarH2MomentConstant*(ν : ℝ)^128 :=by
    simpa only [he] using integral_scalar_h2_abs128_le ν i
  have h :=weighted_power_moment_le (iidGaussian (Fin m) ν) (fun _ : Fin m=>(1 : ℝ))
    (fun i x=>(x i^2-(ν : ℝ))^2) 64 (by norm_num) (fun _=>by norm_num)
    (fun _ _=>sq_nonneg _) hi hm
  simpa only [one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using h

theorem h2PairCovariance_eq_quadratic (ν : ℝ≥0) (x y : Fin m → ℝ) :
    h2PairCovariance ν x y=
      centeredQuadraticVariance ν (Matrix.diagonal (fun r=>x r^2-(ν : ℝ))) y :=by
  simp only [h2PairCovariance,centeredQuadraticVariance,
    Matrix.trace_diagonal,dotProduct,Matrix.mulVec_diagonal,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem frob_diagonal_h2 (ν : ℝ≥0) (x : Fin m → ℝ) :
    frobInner (Matrix.diagonal (fun r=>x r^2-(ν : ℝ)))
      (Matrix.diagonal (fun r=>x r^2-(ν : ℝ)))=∑r : Fin m,(x r^2-(ν : ℝ))^2 :=by
  simp [frobInner_eq_sum,Matrix.diagonal_apply,pow_two]

theorem integral_h2PairCovariance_abs128_le (ν : ℝ≥0) :
    (∫p : (Fin m → ℝ)×(Fin m → ℝ),|h2PairCovariance ν p.1 p.2|^128
      ∂((iidGaussian (Fin m) ν).prod (iidGaussian (Fin m) ν)))≤
      covarianceMomentConstant*(ν : ℝ)^256*(m : ℝ)^64 :=by
  rw [integral_prod _ (integrable_h2PairCovariance_abs128 ν)]
  have hc (x : Fin m → ℝ) :
      (∫y : Fin m → ℝ,|h2PairCovariance ν x y|^128 ∂iidGaussian (Fin m) ν)≤
      scalarH2MomentConstant*(ν : ℝ)^128*(∑r : Fin m,(x r^2-(ν : ℝ))^2)^64 :=by
    have h :=integral_abs_centeredQuadraticVariance_even_le ν
      (Matrix.diagonal (fun r=>x r^2-(ν : ℝ))) (Matrix.isSymm_diagonal _) 64
    simpa only [←h2PairCovariance_eq_quadratic,frob_diagonal_h2,
      scalarH2MomentConstant,Nat.cast_ofNat] using h
  have hi :=(integrable_h2Energy_pow64 (m:=m) ν).const_mul
    (scalarH2MomentConstant*(ν : ℝ)^128)
  calc
    _ ≤ ∫x : Fin m → ℝ,scalarH2MomentConstant*(ν : ℝ)^128*
        (∑r : Fin m,(x r^2-(ν : ℝ))^2)^64 ∂iidGaussian (Fin m) ν :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x=>integral_nonneg (fun _=>by positivity)))
        hi (Filter.Eventually.of_forall hc)
    _ = scalarH2MomentConstant*(ν : ℝ)^128*
        (∫x : Fin m → ℝ,(∑r : Fin m,(x r^2-(ν : ℝ))^2)^64 ∂iidGaussian (Fin m) ν) :=
      integral_const_mul _ _
    _ ≤ scalarH2MomentConstant*(ν : ℝ)^128*
        (scalarH2MomentConstant*(ν : ℝ)^128*(m : ℝ)^64) :=
      mul_le_mul_of_nonneg_left (integral_h2Energy_pow64_le ν) (by unfold scalarH2MomentConstant; positivity)
    _ = _ :=by unfold covarianceMomentConstant; ring

end EllipsoidFitting.Graph.FreshBoundaryEntryProbability

end

/-! ## `boundary_forcing` -/

section

open Matrix MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.FreshBoundaryCovariance
open ProperRecursion VerticalRepeatedRowSplit VerticalLongFiniteCoefficients
  HorizontalMPEvolution MPForcedRecurrence FreshBoundaryPairContractions
variable {d m : ℕ}

noncomputable def unrestrictedBoundaryPair (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  boundaryPairKernel v ⊙ (τ.toShape.matrix v+(τ.toShape.matrix v)ᵀ)

noncomputable def boundaryInitialOf (H : FramedCombination) (B : FramedShape → Mat d) : Mat d :=
  -(∑τ ∈ H.support, H τ • B τ)

noncomputable def boundaryForcingOf (H : FramedCombination) (B : FramedShape → Mat d) : ℕ → Mat d
  | 0 => -(∑τ ∈ H.support, H τ • (rootPairCoefficient τ d • B τ+B τ.wrap))
  | r+1 => -(∑τ ∈ H.support, H τ •
      (rootPairCoefficient (FramedShape.stem r τ.wrap) d • B (FramedShape.stem r τ.wrap)+
        B (FramedShape.stem r τ.wrap).wrap))

noncomputable def boundaryPairInitial (H : FramedCombination) (v : Fin m → Fin d → ℝ) : Mat d :=
  boundaryInitialOf H (fun τ => boundaryPairRemainder τ v)

noncomputable def boundaryPairForcing (H : FramedCombination) (v : Fin m → Fin d → ℝ) : ℕ → Mat d :=
  boundaryForcingOf H (fun τ => boundaryPairRemainder τ v)

noncomputable def boundaryPairRawResponse (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (gamma : ℝ) (N : ℕ) : Mat d :=
  rawPrimitiveConvolution v gamma (forcingPrimitive (boundaryPairInitial H v) (boundaryPairForcing H v)) N

noncomputable def unrestrictedBoundaryPairInitial (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d := boundaryInitialOf H (fun τ => unrestrictedBoundaryPair τ v)

noncomputable def unrestrictedBoundaryPairForcing (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : ℕ → Mat d := boundaryForcingOf H (fun τ => unrestrictedBoundaryPair τ v)

noncomputable def unrestrictedBoundaryPairRawResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (gamma : ℝ) (N : ℕ) : Mat d :=
  rawPrimitiveConvolution v gamma
    (forcingPrimitive (unrestrictedBoundaryPairInitial H v) (unrestrictedBoundaryPairForcing H v)) N

noncomputable def usedRowsBoundaryPairInitial (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d := boundaryInitialOf H (fun τ => boundaryPairUsedRows τ v)

noncomputable def usedRowsBoundaryPairForcing (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : ℕ → Mat d := boundaryForcingOf H (fun τ => boundaryPairUsedRows τ v)

noncomputable def usedRowsBoundaryPairRawResponse (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (gamma : ℝ) (N : ℕ) : Mat d :=
  rawPrimitiveConvolution v gamma
    (forcingPrimitive (usedRowsBoundaryPairInitial H v) (usedRowsBoundaryPairForcing H v)) N

private theorem boundaryInitialOf_sub (H : FramedCombination) (B C : FramedShape → Mat d) :
    boundaryInitialOf H (fun τ => B τ-C τ) = boundaryInitialOf H B-boundaryInitialOf H C := by
  simp only [boundaryInitialOf, smul_sub, Finset.sum_sub_distrib]
  abel

private theorem boundaryForcingOf_sub (H : FramedCombination) (B C : FramedShape → Mat d) (n : ℕ) :
    boundaryForcingOf H (fun τ => B τ-C τ) n = boundaryForcingOf H B n-boundaryForcingOf H C n := by
  cases n <;> simp only [boundaryForcingOf, smul_sub, smul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib] <;> abel

private theorem forcingPrimitive_sub (i j : Mat d) (E F : ℕ → Mat d) (n : ℕ) :
    forcingPrimitive (i-j) (fun r => E r-F r) n =
      forcingPrimitive i E n-forcingPrimitive j F n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [forcingPrimitive_succ, ih, forcingPrimitive_succ, forcingPrimitive_succ]; abel

theorem boundaryPairInitial_eq_unrestricted_sub_used (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) :
    boundaryPairInitial H v = unrestrictedBoundaryPairInitial H v-usedRowsBoundaryPairInitial H v := by
  have hb : (fun τ => boundaryPairRemainder τ v) =
      fun τ => unrestrictedBoundaryPair τ v-boundaryPairUsedRows τ v :=
    funext (fun τ => boundaryPairRemainder_eq_covariance_sub_used τ v)
  rw [boundaryPairInitial, hb, boundaryInitialOf_sub]
  rfl

theorem boundaryPairForcing_eq_unrestricted_sub_used (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (n : ℕ) :
    boundaryPairForcing H v n = unrestrictedBoundaryPairForcing H v n-usedRowsBoundaryPairForcing H v n := by
  have hb : (fun τ => boundaryPairRemainder τ v) =
      fun τ => unrestrictedBoundaryPair τ v-boundaryPairUsedRows τ v :=
    funext (fun τ => boundaryPairRemainder_eq_covariance_sub_used τ v)
  rw [boundaryPairForcing, hb, boundaryForcingOf_sub]
  rfl

/-- The whole literal initial/later boundary-pair forcing keeps its true
primitive, all endpoint multipliers, and its explicit used-row subtraction. -/
theorem boundaryPairRawResponse_eq_unrestricted_sub_used (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (gamma : ℝ) (N : ℕ) :
    boundaryPairRawResponse H v gamma N =
      unrestrictedBoundaryPairRawResponse H v gamma N-usedRowsBoundaryPairRawResponse H v gamma N := by
  have hf : boundaryPairForcing H v = fun n =>
      unrestrictedBoundaryPairForcing H v n-usedRowsBoundaryPairForcing H v n :=
    funext (boundaryPairForcing_eq_unrestricted_sub_used H v)
  rw [boundaryPairRawResponse, boundaryPairInitial_eq_unrestricted_sub_used, hf]
  simp only [rawPrimitiveConvolution, forcingPrimitive_sub, map_sub, smul_sub,
    Finset.sum_sub_distrib, unrestrictedBoundaryPairRawResponse, usedRowsBoundaryPairRawResponse]

end EllipsoidFitting.Graph.FreshBoundaryCovariance

end
