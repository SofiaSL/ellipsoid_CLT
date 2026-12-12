import graph.horizontal.mp_signed_graph_telescope
import graph.lifted_inverse_energy_event
import graph.polynomial.matrix_norm_moments
import graph.norm.weighted_tail
import graph.vertical.stem.row_depth_split
import Mathlib.Analysis.MeanInequalitiesPow
import graph.offdiag.graph_terminal_decay

/-!
# Mp whole terminal bound

This module collects the following parts, each in its own section:

- `mp_raw_primitive_cumulative_inverse`
- `mp_single_source_error`: The literal symmetrized source error for long horizontal spines
- `mp_single_source_recurrence`: Actual MP forcing for an individual oriented horizontal source
- `mp_source_moment_reduction`: Original coefficient L1 reduces the actual long-spine moment
- `mp_whole_terminal_bound`: All three actual terminal modes share one decaying bound
-/

/-! ## `mp_raw_primitive_cumulative_inverse` -/

section

open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open MPInverse VerticalRawEvaluation

private theorem rawQ81_scalar_first_sub_second (γ : ℝ) :
    (1-2*γ)/(1-γ)^2-1/(1-γ)^2=(-2*γ)*(1/(1-γ)^2) := by
  ring

private theorem rawQ81_scalar_one_sub_first (γ : ℝ) (hγ : γ  ≠  1) :
    1-(1-2*γ)/(1-γ)^2=γ^2*(1/(1-γ)^2) := by
  have hn : 1-γ  ≠  0 := sub_ne_zero.mpr (Ne.symm hγ)
  field_simp [hn]
  ring

private theorem rawQ81_three_increment {V : Type*} [AddCommGroup V] [Module ℝ V]
    (γ : ℝ) (hγ : γ  ≠  1) (u v w : V) :
    u+((1-2*γ)/(1-γ)^2) • (v-u)+(1/(1-γ)^2) • (w-v)=
      (1/(1-γ)^2) • (w-(2*γ) • v+γ^2 • u) := by
  calc
    _=(1-(1-2*γ)/(1-γ)^2) • u+
        ((1-2*γ)/(1-γ)^2-1/(1-γ)^2) • v+(1/(1-γ)^2) • w := by module
    _=_ := by
      rw [rawQ81_scalar_one_sub_first γ hγ,rawQ81_scalar_first_sub_second]
      module

/-- The cap-zero primitive retains the literal boundary multiplier. -/
theorem rawMPPrimitivePolynomial_zero_formula (γ : ℝ) :
    rawMPPrimitivePolynomial γ 0=(1/(1-γ)^2) • signedOrthogonalMode γ 0 := by
  unfold rawMPPrimitivePolynomial
  simp only [Nat.zero_add,Finset.sum_range_one,pow_zero,mul_one,
    rawPathCutMultiplier_at_boundary,mpGraphPolynomial_zero,signedOrthogonalMode_zero]

/-- The cap-one base is separate; no truncated negative index is inserted. -/
theorem rawMPPrimitivePolynomial_one_formula (γ : ℝ) :
    rawMPPrimitivePolynomial γ 1=(1/(1-γ)^2) •
      (signedOrthogonalMode γ 1-(2*γ) • signedOrthogonalMode γ 0) := by
  have h0 : rawPathCutMultiplier γ 1 0=(1-2*γ)/(1-γ)^2 :=
    rawPathCutMultiplier_next_boundary γ 0
  have h1 : rawPathCutMultiplier γ 1 1=1/(1-γ)^2 :=
    rawPathCutMultiplier_at_boundary γ 1
  have hq : rawMPPrimitivePolynomial γ 1=
      ((1-2*γ)/(1-γ)^2) • signedGraphMode γ 0+
        (1/(1-γ)^2) • signedGraphMode γ 1 := by
    unfold rawMPPrimitivePolynomial
    rw [Finset.sum_range_succ,Finset.sum_range_one]
    simp only [signedGraphMode,smul_smul,pow_zero,pow_one,mul_one,h0,h1]
  have hz : signedGraphMode γ 0=signedOrthogonalMode γ 0 := by simp
  have hg1 : signedGraphMode γ 1=signedOrthogonalMode γ 1-signedOrthogonalMode γ 0 :=
    signedGraphMode_eq_signedOrthogonal_increment γ 0
  rw [hq,hz,hg1]
  calc
    _=((1-2*γ)/(1-γ)^2-1/(1-γ)^2) • signedOrthogonalMode γ 0+
        (1/(1-γ)^2) • signedOrthogonalMode γ 1 := by module
    _=_ := by rw [rawQ81_scalar_first_sub_second];module

/-- The four original raw records are combined before taking differences. -/
theorem rawMPPrimitivePolynomial_add_two_eq_second_difference
    (γ : ℝ) (hγ : γ  ≠  1) (n : ℕ) :
    rawMPPrimitivePolynomial γ (n+2)=(1/(1-γ)^2) •
      (signedOrthogonalMode γ (n+2)-(2*γ) • signedOrthogonalMode γ (n+1)+
        γ^2 • signedOrthogonalMode γ n) := by
  have hq : rawMPPrimitivePolynomial γ (n+2)=
      ∑k∈Finset.range (n+3),rawPathCutMultiplier γ (n+2) k • signedGraphMode γ k := by
    unfold rawMPPrimitivePolynomial
    rw [show n+2+1=n+3 by omega]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [signedGraphMode,smul_smul]
  have hg2 : signedGraphMode γ (n+2)=
      signedOrthogonalMode γ (n+2)-signedOrthogonalMode γ (n+1) := by
    simpa only [Nat.add_assoc] using signedGraphMode_eq_signedOrthogonal_increment γ (n+1)
  have hg1 := signedGraphMode_eq_signedOrthogonal_increment γ n
  rw [hq,rawPathCut_sum γ hγ n (signedGraphMode γ),
    sum_signedGraphMode_eq_signedOrthogonal,hg1,hg2]
  exact rawQ81_three_increment γ hγ _ _ _

theorem sum_rawMPPrimitivePolynomial_range_one (γ : ℝ) :
    (∑k∈Finset.range 1,rawMPPrimitivePolynomial γ k)=
      (1/(1-γ)^2) • mpInversePolynomial γ 0 := by
  rw [Finset.sum_range_one,rawMPPrimitivePolynomial_zero_formula]
  simp only [signedOrthogonalMode_zero,mpInversePolynomial_zero]

theorem sum_rawMPPrimitivePolynomial_range_two (γ : ℝ) :
    (∑k∈Finset.range 2,rawMPPrimitivePolynomial γ k)=
      (1/(1-γ)^2) • (mpInversePolynomial γ 1-(2*γ) • mpInversePolynomial γ 0) := by
  rw [Finset.sum_range_succ,Finset.sum_range_one,
    rawMPPrimitivePolynomial_zero_formula,rawMPPrimitivePolynomial_one_formula,
    mpInversePolynomial_succ_eq_add_signedOrthogonal,mpInversePolynomial_zero,
    signedOrthogonalMode_zero]
  module

/-- The literal cumulative cap n+2 has exactly THREE adjacent inverse
polynomials. This never identifies one standalone raw primitive with p. -/
theorem sum_rawMPPrimitivePolynomial_padded_eq_adjacent_inverse
    (γ : ℝ) (hγ : γ  ≠  1) (n : ℕ) :
    (∑k∈Finset.range (n+3),rawMPPrimitivePolynomial γ k)=
      (1/(1-γ)^2) • (mpInversePolynomial γ (n+2)-
        (2*γ) • mpInversePolynomial γ (n+1)+γ^2 • mpInversePolynomial γ n) := by
  induction n with
  | zero =>
    rw [show (0 : ℕ)+3=2+1 by rfl,Finset.sum_range_succ,
      sum_rawMPPrimitivePolynomial_range_two,
      rawMPPrimitivePolynomial_add_two_eq_second_difference γ hγ 0]
    simp only [mpInversePolynomial_succ_eq_add_signedOrthogonal,
      mpInversePolynomial_zero,signedOrthogonalMode_zero,Nat.zero_add]
    module
  | succ n ih =>
    change (∑k∈Finset.range ((n+3)+1),rawMPPrimitivePolynomial γ k)=
      (1/(1-γ)^2) • (mpInversePolynomial γ (n+3)-
        (2*γ) • mpInversePolynomial γ (n+2)+γ^2 • mpInversePolynomial γ (n+1))
    have hq : rawMPPrimitivePolynomial γ (n+3)=(1/(1-γ)^2) •
        (signedOrthogonalMode γ (n+3)-(2*γ) • signedOrthogonalMode γ (n+2)+
          γ^2 • signedOrthogonalMode γ (n+1)) := by
      simpa only [Nat.add_assoc] using
        rawMPPrimitivePolynomial_add_two_eq_second_difference γ hγ (n+1)
    have hp1 := mpInversePolynomial_succ_eq_add_signedOrthogonal γ n
    have hp2 : mpInversePolynomial γ (n+2)=mpInversePolynomial γ (n+1)+
        signedOrthogonalMode γ (n+2) := by
      simpa only [Nat.add_assoc] using mpInversePolynomial_succ_eq_add_signedOrthogonal γ (n+1)
    have hp3 : mpInversePolynomial γ (n+3)=mpInversePolynomial γ (n+2)+
        signedOrthogonalMode γ (n+3) := by
      simpa only [Nat.add_assoc] using mpInversePolynomial_succ_eq_add_signedOrthogonal γ (n+2)
    rw [Finset.sum_range_succ,ih,hq]
    simp only [hp1,hp2,hp3]
    module

/-- A prefix range N uses indices N-1,N-2,N-3, at the SAME actual N. -/
theorem sum_rawMPPrimitivePolynomial_range_eq_adjacent_inverse
    (γ : ℝ) (hγ : γ  ≠  1) (N : ℕ) (hN : 3  ≤  N) :
    (∑k∈Finset.range N,rawMPPrimitivePolynomial γ k)=
      (1/(1-γ)^2) • (mpInversePolynomial γ (N-1)-
        (2*γ) • mpInversePolynomial γ (N-2)+γ^2 • mpInversePolynomial γ (N-3)) := by
  have hn : N-3+3=N := by omega
  have h1 : N-3+2=N-1 := by omega
  have h2 : N-3+1=N-2 := by omega
  simpa only [hn,h1,h2] using
    sum_rawMPPrimitivePolynomial_padded_eq_adjacent_inverse γ hγ (N-3)

end EllipsoidFitting.Graph.HorizontalMPEvolution

end

/-! ## `mp_single_source_error` -/

section

/-! # The literal symmetrized source error for long horizontal spines

An individual oriented source need not lie in horizontalSpace. Its correct
comparison uses the symmetric source matrix, so that no antisymmetric
zero-mode artifact is asserted small. The actual horizontal error is the
original coefficient sum of these literal source errors. Their Gaussian
moments exist; no quantitative Wick bound is assumed or claimed.
-/

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open ProperRecursion WrapTelescope VerticalRepeatedRowSplit VerticalMPCollision
  MPForcedRecurrence MPInverse VerticalRawEvaluation OriginalEstimatesProof
  HorizontalChainMoments

variable {d m : ℕ}

noncomputable def symmetrizedFramedSource (τ : FramedShape)
    (v : Fin m→ Fin d→ℝ) : Mat d :=
  (1/2 : ℝ) • (τ.toShape.matrix v+(τ.toShape.matrix v).transpose)

theorem symmetrizedFramedSource_isSymm (τ : FramedShape) (v : Fin m→ Fin d→ℝ) :
    (symmetrizedFramedSource τ v).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [symmetrizedFramedSource,Matrix.smul_apply,Matrix.add_apply,
    Matrix.transpose_apply,smul_eq_mul]
  ring

theorem symmetrizedFramedSource_isPolyFn (τ : FramedShape) (i j : Fin d) :
    IsPolyFn (fun v : Fin m→ Fin d→ℝ=>symmetrizedFramedSource τ v i j) := by
  exact ((τ.toShape.matrix_isPolyFn i j).add (τ.toShape.matrix_isPolyFn j i)).smul (1/2 : ℝ)

/-- The actual wrap operator takes every polynomial matrix to a polynomial
matrix. This does not use spectral confinement or a comparison estimate. -/
theorem offdiagLiftConstraint_isPolyFn_apply
    {A : (Fin m→ Fin d→ℝ)→ Mat d}
    (hA : ∀i j,IsPolyFn (fun v=>A v i j)) (i j : Fin d) :
    IsPolyFn (fun v=>offdiagLiftConstraint v (A v) i j) := by
  by_cases hij : i=j
  · subst j
    simp only [offdiagLiftConstraint_apply,SeedAlgebra.seedOffDiag,ite_true]
    exact IsPolyFn.const 0
  · simp only [offdiagLiftConstraint_apply,SeedAlgebra.seedOffDiag,ite_eq_right hij,
      liftMap_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
      constraintMap_apply,Matrix.mulVec,dotProduct]
    apply IsPolyFn.sum
    intro a _
    exact (IsPolyFn.sum Finset.univ (fun x _=>
      (IsPolyFn.coord a x).mul (IsPolyFn.sum Finset.univ
        (fun y _=>(hA x y).mul (IsPolyFn.coord a y))))).mul
      ((IsPolyFn.coord a i).mul (IsPolyFn.coord a j))

theorem offdiagLiftConstraint_isSymm_apply (v : Fin m→ Fin d→ℝ) (A : Mat d) :
    (offdiagLiftConstraint v A).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  by_cases hij : i=j
  · subst j
    rfl
  · simp only [offdiagLiftConstraint_apply,SeedAlgebra.seedOffDiag,ite_eq_right hij,
      ite_eq_right (Ne.symm hij)]
    exact (liftMap_isSymm v (constraintMap v A)).apply i j

/-- Finite polynomial evaluation of the actual lifted operator preserves
entrywise polynomiality, even on dimension-dependent source matrices. -/
theorem offdiagLiftConstraint_aeval_isPolyFn
    {A : (Fin m→ Fin d→ℝ)→ Mat d}
    (hA : ∀i j,IsPolyFn (fun v=>A v i j)) (p : ℝ[X]) (i j : Fin d) :
    IsPolyFn (fun v=>aeval (offdiagLiftConstraint v) p (A v) i j) := by
  have hpow (n : ℕ) : ∀i j,IsPolyFn (fun v=>((offdiagLiftConstraint v)^n) (A v) i j) := by
    induction n with
    | zero => simpa only [pow_zero,Module.End.one_eq_id,LinearMap.id_apply] using hA
    | succ n ih =>
      simpa only [pow_succ',Module.End.mul_apply] using
        (offdiagLiftConstraint_isPolyFn_apply ih)
  simp only [Polynomial.aeval_eq_sum_range,LinearMap.sum_apply,LinearMap.smul_apply,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum _ (fun n _=>(hpow n i j).smul (p.coeff n))

theorem offdiagLiftConstraint_aeval_isSymm_apply (v : Fin m→ Fin d→ℝ)
    {A : Mat d} (hA : A.IsSymm) (p : ℝ[X]) :
    (aeval (offdiagLiftConstraint v) p A).IsSymm := by
  have hpow (n : ℕ) : (((offdiagLiftConstraint v)^n) A).IsSymm := by
    induction n with
    | zero => simpa only [pow_zero,Module.End.one_eq_id,LinearMap.id_apply] using hA
    | succ n ih =>
      simpa only [pow_succ',Module.End.mul_apply] using
        offdiagLiftConstraint_isSymm_apply v (((offdiagLiftConstraint v)^n) A)
  rw [Polynomial.aeval_eq_sum_range]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply]
  apply Matrix.IsSymm.ext
  intro i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro n _
  rw [(hpow n).apply]

noncomputable def singleSourceRawMPError (τ : FramedShape)
    (v : Fin m→ Fin d→ℝ) (γ : ℝ) (N : ℕ) : Mat d :=
  rawVerticalLeading v γ N (Finsupp.single τ 1)-
    aeval (offdiagLiftConstraint v) (rawMPPolynomial γ N) (symmetrizedFramedSource τ v)

theorem singleSourceRawMPError_isSymm (τ : FramedShape)
    (v : Fin m→ Fin d→ℝ) (γ : ℝ) (N : ℕ) :
    (singleSourceRawMPError τ v γ N).IsSymm :=
  (rawVerticalLeading_isSymm v γ N _).sub
    (offdiagLiftConstraint_aeval_isSymm_apply v (symmetrizedFramedSource_isSymm τ v) _)

theorem singleSourceRawMPError_isPolyFn (τ : FramedShape) (γ : ℝ) (N : ℕ)
    (i j : Fin d) : IsPolyFn (fun v : Fin m→ Fin d→ℝ=>singleSourceRawMPError τ v γ N i j) := by
  have hr:=rawVerticalLeading_isPolyFn (m:=m) (Finsupp.single τ 1) γ N i j
  have hp:=offdiagLiftConstraint_aeval_isPolyFn
    (symmetrizedFramedSource_isPolyFn (m:=m) τ) (rawMPPolynomial γ N) i j
  simpa only [singleSourceRawMPError,Matrix.sub_apply,neg_one_mul,sub_eq_add_neg] using
    hr.add (hp.smul (-1 : ℝ))

/-- All true signed source moments exist before their Wick enumeration. -/
theorem singleSourceRawMPError_integrable_norm_pow (τ : FramedShape)
    (γ : ℝ) (N p : ℕ) :
    Integrable (fun v : Fin m→ Fin d→ℝ=>‖singleSourceRawMPError τ v γ N‖^p)
      (gaussianSample d m) :=
  integrable_polynomial_matrix_norm_pow _ (singleSourceRawMPError_isPolyFn τ γ N) p

theorem singleSourceRawMPError_integrable_trace_pow (τ : FramedShape)
    (γ : ℝ) (N p : ℕ) :
    Integrable (fun v : Fin m→ Fin d→ℝ=>(singleSourceRawMPError τ v γ N^p).trace)
      (gaussianSample d m) :=
  (IsPolyFn.trace_pow (singleSourceRawMPError_isPolyFn τ γ N) p).integrable

theorem sum_symmetrizedFramedSource (H : FramedCombination) (hH : H∈horizontalSpace)
    (v : Fin m→ Fin d→ℝ) :
    (∑τ∈H.support,H τ • symmetrizedFramedSource τ v)=evaluateFramed v H := by
  have hs : (∑τ∈H.support,H τ • symmetrizedFramedSource τ v)=
      (1/2 : ℝ) • (∑τ∈H.support,H τ • (τ.toShape.matrix v+(τ.toShape.matrix v).transpose)) := by
    simp only [symmetrizedFramedSource,Finset.smul_sum,smul_comm (1/2 : ℝ)]
  rw [hs,oriented_source_sum,(evaluateFramed_horizontalSpace_isSymm v H hH).eq]
  module

/-- The exact original coefficient sum contains no auxiliary stem budget
and no requirement that an oriented singleton belong to horizontalSpace. -/
theorem horizontalRawMPError_eq_sum_singleSource (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) (γ : ℝ) (hH : H∈horizontalSpace)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (N : ℕ)
    (hm : ∀τ∈H.support,τ.squares+N ≤ m) :
    horizontalRawMPError H v γ N=
      ∑τ∈H.support,H τ • singleSourceRawMPError τ v γ N := by
  have hraw : rawVerticalLeading v γ N H=
      ∑τ∈H.support,H τ • rawVerticalLeading v γ N (Finsupp.single τ 1) := by
    conv_lhs => rw [←H.sum_single]
    simp only [Finsupp.sum,map_sum]
    apply Finset.sum_congr rfl
    intro τ _
    rw [show Finsupp.single τ (H τ)=H τ • Finsupp.single τ (1 : ℝ) by simp]
    rw [map_smul]
  have hpoly : aeval (offdiagLiftConstraint v) (rawMPPolynomial γ N) (evaluateFramed v H)=
      ∑τ∈H.support,H τ • aeval (offdiagLiftConstraint v) (rawMPPolynomial γ N)
        (symmetrizedFramedSource τ v) := by
    rw [←sum_symmetrizedFramedSource H hH v,map_sum]
    simp only [map_smul]
  have he:=rawVerticalLeading_eq_rawMPPolynomial_add_error H v γ hH hcal N hm
  calc
    horizontalRawMPError H v γ N=
        rawVerticalLeading v γ N H-
          aeval (offdiagLiftConstraint v) (rawMPPolynomial γ N) (evaluateFramed v H) := by
      rw [he]
      abel
    _=_ := by
      rw [hraw,hpoly,←Finset.sum_sub_distrib]
      simp only [singleSourceRawMPError,smul_sub]

end EllipsoidFitting.Graph.HorizontalMPEvolution

end

/-! ## `mp_single_source_recurrence` -/

section

/-! # Actual MP forcing for an individual oriented horizontal source

Symmetrizing the initial source is essential: a singleton oriented source
need not belong to horizontalSpace. The forcing remains the literal root,
nonroot, and finite-coordinate collision expression. Its actual signed
raw response is reconstructed without a quantitative error premise.
-/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open ProperRecursion WrapTelescope VerticalRepeatedRowSplit VerticalMPCollision
  MPForcedRecurrence MPInverse VerticalRawEvaluation

variable {d m : ℕ}

theorem constraintMap_transpose_eq (v : Fin m→ Fin d→ℝ) (A : Mat d) :
    constraintMap v A.transpose=constraintMap v A := by
  ext a
  exact Matrix.dotProduct_transpose_mulVec A (v a) (v a)

theorem offdiagLiftConstraint_transpose_eq (v : Fin m→ Fin d→ℝ) (A : Mat d) :
    offdiagLiftConstraint v A.transpose=offdiagLiftConstraint v A := by
  rw [offdiagLiftConstraint_apply,offdiagLiftConstraint_apply,constraintMap_transpose_eq]

theorem offdiagLiftConstraint_symmetrizedFramedSource (τ : FramedShape)
    (v : Fin m→ Fin d→ℝ) :
    offdiagLiftConstraint v (symmetrizedFramedSource τ v)=
      offdiagLiftConstraint v (τ.toShape.matrix v) := by
  rw [symmetrizedFramedSource,map_smul,map_add,offdiagLiftConstraint_transpose_eq]
  module

noncomputable def singleSourceMPForcing (τ : FramedShape)
    (v : Fin m→ Fin d→ℝ) (γ : ℝ) : ℕ→ Mat d
  | 0=>generalInitialMPError τ v γ
  | r+1=>verticalMPError (FramedShape.stem r τ.wrap) v γ

noncomputable def singleSourceMPPrimitive (τ : FramedShape)
    (v : Fin m→ Fin d→ℝ) (γ : ℝ) : ℕ→ Mat d :=
  forcingPrimitive (-compensatedWrapCollision τ v) (singleSourceMPForcing τ v γ)

theorem actualStem_zero_eq_symmetrized_source (τ : FramedShape)
    (v : Fin m→ Fin d→ℝ) (γ : ℝ) (hm : τ.squares ≤ m)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) :
    actualStemMatrix τ v 0=
      offdiagLiftConstraint v (symmetrizedFramedSource τ v)-
        γ • symmetrizedFramedSource τ v-compensatedWrapCollision τ v := by
  rw [offdiagLiftConstraint_symmetrizedFramedSource]
  have h:=wrap_eq_compensated τ v γ hm hcal
  change τ.wrap.toShape.matrix v=_
  rw [h,symmetrizedFramedSource]
  module

theorem actualStem_forcing_eq_symmetrized_source (τ : FramedShape)
    (v : Fin m→ Fin d→ℝ) (γ : ℝ)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (N r : ℕ)
    (hm : τ.squares+N ≤ m) (hr : r < N) :
    forcing γ (offdiagLiftConstraint v) (actualStemMatrix τ v) r=
      if r=0 then -γ • symmetrizedFramedSource τ v+singleSourceMPForcing τ v γ r
      else singleSourceMPForcing τ v γ r := by
  cases r with
  | zero=>
    simp only [ite_true,singleSourceMPForcing]
    change actualStemInitialDefect τ v γ=_
    rw [actualStemInitialDefect_eq_general τ v γ (by omega) hcal,symmetrizedFramedSource]
    module
  | succ r=>
    rw [actualStem_forcing_eq τ v γ hcal N (r+1) hm hr]
    rfl

/-- A literal single-source graph identity, without assuming that single
source lies in the horizontal span or that its oriented matrix is symmetric. -/
theorem actualStem_eq_graphPolynomial_add_source_primitive (τ : FramedShape)
    (v : Fin m→ Fin d→ℝ) (γ : ℝ)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (N : ℕ) (hm : τ.squares+N ≤ m) :
    actualStemMatrix τ v N=
      aeval (offdiagLiftConstraint v) (mpGraphPolynomial γ (N+1))
        (symmetrizedFramedSource τ v)+
      primitiveGraphResponse γ (offdiagLiftConstraint v) (singleSourceMPPrimitive τ v γ) N := by
  have h:=sequence_eq_graphPolynomial_add_response_of_forcing γ (offdiagLiftConstraint v)
    (actualStemMatrix τ v) (symmetrizedFramedSource τ v) (-compensatedWrapCollision τ v)
    (singleSourceMPForcing τ v γ) N
    (by simpa only [sub_eq_add_neg] using
      actualStem_zero_eq_symmetrized_source τ v γ (by omega) hcal)
    (fun r hr=>actualStem_forcing_eq_symmetrized_source τ v γ hcal N r hm hr)
  rw [add_assoc,propagator_add_response_eq_graph_primitive] at h
  simpa only [singleSourceMPPrimitive] using h

/-- The genuine fixed-source error moment is the whole signed convolution
of its original concrete collision primitive, with all depth labels retained. -/
theorem singleSourceRawMPError_eq_primitive_polynomial (τ : FramedShape)
    (v : Fin m→ Fin d→ℝ) (γ : ℝ)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (N : ℕ) (hm : τ.squares+N ≤ m) :
    singleSourceRawMPError τ v γ N=
      ∑j∈Finset.range (N+1),(-1 : ℝ)^j •
        aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (N-j))
          (singleSourceMPPrimitive τ v γ j) := by
  have hraw : rawVerticalLeading v γ N (Finsupp.single τ 1)=
      aeval (offdiagLiftConstraint v) (rawMPPolynomial γ N) (symmetrizedFramedSource τ v)+
      ∑l∈Finset.range (N+1),(rawPathCutMultiplier γ N l*(-1 : ℝ)^l) •
        primitiveGraphResponse γ (offdiagLiftConstraint v) (singleSourceMPPrimitive τ v γ) l := by
    have hlevel (l : ℕ) (hl : l∈Finset.range (N+1)) :
        verticalLevel v l (Finsupp.single τ 1)=(-1 : ℝ)^l •
          (aeval (offdiagLiftConstraint v) (mpGraphPolynomial γ (l+1))
            (symmetrizedFramedSource τ v)+
          primitiveGraphResponse γ (offdiagLiftConstraint v) (singleSourceMPPrimitive τ v γ) l) := by
      simp only [verticalLevel,Finsupp.linearCombination_single,one_smul]
      change (-1 : ℝ)^l • actualStemMatrix τ v l=_
      rw [actualStem_eq_graphPolynomial_add_source_primitive τ v γ hcal l]
      have h:=Finset.mem_range.mp hl
      omega
    simp only [rawVerticalLeading,LinearMap.sum_apply,LinearMap.smul_apply]
    calc
      _=∑l∈Finset.range (N+1),rawPathCutMultiplier γ N l •
          ((-1 : ℝ)^l •
            (aeval (offdiagLiftConstraint v) (mpGraphPolynomial γ (l+1))
              (symmetrizedFramedSource τ v)+
            primitiveGraphResponse γ (offdiagLiftConstraint v) (singleSourceMPPrimitive τ v γ) l)) := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [hlevel l hl]
      _=_ := by
        simp only [smul_add,smul_smul,Finset.sum_add_distrib,rawMPPolynomial,
          map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  rw [singleSourceRawMPError,hraw,add_sub_cancel_left]
  exact raw_primitive_graph_convolution γ (offdiagLiftConstraint v)
    (singleSourceMPPrimitive τ v γ) N

end EllipsoidFitting.Graph.HorizontalMPEvolution

end

/-! ## `mp_source_moment_reduction` -/

section

/-! # Original coefficient L1 reduces the actual long-spine moment

This is a numerical inequality between genuine integrals, with no bound
on a source moment assumed. Finite Jensen pays each original coefficient
once; no source-support cardinal or auxiliary spine cutoff is charged.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open ProperRecursion Quantitative

private theorem weighted_sum_pow_le {I : Type*} (s : Finset I) (w x : I→ℝ)
    (hw : ∀i∈s,0 ≤ w i) (hx : ∀i∈s,0 ≤ x i) (p : ℕ) (hp : 0 < p) :
    (∑i∈s,w i*x i)^p ≤ (∑i∈s,w i)^(p-1)*(∑i∈s,w i*x i^p) := by
  let L:=∑i∈s,w i
  have hL0 : 0 ≤ L:=Finset.sum_nonneg hw
  by_cases hz : L=0
  · have hwz (i : I) (hi : i∈s) : w i=0 := by
      apply le_antisymm _ (hw i hi)
      have h:=Finset.single_le_sum hw hi
      change w i ≤ L at h
      simpa only [hz] using h
    have hs : (∑i∈s,w i*x i)=0:=Finset.sum_eq_zero (fun i hi=>by rw [hwz i hi,zero_mul])
    have ht : (∑i∈s,w i*x i^p)=0:=Finset.sum_eq_zero (fun i hi=>by rw [hwz i hi,zero_mul])
    rw [hs,ht,zero_pow (by omega),mul_zero]
  · have hL : 0 < L:=lt_of_le_of_ne hL0 (Ne.symm hz)
    have hweights : (∑i∈s,w i/L)=1 := by rw [←Finset.sum_div];exact div_self hz
    have hS : (∑i∈s,(w i/L)*x i)=(∑i∈s,w i*x i)/L := by
      simp only [div_mul_eq_mul_div,Finset.sum_div]
    have hT : (∑i∈s,(w i/L)*x i^p)=(∑i∈s,w i*x i^p)/L := by
      simp only [div_mul_eq_mul_div,Finset.sum_div]
    have hJ:=Real.pow_arith_mean_le_arith_mean_pow s (fun i=>w i/L) x
      (fun i hi=>div_nonneg (hw i hi) hL0) hweights hx p
    rw [hS,div_pow,hT] at hJ
    have hJ':=(div_le_iff₀ (pow_pos hL p)).mp hJ
    calc
      _ ≤ ((∑i∈s,w i*x i^p)/L)*L^p:=hJ'
      _=_ := by
        change _=L^(p-1)*(∑i∈s,w i*x i^p)
        rw [show L^p=L^(p-1)*L by rw [←pow_succ];congr 1;omega]
        field_simp [hz]

theorem norm_weighted_sum_pow_le {I E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset I) (a : I→ℝ) (A : I→ E) (p : ℕ) (hp : 0 < p) :
    ‖∑i∈s,a i • A i‖^p ≤
      (∑i∈s,|a i|)^(p-1)*(∑i∈s,|a i| *‖A i‖^p) := by
  have hn : ‖∑i∈s,a i • A i‖ ≤ ∑i∈s,|a i| *‖A i‖ := by
    simpa only [norm_smul,Real.norm_eq_abs] using norm_sum_le s (fun i=>a i • A i)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn p).trans
    (weighted_sum_pow_le s (fun i=>|a i|) (fun i=>‖A i‖)
      (fun i _=>abs_nonneg _) (fun i _=>norm_nonneg _) p hp)

/-- The right-hand side consists of the actual fixed-source moments.
It is not a selected envelope or a hypothesis standing in for a Wick bound. -/
theorem integral_horizontalRawMPError_norm_pow_le_original_sources {d m : ℕ}
    (H : FramedCombination) (γ : ℝ) (hH : H∈horizontalSpace)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (N p : ℕ) (hp : 0 < p)
    (hm : ∀τ∈H.support,τ.squares+N ≤ m) :
    (∫v : Fin m→ Fin d→ℝ,‖horizontalRawMPError H v γ N‖^p ∂gaussianSample d m) ≤
      (finiteCoefficientL1 H)^(p-1)*
        ∑τ∈H.support,|H τ| *(∫v : Fin m→ Fin d→ℝ,
          ‖singleSourceRawMPError τ v γ N‖^p ∂gaussianSample d m) := by
  let g : (Fin m→ Fin d→ℝ)→ℝ:=fun v=>
    ∑τ∈H.support,|H τ| *‖singleSourceRawMPError τ v γ N‖^p
  have hg : Integrable g (gaussianSample d m) := by
    apply integrable_finsetSum
    intro τ _
    exact (singleSourceRawMPError_integrable_norm_pow τ γ N p).const_mul _
  have hpoint (v : Fin m→ Fin d→ℝ) :
      ‖horizontalRawMPError H v γ N‖^p ≤ (finiteCoefficientL1 H)^(p-1)*g v := by
    rw [horizontalRawMPError_eq_sum_singleSource H v γ hH hcal N hm]
    exact norm_weighted_sum_pow_le H.support H (fun τ=>singleSourceRawMPError τ v γ N) p hp
  have hi : (∫v : Fin m→ Fin d→ℝ,g v ∂gaussianSample d m)=
      ∑τ∈H.support,|H τ| *(∫v : Fin m→ Fin d→ℝ,
        ‖singleSourceRawMPError τ v γ N‖^p ∂gaussianSample d m) := by
    dsimp only [g]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · intro τ _
      exact (singleSourceRawMPError_integrable_norm_pow τ γ N p).const_mul _
  calc
    _ ≤ ∫v : Fin m→ Fin d→ℝ,(finiteCoefficientL1 H)^(p-1)*g v ∂gaussianSample d m :=
      integral_mono_of_nonneg
        (Filter.Eventually.of_forall (fun v=>pow_nonneg (norm_nonneg _) p))
        (hg.const_mul _) (Filter.Eventually.of_forall hpoint)
    _=_ := by rw [integral_const_mul,hi]

end EllipsoidFitting.Graph.HorizontalMPEvolution

end

/-! ## `mp_whole_terminal_bound` -/

section

/-! # All three actual terminal modes share one decaying bound

The two padded multipliers and the partial-sum terminal mode are retained
literally. The bound is uniform in the cap and uses only the actual
offdiagonal MP window and the original input radius.
-/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open CompressedLiftGram MPInverse VerticalInverse VerticalRawEvaluation

 theorem mpTerminalEnvelope_add_le (n j : ℕ) :
    2*((n+j+2 : ℕ) : ℝ)*(15/16 : ℝ)^(n+j) ≤
      (j+1 : ℝ)*(2*((n+2 : ℕ) : ℝ)*(15/16 : ℝ)^n) := by
  have hr : (15/16 : ℝ)^j ≤ 1:=pow_le_one₀ (by norm_num) (by norm_num)
  have hn : (0 : ℝ) ≤ n:=Nat.cast_nonneg n
  have hj : (0 : ℝ) ≤ j:=Nat.cast_nonneg j
  have hc : 2*((n+j+2 : ℕ) : ℝ) ≤ (j+1 : ℝ)*(2*((n+2 : ℕ) : ℝ)) := by
    push_cast
    nlinarith
  rw [pow_add]
  calc
    _=(2*((n+j+2 : ℕ) : ℝ)*(15/16 : ℝ)^n)*(15/16 : ℝ)^j:=by ring
    _ ≤ 2*((n+j+2 : ℕ) : ℝ)*(15/16 : ℝ)^n:=by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hr (by positivity :
        (0 : ℝ) ≤ 2*((n+j+2 : ℕ) : ℝ)*(15/16 : ℝ)^n)
    _ ≤ _:=by
      have h:=mul_le_mul_of_nonneg_right hc (pow_nonneg (by norm_num : (0 : ℝ) ≤ 15/16) n)
      nlinarith only [h]

 theorem rawMPTerminalCorrection_qfBound {d m : ℕ} (v : Fin m→ Fin d→ℝ)
    {H : Mat d} {R γ : ℝ} (hH : QFBound H R) (hR : 0 ≤ R)
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (L : ℕ) :
    QFBound (rawMPTerminalCorrection v γ L H)
      (256*(2*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L)*R*
        (1+400*(sampleSquaredNormSum v)^2)) := by
  let B : ℝ:=2*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L
  let E : ℝ:=1+400*(sampleSquaredNormSum v)^2
  let W : ℝ:=B*R*E
  have hB : 0 ≤ B:=by positivity
  have hE : 0 ≤ E:=by dsimp only [E];positivity
  have hW : 0 ≤ W:=mul_nonneg (mul_nonneg hB hR) hE
  have h0 : QFBound (aeval (WrapTelescope.offdiagLiftConstraint v)
      (mpGraphPolynomial γ (L+1)) H) W:=offdiag_graph_terminal_qfBound v hH hR hγ hγ1 hG L
  have h1 : QFBound (aeval (WrapTelescope.offdiagLiftConstraint v)
      (mpGraphPolynomial γ (L+2)) H) (2*W):=by
    apply (offdiag_graph_terminal_qfBound v hH hR hγ hγ1 hG (L+1)).mono
    have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mpTerminalEnvelope_add_le L 1) hR) hE
    simpa only [Nat.add_assoc,Nat.cast_one,show (1+1 : ℝ)=2 from by norm_num,mul_assoc,W,B,E] using h
  have h2 : QFBound (aeval (WrapTelescope.offdiagLiftConstraint v)
      (mpGraphPolynomial γ (L+3)) H) (3*W):=by
    apply (offdiag_graph_terminal_qfBound v hH hR hγ hγ1 hG (L+2)).mono
    have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mpTerminalEnvelope_add_le L 2) hR) hE
    simpa only [Nat.add_assoc,Nat.cast_ofNat,show (2+1 : ℝ)=3 from by norm_num,mul_assoc,W,B,E] using h
  have hg0 : 0 ≤ γ:=by linarith
  have hp : 0 < 1-γ:=by linarith
  have hfrac : |γ/(1-γ)| ≤ 3:=by
    rw [abs_of_nonneg (div_nonneg hg0 hp.le)]
    exact (div_le_iff₀ hp).mpr (by linarith)
  obtain ⟨ha,hb⟩:=tail_multiplier_abs_le γ hg0 hγ1
  unfold rawMPTerminalCorrection
  have ht:=((h0.smul (-(γ/(1-γ)*(-1 : ℝ)^L))).add
    ((h1.smul ((-1 : ℝ)^(L+1))).smul (firstTailMultiplier γ))).add
      ((h2.smul ((-1 : ℝ)^(L+2))).smul (secondTailMultiplier γ))
  apply ht.mono
  simp only [abs_neg,abs_mul,abs_neg_one_pow,mul_one,one_mul]
  change |γ/(1-γ)| * W+|firstTailMultiplier γ| * (2*W)+
    |secondTailMultiplier γ| * (3*W) ≤ 256*B*R*E
  have h0b:=mul_le_mul_of_nonneg_right hfrac hW
  have h1b:=mul_le_mul_of_nonneg_right ha (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hW)
  have h2b:=mul_le_mul_of_nonneg_right hb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hW)
  dsimp only [W] at *
  nlinarith only [h0b,h1b,h2b,mul_nonneg (mul_nonneg hB hR) hE]

end EllipsoidFitting.Graph.HorizontalMPEvolution

end
