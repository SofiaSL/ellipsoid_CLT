import graph.vertical.initial.mp_defect
import graph.vertical.mp_collision_recurrence
import graph.mp.graph
import graph.vertical.raw_evaluation
import graph.compressed.mp_inverse_identity
import graph.mp.gram_primal_inverse_eventual
import Mathlib.Algebra.BigOperators.Intervals
import graph.mp.weighted_binomial_bound
import graph.very_long_seed_tail

/-!
# Mp signed graph telescope

This module collects the following parts, each in its own section:

- `mp_graph_evolution`: The actual horizontal MP graph evolution
- `mp_raw_comparison`: The whole raw vertical error as an actual signed collision response
- `mp_compressed_comparison`: Actual raw vertical graphs and the compressed inverse correction
- `mp_forcing_primitive`: The actual signed horizontal collision primitive
- `mp_raw_primitive_convolution`: The complete signed raw response to the actual collision primitive
- `mp_raw_primitive_window`: A cap-independent bound for the actual raw primitive kernel
- `mp_signed_graph_telescope`
-/

/-! ## `mp_graph_evolution` -/

section

/-! # The actual horizontal MP graph evolution

The aggregate symmetry is used only for the common leading coefficient.
Every varying finite-label correction remains inside its literal error.
The recurrence is used only through the requested finite cutoff.
-/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open ProperRecursion WrapTelescope VerticalRepeatedRowSplit VerticalMPCollision
  MPForcedRecurrence MPInverse VerticalRawEvaluation

variable {d m : ℕ}

noncomputable def horizontalStem (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (n : ℕ) : Mat d :=
  ∑ τ ∈ H.support,H τ • actualStemMatrix τ v n

noncomputable def horizontalInitialLiftError (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  -(∑ τ ∈ H.support,H τ • compensatedWrapCollision τ v)

noncomputable def horizontalMPError (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) : ℕ → Mat d
  | 0 => ∑ τ ∈ H.support,H τ • generalInitialMPError τ v γ
  | n+1 => ∑ τ ∈ H.support,H τ • verticalMPError (FramedShape.stem n τ.wrap) v γ

theorem source_sum_eq_evaluateFramed (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) :
    (∑ τ ∈ H.support,H τ • τ.toShape.matrix v)=evaluateFramed v H := by
  simp only [evaluateFramed,Finsupp.linearCombination_apply,Finsupp.sum]

theorem oriented_source_sum (H : FramedCombination) (v : Fin m → Fin d → ℝ) :
    (∑ τ ∈ H.support,H τ • (τ.toShape.matrix v+(τ.toShape.matrix v)ᵀ))=
      evaluateFramed v H+(evaluateFramed v H)ᵀ := by
  simp only [smul_add,Finset.sum_add_distrib,← Matrix.transpose_smul,← Matrix.transpose_sum,
    source_sum_eq_evaluateFramed]

/-- The initial lift has the graph initial condition X-γ, after summing
both orientations of the actual horizontal input. -/
theorem horizontalStem_zero (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (hH : H ∈ horizontalSpace)
    (hm : ∀ τ ∈ H.support,τ.squares ≤ m)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) :
    horizontalStem H v 0=offdiagLiftConstraint v (evaluateFramed v H)-γ • evaluateFramed v H+
      horizontalInitialLiftError H v := by
  have hsum : horizontalStem H v 0=
      offdiagLiftConstraint v (evaluateFramed v H)-
        (γ/2) • (evaluateFramed v H+(evaluateFramed v H)ᵀ)+
        horizontalInitialLiftError H v := by
    calc
      _ = ∑ τ ∈ H.support,H τ •
          (offdiagLiftConstraint v (τ.toShape.matrix v)-
            (γ/2) • (τ.toShape.matrix v+(τ.toShape.matrix v)ᵀ)-compensatedWrapCollision τ v) := by
        apply Finset.sum_congr rfl
        intro τ hτ
        change H τ • τ.wrap.toShape.matrix v=_
        rw [wrap_eq_compensated τ v γ (hm τ hτ) hcal]
      _ = _ := by
        have hP : (∑ τ ∈ H.support,H τ • offdiagLiftConstraint v (τ.toShape.matrix v))=
            offdiagLiftConstraint v (evaluateFramed v H) := by
          rw [← source_sum_eq_evaluateFramed H v]
          simp only [map_sum,map_smul]
        have ho : (∑ τ ∈ H.support,H τ • ((γ/2) •
            (τ.toShape.matrix v+(τ.toShape.matrix v)ᵀ)))=
            (γ/2) • (evaluateFramed v H+(evaluateFramed v H)ᵀ) := by
          rw [← oriented_source_sum H v,Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro τ hτ
          exact smul_comm (H τ) (γ/2) _
        simp only [smul_sub,Finset.sum_sub_distrib]
        rw [hP,ho]
        simp only [horizontalInitialLiftError,sub_eq_add_neg]
  rw [hsum,(evaluateFramed_horizontalSpace_isSymm v H hH).eq]
  module

/-- Linear aggregation commutes with the literal recurrence residual. -/
theorem forcing_horizontalStem (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (r : ℕ) :
    forcing γ (offdiagLiftConstraint v) (horizontalStem H v) r=
      ∑ τ ∈ H.support,H τ • forcing γ (offdiagLiftConstraint v) (actualStemMatrix τ v) r := by
  cases r <;>
    simp only [forcing,horizontalStem,map_sum,map_smul,smul_sub,smul_add,
      Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.smul_sum,smul_comm γ]

/-- The leading preceding mode is separated before any collision estimate.
Only the weighted aggregate input is required to be symmetric. -/
theorem horizontalStem_forcing_eq (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (hH : H ∈ horizontalSpace)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (N r : ℕ)
    (hm : ∀ τ ∈ H.support,τ.squares+N ≤ m) (hr : r < N) :
    forcing γ (offdiagLiftConstraint v) (horizontalStem H v) r=
      if r=0 then -γ • evaluateFramed v H+horizontalMPError H v γ r
      else horizontalMPError H v γ r := by
  rw [forcing_horizontalStem]
  cases r with
  | zero =>
    simp only [ite_true,horizontalMPError]
    calc
      _ = ∑ τ ∈ H.support,H τ •
          (-(γ/2) • (τ.toShape.matrix v+(τ.toShape.matrix v)ᵀ)+generalInitialMPError τ v γ) := by
        apply Finset.sum_congr rfl
        intro τ hτ
        have hrows : τ.squares+1 ≤ m := by have h := hm τ hτ; omega
        change H τ • actualStemInitialDefect τ v γ=_
        rw [actualStemInitialDefect_eq_general τ v γ hrows hcal]
      _ = -(γ/2) • (evaluateFramed v H+(evaluateFramed v H)ᵀ)+
          ∑ τ ∈ H.support,H τ • generalInitialMPError τ v γ := by
        have ho : (∑ τ ∈ H.support,H τ • (-(γ/2) •
            (τ.toShape.matrix v+(τ.toShape.matrix v)ᵀ)))=
            -(γ/2) • (evaluateFramed v H+(evaluateFramed v H)ᵀ) := by
          rw [← oriented_source_sum H v,Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro τ hτ
          exact smul_comm (H τ) (-(γ/2)) _
        calc
          _ = (∑ τ ∈ H.support,H τ • (-(γ/2) •
                (τ.toShape.matrix v+(τ.toShape.matrix v)ᵀ)))+
              ∑ τ ∈ H.support,H τ • generalInitialMPError τ v γ := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro τ hτ
            exact smul_add _ _ _
          _ = _ := by rw [ho]
      _ = _ := by
        rw [(evaluateFramed_horizontalSpace_isSymm v H hH).eq]
        module
  | succ r =>
    simp only [Nat.succ_ne_zero,ite_false,horizontalMPError]
    apply Finset.sum_congr rfl
    intro τ hτ
    rw [actualStem_forcing_eq τ v γ hcal N (r+1) (hm τ hτ) hr]
    rfl

/-- Actual vertical graphs equal their graph-polynomial mode and the
explicit finite collision response, at the original input coefficients. -/
theorem horizontalStem_eq_graphPolynomial_add_response (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (hH : H ∈ horizontalSpace)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (N : ℕ)
    (hm : ∀ τ ∈ H.support,τ.squares+N ≤ m) :
    horizontalStem H v N=
      aeval (offdiagLiftConstraint v) (mpGraphPolynomial γ (N+1)) (evaluateFramed v H)+
        propagator γ (offdiagLiftConstraint v) N (horizontalInitialLiftError H v)+
        response γ (offdiagLiftConstraint v) (horizontalMPError H v γ) N := by
  apply sequence_eq_graphPolynomial_add_response_of_forcing
  · exact horizontalStem_zero H v γ hH (fun τ hτ => (Nat.le_add_right _ _).trans (hm τ hτ)) hcal
  · intro r hr
    exact horizontalStem_forcing_eq H v γ hH hcal N r hm hr

/-- This is the literal signed level used by rawVerticalLeading. -/
theorem verticalLevel_eq_signed_horizontalStem (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (N : ℕ) :
    verticalLevel v N H=(-1 : ℝ)^N • horizontalStem H v N := by
  simp only [verticalLevel,Finsupp.linearCombination_apply,Finsupp.sum,horizontalStem,
    actualStemMatrix,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro τ hτ
  exact smul_comm (H τ) ((-1 : ℝ)^N) _

end EllipsoidFitting.Graph.HorizontalMPEvolution

end

/-! ## `mp_raw_comparison` -/

section

/-! # The whole raw vertical error as an actual signed collision response

Both terminal multipliers survive exactly. No auxiliary-cap coefficient
budget or norm estimate is substituted for the original finite graph sum.
-/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open ProperRecursion WrapTelescope VerticalRepeatedRowSplit VerticalMPCollision
  MPForcedRecurrence MPInverse VerticalRawEvaluation

variable {d m : ℕ}

noncomputable def rawMPPolynomial (γ : ℝ) (N : ℕ) : ℝ[X] :=
  ∑ l ∈ Finset.range (N+1),rawPathCutMultiplier γ N l •
    ((-1 : ℝ)^l • mpGraphPolynomial γ (l+1))

noncomputable def horizontalMPDeviation (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (n : ℕ) : Mat d :=
  propagator γ (offdiagLiftConstraint v) n (horizontalInitialLiftError H v)+
    response γ (offdiagLiftConstraint v) (horizontalMPError H v γ) n

noncomputable def horizontalRawMPError (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (N : ℕ) : Mat d :=
  ∑ l ∈ Finset.range (N+1),(rawPathCutMultiplier γ N l*(-1 : ℝ)^l) •
    horizontalMPDeviation H v γ l

theorem horizontalStem_eq_graphPolynomial_add_deviation (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (hH : H ∈ horizontalSpace)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (N : ℕ)
    (hm : ∀ τ ∈ H.support,τ.squares+N ≤ m) :
    horizontalStem H v N=
      aeval (offdiagLiftConstraint v) (mpGraphPolynomial γ (N+1)) (evaluateFramed v H)+
        horizontalMPDeviation H v γ N := by
  simpa only [horizontalMPDeviation,add_assoc] using
    horizontalStem_eq_graphPolynomial_add_response H v γ hH hcal N hm

/-- The entire actual raw vertical sum is a polynomial mode plus one
literal signed error. Its future bound must use the original target budget. -/
theorem rawVerticalLeading_eq_rawMPPolynomial_add_error (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (hH : H ∈ horizontalSpace)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (N : ℕ)
    (hm : ∀ τ ∈ H.support,τ.squares+N ≤ m) :
    rawVerticalLeading v γ N H=
      aeval (offdiagLiftConstraint v) (rawMPPolynomial γ N) (evaluateFramed v H)+
        horizontalRawMPError H v γ N := by
  have hlevel (l : ℕ) (hl : l ∈ Finset.range (N+1)) :
      verticalLevel v l H=(-1 : ℝ)^l •
        (aeval (offdiagLiftConstraint v) (mpGraphPolynomial γ (l+1)) (evaluateFramed v H)+
          horizontalMPDeviation H v γ l) := by
    rw [verticalLevel_eq_signed_horizontalStem]
    rw [horizontalStem_eq_graphPolynomial_add_deviation H v γ hH hcal l]
    intro τ hτ
    have ht := hm τ hτ
    have hle := Finset.mem_range.mp hl
    omega
  simp only [rawVerticalLeading,LinearMap.sum_apply,LinearMap.smul_apply]
  calc
    _ = ∑ l ∈ Finset.range (N+1),rawPathCutMultiplier γ N l •
        ((-1 : ℝ)^l •
          (aeval (offdiagLiftConstraint v) (mpGraphPolynomial γ (l+1)) (evaluateFramed v H)+
            horizontalMPDeviation H v γ l)) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [hlevel l hl]
    _ = (∑ l ∈ Finset.range (N+1),(rawPathCutMultiplier γ N l*(-1 : ℝ)^l) •
        aeval (offdiagLiftConstraint v) (mpGraphPolynomial γ (l+1)) (evaluateFramed v H))+
        horizontalRawMPError H v γ N := by
      simp only [smul_add,smul_smul,Finset.sum_add_distrib,horizontalRawMPError]
    _ = _ := by
      congr 1
      simp only [rawMPPolynomial,map_sum,map_smul,LinearMap.sum_apply,
        LinearMap.smul_apply,smul_smul]

/-- The reduced polynomial sum retains the exact original alternating sign. -/
theorem signed_graphPolynomial_sum_eq (γ : ℝ) (L : ℕ) :
    (∑ l ∈ Finset.range (L+1),(-1 : ℝ)^l • mpGraphPolynomial γ (l+1))=
      mpGraphPartialSum γ L := by
  unfold mpGraphPartialSum
  rw [show (-1 : ℝ[X])=C (-1 : ℝ) by simp]
  simp only [← map_pow,← Polynomial.smul_eq_C_mul]

/-- The raw polynomial has precisely the same two padded endpoint levels
as the actual raw graph expansion. -/
theorem rawMPPolynomial_padded (γ : ℝ) (hγ : γ ≠ 1) (L : ℕ) :
    rawMPPolynomial γ (L+2)=mpGraphPartialSum γ L+
      firstTailMultiplier γ • ((-1 : ℝ)^(L+1) • mpGraphPolynomial γ (L+2))+
      secondTailMultiplier γ • ((-1 : ℝ)^(L+2) • mpGraphPolynomial γ (L+3)) := by
  have h := rawPathCut_sum γ hγ L (fun l => (-1 : ℝ)^l • mpGraphPolynomial γ (l+1))
  simpa only [rawMPPolynomial,show L+2+1=L+3 by omega,
    signed_graphPolynomial_sum_eq,firstTailMultiplier,secondTailMultiplier,
    show L+1+1=L+2 by omega] using h

end EllipsoidFitting.Graph.HorizontalMPEvolution

end

/-! ## `mp_compressed_comparison` -/

section

/-! # Actual raw vertical graphs and the compressed inverse correction

The inverse polynomial uses the Gram of the offdiagonal features. All three
terminal modes and the literal collision response are retained. The final
comparison with the original Gram inverse is displayed as a separate actual
matrix difference, with no norm estimate assumed.
-/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open ProperRecursion WrapTelescope VerticalRepeatedRowSplit VerticalMPCollision
  MPForcedRecurrence MPInverse VerticalRawEvaluation CompressedLiftGram

variable {d m : ℕ}

noncomputable def compressedInverseCorrection (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (L : ℕ) (H : Mat d) : Mat d :=
  (1-γ)⁻¹ • (offdiagLift v ((aeval (offdiagGram v) (mpInversePolynomial γ L))*ᵥ
    constraintMap v H)-γ • H)

noncomputable def rawMPTerminalCorrection (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (L : ℕ) (H : Mat d) : Mat d :=
  -(γ/(1-γ)*(-1 : ℝ)^L) •
      aeval (offdiagLiftConstraint v) (mpGraphPolynomial γ (L+1)) H+
    firstTailMultiplier γ • ((-1 : ℝ)^(L+1) •
      aeval (offdiagLiftConstraint v) (mpGraphPolynomial γ (L+2)) H)+
    secondTailMultiplier γ • ((-1 : ℝ)^(L+2) •
      aeval (offdiagLiftConstraint v) (mpGraphPolynomial γ (L+3)) H)

/-- The whole inverse/kernel cancellation is transferred jointly through
the actual offdiagonal feature Gram; no inverse on the kernel is used. -/
theorem graphPartialSum_eq_compressedInverseCorrection (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (hγ : γ ≠ 1) (L : ℕ) (H : Mat d) :
    aeval (offdiagLiftConstraint v) (mpGraphPartialSum γ L) H=
      compressedInverseCorrection v γ L H-
        (γ/(1-γ)*(-1 : ℝ)^L) •
          aeval (offdiagLiftConstraint v) (mpGraphPolynomial γ (L+1)) H := by
  have hne : 1-γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  have h := congrArg (fun X : Mat d => (1-γ)⁻¹ • X)
    (mpGraphPartialSum_actual_compressed_identity v γ L H)
  rw [smul_smul,inv_mul_cancel₀ hne,one_smul] at h
  rw [h]
  dsimp only [compressedInverseCorrection]
  simp only [smul_sub,smul_smul,div_eq_mul_inv]
  module

/-- Every actual raw term, including the two different padded multipliers,
is present in this finite graph/inverse identity. -/
theorem rawVerticalLeading_eq_compressedInverseCorrection (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (hγ : γ ≠ 1) (hH : H ∈ horizontalSpace)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (L : ℕ)
    (hm : ∀ τ ∈ H.support,τ.squares+(L+2) ≤ m) :
    rawVerticalLeading v γ (L+2) H=
      compressedInverseCorrection v γ L (evaluateFramed v H)+
        rawMPTerminalCorrection v γ L (evaluateFramed v H)+
        horizontalRawMPError H v γ (L+2) := by
  rw [rawVerticalLeading_eq_rawMPPolynomial_add_error H v γ hH hcal (L+2) hm,
    rawMPPolynomial_padded γ hγ L]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  rw [graphPartialSum_eq_compressedInverseCorrection v γ hγ L]
  dsimp only [rawMPTerminalCorrection]
  module

/-- For the concrete actual-M inverse witness, the missing graph comparison
is exactly the sum of the literal signed collision response, the three
terminal modes, and the displayed compressed/full inverse difference. -/
theorem rawVerticalLeading_sub_actualWitness (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (hγ : γ ≠ 1) (hH : H ∈ horizontalSpace)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (L K : ℕ)
    (hm : ∀ τ ∈ H.support,τ.squares+(L+2) ≤ m) :
    rawVerticalLeading v γ (L+2) H-
        GramRankOne.mpGramPrimalInverseApproximation v γ K (evaluateFramed v H)=
      horizontalRawMPError H v γ (L+2)+
        rawMPTerminalCorrection v γ L (evaluateFramed v H)+
        (compressedInverseCorrection v γ L (evaluateFramed v H)-
          GramRankOne.mpGramPrimalInverseApproximation v γ K (evaluateFramed v H)) := by
  rw [rawVerticalLeading_eq_compressedInverseCorrection H v γ hγ hH hcal L hm]
  abel

end EllipsoidFitting.Graph.HorizontalMPEvolution

end

/-! ## `mp_forcing_primitive` -/

section

/-! # The actual signed horizontal collision primitive

All source coefficients, wrapped graph matrices and compensated collisions
are literal existing objects. The primitive rewrites the U-response using
q-polynomials, including the zero mode. Its final identity exhibits the
actual signed collision difference whose quantitative count is still open.
-/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open ProperRecursion WrapTelescope VerticalRepeatedRowSplit VerticalMPCollision
  MPForcedRecurrence MPInverse VerticalRawEvaluation

variable {d m : ℕ}

noncomputable def horizontalMPPrimitive (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) : ℕ → Mat d :=
  forcingPrimitive (horizontalInitialLiftError H v) (horizontalMPError H v γ)

noncomputable def horizontalAlternatingSourcePrefix (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : ℕ → Mat d :=
  alternatingSourcePrefix (evaluateFramed v H) (horizontalStem H v)

noncomputable def horizontalCompensatedStemCollision (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (r : ℕ) : Mat d :=
  ∑ τ∈H.support,H τ • compensatedWrapCollision (FramedShape.stem r τ.wrap) v

/-- The actual initial error and recurrence response can be rewritten with
q modes without asserting that either generic U(P) or the forcing decays. -/
theorem horizontalMPDeviation_eq_graph_primitive (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (n : ℕ) :
    horizontalMPDeviation H v γ n=
      primitiveGraphResponse γ (offdiagLiftConstraint v) (horizontalMPPrimitive H v γ) n :=
  propagator_add_response_eq_graph_primitive γ (offdiagLiftConstraint v)
    (horizontalInitialLiftError H v) (horizontalMPError H v γ) n

/-- Both raw endpoint multipliers and all original alternating signs are
preserved in this finite q-response identity. -/
theorem horizontalRawMPError_eq_graph_primitive (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (N : ℕ) :
    horizontalRawMPError H v γ N=
      ∑ l∈Finset.range (N+1),(rawPathCutMultiplier γ N l*(-1 : ℝ)^l) •
        primitiveGraphResponse γ (offdiagLiftConstraint v) (horizontalMPPrimitive H v γ) l := by
  unfold horizontalRawMPError
  apply Finset.sum_congr rfl
  intro l _
  rw [horizontalMPDeviation_eq_graph_primitive]

/-- A finite actual recurrence gives an explicit primitive in terms of its
actual signed source prefix and two adjacent graph matrices. -/
theorem horizontalMPPrimitive_eq_stem_residual (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (hH : H∈horizontalSpace)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (N r : ℕ)
    (hm : ∀ τ ∈ H.support, τ.squares + N ≤ m) (hr : r < N) :
    horizontalMPPrimitive H v γ (r+1)=
      horizontalStem H v (r+1)-offdiagLiftConstraint v (horizontalStem H v r)+
        γ • horizontalStem H v r+
          offdiagLiftConstraint v (horizontalAlternatingSourcePrefix H v r) := by
  apply forcingPrimitive_eq_sequence_residual γ (offdiagLiftConstraint v)
    (horizontalStem H v) (evaluateFramed v H) (horizontalInitialLiftError H v)
    (horizontalMPError H v γ) N
  · exact horizontalStem_zero H v γ hH (fun τ hτ => by have hh := hm τ hτ;omega) hcal
  · intro j hj
    exact horizontalStem_forcing_eq H v γ hH hcal N j hm hj
  · exact hr

/-- This is the calibrated one-wrap formula on the ACTUAL later source,
aggregated at the original source coefficients. -/
theorem horizontalStem_succ_eq_compensated (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (N r : ℕ)
    (hm : ∀ τ ∈ H.support, τ.squares + N ≤ m) (hr : r < N) :
    horizontalStem H v (r+1)=
      offdiagLiftConstraint v (horizontalStem H v r)-γ • horizontalStem H v r-
        horizontalCompensatedStemCollision H v r := by
  have hlevel (τ : FramedShape) (hτ : τ∈H.support) :
      actualStemMatrix τ v (r+1)=
        offdiagLiftConstraint v (actualStemMatrix τ v r)-γ • actualStemMatrix τ v r-
          compensatedWrapCollision (FramedShape.stem r τ.wrap) v := by
    have hs : (FramedShape.stem r τ.wrap).squares≤ m := by
      rw [FramedShape.stem_squares]
      change r+(τ.squares+1)≤ m
      have hh := hm τ hτ
      omega
    have hsym : ((FramedShape.stem r τ.wrap).toShape.matrix v).transpose=
        (FramedShape.stem r τ.wrap).toShape.matrix v :=
      (BipartiteShape.matrix_isSymm _
        ((FramedShape.stem r τ.wrap).transposeIso
          (FramedShape.stem_boundarySymmetric r (FramedShape.wrap_boundarySymmetric τ))) v).eq
    change (FramedShape.stem r τ.wrap).wrap.toShape.matrix v=_
    rw [wrap_eq_compensated (FramedShape.stem r τ.wrap) v γ hs hcal,hsym]
    change offdiagLiftConstraint v (actualStemMatrix τ v r)-
      (γ/2) • (actualStemMatrix τ v r+actualStemMatrix τ v r)-_= _
    module
  unfold horizontalStem
  calc
    _=∑ τ∈H.support,H τ •
        (offdiagLiftConstraint v (actualStemMatrix τ v r)-γ • actualStemMatrix τ v r-
          compensatedWrapCollision (FramedShape.stem r τ.wrap) v) := by
      apply Finset.sum_congr rfl
      intro τ hτ
      rw [hlevel τ hτ]
    _=_ := by
      simp only [horizontalCompensatedStemCollision,smul_sub,Finset.sum_sub_distrib,
        map_sum,map_smul,Finset.smul_sum,smul_comm γ]

/-- The new primitive is exactly a signed actual graph/collision difference.
A small-moment estimate for this difference is NOT a premise or conclusion
of this identity; that is the remaining long-spine counting problem. -/
theorem horizontalMPPrimitive_eq_collision_residual (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (hH : H∈horizontalSpace)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (N r : ℕ)
    (hm : ∀ τ ∈ H.support, τ.squares + N ≤ m) (hr : r < N) :
    horizontalMPPrimitive H v γ (r+1)=
      offdiagLiftConstraint v (horizontalAlternatingSourcePrefix H v r)-
        horizontalCompensatedStemCollision H v r := by
  rw [horizontalMPPrimitive_eq_stem_residual H v γ hH hcal N r hm hr,
    horizontalStem_succ_eq_compensated H v γ hcal N r hm hr]
  module

end EllipsoidFitting.Graph.HorizontalMPEvolution

end

/-! ## `mp_raw_primitive_convolution` -/

section

/-! # The complete signed raw response to the actual collision primitive

The raw cutoff is invariant under simultaneous shifts of its two indices.
Consequently both finite endpoint multipliers survive an exact triangular
sum interchange. The resulting polynomial acts on the actual primitive;
no transferred operator norm or small-collision premise is introduced.
-/

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open ProperRecursion WrapTelescope VerticalRepeatedRowSplit VerticalMPCollision
  MPForcedRecurrence MPInverse VerticalRawEvaluation

theorem rawPathCutMultiplier_shift (γ : ℝ) (N j k : ℕ) :
    rawPathCutMultiplier γ (N+j) (k+j)=rawPathCutMultiplier γ N k := by
  unfold rawPathCutMultiplier
  apply Finset.sum_congr rfl
  intro a _
  have h : k+j+a.deleted≤ N+j ↔ k+a.deleted≤ N := by omega
  simp only [h]

/-- The zero-index graph mode is included in the whole signed primitive
kernel. Its coefficient is the literal raw multiplier, also at N=0,1. -/
noncomputable def rawMPPrimitivePolynomial (γ : ℝ) (N : ℕ) : ℝ[X] :=
  ∑ k∈Finset.range (N+1),(rawPathCutMultiplier γ N k*(-1 : ℝ)^k) •
    mpGraphPolynomial γ k

/-- This is the same raw inverse polynomial with its initial mode restored.
The formula retains the two original padded endpoint multipliers exactly. -/
theorem rawMPPrimitivePolynomial_succ (γ : ℝ) (N : ℕ) :
    rawMPPrimitivePolynomial γ (N+1)=
      C (rawPathCutMultiplier γ (N+1) 0)-rawMPPolynomial γ N := by
  have hs : (∑ k∈Finset.range (N+1),
      (rawPathCutMultiplier γ (N+1) (k+1)*(-1 : ℝ)^(k+1)) •
        mpGraphPolynomial γ (k+1))= -rawMPPolynomial γ N := by
    unfold rawMPPolynomial
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [rawPathCutMultiplier_shift γ N 1 k]
    simp only [pow_succ,smul_smul]
    module
  unfold rawMPPrimitivePolynomial
  rw [Finset.sum_range_succ',hs]
  simp only [pow_zero,mul_one,mpGraphPolynomial_zero,Polynomial.smul_eq_C_mul,mul_one]
  abel

/-- The literal kernel branch is a finite positive-coefficient sum when
γ is nonnegative; it has not been discarded by spectral compression. -/
theorem rawMPPrimitivePolynomial_eval_zero (γ : ℝ) (N : ℕ) :
    (rawMPPrimitivePolynomial γ N).eval 0=
      ∑ k∈Finset.range (N+1),rawPathCutMultiplier γ N k*γ^k := by
  simp only [rawMPPrimitivePolynomial,eval_finsetSum,eval_smul,
    mpGraphPolynomial_eval_zero,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [show (-γ)^k=(-1 : ℝ)^k*γ^k by rw [←mul_pow];congr 1;ring]
  have hsign : (-1 : ℝ)^k*(-1 : ℝ)^k=1 := by
    rw [←mul_pow]
    norm_num
  calc
    _=rawPathCutMultiplier γ N k*((-1 : ℝ)^k*(-1 : ℝ)^k)*γ^k := by ring
    _=_ := by rw [hsign,mul_one]

section Generic
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Interchange the actual finite triangular convolution before any
absolute values. No bound on the primitive is a hypothesis. -/
theorem raw_primitive_graph_convolution (γ : ℝ) (P : V →ₗ[ℝ] V)
    (G : ℕ→ V) (N : ℕ) :
    (∑ l∈Finset.range (N+1),(rawPathCutMultiplier γ N l*(-1 : ℝ)^l) •
      primitiveGraphResponse γ P G l)=
    ∑ j∈Finset.range (N+1),(-1 : ℝ)^j •
      aeval P (rawMPPrimitivePolynomial γ (N-j)) (G j) := by
  let f : ℕ→ℕ→ V:=fun j k=>
    (rawPathCutMultiplier γ N (j+k)*(-1 : ℝ)^(j+k)) •
      aeval P (mpGraphPolynomial γ k) (G j)
  calc
    _=∑ l∈Finset.range (N+1),∑ j∈Finset.range (l+1),f j (l-j) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [primitiveGraphResponse,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hh : j+(l-j)=l := by have h:=Finset.mem_range.mp hj;omega
      dsimp only [f]
      rw [hh]
    _=∑ j∈Finset.range (N+1),∑ k∈Finset.range (N+1-j),f j k :=
      Finset.sum_range_diag_flip (N+1) f
    _=_ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjN : j≤ N := by have h:=Finset.mem_range.mp hj;omega
      have hr : N+1-j=N-j+1 := by omega
      rw [hr]
      simp only [rawMPPrimitivePolynomial,map_sum,map_smul,LinearMap.sum_apply,
        LinearMap.smul_apply,Finset.smul_sum,smul_smul]
      apply Finset.sum_congr rfl
      intro k _
      have hw : rawPathCutMultiplier γ N (j+k)=rawPathCutMultiplier γ (N-j) k := by
        have h:=rawPathCutMultiplier_shift γ (N-j) j k
        simpa only [Nat.sub_add_cancel hjN,Nat.add_comm k j] using h
      dsimp only [f]
      rw [hw,pow_add]
      module
end Generic

/-- The original horizontal error is one finite polynomial convolution of
its ACTUAL signed primitive. Both original endpoint multiplier levels and
the joint kernel mode remain inside the displayed polynomials. -/
theorem horizontalRawMPError_eq_primitive_polynomial {d m : ℕ}
    (H : FramedCombination) (v : Fin m→ Fin d→ℝ) (γ : ℝ) (N : ℕ) :
    horizontalRawMPError H v γ N=
      ∑ j∈Finset.range (N+1),(-1 : ℝ)^j •
        aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (N-j))
          (horizontalMPPrimitive H v γ j) := by
  rw [horizontalRawMPError_eq_graph_primitive]
  exact raw_primitive_graph_convolution γ (offdiagLiftConstraint v)
    (horizontalMPPrimitive H v γ) N

end EllipsoidFitting.Graph.HorizontalMPEvolution

end

/-! ## `mp_raw_primitive_window` -/

section

/-! # A cap-independent bound for the actual raw primitive kernel

The original two endpoint multipliers remain in the polynomial. Its graph
modes, including zero, have a summable spectral envelope. This is an actual
polynomial bound on the true Gram band, with no source-response premise.
-/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open MPInverse MPForcedRecurrence VerticalRawEvaluation VeryLongSeedTail

private theorem finite_graph_mode_mass_le (s : Finset ℕ) :
    ∑n∈s,((n+2 : ℕ) : ℝ)*(15/16 : ℝ)^n≤272 := by
  have hd:=finite_damped_kernel_le (by norm_num : (0 : ℝ)≤15/16)
    (by norm_num : (15/16 : ℝ)<1) s
  have hg:=finite_geometric_mass_le (by norm_num : (0 : ℝ)≤15/16)
    (by norm_num : (15/16 : ℝ)<1) s
  have he : (∑n∈s,((n+2 : ℕ) : ℝ)*(15/16 : ℝ)^n)=
      (∑n∈s,(n+1 : ℝ)*(15/16 : ℝ)^n)+(∑n∈s,(15/16 : ℝ)^n) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    ring
  rw [he]
  norm_num at hd hg
  linarith

/-- The complete original raw kernel is uniformly bounded on the genuine
positive MP band and its zero branch, independently of its cutoff. -/
theorem rawMPPrimitivePolynomial_uniform_eval_bound {γ x : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hx : x=0 ∨ |x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)) (N : ℕ) :
    |(rawMPPrimitivePolynomial γ N).eval x|≤17440 := by
  have hγ0 : 0≤γ:=by linarith
  have ht (n : ℕ) :
      |(rawPathCutMultiplier γ N (n+1)*(-1 : ℝ)^(n+1))*
        (mpGraphPolynomial γ (n+1)).eval x|≤
      64*(((n+2 : ℕ) : ℝ)*(15/16 : ℝ)^n) := by
    rw [abs_mul,abs_mul,abs_pow]
    simp only [abs_neg,abs_one,one_pow,mul_one]
    have hh:=mul_le_mul (rawPathCutMultiplier_abs_le hγ0 hγ1 N (n+1))
      (mpGraphPolynomial_zero_or_window_eval_bound hγ hγ1 hx n)
      (abs_nonneg _) (by norm_num : (0 : ℝ)≤32)
    nlinarith
  have hsum : (∑n∈Finset.range N,
      |(rawPathCutMultiplier γ N (n+1)*(-1 : ℝ)^(n+1))*
        (mpGraphPolynomial γ (n+1)).eval x|)≤64*272 := by
    calc
      _≤∑n∈Finset.range N,64*(((n+2 : ℕ) : ℝ)*(15/16 : ℝ)^n):=
        Finset.sum_le_sum (fun n _=>ht n)
      _=64*(∑n∈Finset.range N,((n+2 : ℕ) : ℝ)*(15/16 : ℝ)^n):=by rw [Finset.mul_sum]
      _≤64*272:=mul_le_mul_of_nonneg_left (finite_graph_mode_mass_le _) (by norm_num)
  have hzero:=rawPathCutMultiplier_abs_le hγ0 hγ1 N 0
  calc
    _=|(rawPathCutMultiplier γ N 0)+
      ∑n∈Finset.range N,(rawPathCutMultiplier γ N (n+1)*(-1 : ℝ)^(n+1))*
        (mpGraphPolynomial γ (n+1)).eval x| := by
      simp only [rawMPPrimitivePolynomial,eval_finsetSum,eval_smul,smul_eq_mul]
      rw [Finset.sum_range_succ']
      simp only [pow_zero,mul_one,mpGraphPolynomial_zero,eval_one]
      rw [add_comm]
    _≤|rawPathCutMultiplier γ N 0|+
      |∑n∈Finset.range N,(rawPathCutMultiplier γ N (n+1)*(-1 : ℝ)^(n+1))*
        (mpGraphPolynomial γ (n+1)).eval x|:=abs_add_le _ _
    _≤32+64*272:=add_le_add hzero ((Finset.abs_sum_le_sum_abs _ _).trans hsum)
    _=17440:=by norm_num

/-- Dimension-free operator control of the literal primitive polynomial.
The actual marked sample vector is not estimated by this statement. -/
theorem norm_rawMPPrimitivePolynomial_le_of_zero_or_window {s : ℕ} {A : Mat s} {γ : ℝ}
    (hA : A.IsSymm) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hwindow : ∀x∈spectrum ℝ A,x=0 ∨
      |x-(1+γ)|≤2*Real.sqrt γ*(1001/1000 : ℝ)) (N : ℕ) :
    ‖aeval A (rawMPPrimitivePolynomial γ N)‖≤17440 := by
  have hself : IsSelfAdjoint A:=(isHermitian_iff_isSymm.mpr hA).isSelfAdjoint
  rw [←cfc_polynomial _ A hself]
  apply norm_cfc_le (by norm_num)
  intro x hx
  simpa only [Real.norm_eq_abs] using
    rawMPPrimitivePolynomial_uniform_eval_bound hγ hγ1 (hwindow x hx) N

end EllipsoidFitting.Graph.HorizontalMPEvolution

end

/-! ## `mp_signed_graph_telescope` -/

section

open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInverse

noncomputable def signedOrthogonalMode (γ : ℝ) (n : ℕ) : ℝ[X] :=
  (-1 : ℝ)^n • mpOrthogonal γ n

noncomputable def signedGraphMode (γ : ℝ) (n : ℕ) : ℝ[X] :=
  (-1 : ℝ)^n • mpGraphPolynomial γ n

@[simp] theorem signedOrthogonalMode_zero (γ : ℝ) : signedOrthogonalMode γ 0=1 := by
  simp only [signedOrthogonalMode,pow_zero,one_smul,mpOrthogonal_zero]

@[simp] theorem signedGraphMode_zero (γ : ℝ) : signedGraphMode γ 0=1 := by
  simp only [signedGraphMode,pow_zero,one_smul,mpGraphPolynomial_zero]

/-- The actual graph initial condition gives this signed finite difference. -/
theorem signedGraphMode_eq_signedOrthogonal_increment (γ : ℝ) (n : ℕ) :
    signedGraphMode γ (n+1)=signedOrthogonalMode γ (n+1)-signedOrthogonalMode γ n := by
  have hs : (-1 : ℝ)^(n+1) • mpOrthogonal γ n=
      -((-1 : ℝ)^n • mpOrthogonal γ n) := by
    rw [pow_succ,mul_neg_one,neg_smul]
  unfold signedGraphMode signedOrthogonalMode
  rw [mpGraphPolynomial_succ,smul_add,hs,sub_eq_add_neg]

/-- This includes graph mode zero and has no negative natural index. -/
theorem sum_signedGraphMode_eq_signedOrthogonal (γ : ℝ) (n : ℕ) :
    (∑k∈Finset.range (n+1),signedGraphMode γ k)=signedOrthogonalMode γ n := by
  induction n with
  | zero => simp only [Nat.zero_add,Finset.sum_range_one,signedGraphMode_zero,
      signedOrthogonalMode_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,signedGraphMode_eq_signedOrthogonal_increment]
    abel

theorem signedOrthogonalMode_eq_polynomial_sign (γ : ℝ) (n : ℕ) :
    signedOrthogonalMode γ n=(-1 : ℝ[X])^n*mpOrthogonal γ n := by
  simp only [signedOrthogonalMode,Polynomial.smul_eq_C_mul,map_pow,map_neg,map_one]

theorem mpInversePolynomial_succ_eq_add_signedOrthogonal (γ : ℝ) (n : ℕ) :
    mpInversePolynomial γ (n+1)=mpInversePolynomial γ n+signedOrthogonalMode γ (n+1) := by
  rw [mpInversePolynomial_succ,signedOrthogonalMode_eq_polynomial_sign]

end EllipsoidFitting.Graph.MPInverse

end
