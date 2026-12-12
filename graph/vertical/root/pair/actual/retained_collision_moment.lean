import graph.vertical.root.pair.terminal.gaussian_fresh_weight
import graph.vertical.root.pair.raw.coupled_source_response

/-! The genuine whole signed raw root-pair moment on the actual retained
terminal-plus-hit collision families. Every original source profile and
response mode is still summed before absolute values. -/
open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite HorizontalSpaceSupport SourceCollision MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B]

 theorem fixedLength_original_collision_constant_eq_retainedMass
    (σ : B → FramedShape) (r : B → ℕ) (κ : B → Fin 3) (l : B → ℕ)
    (hσ : ∀ b, ProperHorizontalShape (σ b)) (next : B → B) {N : ℕ}
    (Z : {X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N //
      X.length = walkLength r l})
    (hs : StructurallyAdmissibleAt σ κ Z.val.length next Z.val.raw) (d m : ℕ) (a : ℝ) :
    (∑ c : RowCodes (stemFamily σ r) κ l
        (rawPairingEquiv σ r κ l hσ (fixedLengthRaw (walkLength r l) Z)),
      sourceCollisionTerm (stemFamily σ r) κ l next
        (rawPairingEquiv σ r κ l hσ (fixedLengthRaw (walkLength r l) Z)) d m (fun _ _ => a) c) =
      ∑ H : Finset (IntrinsicUnit Z.val),
        terminalRetainedHitMass σ κ next Z.val H d m (fun _ _ => 1) a *
          ((m : ℝ) * (d.descFactorial 2 : ℝ)) ^ Fintype.card {z : IntrinsicUnit Z.val // z ∉ H} := by
  rcases Z with ⟨⟨L, P, labels, hrows⟩, hL⟩
  cases hL
  have h1 := complete_original_collision_sum_eq_compact_full (d:=d) (m:=m)
    σ r κ l hσ next P (fun _ _ => a)
  have h2 := complete_compact_collision_sum_eq_terminalRetainedHitMass σ κ next
    (⟨walkLength r l, P, labels, hrows⟩ : RawCleanUnitState
      (retainedDegree σ κ) (retainedAttachment σ) N) hs d m a
  exact h1.trans h2

noncomputable local instance actualRetainedStreamFiberFintype
    (σ : B → FramedShape) (κ : B → Fin 3) (N : ℕ) (L : B ⊕ B → ℕ) :
    Fintype {s : CleanStreamCode (retainedDegree σ κ) (retainedAttachment σ) N // cleanStreamProfile s = L} :=
  Fintype.ofFinite _

noncomputable def retainedCollisionStreamMass
    (σ : B → FramedShape) (r : B → ℕ) (κ : B → Fin 3) (l : B → ℕ)
    (next : B → B) (d m : ℕ) (a : ℝ) : ℝ :=
  ∑ n : Fin ((∑ b, walkLength r l b) + 1),
    (∑ s : {s : CleanStreamCode (retainedDegree σ κ) (retainedAttachment σ) n.val //
        cleanStreamProfile s = walkLength r l},
      if ResidualAdmissibleState σ κ next s.val.1.val then
        let X := ((cleanStreamEquiv_fixedLength (walkLength r l)).symm s).val
        ∑ H : Finset (IntrinsicUnit X), terminalRetainedHitMass σ κ next X H d m (fun _ _ => 1) a *
          ((m : ℝ) * (d.descFactorial 2 : ℝ)) ^ Fintype.card {z : IntrinsicUnit X // z ∉ H}
      else 0) / ((2 ^ n.val * n.val.factorial : ℕ) : ℝ)

 theorem originalCollisionStreamMass_constant_eq_retainedCollisionStreamMass
    (σ : B → FramedShape) (r : B → ℕ) (κ : B → Fin 3) (l : B → ℕ)
    (hσ : ∀ b, ProperHorizontalShape (σ b)) (next : B → B) (d m : ℕ) (a : ℝ) :
    originalCollisionStreamMass σ r κ l hσ next d m (fun _ _ _ => a) =
      retainedCollisionStreamMass σ r κ l next d m a := by
  unfold originalCollisionStreamMass retainedCollisionStreamMass
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  by_cases hres : ResidualAdmissibleState σ κ next s.val.1.val
  · rw [ite_eq_left hres, ite_eq_left hres]
    have hr := (decoded_residualAdmissible_iff σ κ next (walkLength r l) s).mpr hres
    have hs := (fixedLengthRaw_residualAdmissible_iff σ κ next (walkLength r l)
      ((cleanStreamEquiv_fixedLength (walkLength r l)).symm s)).mp hr
    exact fixedLength_original_collision_constant_eq_retainedMass σ r κ l hσ next
      ((cleanStreamEquiv_fixedLength (walkLength r l)).symm s) hs.1 d m a
  · rw [ite_eq_right hres, ite_eq_right hres]
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval
open InitialWrapHermite OriginalEstimatesProof CompressedLiftGram MPInverse FixedSourceWalk
open HorizontalMPEvolution

/-- The true rectangular common box automatically vanishes outside the
joint source/response triangle, including all boundary multiplier levels. -/
 theorem rawPrimitiveResponse_product_eq_zero_of_large_joint_degree {K d m N : ℕ}
    (γ : ℝ) (r q : Fin K → Fin (N + 1))
    (h : ∃ b, N < (r b).val + (q b).val) :
    (∏ b, mpSeriesCoefficientFunctional (rawMPPrimitivePolynomial γ (N - (r b).val))
      (gramIndependentGapWeightSeries d m *
        (PowerSeries.X * gramIndependentGapWeightSeries d m) ^ (q b).val)) = 0 := by
  obtain ⟨b, hb⟩ := h
  apply Finset.prod_eq_zero (Finset.mem_univ b)
  apply mpSeriesCoefficientFunctional_independent_gap_mode_eq_zero
  exact (rawMPPrimitivePolynomial_natDegree_le γ (N - (r b).val)).trans_lt (by omega)

set_option maxHeartbeats 400000 in
 theorem integral_rawRootPairSourceResponse_trace_eq_retained_collisions {K d m : ℕ}
    (σ : Fin K → FramedShape) (hσ : ∀ b, HorizontalSpaceSupport.ProperHorizontalShape (σ b))
    (γ : ℝ) (N : ℕ) (hK : 0 < K) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b => rawRootPairSourceResponse (σ b) γ N v)).prod.trace ∂gaussianSample d m) =
      ∑ r : Fin K → Fin (N + 1),
        (∏ b, (-1 : ℝ) ^ (r b).val) *
          (∑ k : Fin K → Fin 3, ∑ q : Fin K → Fin (N + 1),
            retainedCollisionStreamMass σ (fun b => (r b).val) k (fun b => (q b).val)
              nextIndex d m ((d : ℝ)⁻¹ ^ (2 * generatedClassEdgeCount
                (stemFamily σ (fun b => (r b).val)) (fun b => (q b).val))) *
              ∏ b, mpSeriesCoefficientFunctional (rawMPPrimitivePolynomial γ (N - (r b).val))
                (gramIndependentGapWeightSeries d m *
                  (PowerSeries.X * gramIndependentGapWeightSeries d m) ^ (q b).val)) := by
  have heq := integral_rawRootPairSourceResponse_trace_eq_complete_cleanStreams (d:=d) (m:=m) σ hσ γ N hK
  refine heq.trans ?_
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro q _
  exact congrArg (fun z : ℝ => z * ∏ b,
    mpSeriesCoefficientFunctional (rawMPPrimitivePolynomial γ (N - (r b).val))
      (gramIndependentGapWeightSeries d m *
        (PowerSeries.X * gramIndependentGapWeightSeries d m) ^ (q b).val))
    (originalCollisionStreamMass_constant_eq_retainedCollisionStreamMass σ (fun b => (r b).val) k
      (fun b => (q b).val) hσ nextIndex d m
      ((d : ℝ)⁻¹ ^ (2 * generatedClassEdgeCount (stemFamily σ (fun b => (r b).val)) (fun b => (q b).val))))
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval
