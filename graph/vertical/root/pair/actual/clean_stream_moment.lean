import graph.vertical.root.pair.exact_cut_mark_ledger
import graph.three
import graph.vertical.root.pair.original_collision_stream_family

/-!
# Clean stream moment

This module collects the following parts, each in its own section:

- `jacket_euler`: The three-matching Euler inequality on the actual original source slots
- `clean_stream_moment`: The genuine coupled Gaussian polynomial-response trace is the complete eligible clean-stream collision family at every original copy profile. All source/response weights, orientations and collision si
-/

/-! ## `jacket_euler` -/

section

/-! # The three-matching Euler inequality on the actual original source slots

The original matching and its computed physical-circle matching are fixed.
For each literal row transition, the Euler count uses their actual slot
components. The absent Gaussian fibers cancel from both sides exactly;
no source deficit, topology or contour multiplicity is assumed.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport ThreeMatching MatchingFiber OuterTransfer
variable {B : Type} [Fintype B]

 theorem actual_jacket_euler (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hτ : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (T : ThreeMatching.Matching (GlobalSlots (productDegree τ k l))) :
    Nat.card (Quotient (pretraceCircleSetoid τ k l P))+
      Nat.card (Quotient (outerCopySetoid (actualOuterMatching τ k l hτ P)))+
      Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) T))+
      Nat.card (Quotient (pairSetoid (physicalCircleMatching τ k l hτ) T)) ≤
      2*generatedClassEdgeCount τ l+Fintype.card B+
        2*Nat.card (Quotient (globalSetoid (tripleMatching
          (rawSlotMatching τ k l P) (physicalCircleMatching τ k l hτ) T))) := by
  have h:=pair_components_euler (rawSlotMatching τ k l P)
    (physicalCircleMatching τ k l hτ) T
  have hs:=originalSlot_card_add_ghosts τ k l hτ
  have hc:=actual_circle_jacket_copy_identity τ k l hτ P
  have he:=MatchingEdges.twice_edge_card (rawSlotMatching τ k l P)
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `clean_stream_moment` -/

section

/-! The genuine coupled Gaussian polynomial-response trace is the
complete eligible clean-stream collision family at every original copy
profile. All source/response weights, orientations and collision signs
remain inside the signed mass before analytic estimates. -/
open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval
open InitialWrapHermite OriginalEstimatesProof CompressedLiftGram MPInverse FixedSourceWalk

 theorem integral_rootPair_polynomial_responses_trace_eq_complete_cleanStreams
    {K d m : ℕ} (σ : Fin K → FramedShape) (r : Fin K → ℕ)
    (hσ : ∀ b, HorizontalSpaceSupport.ProperHorizontalShape (σ b))
    (p : Fin K → ℝ[X]) (hK : 0 < K) (L : ℕ) (hL : ∀ b, (p b).natDegree ≤ L) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b => aeval (WrapTelescope.offdiagLiftConstraint v) (p b)
        (VerticalRepeatedRowSplit.rootPairRemainder (stemFamily σ r b) v))).prod.trace ∂gaussianSample d m) =
      ∑ k : Fin K → Fin 3, ∑ q : Fin K → Fin (L + 1),
        originalCollisionStreamMass σ r k (fun b => (q b).val) hσ nextIndex d m
          (fun _ _ _ => (d : ℝ)⁻¹ ^ (2 * generatedClassEdgeCount (stemFamily σ r) (fun b => (q b).val))) *
          ∏ b : Fin K, mpSeriesCoefficientFunctional (p b)
            (gramIndependentGapWeightSeries d m *
              (PowerSeries.X * gramIndependentGapWeightSeries d m) ^ (q b).val) := by
  have hrows : ∀ b (a : Fin (stemFamily σ r b).squares),
      (∑ c : Fin ((stemFamily σ r b).interior + 2), (stemFamily σ r b).edge a c) = 4 := by
    intro b a
    exact (stemFamilySourceGeometry σ r hσ b).degreeFourRows a a.isLt
  rw [integral_rootPair_polynomial_responses_trace_eq_common_box_source_collisions
    (stemFamily σ r) p hK L hL hrows]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro q _
  rw [sum_original_source_collisions_eq_complete_cleanStreams σ r k (fun b => (q b).val)
    hσ nextIndex d m (fun _ _ _ =>
      (d : ℝ)⁻¹ ^ (2 * generatedClassEdgeCount (stemFamily σ r) (fun b => (q b).val)))]
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval

end
