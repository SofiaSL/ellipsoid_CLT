import roadmap.critical_native_high_deficit
import roadmap.critical_masked_native_fourth

/-! # The five possible low deficits in the volume-restricted native trace -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative ProperRecursion ActualMixedCollision EllipsoidFitting.Graph.HorizontalJoin HorizontalChainMoments
noncomputable local instance observedLowDeficitWickFintype {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _
/-- On the native observed-volume window, the signed fourth trace differs
from the sum of its five lowest possible dimension deficits by O(1/d).
The selection may also require an above-cutoff tree in each of the four
copies. -/
theorem masked_native_fourth_sub_low {d m n N : ℕ} {γ : ℝ} (hd : 1≤ d) (hn : 1≤ N)
    (hm : d^2≤8*m) (hm' : m≤ d^2) (hR : 2*N≤ m) (hC : 2*N≤ d)
    (hvol : (N:ℝ)^6≤ d) (hbig : ((2:ℝ)^520)^48≤ d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hv : VerticalTailVariance.orderedMass γ f≤1)
    (P : (Fin (n+2) → f.support) → Prop)
    (hP : ∀w : Fin (4*(n+2)) → f.support,(∀i,P (unflattenOriented (alternatingFlip 2) w i)) →
      ∀u,2*HorizontalPins.nativeGroupCost (alternatingFlip 2) w u+1≤ N) :
    |(∫v : Fin m → Fin d → ℝ,let A := ∑b : Bool,maskedNativeSector f P b v
       ((A*A.transpose)^2).trace ∂gaussianSample d m)-
       ∑C : Fin 4 → Bool,∑X : SupportedOriginalWickInput f (4*(n+2)),
         if (∀i,P (unflattenOriented (alternatingFlip 2) X.1 i)) ∧
           2≤ dimensionDeficit X.trees X.pattern ∧ dimensionDeficit X.trees X.pattern<7
         then collisionFourthTerm d m C X else 0| ≤2*((2*(2:ℝ)^520)^104*(d:ℝ)⁻¹) := by
  rw [masked_native_fourth_trace,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (native_high_deficit_fourth (n:=n) hd hn hm hm' hR hC hvol hbig hγ hcal f hf hv)
  apply Finset.sum_le_sum
  intro C _
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro X _
  by_cases h : ∀i,P (unflattenOriented (alternatingFlip 2) X.1 i)
  · by_cases hx : collisionFourthTerm d m C X=0
    · simp [hx]
    have hz := collisionFourthTerm_deficit hd C X hx
    by_cases hl : dimensionDeficit X.trees X.pattern<7
    · simp [h,hz,hl,show ¬7≤(dimensionDeficit X.trees X.pattern).toNat by omega]
    · simp [h,hl,hP X.1 h,show 7≤(dimensionDeficit X.trees X.pattern).toNat by omega]
  · simp only [h,false_and,ite_false,sub_self,abs_zero]
    split <;> positivity

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
