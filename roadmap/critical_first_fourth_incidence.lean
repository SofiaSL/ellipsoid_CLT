import roadmap.critical_full_word_pins
import roadmap.critical_first_fourth_low_deficits

/-! # The untruncated first fourth trace after counting exceptional incidences -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative ProperRecursion ActualMixedCollision EllipsoidFitting.Graph.HorizontalJoin HorizontalChainMoments HorizontalPins

noncomputable local instance firstIncidenceFintype {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

/-- The exact signed terms of the first collision whose exceptional incidence
count exceeds the estimate at deficits two through five. -/
noncomputable def firstIncidenceRemainder (d m : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑C : Fin 4 → Bool, ∑X : SupportedOriginalWickInput f (4*(0+2)),
    let z := (dimensionDeficit X.trees X.pattern).toNat
    if 2≤ z ∧ z≤5 ∧ ¬SourceIncidenceWindow z (nativePinMembership (n:=0) (p:=X.pattern) (alternatingFlip 2))
    then collisionFourthTerm (n:=0) d m C X else 0

/-- The error at the first frequency is bounded by the fourth power of the
first tree-cost moment divided by dimension, plus the high-deficit error. -/
theorem first_random_fourth_sub_incidence {d m N S : ℕ} {γ : ℝ} (hd : 1≤ d) (hn : 1≤ N)
    (hm : d^2≤8*m) (hm' : m≤ d^2) (hR : 2*N≤ m) (hC : 2*N≤ d)
    (hvol : (N:ℝ)^6≤ d) (hbig : ((2:ℝ)^520)^48≤ d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hv : VerticalTailVariance.orderedMass γ f≤1)
    (hS : ∀t∈f.support,t.cost≤ S) (cap : 2*S+1≤ N) :
    |(∫v : Fin m → Fin d → ℝ,let A := randomCollisionPart f 1 v
       ((A*A.transpose)^2).trace ∂gaussianSample d m)-firstIncidenceRemainder d m f| ≤
       2*((2*(2:ℝ)^520)^104*(d:ℝ)⁻¹)+5*(3*∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ))^4*((2:ℝ)^6000/d) := by
  have hb (w : Fin (4*(0+2)) → f.support) (u : ProfileGroup) :
      2*nativeGroupCost (n:=0) (alternatingFlip 2) w u+1≤ N := by
    obtain ⟨i,t⟩ := u
    have hh (a : Fin 2) := hS _ (unflattenOriented (alternatingFlip 2) w i a).property
    cases t <;> simp only [nativeGroupCost,Bool.false_eq_true,ite_false,ite_true]
    all_goals apply le_trans _ cap; gcongr; apply hh
  have main := masked_native_fourth_sub_sparse_frequency (n:=0) hd hn hm hm' hR hC hvol hbig hγ hcal f hf hv
    (fun _ => True) (fun w _ => hb w)
  simp only [←randomCollisionPart_eq_unmasked,forall_const,true_and,Nat.zero_add,Nat.cast_one,one_pow,mul_one] at main
  apply le_trans (b:=_) _ main
  apply le_of_eq
  congr 2

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
