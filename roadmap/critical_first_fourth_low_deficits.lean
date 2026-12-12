import roadmap.critical_observed_low_deficits

/-! # The five remaining contributions at the first collision level -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative ProperRecursion ActualMixedCollision EllipsoidFitting.Graph.HorizontalJoin HorizontalChainMoments

noncomputable local instance firstFourthWickFintype {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

/-- With the entire word retained the two native sectors sum to the actual
random collision, also at the first positive frequency. -/
theorem randomCollisionPart_eq_unmasked {d m : ℕ} (f : DerivationTree →₀ ℝ) (n : ℕ) (v : Fin m → Fin d → ℝ) :
    randomCollisionPart f (n+1) v = ∑c : Bool, maskedNativeSector (n:=n) f (fun _ => True) c v := by
  have allc (c : Bool) : maskedNativeSector (n:=n) f (fun _ => True) c v = randomCollisionLevel f n c v := by
    rw [randomCollisionLevel_eq_supported_words]
    simp only [maskedNativeSector,ite_true]
  simp only [Fintype.sum_bool,allc,randomCollisionLevel,Bool.false_eq_true,ite_false,ite_true,randomCollisionPart,add_comm]

/-- At level one each native group is a single retained tree. Its size cap
suffices to bound the discarded high-deficit part of the *untruncated*
Gaussian fourth trace by the same absolute constant over the dimension. -/
theorem first_random_fourth_sub_low {d m N S : ℕ} {γ : ℝ} (hd : 1≤ d) (hn : 1≤ N)
    (hm : d^2≤8*m) (hm' : m≤ d^2) (hR : 2*N≤ m) (hC : 2*N≤ d)
    (hvol : (N:ℝ)^6≤ d) (hbig : ((2:ℝ)^520)^48≤ d) (hγ : 0≤γ) (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t) (hv : VerticalTailVariance.orderedMass γ f≤1)
    (hS : ∀t∈f.support,t.cost≤ S) (cap : 2*S+1≤ N) :
    |(∫v : Fin m → Fin d → ℝ,let A := randomCollisionPart f 1 v
       ((A*A.transpose)^2).trace ∂gaussianSample d m)-
       ∑C : Fin 4 → Bool,∑X : SupportedOriginalWickInput f (4*(0+2)),
         if 2≤ dimensionDeficit X.trees X.pattern ∧ dimensionDeficit X.trees X.pattern<7
         then collisionFourthTerm (n:=0) d m C X else 0| ≤ 2*((2*(2:ℝ)^520)^104*(d:ℝ)⁻¹) := by
  have hb (w : Fin (4*(0+2)) → f.support) (u : HorizontalPins.ProfileGroup) :
      2*HorizontalPins.nativeGroupCost (n:=0) (alternatingFlip 2) w u+1≤ N := by
    obtain ⟨i,t⟩ := u
    have hh (a : Fin 2) := hS _ (unflattenOriented (alternatingFlip 2) w i a).property
    cases t <;> simp only [HorizontalPins.nativeGroupCost,Bool.false_eq_true,ite_false,ite_true,Fin.sum_univ_one]
    all_goals apply le_trans _ cap; gcongr; apply hh
  have h := masked_native_fourth_sub_low (n:=0) hd hn hm hm' hR hC hvol hbig hγ hcal f hf hv (fun _ => True) (fun w _ u => hb w u)
  simp only [←randomCollisionPart_eq_unmasked,forall_const,true_and] at h
  exact h

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
