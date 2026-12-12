import roadmap.critical_escape_late_geometry
import roadmap.critical_escape_pinned_early
import roadmap.critical_recovered_fourth

/-! # The minimum fourth-trace stratum at early locations

At the quarter witness the tree cutoff has exponent `1/12`. If the
location is at most `d^β`, the tenth letter moment allows a word scale
with exponent arbitrarily close to `(β+7/12)/10`. The four compulsory
heads give the summable fourth-moment bound throughout `β < 1/28`. -/

open Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  ActualMixedCollision HorizontalChainMoments HorizontalJoin
open private sector_from_profile_budget from roadmap.critical_recovered_fourth

/-- Absolute Wick mass of all diagrams of deficit two in a single collision
fourth trace, priced using the degree-ten word moment. -/
theorem binomial_minimum_fourth_bound {d m n N S : ℕ} {γ M₃ W : ℝ}
    (hd : 0< d) (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d)
    (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S)
    (hv : VerticalTailVariance.orderedMass γ f ≤ 1) (hM₀ : 0 ≤ M₃)
    (hM : (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ M₃)
    (hN : 2*((n+1)*S)+1 ≤ N) (hW : 1 ≤ W)
    (hfirst : ((n+1:ℕ):ℝ)*(1+M₃) ≤ W)
    (htenth : ((n+1:ℕ):ℝ)*(1+M₃)*((S:ℝ)+1)^7 ≤ W^10) :
    (∑ C : Fin 4 → Bool,∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if (dimensionDeficit X.trees X.pattern).toNat=2 then |collisionFourthTerm d m C X| else 0) ≤
        (2*recoveredProfileConstant^5*binomialDeficitConstant)*W^15/d := by
  let V := binomialDeficitConstant*W^15
  have hV : 0 ≤ V := mul_nonneg binomialDeficitConstant_nonneg (pow_nonneg (zero_le_one.trans hW) _)
  have hB : 0 ≤ recoveredProfileConstant := by unfold recoveredProfileConstant; positivity
  refine le_trans (le_of_eq ?_) ((native_fourth_filtered_of_strata (m:=m) (n:=n) hd f (·=2)
    (A:=recoveredProfileConstant^5*V/d) (by positivity) ?_).trans_eq (by dsimp only [V]; ring))
  · apply Finset.sum_congr rfl
    intro C _
    apply Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
    intro X _
    by_cases h : (dimensionDeficit X.trees X.pattern).toNat=2 <;> simp only [h,ite_true,ite_false]
  intro C z _ he
  subst z
  simp only [Nat.sub_self,pow_zero,mul_one]
  have hp := sector_from_profile_budget (m:=m) (z:=2) hd f hs hN hV (C:=C) (by
    intro r c M hvalid ht
    have h := binomial_deficit_two_placement_mass (n:=n) hd hγ hcal f hf hs hv hM₀ hM
      hW hfirst htenth M hvalid hm hmN hdN ht.1 ht.2
    apply h.trans
    calc _ = 1*((d:ℝ)^4*V) := by dsimp only [V]; ring
         _ ≤ _ := (mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2^(1024*(2+3)) from one_le_pow₀ (by norm_num))
           (mul_nonneg (by positivity) hV)).trans_eq (mul_assoc ..).symm)
  have hd' : (0:ℝ)< d := by exact_mod_cast hd
  apply (le_div_iff₀ hd').mpr
  apply le_of_mul_le_mul_left (a:=(d:ℝ)^4) _ (pow_pos hd' 4)
  convert hp using 1 <;> ring

end EllipsoidFitting.Graph.HorizontalPins

namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins

/-- At either calibrated quarter family, the absolute minimum-deficit Wick
mass decays faster than the inverse fourth power of the early horizon. The
bound includes the endpoint `floor(d^β)`. -/
theorem calibrated_quarter_early_minimum_deficit {β : ℝ} (hβ : 0 ≤ β) (hb : β < 1/44)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c) :
    ∃ v : ℝ, β < v ∧ ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, n+1 ≤ ⌊(d:ℝ)^β⌋₊ →
      let f := retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d
      (∑ C : Fin 4 → Bool,∑ X : SupportedOriginalWickInput f (4*(n+2)),
        if (dimensionDeficit X.trees X.pattern).toNat=2 then |collisionFourthTerm d (m d) C X| else 0) ≤
        (d:ℝ)^(-4*v) := by
  exact calibrated_quarter_early_pinned_minimum hβ (by linarith only [hb]) fam

end EllipsoidFitting.Roadmap.ProfileEscape
