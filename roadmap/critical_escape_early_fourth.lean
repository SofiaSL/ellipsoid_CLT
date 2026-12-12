import roadmap.critical_recovered_fourth
import roadmap.critical_escape_cubic_profile
import roadmap.critical_escape_pin_surplus

/-! # Fourth moments at early locations with the full tree cutoff

The minimum deficit uses a third tree-cost moment. All larger deficits
have an extra inverse power of the dimension. Keeping both contributions
separate gives different powers for the word length and the tree cutoff. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  ActualMixedCollision HorizontalChainMoments HorizontalJoin
open private sector_from_profile_budget from roadmap.critical_recovered_fourth

private theorem higher_deficit_price {d N z : ℕ} (hd : 0 < d) (hz : 3 ≤ z) {B X : ℝ}
    (hB : 0 ≤ B) (hcap : 2*B*(N:ℝ)^8 ≤ d)
    (hX : (d:ℝ)^(z+3)*X ≤ B^(z+3)*(d:ℝ)^4*(N:ℝ)^(15+8*(z-2))) :
    X ≤ (2*B^6*(N:ℝ)^23/(d:ℝ)^2)*(1/2:ℝ)^(z-2) := by
  have hd' : (0:ℝ)< d := by exact_mod_cast hd
  have hq : B*(N:ℝ)^8/d ≤ 1/2 := (div_le_iff₀ hd').mpr (by linarith only [hcap])
  have he : z+3 = 6+(z-3) := by omega
  have hn : 15+8*(z-2)=23+8*(z-3) := by omega
  calc
    X ≤ B^(z+3)*(d:ℝ)^4*(N:ℝ)^(15+8*(z-2))/(d:ℝ)^(z+3) :=
      (le_div_iff₀ (pow_pos hd' _)).mpr ((mul_comm ..).trans_le hX)
    _ = (B^6*(N:ℝ)^23/(d:ℝ)^2)*(B*(N:ℝ)^8/d)^(z-3) := by
      rw [he,hn,pow_add,pow_add (d:ℝ),pow_add (N:ℝ),pow_mul,div_pow,mul_pow]
      field_simp
    _ ≤ (B^6*(N:ℝ)^23/(d:ℝ)^2)*(1/2:ℝ)^(z-3) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq _) (by positivity)
    _ = _ := by rw [show z-2=(z-3)+1 by omega,pow_succ]; ring

/-- Absolute fourth trace estimate with separate word length and tree cutoff.
The first contribution is the complete deficit-two stratum. The second
sums every higher stratum, starting with its two inverse dimensions. -/
theorem cubic_early_fourth_bound {d m n N S : ℕ} {γ M₀ : ℝ}
    (hd : 0< d) (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d)
    (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S)
    (hv : VerticalTailVariance.orderedMass γ f ≤ 1) (hM₀ : 0 ≤ M₀)
    (hM : (∑t ∈ f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ M₀)
    (hN : 2*((n+1)*S)+1 ≤ N) (hcap : 2*recoveredProfileConstant*(N:ℝ)^8 ≤ d) :
    (∑ C : Fin 4 → Bool, ∑ W : SupportedOriginalWickInput f (4*(n+2)), |collisionFourthTerm d m C W|) ≤
      2*(recoveredProfileConstant^5*cubicDeficitConstant*(1+M₀)^4*((n+1:ℕ):ℝ)^15*((S:ℝ)+1)^11/d +
        2*recoveredProfileConstant^6*(N:ℝ)^23/(d:ℝ)^2) := by
  let B := recoveredProfileConstant
  let V := cubicDeficitConstant*(1+M₀)^4*((n+1:ℕ):ℝ)^15*((S:ℝ)+1)^11
  have hB : 0 ≤ B := by unfold B recoveredProfileConstant; positivity
  have hV : 0 ≤ V := by
    dsimp only [V]
    have := cubicDeficitConstant_nonneg
    positivity
  let A := B^5*V/d
  let U := 2*B^6*(N:ℝ)^23/(d:ℝ)^2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  apply (native_fourth_of_strata hd f (add_nonneg hA hU) ?_).trans_eq
  · dsimp only [A,V,B,U]; ring
  intro C z hz
  by_cases he : z=2
  · subst z
    have hp := sector_from_profile_budget (n:=n) (m:=m) (z:=2) hd f hs hN hV (C:=C) (by
      intro r c M hvalid ht
      have he := deficit_two_third_moment_power M hvalid ht.1 ht.2
      have h := cubic_deficit_two_placement_mass (n:=n) hd hγ hcal f hf hs hv hM₀ hM M hvalid hm hmN hdN ht.1 ht.2
        (he.trans (by decide))
      apply h.trans
      calc _ = 1*((d:ℝ)^4*V) := by dsimp only [V]; ring
           _ ≤ _ := (mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2^(1024*(2+3)) from one_le_pow₀ (by norm_num))
             (mul_nonneg (by positivity) hV)).trans_eq (mul_assoc ..).symm)
    simp only [Nat.sub_self,pow_zero,mul_one]
    apply le_trans _ (le_add_of_nonneg_right hU)
    have hd' : (0:ℝ)< d := by exact_mod_cast hd
    dsimp only [A]
    apply (le_div_iff₀ hd').mpr
    apply le_of_mul_le_mul_left (a:=(d:ℝ)^4) _ (pow_pos hd' 4)
    convert hp using 1 <;> ring
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity))
    apply higher_deficit_price hd (by omega) hB hcap
    apply sector_from_profile_budget hd f hs hN (by positivity)
    intro r c M hvalid ht
    exact recovered_placement_mass_bound hd hγ hcal f hf hs hv hN M hvalid hm hmN hdN ht.1 ht.2 hz

end EllipsoidFitting.Graph.HorizontalPins
