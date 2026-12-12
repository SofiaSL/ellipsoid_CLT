import roadmap.critical_recovered_fourth
import roadmap.critical_profile_bounded_deficit

/-! # Higher native deficits on the escape horizon

For deficits three through six, an exponential tree-cost moment prices each
incidence at the larger of the tree cutoff and the word length. At higher
deficits, the sorted inventory bounds address permutations by a fixed
exponential at bounded deficit and charges their variable part to the
incidences at large deficit. Together these estimates give a geometric bound
for all higher native fourth-trace sectors. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  ActualMixedCollision HorizontalChainMoments HorizontalJoin
open EllipsoidFitting.Roadmap
open private sector_from_profile_budget from roadmap.critical_recovered_fourth

private theorem geometric_sector_price {d z a v k : ℕ} {B D H X : ℝ}
    (hd : 0 < d) (ha : 2 ≤ a) (hz : a ≤ z) (hB : 0 ≤ B) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hcap : 2*B*H^k ≤ d)
    (hX : (d:ℝ)^(z+3)*X ≤ B^(z+3)*(d:ℝ)^4*(D*H^(v+k*(z-a)))) :
    X ≤ ((2:ℝ)^(a-2)*B^(a+3)*D*H^v/(d:ℝ)^(a-1))*(1/2:ℝ)^(z-2) := by
  have hd' : (0:ℝ)< d := by exact_mod_cast hd
  have hq : B*H^k/d ≤ 1/2 := (div_le_iff₀ hd').mpr (by linarith only [hcap])
  have hcancel : (d:ℝ)^(z-1)*X ≤ B^(z+3)*(D*H^(v+k*(z-a))) := by
    apply le_of_mul_le_mul_left (a:=(d:ℝ)^4) _ (pow_pos hd' 4)
    calc
      _ = (d:ℝ)^(z+3)*X := by rw [←mul_assoc,←pow_add,show 4+(z-1)=z+3 by omega]
      _ ≤ _ := hX.trans_eq (by ring)
  calc
    X ≤ B^(z+3)*(D*H^(v+k*(z-a)))/(d:ℝ)^(z-1) :=
      (le_div_iff₀ (pow_pos hd' _)).mpr ((mul_comm ..).trans_le hcancel)
    _ = (B^(a+3)*D*H^v/(d:ℝ)^(a-1))*(B*H^k/d)^(z-a) := by
      rw [show z+3=(a+3)+(z-a) by omega, show z-1=(a-1)+(z-a) by omega,
        pow_add B, pow_add (d:ℝ), pow_add H, pow_mul, div_pow, mul_pow]
      field_simp
    _ ≤ (B^(a+3)*D*H^v/(d:ℝ)^(a-1))*(1/2:ℝ)^(z-a) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq _) (by positivity)
    _ = _ := by
      rw [show z-2=(a-2)+(z-a) by omega,pow_add (1/2:ℝ)]
      simp only [one_div_pow]
      field_simp

/-- Every native fourth-trace stratum of deficit at least three has a
geometric tail. The first term covers deficits three through six using the
maximum single cutoff. The second covers all larger deficits using the
total word volume. -/
theorem higher_escape_strata_bound {d m n N S z : ℕ} {γ H M₀ : ℝ}
    (hd : 0< d) (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d)
    (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S)
    (hv : VerticalTailVariance.orderedMass γ f ≤ 1) (hM₀ : 0 ≤ M₀)
    (hM : FiniteForcing.costMoment γ f ≤ M₀) (hH : 1 ≤ H)
    (hsH : (S:ℝ) ≤ H) (hnH : ((n+1:ℕ):ℝ) ≤ H) (hN : 2*((n+1)*S)+1 ≤ N)
    (hcapH : 2*recoveredProfileConstant*H^3 ≤ d) (hcapN : 2*recoveredProfileConstant*(N:ℝ)^4 ≤ d)
    (hz : 3 ≤ z) (C : Fin 4 → Bool) :
    16*16^(12*z+36)*
      (∑ l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
        @ite ℝ (nativeSectorDeficit l=z ∧ NativeSectorLive l) (Classical.propDecidable _) (sectorWeight l) 0) ≤
      (2*recoveredProfileConstant^6*boundedDeficitConstant M₀*H^18/(d:ℝ)^2 +
        32*recoveredProfileConstant^10*(N:ℝ)^30/(d:ℝ)^6)*(1/2:ℝ)^(z-2) := by
  let B := recoveredProfileConstant
  let K := boundedDeficitConstant M₀
  have hB : 0 ≤ B := by unfold B recoveredProfileConstant; positivity
  have hK : 0 ≤ K := boundedDeficitConstant_nonneg M₀
  have hH' : 0 ≤ H := zero_le_one.trans hH
  by_cases hsmall : z ≤ 6
  · have hprice := sector_from_profile_budget (m:=m) (z:=z) hd f hs hN
      (V:=K*H^(3*z+9)) (by positivity) (C:=C) (by
        intro r c P hvalid ht
        have hp := bounded_deficit_placement_mass hd hγ hcal f hf hs hv hM₀ hM hH hsH hnH P hvalid
          hm hmN hdN ht.1 ht.2 hsmall
        apply hp.trans
        have hcost : 0 ≤ (d:ℝ)^4*(K*H^(3*z+9)) := by positivity
        calc
          _ = 1*((d:ℝ)^4*(K*H^(3*z+9))) := by dsimp only [K]; ring
          _ ≤ _ := (mul_le_mul_of_nonneg_right (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num)) hcost).trans_eq
            (mul_assoc ..).symm)
    have hh := geometric_sector_price (a:=3) (v:=18) (k:=3) hd (by decide) hz hB hK hH' hcapH
      (by simpa only [show 18+3*(z-3)=3*z+9 by omega, B] using hprice)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
    simpa only [B,K,show (2:ℝ)^(3-2:ℕ)=2 by norm_num] using hh
  · have hz7 : 7 ≤ z := by omega
    have hn := Nat.cast_nonneg (α:=ℝ) N
    have hprice := sector_from_profile_budget (m:=m) (z:=z) hd f hs hN
      (V:=(N:ℝ)^(30+4*(z-7))) (by positivity) (C:=C) (by
        intro r c P hvalid ht
        rw [show 30+4*(z-7)=max (3*z+9) (4*z+2) by omega]
        exact recovered_placement_mass_bound_by_deficit hd hγ hcal f hf hs hv hN P hvalid hm hmN hdN ht.1 ht.2)
    have hh := geometric_sector_price (a:=7) (v:=30) (D:=1) hd (by decide) hz7 hB zero_le_one hn hcapN
      (by simpa only [one_mul,B] using hprice)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))
    simpa only [B,mul_one,show (2:ℝ)^(7-2:ℕ)=32 by norm_num] using hh

end EllipsoidFitting.Graph.HorizontalPins
