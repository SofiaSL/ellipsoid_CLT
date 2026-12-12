import roadmap.critical_profile_placement_mass
import roadmap.critical_profile_bounded_deficit
import roadmap.critical_profile_degree_budget
import graph.polynomial.horizontal.unpaired

/-! # The full fourth moment from recovered exterior labels

This module sums all centering sectors and deficits of the physical collision.
The word-volume bound is a parameter independent of the tested level and tree
cutoff. A geometric series controls higher deficits. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HorizontalPins
open Quantitative ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  ActualMixedCollision HorizontalChainMoments HorizontalJoin
open EllipsoidFitting.Roadmap
open private sum_bound from graph.polynomial.horizontal.profile_asymptotics
open private pin_count_choices from graph.polynomial.horizontal.profile

/-- A common dimension-independent bound for the choices at one additional deficit. -/
def recoveredProfileConstant : ℝ := 2^2048

private theorem count_profile_choices (z r c : ℕ) (hr : r < 6*z+19) (hc : c < 6*z+19) :
    (6*(z:ℝ)+19)^2*256^(r+c)*16*16^(12*z+36)*4^(z+3)*2^(1024*(z+3)) ≤
      recoveredProfileConstant^(z+3) := by
  have hchoices : 6*(z:ℝ)+19 ≤ (2^5:ℝ)^(z+1) := by
    norm_num only [Nat.reducePow, show (2:ℝ)^5=32 by norm_num]
    exact_mod_cast pin_count_choices z
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hchoices 2) (by positivity)) (by norm_num : (0:ℝ)≤16))
        (by positivity)) (by positivity)) (by positivity)).trans
  rw [show (256:ℝ)=2^8 by norm_num, show (16:ℝ)=2^4 by norm_num, show (4:ℝ)=2^2 by norm_num]
  simp only [recoveredProfileConstant,←pow_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Count all sorted profiles when each membership has a common price. -/
theorem sum_sorted_profile_prices {d m z : ℕ} (mass : SortedSharedProfile z m d → ℝ) {V : ℝ} (hV : 0 ≤ V)
    (hplace : ∀ (r c : Fin (6*z+19)) (M : PinMembership r.val c.val),
      ((d:ℝ)/4)^(z+3)*(∑ pl : (PinSet r.val m × PinSet c.val d) × SharedExceptional M,
        mass ⟨r,c,M,pl⟩) ≤ (2:ℝ)^(1024*(z+3))*(d:ℝ)^4*V) :
    (d:ℝ)^(z+3)*(16*16^(12*z+36)*(∑ P : SortedSharedProfile z m d, mass P)) ≤
      recoveredProfileConstant^(z+3)*(d:ℝ)^4*V := by
  have hU : 0 ≤ recoveredProfileConstant^(z+3)*(d:ℝ)^4*V := by
    unfold recoveredProfileConstant
    positivity
  rw [←mul_assoc,Fintype.sum_sigma]
  apply sum_bound _ _ (by positivity) hU
  intro r
  rw [Fintype.sum_sigma]
  apply sum_bound _ _ (by positivity) hU
  intro c
  rw [Fintype.sum_sigma]
  apply sum_bound _ _ (by positivity) hU
  intro M
  have hmem : (Fintype.card (PinMembership r.val c.val):ℝ) = 256^(r.val+c.val) := by
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using pinMembership_card r.val c.val)
  let X := ∑ pl : (PinSet r.val m × PinSet c.val d) × SharedExceptional M,
    mass ⟨r,c,M,pl⟩
  let H := (6*(z:ℝ)+19)^2*256^(r.val+c.val)*16*16^(12*z+36)*4^(z+3)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  simp only [Fintype.card_fin,hmem,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ = H*(((d:ℝ)/4)^(z+3)*X) := by dsimp only [H]; rw [div_pow]; field_simp; ring
    _ ≤ H*((2:ℝ)^(1024*(z+3))*(d:ℝ)^4*V) :=
      mul_le_mul_of_nonneg_left (hplace r c M) hH
    _ ≤ _ := by
      rw [←mul_assoc,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (count_profile_choices z r.val c.val r.isLt c.isLt) (by positivity)) (by positivity)

private theorem sum_deficit_price {d N z : ℕ} (hd : 0 < d) (hz : 2 ≤ z)
    (hcap : 2*recoveredProfileConstant*(N:ℝ)^8 ≤ d) {X : ℝ}
    (hX : (d:ℝ)^(z+3)*X ≤ recoveredProfileConstant^(z+3)*(d:ℝ)^4*(N:ℝ)^(15+8*(z-2))) :
    X ≤ (recoveredProfileConstant^5*(N:ℝ)^15/d)*(1/2:ℝ)^(z-2) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hB : 0 ≤ recoveredProfileConstant := by unfold recoveredProfileConstant; positivity
  have he : z+3=5+(z-2) := by omega
  have hratio : recoveredProfileConstant*(N:ℝ)^8/d ≤ 1/2 := by
    apply (div_le_iff₀ hd').mpr
    linarith only [hcap]
  calc
    X ≤ (recoveredProfileConstant^(z+3)*(d:ℝ)^4*(N:ℝ)^(15+8*(z-2)))/(d:ℝ)^(z+3) :=
      (le_div_iff₀ (pow_pos hd' _)).mpr ((mul_comm ..).trans_le hX)
    _ = (recoveredProfileConstant^5*(N:ℝ)^15/d)*(recoveredProfileConstant*(N:ℝ)^8/d)^(z-2) := by
      rw [he,pow_add,pow_add (d:ℝ),pow_add (N:ℝ),pow_mul,div_pow,mul_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)

private theorem sector_from_profile_budget {d m n N S z : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    (hs : ∀ t∈f.support, t.cost ≤ S) (hN : 2*((n+1)*S)+1 ≤ N) {V : ℝ} (hV : 0 ≤ V)
    (hprice : ∀ (r c : Fin (6*z+19)) (M : PinMembership r.val c.val), Valid M N z → TriplePins M →
      ((d:ℝ)/4)^(z+3) *
        (∑ P : (PinSet r.val m × PinSet c.val d) × SharedExceptional M,
          profileMass (M.rowPin P.1.1.placement) (M.colPin P.1.2.placement)
            (M.placeTables P.1.1.placement P.1.2.placement P.2.val)
            (fun u => 1+4*rowCount M u+2*colCount M u) (eightKernel f n)) ≤
        (2:ℝ)^(1024*(z+3))*(d:ℝ)^4*V)
    (C : Fin 4 → Bool) :
    (d:ℝ)^(z+3)*(16*16^(12*z+36)*
      (∑ l : HorizontalLabeledSector (n:=n) f C (alternatingFlip 2) d m,
        @ite ℝ (nativeSectorDeficit l=z ∧ NativeSectorLive l) (Classical.propDecidable _) (sectorWeight l) 0)) ≤
      recoveredProfileConstant^(z+3)*(d:ℝ)^4*V := by
  have hcov := native_sector_le_sorted_profiles (m:=m) (z:=z) hd f hs hN C
  refine le_trans ?_ (sum_sorted_profile_prices (m:=m) (d:=d) (z:=z) (sortedProfileMass N f n) hV ?_)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (le_of_eq ?_) hcov
    apply Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
    intro l _
    split_ifs <;> rfl
  · intro r c M
    by_cases hp : Valid M N z ∧ TriplePins M
    · simpa only [sortedProfileMass,ite_eq_left hp] using hprice r c M hp.1 hp.2
    · simp only [sortedProfileMass,ite_eq_right hp,Finset.sum_const_zero,mul_zero]
      positivity

/-- Fourth moment of the complete signed random collision at one level, with
an absolute bound on every Wick summand. Here `N` covers the volume of the
longest contributing word. -/
theorem recovered_native_fourth_bound {d m n N S : ℕ} {γ : ℝ}
    (hd : 0 < d) (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d)
    (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S)
    (hv : VerticalTailVariance.orderedMass γ f ≤ 1) (hN : 2*((n+1)*S)+1 ≤ N)
    (hcap : 2*recoveredProfileConstant*(N:ℝ)^8 ≤ d) :
    (∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)), |collisionFourthTerm d m C X|) ≤
      2*(recoveredProfileConstant^5*(N:ℝ)^15/d) := by
  have hB : 0 ≤ recoveredProfileConstant := by unfold recoveredProfileConstant; positivity
  apply native_fourth_of_strata hd f (by positivity)
  intro C z hz
  apply sum_deficit_price hd hz hcap
  apply sector_from_profile_budget hd f hs hN (by positivity)
  intro r c M hM ht
  exact recovered_placement_mass_bound hd hγ hcal f hf hs hv hN M hM hm hmN hdN ht.1 ht.2 hz

/-- Coefficient in the fourth-moment bound when the horizon and tree cutoff
are controlled separately. -/
noncomputable def recoveredTiltedConstant (M : ℝ) : ℝ :=
  max (degreeBudgetConstant recoveredProfileConstant)
    (recoveredProfileConstant^9*boundedDeficitConstant M)

theorem recoveredTiltedConstant_nonneg (M : ℝ) : 0 ≤ recoveredTiltedConstant M :=
  (show 0 ≤ degreeBudgetConstant recoveredProfileConstant by
    unfold degreeBudgetConstant; positivity).trans (le_max_left ..)

/-- All Wick summands of the signed collision at level `n+1`. A bounded second
tree-cost moment allows the fifteenth power to be paid at the common scale
`H ≥ max (n+1) S`. The dimension condition also sums all higher deficits. -/
theorem recovered_tilted_fourth_bound {d m n N S : ℕ} {γ H M₀ : ℝ}
    (hd : 0 < d) (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d)
    (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S)
    (hv : VerticalTailVariance.orderedMass γ f ≤ 1) (hM₀ : 0 ≤ M₀)
    (hM : FiniteForcing.costMoment γ f ≤ M₀) (hN : 2*((n+1)*S)+1 ≤ N)
    (hH : 1 ≤ H) (hsH : (S:ℝ) ≤ H) (hnH : ((n+1:ℕ):ℝ) ≤ H) (hNH : (N:ℝ) ≤ 3*H^2)
    (hcap : 2*degreeBudgetBase recoveredProfileConstant*H^19 ≤ d) :
    (∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)), |collisionFourthTerm d m C X|) ≤
      2*(recoveredTiltedConstant M₀*H^15/d) := by
  let B := recoveredProfileConstant
  have hB : 1 ≤ B := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  have hB₀ := zero_le_one.trans hB
  have hU := recoveredTiltedConstant_nonneg M₀
  have hC := boundedDeficitConstant_nonneg M₀
  have hH₀ := zero_le_one.trans hH
  apply native_fourth_of_strata hd f (by positivity)
  intro C z hz
  have mono {A : ℝ} (ha : A ≤ recoveredTiltedConstant M₀) :
      A*H^15/d*(1/2:ℝ)^(z-2) ≤ recoveredTiltedConstant M₀*H^15/d*(1/2:ℝ)^(z-2) := by gcongr
  by_cases hsmall : z ≤ 6
  · apply le_trans _ (mono (le_max_right ..))
    apply small_deficit_degree_bound (B:=B) (mul_nonneg (pow_nonneg hB₀ _) hC) hH hcap hz
    have h := sector_from_profile_budget (n:=n) (z:=z) (m:=m) hd f hs hN
      (mul_nonneg hC (pow_nonneg hH₀ (3*z+9))) (C:=C) (by
        intro r c M hv' ht
        have h' := bounded_deficit_placement_mass hd hγ hcal f hf hs hv hM₀ hM hH hsH hnH M hv' hm hmN hdN ht.1 ht.2 hsmall
        apply h'.trans
        calc _ = 1*((d:ℝ)^4*(boundedDeficitConstant M₀*H^(3*z+9))) := by ring
             _ ≤ _ := (mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2^(1024*(z+3)) from one_le_pow₀ (by norm_num))
               (by positivity : 0 ≤ (d:ℝ)^4*(boundedDeficitConstant M₀*H^(3*z+9)))).trans_eq (mul_assoc ..).symm)
    apply h.trans
    change B^_ * _ * _ ≤ _
    calc _ = B^(z+3)*(boundedDeficitConstant M₀*(d:ℝ)^4*H^(3*z+9)) := by ring
         _ ≤ _ := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by omega : z+3 ≤ 9)) (by positivity)).trans_eq (by ring)
  · apply le_trans _ (mono (le_max_left ..))
    apply large_deficit_degree_bound hB₀ hH hNH hcap (by omega : 7 ≤ z)
    apply sector_from_profile_budget hd f hs hN (by positivity)
    intro r c M hv' ht
    exact recovered_placement_mass_bound hd hγ hcal f hf hs hv hN M hv' hm hmN hdN ht.1 ht.2 hz

end EllipsoidFitting.Graph.HorizontalPins
