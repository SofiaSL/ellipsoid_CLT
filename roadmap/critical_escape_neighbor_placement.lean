import roadmap.critical_escape_local_address_price
import roadmap.critical_escape_neighbor_cover
import roadmap.critical_escape_multi_anchor_placement

/-! # Pricing one prescribed neighbor of an exterior square in each tail -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical
  HorizontalChainMoments HorizontalPins VerticalTailVariance
open private groupConstant placementConstant placement_of_volume_powers from roadmap.critical_escape_sparse_volume
open private anchorKernel anchored_group_square nested_ite from roadmap.critical_escape_anchor_placement
open private univ_eq from graph.polynomial.horizontal.profile_asymptotics

open private neighborKernel neighborTest from roadmap.critical_escape_neighbor_cover

private theorem neighbor_group_square {r c d m n N S : ℕ} (hd : 0 < d) (hN : 1 ≤ N) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost ≤ S) (hsN : S ≤ N) (hv : orderedMass γ f ≤ 1)
    {Q : ℝ} (hQ : 1 ≤ Q) (hM : (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ Q)
    (M : PinMembership r c) (rs : Fin r ↪ Fin m) (cs : Fin c ↪ Fin d)
    (u : ProfileGroup) (hab : rowCount M u+colCount M u ≤ 54) :
    let a := rowCount M u
    let b := colCount M u
    let K := maskedGroupKernel (d:=d) (m:=m) f n (groupVolumeMask N)
    8^(1+4*a+2*b)*(∑ F ∈ Finset.univ.filter (UsesPins (M.rowPin rs u) (M.colPin cs u)), (neighborKernel M rs cs K u F)^2) ≤
      (groupConstant*Q)*(d:ℝ)*(N:ℝ)^(anchoredPinPower Finset.univ u (a+b)) /
        ((m.descFactorial a:ℝ)*(d.descFactorial b:ℝ)) := by
  intro a b K
  let P := groupVolumeMask (f:=f) (n:=n) N
  let v := maskedGroupAmplitude f n P u
  by_cases hu : u.2 = false
  · have h0 (w) : 0 ≤ v w := by dsimp [v,maskedGroupAmplitude]; split <;> positivity
    have hvol (w) (hw : v w ≠ 0) : 2*(∑i,(w i).val.cost)+1 ≤ N := by
      by_contra hn
      exact hw (ite_eq_right (show ¬P u w from hn))
    let R := M.rowPin rs u
    let D := M.colPin cs u
    have hh := boundary_neighbor_word_volume_square hd hγ hcal (groupLength_pos n u) f hf hv v h0
      (maskedGroupAmplitude_sq_le P u) hvol R D
    have h8 : (8:ℝ)^(1+4*a+2*b) ≤ 8^217 := by
      apply pow_le_pow_right₀ (by norm_num); dsimp only [a,b]; omega
    have hcount : 2*(a:ℝ)+8*b ≤ 432 := by exact_mod_cast (show 2*a+8*b ≤ 432 by dsimp only [a,b]; omega)
    have hcoef : 8^(1+4*a+2*b)*4*(2*(a:ℝ)+8*b) ≤ groupConstant*Q := by
      apply (mul_le_mul (mul_le_mul_of_nonneg_right h8 (by norm_num : 0 ≤ (4:ℝ))) hcount (by positivity) (by positivity)).trans
      exact (by unfold groupConstant; norm_num : (8:ℝ)^217*4*432 ≤ groupConstant).trans
        (le_mul_of_one_le_right (by unfold groupConstant; positivity) hQ)
    apply le_trans (le_of_eq ?_) (hh.trans ?_)
    · congr 1
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro F _
      simp only [neighborKernel,neighborTest,hu,true_implies]
      split_ifs <;> simp_all [K,maskedGroupKernel,v,R,D,P]
    · simp only [anchoredPinPower,tailAnchored,hu,Finset.mem_univ,and_self,ite_true]
      apply div_le_div_of_nonneg_right _ (by positivity)
      change 8^(1+4*a+2*b)*(4*(d:ℝ))*(2*(a:ℝ)+8*b)*(N:ℝ)^(a+b-1) ≤ _
      calc _ = (8^(1+4*a+2*b)*4*(2*(a:ℝ)+8*b))*(d:ℝ)*(N:ℝ)^(a+b-1) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by positivity)
  · have hh := anchored_group_square (n:=n) hd hN hγ hcal f hf hs hsN hv hQ hM ∅ M rs cs u hab
    simpa only [anchorKernel,tailAnchored,anchoredPinPower,hu,false_and,false_implies,ite_true,ite_false,
      neighborTest,neighborKernel,Bool.true_eq_false] using hh

private theorem sorted_neighbor_placements {z k d m n N S : ℕ} (hz : z ≤ 6) (hd : 0 < d) (hN : 1 ≤ N)
    (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost ≤ S) (hsN : S ≤ N) (hv : orderedMass γ f ≤ 1)
    {Q : ℝ} (hQ : 1 ≤ Q) (hM : (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ Q) :
    (d:ℝ)^(z+3)*(16*16^(12*z+36)*(∑B : SortedSharedProfile z m d,sortedNeighborVolumeMass k N f n B)) ≤
      recoveredProfileConstant^(z+3)*(d:ℝ)^4*(placementConstant*Q^4*(Real.sqrt N)^k) := by
  let V := placementConstant*Q^4*(Real.sqrt N)^k
  have hV : 0 ≤ V := by dsimp [V,placementConstant,groupConstant]; positivity
  apply sum_sorted_profile_prices _ hV
  intro r c M
  let power (u : ProfileGroup) := anchoredPinPower Finset.univ u (rowCount M u+colCount M u)
  by_cases H : Valid M N z ∧ TriplePins M ∧ ∑u,power u ≤ k
  · dsimp only [power] at H
    simp only [sortedNeighborVolumeMass,ite_eq_left H]
    have bound := placement_of_volume_powers hN hQ M H.1 hm hmN hdN H.2.1 hz power H.2.2
      (fun q => profileMass (M.rowPin q.1.1.placement) (M.colPin q.1.2.placement)
        (M.placeTables q.1.1.placement q.1.2.placement q.2.val) (fun u => 1+4*rowCount M u+2*colCount M u)
        (neighborKernel M q.1.1.placement q.1.2.placement (maskedGroupKernel f n (groupVolumeMask N)))) (by
      intro q
      apply (profileMass_le_sqrt _ _ _ _ _ (fun u F => by
        unfold neighborKernel
        exact ite_nonneg (abs_nonneg _) (le_refl _))).trans
        (Real.sqrt_le_sqrt _)
      apply Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      intro u _
      have hr : rowCount M u ≤ r.val := by simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i => u ∈ M.rows i)
      have hc : colCount M u ≤ c.val := by simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i => u ∈ M.cols i)
      have hsum := H.1.pins
      have hab : rowCount M u+colCount M u ≤ 54 := by omega
      simpa only [show (Fintype.card ProfileGroup:ℝ)=8 by norm_num [ProfileGroup]] using
        neighbor_group_square (n:=n) hd hN hγ hcal f hf hs hsN hv hQ hM M q.1.1.placement q.1.2.placement u hab)
    apply bound.trans
    calc _ = 1*((d:ℝ)^4*V) := by dsimp [V]; ring
         _ ≤ _ := (mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2^(1024*(z+3)) from one_le_pow₀ (by norm_num))
           (show 0≤(d:ℝ)^4*V by positivity)).trans_eq (mul_assoc ..).symm
  · dsimp only [power] at H
    simp only [sortedNeighborVolumeMass,ite_eq_right H,Finset.sum_const_zero,mul_zero]
    positivity

/-- The common fixed-deficit placement bound after one compulsory power per tail. -/
theorem sorted_neighbor_volume_sum {z k d m n N S : ℕ} (hz : z ≤ 6) (hd : 0 < d) (hN : 1 ≤ N)
    (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hs : ∀t∈f.support,t.cost ≤ S) (hsN : S ≤ N) (hv : orderedMass γ f ≤ 1)
    {M₃ : ℝ} (hM₀ : 0 ≤ M₃) (hM : (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ M₃) :
    (d:ℝ)^(z+3)*(16*16^(12*z+36)*(∑ B : SortedSharedProfile z m d,sortedNeighborVolumeMass k N f n B)) ≤
      multiProfileConstant*(1+M₃)^4*(d:ℝ)^4*(Real.sqrt N)^k := by
  have h := sorted_neighbor_placements (n:=n) (k:=k) hz hd hN hm hmN hdN hγ hcal f hf hs hsN hv
    (show 1 ≤ 1+M₃ by linarith) (hM.trans (by linarith : M₃ ≤ 1+M₃))
  have hB := pow_le_pow_right₀ (show 1 ≤ recoveredProfileConstant by unfold recoveredProfileConstant; exact one_le_pow₀ (by norm_num))
    (show z+3 ≤ 9 by omega)
  apply h.trans
  unfold multiProfileConstant
  have hV : 0 ≤ placementConstant*(1+M₃)^4*(Real.sqrt N)^k := by unfold placementConstant groupConstant; positivity
  calc _ ≤ (recoveredProfileConstant^9*(d:ℝ)^4)*(placementConstant*(1+M₃)^4*(Real.sqrt N)^k) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by positivity)) hV
       _ ≤ 81*((recoveredProfileConstant^9*(d:ℝ)^4)*(placementConstant*(1+M₃)^4*(Real.sqrt N)^k)) :=
            le_mul_of_one_le_left (mul_nonneg (by unfold recoveredProfileConstant; positivity) hV) (by norm_num)
       _ = _ := by ring

end EllipsoidFitting.Roadmap.ProfileEscape
