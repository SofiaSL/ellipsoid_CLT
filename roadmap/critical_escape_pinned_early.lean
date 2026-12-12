import roadmap.critical_escape_boundary_incidence
import roadmap.critical_escape_remainder_levels

/-! # Compulsory head pins at early escape locations

On the quarter schedule each of the four nonempty heads saves a factor
against the degree-ten word price. Their product after taking a square root
extends full absolute minimum-deficit control through every early location
of exponent strictly below one twenty-eighth. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins

private theorem live_minimum_incidence_one {d m n : ℕ} {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2))) (hlive : collisionFourthTerm d m C X ≠ 0)
    (hz : dimensionDeficit X.trees X.pattern=2) :
    profileIncidencesWithHeads 1 (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) ≤ 26 := by
  let M := nativePinMembership (p:=X.pattern) (alternatingFlip 2)
  have hsect : recoveredPatternSector X.trees C (alternatingFlip 2) X.pattern := by
    by_contra h
    exact hlive (by simp [collisionFourthTerm,h])
  have hpoint (u : ProfileGroup) :
      (if u.2 then 1 else 0)+groupIncidencePower 1 u (rowCount M u+colCount M u) ≤ rowCount M u+colCount M u := by
    have hp := native_group_has_pin hsect X.witness u
    change 1 ≤ rowCount M u+colCount M u at hp
    rcases u with ⟨i,b⟩; cases b <;> simp [groupIncidencePower] at *; omega
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => hpoint u)
  rw [Finset.sum_add_distrib,show (∑u : ProfileGroup,if u.2 then 1 else 0 : ℕ) = 4 by decide,
    Finset.sum_add_distrib] at hsum
  have hcap := (native_inventory_bounds hsect X.witness 2 hz).2.1
  change 2*(∑u,rowCount M u)+(∑u,colCount M u) ≤ 30 at hcap
  change ∑u,groupIncidencePower 1 u (rowCount M u+colCount M u) ≤ 26
  omega

/-- The full deficit-two sum pays the head coefficient twice, with at most
twenty-six further pin powers under the square root. -/
theorem pinned_early_minimum_fourth {d m n N S : ℕ} {γ M₃ W Q : ℝ}
    (hd : 0< d) (hm : d^2 ≤ 8*m) (hmN : 16*N ≤ m) (hdN : 16*N ≤ d)
    (hγ : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀t∈f.support,Cactus.Proper t) (hs : ∀t∈f.support,t.cost ≤ S)
    (hv : VerticalTailVariance.orderedMass γ f ≤ 1) (hM₀ : 0 ≤ M₃)
    (hM : (∑t∈f.support,γ^t.cost*(f t)^2*(t.cost:ℝ)^3) ≤ M₃)
    (hN : 2*((n+1)*S)+1 ≤ N) (hW : 1 ≤ W)
    (hfirst : ((n+1:ℕ):ℝ)*(1+M₃) ≤ W)
    (htenth : ((n+1:ℕ):ℝ)*(1+M₃)*((S:ℝ)+1)^7 ≤ W^10)
    (hQ : 1 ≤ Q) (hprices : ∀ j : ℕ,j ≤ 10 → (S:ℝ)^(j-3)*M₃ ≤ Q*W^(j-1)) :
    (∑ C : Fin 4 → Bool,∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if (dimensionDeficit X.trees X.pattern).toNat=2 then |collisionFourthTerm d m C X| else 0) ≤
      sparseMinimumConstant*Q^2*W^13/d := by
  have hp := sparse_minimum_fourth_bound_of_head_prices (n:=n) (k:=26) hd hγ hcal f hf hs hv hM₀ hM hW
    hfirst htenth hQ (Or.inr hprices) hm hmN hdN hN
  have he : (Real.sqrt W)^26=W^13 := by rw [show 26=2*13 by decide,pow_mul,Real.sq_sqrt (zero_le_one.trans hW)]
  rw [he] at hp
  apply le_trans _ hp
  unfold sparseMinimumFourthWithHeads
  apply Finset.sum_le_sum
  intro C _
  apply Finset.sum_le_sum
  intro X _
  by_cases hlive : collisionFourthTerm d m C X = 0
  · simp [hlive]
  by_cases hz : (dimensionDeficit X.trees X.pattern).toNat=2
  · have hd' := collisionFourthTerm_deficit hd C X hlive
    have hi := live_minimum_incidence_one C X hlive (by omega : dimensionDeficit X.trees X.pattern=2)
    simp [hz,hi]
  · simp [hz]

private theorem early_head_exponents {β t : ℝ} (hb : β < 1/28) (ht : 0 < t)
    (j : ℕ) (hj : j ≤ 10) :
    let w := (β+7/12)/10+2*t
    (1/12+t)*((j-3:ℕ):ℝ)+t ≤ (w-β+2*t)+w*((j-1:ℕ):ℝ) := by
  intro w
  dsimp only [w]
  interval_cases j <;> norm_num <;> linarith

/-- Both calibrated quarter witnesses satisfy a summable level bound for
the full minimum native deficit when the early exponent is below 1/28. -/
theorem calibrated_quarter_early_pinned_minimum {β : ℝ} (hβ : 0 ≤ β) (hb : β < 1/28)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c) :
    ∃ v : ℝ, β < v ∧ ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, n+1 ≤ ⌊(d:ℝ)^β⌋₊ →
      let f := retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d
      (∑ C : Fin 4 → Bool,∑ X : SupportedOriginalWickInput f (4*(n+2)),
        if (dimensionDeficit X.trees X.pattern).toNat=2 then |collisionFourthTerm d (m d) C X| else 0) ≤
        (d:ℝ)^(-4*v) := by
  let ω : ℝ := (β+7/12)/10
  let t := (1-15*ω-2*β)/100
  let a := 1/12+t
  let w := ω+2*t
  let v := β+t
  have ht : 0 < t := by dsimp [t,ω]; linarith
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hw : 0 ≤ w := by dsimp [w,ω]; linarith
  have hfit : t+2*(w-β+2*t)+13*w-1 ≤ -4*v := by dsimp [v,w,t,ω]; linarith
  have hdim : β+a+t ≤ 1 := by dsimp [a,t,ω]; linarith
  let B := sparseMinimumConstant
  let S := (witness (ε:=1/4) (by norm_num) (by norm_num)).size
  let M := fun d => thirdCostBound (degree (1/4) d)
  have hS := calibrated_escape_schedule_bounds (ε:=1/4) (by norm_num) (by norm_num)
    (show exponent (1/4) < a by dsimp [exponent,a]; linarith)
  have hM := thirdCostBound_eventually_le_rpow (ε:=1/4) (by norm_num) (by norm_num) ht
  have hlg := ((tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (max 48 B)
  refine ⟨v,by dsimp [v]; linarith,?_⟩
  filter_upwards [hS,hM,hlg,calibrated_profile_inputs _ _ fam,calibrated_third_cost _ _ fam]
    with d hs hm hlg ⟨hd,hmd,hmd',hf,hcost,hv,_⟩ hthird n hn
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := zero_lt_one.trans_le hd1
  have ht48 : 48 ≤ (d:ℝ)^t := (le_max_left ..).trans hlg
  have htB : B ≤ (d:ℝ)^t := (le_max_right ..).trans hlg
  have hlen : ((n+1:ℕ):ℝ) ≤ (d:ℝ)^β := (Nat.cast_le.mpr hn).trans (Nat.floor_le (by positivity))
  have hs0 : (S d:ℝ) ≤ (d:ℝ)^a := (Nat.cast_le.mpr (le_max_left ..)).trans hs.1
  have hs1 := Real.one_le_rpow hd1 ha
  have hsplus : (S d:ℝ)+1 ≤ (d:ℝ)^(a+t) := by
    rw [Real.rpow_add hd0]
    nlinarith only [hs0,hs1,mul_le_mul_of_nonneg_left ht48 (Real.rpow_nonneg hd0.le a)]
  have hM0 : 0 ≤ M d := by
    unfold M thirdCostBound
    have h := Real.log_nonneg (show 1 ≤ 12*(degree (1/4) d:ℝ)+2 by linarith only [Nat.cast_nonneg (α:=ℝ) (degree (1/4) d)])
    positivity
  have hMplus : 1+M d ≤ (d:ℝ)^(2*t) := by
    rw [show 2*t=t+t by ring,Real.rpow_add hd0]
    change M d ≤ (d:ℝ)^t at hm
    nlinarith only [hm,ht48,mul_le_mul_of_nonneg_right ht48 (Real.rpow_nonneg hd0.le t)]
  have hfirst := mul_le_mul hlen hMplus (by positivity) (by positivity)
  rw [←Real.rpow_add hd0] at hfirst
  have htenth := mul_le_mul hfirst (pow_le_pow_left₀ (by positivity) hsplus 7) (by positivity) (by positivity)
  rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_add hd0] at htenth
  have hW := Real.one_le_rpow hd1 hw
  have hscale1 : β+2*t ≤ w := by dsimp only [w,ω]; linarith
  have hscale10 : β+2*t+(a+t)*(7:ℕ) ≤ w*(10:ℕ) := by dsimp [w,a,ω]; norm_num; linarith
  have hNW : 16*(2*((n+1)*(S d))+1) ≤ d := by
    have hns := mul_le_mul hlen hs0 (Nat.cast_nonneg _) (by positivity)
    rw [←Real.rpow_add hd0] at hns
    have h1 := Real.one_le_rpow hd1 (add_nonneg hβ ha)
    have h := mul_le_mul_of_nonneg_left ht48 (Real.rpow_nonneg hd0.le (β+a))
    rw [←Real.rpow_add hd0] at h
    have hup := Real.rpow_le_rpow_of_exponent_le hd1 hdim
    rw [Real.rpow_one] at hup
    exact_mod_cast (show (16:ℝ)*(2*(((n+1:ℕ):ℝ)*(S d:ℝ))+1) ≤ d by linarith only [hns,h1,h,hup])
  let q := w-β+2*t
  have hq : 0 ≤ q := by dsimp [q,w,ω]; linarith
  have hprices (j : ℕ) (hj : j ≤ 10) : (S d:ℝ)^(j-3)*M d ≤ (d:ℝ)^q*((d:ℝ)^w)^(j-1) := by
    have hcost := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hs0 (j-3)) hm hM0 (by positivity)
    apply hcost.trans
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_add hd0,←Real.rpow_mul_natCast hd0.le,←Real.rpow_add hd0]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (early_head_exponents hb ht j hj)
  have h := pinned_early_minimum_fourth hd hmd (hNW.trans hmd') hNW (by unfold aspect; positivity)
    (show (m d:ℝ)/(d:ℝ)^2 ≤ aspect d (m d)/2 by unfold aspect; apply le_of_eq; ring)
    _ hf hcost hv hM0 hthird (le_refl _) hW
    (hfirst.trans (Real.rpow_le_rpow_of_exponent_le hd1 hscale1))
    (htenth.trans ((Real.rpow_le_rpow_of_exponent_le hd1 hscale10).trans_eq (Real.rpow_mul_natCast hd0.le _ _)))
    (Real.one_le_rpow hd1 hq) hprices
  apply h.trans
  calc
    _ ≤ (d:ℝ)^t*((d:ℝ)^q)^2*((d:ℝ)^w)^13/d := by
      apply div_le_div_of_nonneg_right _ hd0.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htB (by positivity)) (by positivity)
    _ = (d:ℝ)^(t+2*q+13*w-1) := by
      rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_mul_natCast hd0.le,←Real.rpow_add hd0,←Real.rpow_add hd0,
        Real.rpow_sub hd0,Real.rpow_one]
      congr 2; push_cast; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd1 hfit

end EllipsoidFitting.Roadmap.ProfileEscape
