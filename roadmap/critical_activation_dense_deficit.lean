import roadmap.critical_activation_wick_moments
import roadmap.critical_nonback_geometry_deep

/-! # Dimension deficit proportional to tree cost in the activation moments

On the activation horizon each retained oriented copy has total cost at most
a constant times the degree. The absolute dense-deficit bound therefore
applies to the actual selected words, including the marked eighth moment.
-/

open Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalTasks
  ActualOrientedIntervals ShortCollision Quantitative.polynomialWitness
open private region_mass cost Z from roadmap.critical_nonback_deficit_mass
open private dense_payment from roadmap.critical_nonback_geometry_deep

private theorem oriented_total_cost {j k : ℕ} (flip : Fin j → Bool) (ts : Fin (j*k) → DerivationTree) :
    ∑ a, (ts a).cost = ∑ i, ∑ t, (unflattenOriented flip ts i t).cost := by
  calc
    _ = ∑ p : Fin j × Fin k, (ts (finProdFinEquiv p)).cost := by
      exact (Equiv.sum_comp finProdFinEquiv (fun a => (ts a).cost)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      cases h : flip i
      · simp [unflattenOriented,h]
      · simp only [unflattenOriented,h,ite_true]
        exact (Equiv.sum_comp Fin.revPerm (fun t => (ts (finProdFinEquiv (i,t))).cost)).symm

private theorem activation_copy_cost {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) {d n : ℕ}
    (hK : 1 ≤ degree ε d) (hn : n+1 ≤ 12*degree ε d+2) (w : Fin (n+2) → DerivationTree)
    (hcut : ∀ i, (w i).cost ≤ (witness hε hu).size d) (hfit : activationCopyFits ε d n w) :
    ∑ i, (w i).cost ≤ 10^11*degree ε d := by
  let K := degree ε d
  have hsize : (((witness hε hu).size d:ℕ):ℝ) ≤ (witnessCutoff+1)*(K:ℝ) := witness_size_le hε hu d
  have hwd (i) : ((w i).cost:ℝ) ≤ (witnessCutoff+1)*(K:ℝ) := (Nat.cast_le.mpr (hcut i)).trans hsize
  apply Nat.cast_le (α:=ℝ).mp
  push_cast
  cases n with
  | zero =>
    rw [Fin.sum_univ_two]
    norm_num [witnessCutoff] at hwd
    linarith only [hwd 0,hwd 1]
  | succ n =>
    change (∑j : Fin (n+1), ((w j.succ.succ).cost:ℝ)) ≤ wordCostBudget ε d (n+3) at hfit
    have hj : ((n:ℝ)+3) ≤ 15*(K:ℝ) := by
      exact_mod_cast (show n+3 ≤ 15*K by dsimp [K]; omega)
    change (∑j, ((w j).cost:ℝ)) ≤ 100000000000*(K:ℝ)
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    change (∑j : Fin (n+1), ((w j.succ.succ).cost:ℝ)) ≤
      2*300000000*((n+3:ℕ):ℝ)+3840*(witnessCutoff+1)*(K:ℝ) at hfit
    norm_num [witnessCutoff] at hwd hfit
    linarith only [hwd 0,hwd (Fin.succ 0),hj,hfit,Nat.cast_nonneg (α:=ℝ) K]

/-- Retain only selected diagrams whose excess above `b` fails to pay the specified fraction of
the actual total tree cost. The local branch and the optional
long-tree mask are the ones from the original matrix expansion. -/
noncomputable def sparseActivationWickWords (ε : ℝ) (d m n q b : ℕ) (T : Option ℕ)
    (f : DerivationTree →₀ ℝ) (slope : ℕ := 10) : ℝ :=
  ∑ C : Fin (2*q) → Bool, ∑ X : SupportedOriginalWickInput f (2*q*(n+2)),
    if activationCopiesFit ε d T X.trees ∧
      slope*((dimensionDeficit X.trees X.pattern).toNat-b) < 9*∑ i, (X.trees i).cost
    then signedCollisionTerm d m C X else 0

private def denseWithin {k : ℕ} {f : DerivationTree →₀ ℝ} (b M slope : ℕ)
    (X : SupportedOriginalWickInput f k) : Prop :=
  cost X.1 ≤ M ∧ 9*cost X.1 ≤ slope*(Z X-b)

private theorem activation_dense_error_of_price {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) {q : ℕ} (hq : 0< q)
    (b slope : ℕ) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hprice : ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ k : ℕ, 0< k → (∑ X : SupportedOriginalWickInput f k,
        if denseWithin b (2*q*10^11*degree ε d) slope X then supportedOriginalWickWeight d (m d) X else 0)
        ≤ 4*(d:ℝ)^(1-(b:ℝ))) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ n : ℕ, n+1 ≤ 12*degree ε d+2 → ∀ T : Option ℕ,
        |activationWickWords ε d (m d) n q T f - sparseActivationWickWords ε d (m d) n q b T f slope| ≤
          (2:ℝ)^(2*q)*(4*(d:ℝ)^(1-(b:ℝ))) := by
  let A := 2*q*10^11
  filter_upwards [hprice,calibrated_profile_inputs hε hu fam,
    (degree_tendsto hu).eventually_ge_atTop 1] with d hmass ⟨_,_,_,_,hcut,_,_⟩ hK f n hn T
  let k := 2*q*(n+2)
  have hcost (X : SupportedOriginalWickInput f k) (hx : activationCopiesFit ε d T X.trees) :
      ∑ i, (X.trees i).cost ≤ A*degree ε d := by
    rw [oriented_total_cost (alternatingFlip q) X.trees]
    apply (Finset.sum_le_sum (fun i _ => activation_copy_cost hε hu hK hn _ (fun j =>
      hcut _ (X.1 _).property) (hx i).1)).trans_eq
    simp [A,mul_assoc]
  unfold activationWickWords sparseActivationWickWords
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hC (C : Fin (2*q) → Bool) : |(∑ X : SupportedOriginalWickInput f k,
      if activationCopiesFit ε d T X.trees then signedCollisionTerm d (m d) C X else 0) -
      (∑ X : SupportedOriginalWickInput f k, if activationCopiesFit ε d T X.trees ∧
        slope*((dimensionDeficit X.trees X.pattern).toNat-b) < 9*∑ i, (X.trees i).cost
        then signedCollisionTerm d (m d) C X else 0)| ≤ 4*(d:ℝ)^(1-(b:ℝ)) := by
    rw [←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans (hmass k (by dsimp [k]; positivity)))
    intro X _
    by_cases hfit : activationCopiesFit ε d T X.trees
    · by_cases hs : slope*((dimensionDeficit X.trees X.pattern).toNat-b) < 9*∑ i, (X.trees i).cost
      · simp only [hfit,hs,true_and,ite_true,sub_self,abs_zero]
        split_ifs
        · exact (abs_nonneg _).trans (signedCollisionTerm_abs_le f C X)
        · rfl
      · have hdense : denseWithin b (2*q*10^11*degree ε d) slope X := ⟨hcost X hfit,le_of_not_gt hs⟩
        simp only [hfit,hs,true_and,ite_true,ite_false,sub_zero,hdense]
        exact signedCollisionTerm_abs_le f C X
    · simp only [hfit,false_and,ite_false,sub_self,abs_zero]
      split_ifs
      · exact (abs_nonneg _).trans (signedCollisionTerm_abs_le f C X)
      · rfl
  exact (Finset.sum_le_sum (fun C _ => hC C)).trans_eq (by simp)

/-- The entire removed sector costs at most `2^(2q)·4 d^(1−b)` at every activation
location, simultaneously for every optional marking. In particular its eighth-moment
contribution for `q=b=4` is at most `1024/d³` on either calibrated family. -/
theorem calibrated_activation_dense_error {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) {q : ℕ} (hq : 0< q)
    (b : ℕ) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ n : ℕ, n+1 ≤ 12*degree ε d+2 → ∀ T : Option ℕ,
        |activationWickWords ε d (m d) n q T f - sparseActivationWickWords ε d (m d) n q b T f| ≤
          (2:ℝ)^(2*q)*(4*(d:ℝ)^(1-(b:ℝ))) :=
  activation_dense_error_of_price hε hu hq b 10 fam (calibrated_denseAtCost_mass hε hu b _ fam)

/-- Eleven powers of the cost budget fit both schedules used for seven fourths.
This removes all excess deficits paying at least 45 percent of word cost. -/
theorem calibrated_activation_dense_error_twenty {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (hκ : 11*exponent ε < 1) {q : ℕ} (hq : 0< q) (b : ℕ)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ n : ℕ, n+1 ≤ 12*degree ε d+2 → ∀ T : Option ℕ,
        |activationWickWords ε d (m d) n q T f - sparseActivationWickWords ε d (m d) n q b T f 20| ≤
          (2:ℝ)^(2*q)*(4*(d:ℝ)^(1-(b:ℝ))) := by
  apply activation_dense_error_of_price hε hu hq b 20 fam
  let A := 2*q*10^11
  let B : ℝ := (240*2^12*5^b)^3*(8*(A:ℝ)+1)^11
  have hdata : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧ (∀ᶠ d in atTop, ∀ j, |c d j|≤5) := by
    let P := witness hε hu
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨P.endpointPrimalAdmissible,P.eventually_primal_coefficients.mono fun _ h => h.2⟩
    · exact ⟨P.endpointDualAdmissible,P.eventually_dual_coefficients.mono fun _ h => h.2⟩
  have hlim := (tendsto_rpow_atTop (sub_pos.mpr hκ)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlim.eventually_ge_atTop B,feedback_dimensions hdata.1,hdata.2,eventually_ge_atTop (1:ℕ)]
    with d hB hm hc hd f k hk
  let M := A*degree ε d
  let N := f.support.sup DerivationTree.cost
  have hN (w : Fin k → f.support) : ∑ i,(w i).val.cost ≤ k*N := by
    calc _ ≤ ∑ _i : Fin k,N := Finset.sum_le_sum fun i _ => Finset.le_sup (w i).property
         _ = _ := by simp
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hx := Real.one_le_rpow (by exact_mod_cast hd : 1 ≤ (d:ℝ)) (exponent_pos hu).le
  have hcap : 4*(M:ℝ)+1 ≤ (8*(A:ℝ)+1)*(d:ℝ)^exponent ε := by
    dsimp only [M]; push_cast
    nlinarith only [mul_le_mul_of_nonneg_left (degree_bounds hu hd).2 (Nat.cast_nonneg (α:=ℝ) A),hx]
  have hroom : (240*2^12*5^b)^3*(4*M+1)^11 ≤ d := by
    apply Nat.cast_le (α:=ℝ).mp
    push_cast
    calc
      _ ≤ (240*2^12*(5:ℝ)^b)^3*((8*(A:ℝ)+1)*(d:ℝ)^exponent ε)^11 := by
        gcongr
        norm_num
      _ = ((d:ℝ)^exponent ε)^11*B := by dsimp only [B]; ring
      _ ≤ ((d:ℝ)^exponent ε)^11*(d:ℝ)^(1-11*exponent ε) := by
        exact mul_le_mul_of_nonneg_left hB (by positivity)
      _ = d := by
        rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_add hd0,
          show exponent ε*((11:ℕ):ℝ)+(1-11*exponent ε)=1 by push_cast; ring,Real.rpow_one]
  apply region_mass hk hd
    ((div_le_iff₀ (sq_pos_of_pos hd0)).mpr (by exact_mod_cast (show m d≤1*d^2 by simpa using hm.2.1)))
    f (retained_coefficient_abs_le _ _ _ _ hc) hN (fun R z => R≤ M ∧ 9*R≤20*(z-b))
  intro R z _ hkR hz hp
  obtain ⟨hR,h⟩ := hp
  have hr := hk.trans_le hkR
  refine ⟨by omega,(dense_payment (l:=10) (u:=3) hkR hr hz h (by omega)).trans (Nat.pow_le_pow_left ?_ (z-b))⟩
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 4*R+1 ≤ 4*M+1) 11)).trans hroom

end EllipsoidFitting.Roadmap.ProfileEscape
