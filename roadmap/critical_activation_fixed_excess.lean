import roadmap.critical_activation_dense_deficit

/-! # Excess-deficit payment at a fixed activation location

The sixteen block choices at the first eighth moment enter as a constant
alphabet. The only factor with a growing cost alphabet in the counting bound
then has exponent at most half the word cost plus its deficit. On the internal
seven-fourths schedule this pays all diagrams with cost at most twenty-one
times their excess above the reserved deficit.
-/

open Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  OriginalEstimatesProof.CorePhysical OriginalEstimatesProof.ActualMixedCollision HorizontalTasks
  ShortCollision Quantitative.polynomialWitness

open private region_mass cost Z from roadmap.critical_nonback_deficit_mass

/-- The dimension power left above deficit b pays for the absolute diagram count
at the word's own length, total cost, and deficit. -/
def fixedCostPaid (d k b R z : ℕ) : Prop :=
  b ≤ z ∧ (240*2^12*(4*k)^4)^R*(4*R+1)^(R/2+z) ≤ d^(z-b)

private theorem count_le_fixed_price {k R z : ℕ} (hR : 0 < R) (hz : z ≤ 2*R+1) :
    2^(R+z)*48^R*5^R*((z+1)*2^(5*R)*(4*k)^(4*R)*(4*R+1)^(R/2+z)) ≤
      (240*2^12*(4*k)^4)^R*(4*R+1)^(R/2+z) := by
  have hb : 2^(R+z)*(z+1)*2^(5*R) ≤ (2^12)^R := by
    calc _ ≤ 2^(R+z)*2^z*2^(5*R) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)
         _ ≤ _ := by rw [←pow_add,←pow_add,←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ = (2^(R+z)*(z+1)*2^(5*R))*(48^R*5^R)*((4*k)^4)^R*(4*R+1)^(R/2+z) := by rw [←pow_mul]; ring
    _ ≤ (2^12)^R*(48^R*5^R)*((4*k)^4)^R*(4*R+1)^(R/2+z) := by gcongr
    _ = _ := by rw [show (240:ℕ)=48*5 by decide]; simp only [mul_pow]; ring

/-- Finite-sample weight of a selected paid subset, using only a coefficient
envelope and the physical sample-size bound. -/
theorem fixed_cost_paid_subset {d m k : ℕ} (hk : 0 < k) (hd : 0 < d)
    (hm : (m:ℝ)/(d:ℝ)^2 ≤ 1) (f : DerivationTree →₀ ℝ)
    (hc : ∀ t ∈ f.support, |f t| ≤ 5^t.cost) (b : ℕ)
    (V : Finset (SupportedOriginalWickInput f k))
    (hV : ∀ X ∈ V, fixedCostPaid d k b (∑ i, (X.trees i).cost)
      (dimensionDeficit X.trees X.pattern).toNat) :
    (∑ X ∈ V, supportedOriginalWickWeight d m X) ≤ 4*(d:ℝ)^(1-(b:ℝ)) := by
  let N := f.support.sup DerivationTree.cost
  have hN (w : Fin k → f.support) : ∑ i,(w i).val.cost ≤ k*N := by
    calc _ ≤ ∑ _i : Fin k,N := Finset.sum_le_sum fun i _ => Finset.le_sup (w i).property
         _ = _ := by simp
  have h := region_mass (q:=b) hk hd hm f hc hN (fixedCostPaid d k b)
    (fun _ _ _ hkR hz hp => ⟨hp.1, (count_le_fixed_price (hk.trans_le hkR) hz).trans hp.2⟩)
  apply le_trans _ h
  rw [←Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact fun X hX => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV X hX⟩
  · exact fun X _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) (actualWickLabelFactor_nonneg ..)

/-- Every selected subset passing the cost test has absolute mass at most
four times the reserved dimension power. This holds for any positive length. -/
theorem calibrated_fixed_cost_paid_subset {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (b : ℕ)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ k : ℕ, 0 < k → ∀ V : Finset (SupportedOriginalWickInput f k),
        (∀ X ∈ V, fixedCostPaid d k b (∑ i, (X.trees i).cost)
          (dimensionDeficit X.trees X.pattern).toNat) →
        (∑ X ∈ V, supportedOriginalWickWeight d (m d) X) ≤ 4*(d:ℝ)^(1-(b:ℝ)) := by
  have hdata : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧ (∀ᶠ d : ℕ in atTop, ∀ j, |c d j| ≤ 5) := by
    let P := witness hε hu
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨P.endpointPrimalAdmissible,P.eventually_primal_coefficients.mono fun _ h => h.2⟩
    · exact ⟨P.endpointDualAdmissible,P.eventually_dual_coefficients.mono fun _ h => h.2⟩
  filter_upwards [feedback_dimensions hdata.1,hdata.2,eventually_ge_atTop (1:ℕ)] with d hm hc hd f k hk V hV
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  exact fixed_cost_paid_subset hk hd
    ((div_le_iff₀ (sq_pos_of_pos hd0)).mpr (by exact_mod_cast (show m d≤1*d^2 by simpa using hm.2.1)))
    f (retained_coefficient_abs_le _ _ _ _ hc) b V hV

private def fixedAlphabet (k b : ℕ) : ℕ := 240*2^12*(4*k)^4*5^b

private theorem fixed_count_payment {d k R z b l : ℕ} (hk : 0 < k) (hR : 0 < R)
    (hcost : R ≤ l*(z-b)) (hroom : (fixedAlphabet k b)^(2*l) * (4*R+1)^(l+2) ≤ d^2) :
    fixedCostPaid d k b R z := by
  let e := z-b
  let B := 4*R+1
  have hzb : b ≤ z := by
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le hn.le,Nat.mul_zero] at hcost
    omega
  refine ⟨hzb,?_⟩
  have h5 (n : ℕ) : 4*n+1 ≤ 5^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have hbase : B^b ≤ (5^b)^R := by
    dsimp [B]
    exact (Nat.pow_le_pow_left (h5 R) b).trans_eq (by rw [←pow_mul,←pow_mul,Nat.mul_comm])
  have hcount : (240*2^12*(4*k)^4)^R*B^(R/2+z) ≤ (fixedAlphabet k b)^R*B^(R/2+e) := by
    let U := 240*2^12*(4*k)^4
    change U^R*B^(R/2+z) ≤ (U*5^b)^R*B^(R/2+e)
    rw [show R/2+z=b+(R/2+e) by dsimp [e]; omega,pow_add,←mul_assoc,mul_pow U (5^b) R]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbase)
  apply hcount.trans
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = (fixedAlphabet k b)^(R*2)*B^((R/2+e)*2) := by rw [mul_pow,←pow_mul,←pow_mul]
    _ ≤ (fixedAlphabet k b)^((2*l)*e)*B^((l+2)*e) := by
      apply Nat.mul_le_mul
      · apply Nat.pow_le_pow_right (by dsimp [fixedAlphabet]; positivity)
        change R ≤ l*e at hcost
        calc _ ≤ (l*e)*2 := Nat.mul_le_mul_right 2 hcost
             _ = _ := by ring
      · apply Nat.pow_le_pow_right (by dsimp [B]; omega)
        change R ≤ l*e at hcost
        rw [Nat.add_mul l 2 e]
        omega
    _ = ((fixedAlphabet k b)^(2*l) * B^(l+2))^e := by simp only [mul_pow,←pow_mul]
    _ ≤ _ := (Nat.pow_le_pow_left hroom e).trans_eq (by dsimp [e]; rw [←pow_mul,←pow_mul,Nat.mul_comm])

/-- For cost R at most a fixed multiple of d^ρ, every slope l with
(l+2)ρ < 2 is paid eventually, uniformly in cost and deficit. -/
theorem fixedCostPaid_of_power {ρ : ℝ} {k : ℕ} (hk : 0 < k) (b l A : ℕ)
    (hρ : ((l:ℝ)+2)*ρ < 2) :
    ∀ᶠ d : ℕ in atTop, ∀ R z : ℕ, 0 < R → (R:ℝ) ≤ A*(d:ℝ)^ρ →
      R ≤ l*(z-b) → fixedCostPaid d k b R z := by
  let B : ℝ := ((fixedAlphabet k b : ℕ):ℝ)^(2*l)*(5*(A:ℝ))^(l+2)
  have hlim := (tendsto_rpow_atTop (sub_pos.mpr hρ)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlim.eventually_ge_atTop B,eventually_ge_atTop (1:ℕ)] with d hB hd R z hR hcap hcost
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  apply fixed_count_payment hk hR hcost
  apply Nat.cast_le (α:=ℝ).mp
  push_cast
  have hcap' : 4*(R:ℝ)+1 ≤ (5*(A:ℝ))*(d:ℝ)^ρ := by linarith
  calc
    _ ≤ ((fixedAlphabet k b:ℕ):ℝ)^(2*l)*((5*(A:ℝ))*(d:ℝ)^ρ)^(l+2) := by gcongr
    _ = ((d:ℝ)^ρ)^(l+2)*B := by dsimp only [B]; rw [mul_pow]; ring
    _ ≤ ((d:ℝ)^ρ)^(l+2)*(d:ℝ)^(2-((l:ℝ)+2)*ρ) := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (d:ℝ)^2 := by
      rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_add hd0,
        show ρ*((l+2:ℕ):ℝ)+(2-((l:ℝ)+2)*ρ)=2 by push_cast; ring,Real.rpow_two]

/-- Every word of a fixed length on either seven-fourths family meets the
adaptive test as soon as its cost is at most 21 times its excess. -/
theorem calibrated_fixedCostPaid_of_dense {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : 23*exponent ε < 2) {k : ℕ} (hk : 0 < k) (b : ℕ)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ X : SupportedOriginalWickInput f k,
        (∑ i, (X.trees i).cost) ≤ 21*((dimensionDeficit X.trees X.pattern).toNat-b) →
        fixedCostPaid d k b (∑ i, (X.trees i).cost) (dimensionDeficit X.trees X.pattern).toNat := by
  let A := 2*k*10^8
  have hκ' : (((21:ℕ):ℝ)+2)*exponent ε < 2 := by norm_num; exact hκ
  filter_upwards [fixedCostPaid_of_power hk b 21 A hκ',calibrated_profile_inputs hε hu fam,
    eventually_ge_atTop (1:ℕ)] with d hpaid hprofile hd f X hx
  let R := ∑ i, (X.trees i).cost
  have hpos : k ≤ R := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using
      Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ : Fin k => 1) (g:=fun i => (X.trees i).cost)
        (fun i _ => (X.trees i).cost_pos)
  apply hpaid R _ (hk.trans_le hpos) _ hx
  have hsize : (witness hε hu).size d ≤ 10^8*degree ε d := by
    apply Nat.cast_le (α:=ℝ).mp
    push_cast
    apply (witness_size_le hε hu d).trans
    exact mul_le_mul_of_nonneg_right (by norm_num [witnessCutoff]) (by positivity)
  have hcost : R ≤ k*(10^8*degree ε d) := by
    calc _ ≤ ∑ _i : Fin k, 10^8*degree ε d := Finset.sum_le_sum fun i _ =>
           (hprofile.2.2.2.2.1 (X.trees i) (X.1 i).property).trans hsize
         _ = _ := by simp
  calc
    (R:ℝ) ≤ k*(10^8*(degree ε d:ℝ)) := by exact_mod_cast hcost
    _ ≤ (A:ℝ)*(d:ℝ)^exponent ε := by
      dsimp only [A]; push_cast
      nlinarith only [mul_le_mul_of_nonneg_left (degree_bounds hu hd).2 (by positivity : (0:ℝ) ≤ k*10^8)]

/-- Absolute mass of any selected subset satisfying the linear excess test. -/
theorem calibrated_fixed_dense_subset {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : 23*exponent ε < 2) {k : ℕ} (hk : 0 < k) (b : ℕ)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ V : Finset (SupportedOriginalWickInput f k),
        (∀ X ∈ V, (∑ i, (X.trees i).cost) ≤ 21*((dimensionDeficit X.trees X.pattern).toNat-b)) →
        (∑ X ∈ V, supportedOriginalWickWeight d (m d) X) ≤ 4*(d:ℝ)^(1-(b:ℝ)) := by
  filter_upwards [calibrated_fixedCostPaid_of_dense hε hu hκ hk b fam,
    calibrated_fixed_cost_paid_subset hε hu b fam] with d hp hs f V hV
  exact hs k hk V (fun X hX => hp X (hV X hX))

/-- Removing all words with cost at most twenty-one times their excess costs
at most 1024/d³ at the first eighth moment. The same statement holds for any
fixed location and moment order with its displayed sector count. -/
theorem calibrated_fixed_location_dense_error {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : 23*exponent ε < 2) {q : ℕ} (hq : 0 < q) (n b : ℕ)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ T : Option ℕ, |activationWickWords ε d (m d) n q T f -
        sparseActivationWickWords ε d (m d) n q b T f 189| ≤
        (2:ℝ)^(2*q)*(4*(d:ℝ)^(1-(b:ℝ))) := by
  let k := 2*q*(n+2)
  filter_upwards [calibrated_fixed_dense_subset hε hu hκ (k:=k) (by dsimp [k]; positivity) b fam]
    with d hmass f T
  let V := Finset.univ.filter fun X : SupportedOriginalWickInput f k =>
    (∑ i, (X.trees i).cost) ≤ 21*((dimensionDeficit X.trees X.pattern).toNat-b)
  have bound := hmass V (fun X hX => (Finset.mem_filter.mp hX).2)
  rw [Finset.sum_filter] at bound
  unfold activationWickWords sparseActivationWickWords
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hC (C : Fin (2*q) → Bool) : |(∑ X : SupportedOriginalWickInput f k,
      if activationCopiesFit ε d T X.trees then signedCollisionTerm d (m d) C X else 0) -
      (∑ X : SupportedOriginalWickInput f k, if activationCopiesFit ε d T X.trees ∧
        189*((dimensionDeficit X.trees X.pattern).toNat-b) < 9*∑ i, (X.trees i).cost
        then signedCollisionTerm d (m d) C X else 0)| ≤ 4*(d:ℝ)^(1-(b:ℝ)) := by
    rw [←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans bound)
    intro X _
    have hnn := (abs_nonneg _).trans (signedCollisionTerm_abs_le (d:=d) (m:=m d) f C X)
    by_cases hfit : activationCopiesFit ε d T X.trees
    · by_cases hdense : (∑ i, (X.trees i).cost) ≤ 21*((dimensionDeficit X.trees X.pattern).toNat-b)
      · have hs : ¬189*((dimensionDeficit X.trees X.pattern).toNat-b) < 9*∑ i, (X.trees i).cost := by omega
        simpa only [hfit,hs,hdense,ite_true,true_and,ite_false,sub_zero] using signedCollisionTerm_abs_le (d:=d) (m:=m d) f C X
      · have hs : 189*((dimensionDeficit X.trees X.pattern).toNat-b) < 9*∑ i, (X.trees i).cost := by omega
        simp only [hfit,hs,hdense,ite_true,true_and,ite_false,sub_self,abs_zero,le_refl]
    · simp only [hfit,false_and,ite_false,sub_self,abs_zero]
      split_ifs
      · exact hnn
      · rfl
  exact (Finset.sum_le_sum fun C _ => hC C).trans_eq (by simp)

end EllipsoidFitting.Roadmap.ProfileEscape
