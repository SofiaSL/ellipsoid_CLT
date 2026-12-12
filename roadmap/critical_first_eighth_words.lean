import roadmap.critical_activation_fixed_excess
import roadmap.critical_first_eighth_cutoff
import roadmap.critical_seven_fourths

/-! # The remaining signed words in the first eighth moment

At the first activation location there are sixteen trees and eight pairwise
long-tree marks. The nonbacktracking sector suffices. Remove diagrams paid
for by their excess deficit and diagrams paid for by the marked quotient.
The resulting one-sided signed estimate feeds the seven-fourths window. -/

open Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical ShortCollision

/-- Diagrams whose trees cost at most d^(1/512) and whose selected quotient
has unmatched cost at most floor(log d / 16) times the deficit. -/
noncomputable def activationPairedDiagrams (f : DerivationTree →₀ ℝ) (d n : ℕ) :=
  controlledDiagrams f d n 4 ⌊(d:ℝ)^(1/512:ℝ)⌋₊ ⌊Real.log d/16⌋₊

/-- The absolute eighth-moment mass of these diagrams meets d^(-9/4) in
each sector, uniformly through all locations with n+3 ≤ d^(1/2048). -/
theorem calibrated_paired_eighth_mass {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ n : ℕ, (n:ℝ)+3 ≤ (d:ℝ)^(1/2048:ℝ) → ∀ C : Fin (2*4) → Bool,
        ∑ X ∈ activationPairedDiagrams f d n, |signedCollisionTerm d (m d) C X| ≤
          2*(d:ℝ)^(-(9/4:ℝ)) := by
  have hγ : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hprice : 23*(1/2048:ℝ)+55*(1/512)+(1/16)*Real.log 2 < 3/16 := by linarith
  filter_upwards [controlled_diagrams_polynomial (q:=4) (by decide) (by norm_num) hprice (by norm_num),
    calibrated_profile_inputs hε hu fam,hγ.aspect_range] with d hmom hd hγ' f n hn C
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd.1
  have h := hmom (m d) n ⌊(d:ℝ)^(1/512:ℝ)⌋₊ ⌊Real.log d/16⌋₊ (aspect d (m d)) f hn
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    ((Nat.floor_le (div_nonneg (Real.log_nonneg hd1) (by norm_num : (0:ℝ) ≤ 16))).trans_eq (by ring))
    hd.2.2.2.1 (by unfold aspect; ring) hγ'.1 hγ'.2 hd.2.2.2.2.2.1 C
  simpa only [activationPairedDiagrams, show (1+(3/16-1)*((4:ℕ):ℝ)) = -(9/4:ℝ) by norm_num] using h

/-- Only the nonbacktracking sector occurs. A surviving diagram must pass
both the fixed-length deficit test and the marked-quotient test. -/
noncomputable def firstUnpaidEighthWords (ε : ℝ) (d m T : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ X : SupportedOriginalWickInput f (2*4*(0+2)),
    if activationCopiesFit ε d (some T) X.trees ∧
        ¬ fixedCostPaid d (2*4*(0+2)) 4 (∑ i, (X.trees i).cost) (dimensionDeficit X.trees X.pattern).toNat ∧
        X ∉ activationPairedDiagrams f d 0
    then signedCollisionTerm d m (fun _ : Fin (2*4) => false) X else 0

/-- Removing an arbitrary marked subset of the two paid diagram families costs
at most the sum of their absolute budgets. -/
theorem first_nonback_sub_unpaid_le {ε : ℝ} {d m : ℕ} (f : DerivationTree →₀ ℝ)
    {r s : ℝ}
    (hD : ∀ V : Finset (SupportedOriginalWickInput f (2*4*(0+2))),
      (∀ X ∈ V, fixedCostPaid d (2*4*(0+2)) 4 (∑ i, (X.trees i).cost)
        (dimensionDeficit X.trees X.pattern).toNat) → (∑ X ∈ V, supportedOriginalWickWeight d m X) ≤ r)
    (hpaired : ∑ X ∈ activationPairedDiagrams f d 0,
      |signedCollisionTerm d m (fun _ : Fin (2*4) => false) X| ≤ s) (T : ℕ) :
    |firstNonbackWickWords ε d m T f - firstUnpaidEighthWords ε d m T f| ≤ r+s := by
  let I := SupportedOriginalWickInput f (2*4*(0+2))
  let D := (Finset.univ : Finset I).filter (fun X =>
    fixedCostPaid d (2*4*(0+2)) 4 (∑ i, (X.trees i).cost) (dimensionDeficit X.trees X.pattern).toNat)
  let P := activationPairedDiagrams f d 0
  let w := fun X : I => signedCollisionTerm d m (fun _ : Fin (2*4) => false) X
  let v := fun X : I => supportedOriginalWickWeight d m X
  have hdense := hD D (fun X hX => (Finset.mem_filter.mp hX).2)
  unfold firstNonbackWickWords firstUnpaidEighthWords
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ X : I, ((if X ∈ D then v X else 0) + if X ∈ P then |w X| else 0) := by
      apply Finset.sum_le_sum
      intro X _
      have hnon : 0 ≤ v X := (abs_nonneg (w X)).trans (signedCollisionTerm_abs_le f _ X)
      by_cases hm : activationCopiesFit ε d (some T) X.trees
      · by_cases hc : fixedCostPaid d (2*4*(0+2)) 4 (∑ i, (X.trees i).cost) (dimensionDeficit X.trees X.pattern).toNat
        · have hin : X ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
          simp only [hm,hc,not_true_eq_false,false_and,true_and,ite_true,ite_false,sub_zero,hin]
          exact (signedCollisionTerm_abs_le f _ X).trans (le_add_of_nonneg_right (by split <;> positivity))
        · have hout : X ∉ D := fun hX => hc (Finset.mem_filter.mp hX).2
          by_cases hP' : X ∈ P <;> simp [hm,hc,hout,P,w] at hP' ⊢ <;> simp [hP']
      · simp only [hm,false_and,ite_false,sub_zero,abs_zero]
        exact add_nonneg (by split <;> positivity) (by split <;> positivity)
    _ = (∑ X ∈ D, v X) + ∑ X ∈ P, |w X| := by
      rw [Finset.sum_add_distrib]
      simp
      rfl
    _ ≤ _ := add_le_add hdense hpaired

/-- Both removals together cost at most 4 d^(-3) + 2 d^(-9/4) in the
first nonbacktracking eighth moment, for every choice of long-tree cutoff. -/
theorem calibrated_first_nonback_sub_unpaid {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ T : ℕ, |firstNonbackWickWords ε d (m d) T f - firstUnpaidEighthWords ε d (m d) T f| ≤
        4*(d:ℝ)^(-(3:ℝ)) + 2*(d:ℝ)^(-(9/4:ℝ)) := by
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2048)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [calibrated_fixed_cost_paid_subset hε hu 4 fam,
    calibrated_paired_eighth_mass hε hu fam, hlim.eventually_ge_atTop 3]
    with d hD hP h3 f T
  change (3:ℝ) ≤ (d:ℝ)^(1/2048:ℝ) at h3
  apply first_nonback_sub_unpaid_le f _ (hP 0 (by simpa only [Nat.cast_zero,zero_add] using h3) _) T
  simpa only [show 1-((4:ℕ):ℝ) = -(3:ℝ) by norm_num] using hD (2*4*(0+2)) (by decide)

theorem absorb_rpow_constant {p q : ℝ} (hp : q < p) (C : ℝ) :
    ∀ᶠ d : ℕ in atTop, C*(d:ℝ)^(-p) ≤ (d:ℝ)^(-q) := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr hp)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually_ge_atTop C,eventually_gt_atTop (0:ℕ)] with d hd hd0
  have hd' : (0:ℝ)< d := by exact_mod_cast hd0
  change C ≤ (d:ℝ)^(p-q) at hd
  apply (mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hd'.le (-p))).trans_eq
  rw [← Real.rpow_add hd']
  congr 1
  ring

/-- The unrestricted first nonbacktracking rate reaches the original marked
test at any strictly slower power below three. All constants are absorbed. -/
theorem calibrated_first_sparse_of_nonback {ε p q : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    (hκ : 11*exponent ε < 1) (hp : q < p) (hq : q < 3) (T : ℕ → ℕ)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    {M : ℝ} (hM : 0 ≤ M)
    (hN : ∀ᶠ d : ℕ in atTop, firstNonbackWickWords ε d (m d) (T d)
      (retainedWith ε c (witness hε hu).size d) ≤ M*(d:ℝ)^(-p)) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      sparseActivationWickWords ε d (m d) 0 4 4 (some (T d)) f 20 ≤ (d:ℝ)^(-q) := by
  let r := min p 3
  obtain ⟨B,hB,hback⟩ := calibrated_first_eighth_split hε hu hs fam
  filter_upwards [calibrated_activation_dense_error_twenty hε hu hκ (q:=4) (by decide) 4 fam,
    hback,hN,absorb_rpow_constant (p:=r) (lt_min hp hq) (128*(M+B)+1024),eventually_ge_atTop (1:ℕ)]
    with d hdense hback hN hscale hd f
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hpow (t : ℝ) (ht : r ≤ t) : (d:ℝ)^(-t) ≤ (d:ℝ)^(-r) :=
    Real.rpow_le_rpow_of_exponent_le hd1 (neg_le_neg ht)
  have hN' := hN.trans (mul_le_mul_of_nonneg_left (hpow p (min_le_left _ _)) hM)
  have hB' : B/(d:ℝ)^7 ≤ B*(d:ℝ)^(-r) := by
    rw [div_eq_mul_inv,← Real.rpow_ofNat (d:ℝ) 7,←Real.rpow_neg (Nat.cast_nonneg d)]
    exact mul_le_mul_of_nonneg_left (hpow 7 ((min_le_right _ _).trans (by norm_num))) hB
  have hw := hback (T d)
  have he := (abs_le.mp (hdense 0 (by omega) (some (T d)))).1
  have heq : (2:ℝ)^(2*(4:ℕ))*(4*(d:ℝ)^(1-((4:ℕ):ℝ))) = 1024*(d:ℝ)^(-(3:ℝ)) := by
    norm_num
    ring
  rw [heq] at he
  apply le_trans _ hscale
  linarith only [he,hw,hN',hB',hpow 3 (min_le_right _ _)]

/-- Passing to the unpaid words preserves every one-sided moment rate up to 9/4. -/
theorem calibrated_first_nonback_of_unpaid {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hp : p ≤ 9/4) (T : ℕ → ℕ)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    {M : ℝ} (hU : ∀ᶠ d : ℕ in atTop, firstUnpaidEighthWords ε d (m d) (T d)
      (retainedWith ε c (witness hε hu).size d) ≤ M*(d:ℝ)^(-p)) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      firstNonbackWickWords ε d (m d) (T d) f ≤ (M+6)*(d:ℝ)^(-p) := by
  filter_upwards [hU,calibrated_first_nonback_sub_unpaid hε hu fam,eventually_ge_atTop (1:ℕ)]
    with d hU he hd f
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hsmall := Real.rpow_le_rpow_of_exponent_le hd1 (show -(3:ℝ) ≤ -p by linarith)
  have hlarge := Real.rpow_le_rpow_of_exponent_le hd1 (neg_le_neg hp)
  have hdiff := (abs_le.mp (he (T d))).2
  linarith only [hU,hdiff,hsmall,hlarge]

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph Graph.ProperRecursion ProfileEscape

/-- At each later location either the signed eighth sum or the minimum-deficit
fourth sum can supply the moment bound. -/
def LaterActivationWordsAt (p C ε : ℝ) (d m : ℕ) (f : DerivationTree →₀ ℝ) : Prop :=
  let T := some (ShortCollision.markedTreeCutoff (1/32) d)
  ∀ n : ℕ, 0 < n → n+1 < 12*degree ε d+2 →
    sparseActivationWickWords ε d m n 4 4 T f 20 ≤ C*(d:ℝ)^(-p) ∨
    activationMinimumWords ε d m n T f ≤ C*(d:ℝ)^(-(p/2))

/-- A one-sided bound on the first unpaid nonbacktracking sum and one of
the two moment bounds at each later location. The cutoffs at the first and
later locations differ. The constant is uniform over the activation horizon. -/
def UnpaidActivationWordsAt (p ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop,
    let f := retainedWith ε c S d
    firstUnpaidEighthWords ε d (m d) (firstMomentTreeCutoff d) f ≤ C*(d:ℝ)^(-p) ∧
      LaterActivationWordsAt p C ε d (m d) f

/-- Any eighth-moment exponent strictly above 52/25 suffices on the 7/4
schedule. Only unpaid nonbacktracking diagrams with a tree above log(d)/16
in each pair enter the first estimate. -/
theorem seven_fourths_of_unpaid_eighth {p : ℝ} (hp : 52/25 < p)
    (words : OnSevenFourthsFamilies (UnpaidActivationWordsAt p))
    (base : OnSevenFourthsFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnSevenFourthsFamilies (VerticalPolynomial.ReferencePairingPower (1/5))) :
    CriticalWindow (1/4) := by
  let r := min p (11/5)
  have hr : 52/25 < r := lt_min hp (by norm_num)
  have hrp : r ≤ p := min_le_left _ _
  have hrc : r ≤ 11/5 := min_le_right _ _
  let b := (13/50+r/8)/2
  have hb : 13/50 < b := by dsimp [b]; linarith
  have hbr : 8*b < r := by dsimp [b]; linarith
  have hbc : b ≤ 11/40 := by linarith
  apply seven_fourths_of_moment_words_at_power hb hbc _ base pairing
  intro m c fam
  have hτ : (0:ℝ)<6/25 := by norm_num
  have hu : (6/25:ℝ)<1/2 := by norm_num
  let f := retainedWith (6/25) c (witness hτ hu).size
  let T := ShortCollision.markedTreeCutoff (1/32)
  obtain ⟨C,hC,hW⟩ := words fam
  have hU : ∀ᶠ d : ℕ in atTop, firstUnpaidEighthWords (6/25) d (m d) (firstMomentTreeCutoff d)
      (f d) ≤ C*(d:ℝ)^(-r) := by
    filter_upwards [hW,eventually_ge_atTop (1:ℕ)] with d h hd
    exact h.1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (neg_le_neg hrp)) hC)
  have hN := calibrated_first_nonback_of_unpaid hτ hu (by linarith : r ≤ 9/4) firstMomentTreeCutoff fam hU
  have hfirst : ∀ᶠ d : ℕ in atTop, firstNonbackWickWords (6/25) d (m d) (T d) (f d) ≤
      (128*(C+8))*(d:ℝ)^(-r) := by
    filter_upwards [hN,calibrated_nonback_cutoff_upgrade hτ hu fam,eventually_ge_atTop (1:ℕ)] with d hn hu' hd
    have hpow := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd : (1:ℝ) ≤ d)
      (show -(9/4:ℝ) ≤ -r by linarith)
    apply hu'.trans
    linarith only [hn,hpow]
  filter_upwards [calibrated_first_sparse_of_nonback hτ hu (by norm_num) (by norm_num [exponent]) hbr
    (by linarith) T fam (by positivity) hfirst,hW,
    absorb_rpow_constant (p:=p) (q:=8*b) (by linarith) C,
    absorb_rpow_constant (p:=p/2) (q:=4*b) (by linarith) C] with d h0 hW h8 h4 n hn
  cases n with
  | zero => exact Or.inl h0
  | succ n =>
    rcases hW.2 (n+1) (by omega) hn with he | he
    · exact Or.inl (he.trans h8)
    · exact Or.inr ⟨by omega,he.trans h4⟩

end EllipsoidFitting.Roadmap
