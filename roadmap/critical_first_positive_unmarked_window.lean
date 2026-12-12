import roadmap.critical_first_unmarked_ideal_mass

/-! # The seven-fourths window from positive unmarked quotients

Generators admitting a Wick quotient of deficit zero have bounded total
matching cost. The coefficient-weighted first-location count and the finite
address encoding can therefore be restricted to the remaining generators. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical ActualMixedCollision
  HorizontalJoin ShortCollision
open private symmetricWeight from roadmap.critical_first_minimum_matchings
open private costMoment_filter_le from roadmap.critical_first_branch_moments

private abbrev Pos := Fin 16
private noncomputable abbrev power : ℝ := 201/100
private noncomputable abbrev slack := sevenFourthsMomentSlack power

/-- The unmarked word measure restricted to generators with positive
unmarked deficit for every Wick witness. -/
noncomputable def firstPositiveUnmarkedExcessTotal (ε : ℝ) (d m T : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ w : Pos → f.support, symmetricWeight (aspect d m) w *
    (∏ i, ((w i).val.cost:ℝ))*firstPositiveUnmarkedExcessWeight ε d T w

/-- Removing the deficit-zero quotients costs an additive constant in the
coefficient-weighted unmarked count on either calibrated family. -/
theorem calibrated_first_unmarked_total_le_positive {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hu : ε < 1/2) (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ T : ℕ, firstUnmarkedExcessTotal ε d (m d) T f ≤ firstPositiveUnmarkedExcessTotal ε d (m d) T f + B := by
  let A : ℝ := 2*((2^16:ℕ):ℝ)
  let M := (Nat.factorial 16:ℝ)*(1+(8:ℝ)^8)*(300000000:ℝ)^8
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A*M,mul_nonneg hA (by dsimp [M]; positivity),?_⟩
  filter_upwards [calibrated_profile_inputs hε hu fam,eventually_ge_atTop (2^69:ℕ)] with d hd large f₀ keep _ f T
  let γ := aspect d (m d)
  have hz : 0 < (d:ℝ) := by exact_mod_cast hd.1
  have ratio : (2:ℝ)^68/d ≤ 1/2 := by
    apply (div_le_iff₀ hz).mpr
    have h : (2:ℝ)^69 ≤ d := by exact_mod_cast large
    linarith only [h,pow_succ (2:ℝ) 68]
  have hγ : 0 ≤ γ := by dsimp [γ,aspect]; positivity
  have proper (t) (ht : t ∈ f.support) := hd.2.2.2.1 t (Finset.mem_filter.mp ht).1
  have cost := (costMoment_filter_le hγ f₀ keep).trans hd.2.2.2.2.2.2
  have c0 : 0 ≤ FiniteForcing.costMoment γ f := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)) (sq_nonneg _)
  have total : (∑ w : Pos → f.support, symmetricWeight γ w * firstCostedExcessMatchingBudget (fun i => (w i).val)) ≤ M :=
    (first_costed_excess_matching_mass γ hγ proper).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c0 cost 8) (by positivity))
  apply le_trans _ (add_le_add (le_refl (firstPositiveUnmarkedExcessTotal ε d (m d) T f)) (mul_le_mul_of_nonneg_left total hA))
  unfold firstUnmarkedExcessTotal firstPositiveUnmarkedExcessTotal
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  let ts := fun i => (w i).val
  let G := ∏ i, ((ts i).cost:ℝ)
  let W := symmetricWeight γ w
  have hW : 0 ≤ W := by unfold W symmetricWeight; positivity
  have hG : 0 ≤ G := Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  have cap : (firstMatchingBudget ts:ℝ) ≤ (firstMatchingBudget ts+firstStemMatchingBudget ts:ℕ) := by
    exact_mod_cast Nat.le_add_right (firstMatchingBudget ts) (firstStemMatchingBudget ts)
  have h := (first_unmarked_weight_le_positive ε d T w ratio).trans
    (add_le_add (le_refl (firstPositiveUnmarkedExcessWeight ε d T w)) (mul_le_mul_of_nonneg_left cap hA))
  change W*G*firstUnmarkedExcessWeight ε d T w ≤ W*G*firstPositiveUnmarkedExcessWeight ε d T w+A*(W*firstCostedExcessMatchingBudget ts)
  apply (mul_le_mul_of_nonneg_left h (mul_nonneg hW hG)).trans_eq
  simp only [firstCostedExcessMatchingBudget,Nat.cast_mul,Nat.cast_prod]
  dsimp only [G]; ring

/-- Finite matching count after excluding every generator with a zero-deficit
unmarked Wick quotient. -/
def FirstPositiveUnmarkedAddressCount (K D : ℕ) : Prop :=
  ∀ {f : DerivationTree →₀ ℝ} (d T : ℕ) (w : Pos → f.support),
    (∀ i, Cactus.Proper (w i).val) → ∀ j : ℕ, let ts := fun i => (w i).val
    let X := 64*(1+∑ i, (ts i).cost)
    let F := (firstGeneratedExcessResidual slack d T w).filter fun b => (dimensionDeficit ts b).toNat-5=j
    firstUnmarkedCoverCount (F.filter fun p => ¬ FirstAdmitsIdealWick p) ≤
        (K*X^23*(firstMatchingBudget ts+firstStemMatchingBudget ts))*(D*X^11)^j

/-- At each stratum the full matching budget absorbs the removed ideal
patterns with a uniform constant and zero additional word addresses. -/
theorem first_unmarked_address_count_of_positive {K D : ℕ} (count : FirstPositiveUnmarkedAddressCount K D) :
    FirstUnmarkedAddressCount (K+2^16) (D+1) := by
  intro f d T w proper j ts X
  let F := (firstGeneratedExcessResidual slack d T w).filter fun b => (dimensionDeficit ts b).toNat-5=j
  let cap := firstMatchingBudget ts+firstStemMatchingBudget ts
  have live : F ⊆ firstLivePatterns ts := by
    intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
  have remove := first_unmarked_cover_count_le_positive ts F live
  have enc := count d T w proper j
  let a := X^23
  let b := ((D+1)*X^11)^j
  have Xpos : 0 < X := by dsimp [X]; positivity
  have a1 : 1 ≤ a := Nat.pow_pos Xpos
  have b1 : 1 ≤ b := Nat.pow_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos Xpos))
  have enlarge : (D*X^11)^j ≤ b := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_succ D)) j
  have extra : 2^16*firstMatchingBudget ts ≤ (2^16*a*cap)*b := by
    calc _ ≤ 2^16*cap := Nat.mul_le_mul_left _ (Nat.le_add_right ..)
         _ = (2^16*1*cap)*1 := by simp
         _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a1)) b1
  apply remove.trans
  apply (Nat.add_le_add (enc.trans (Nat.mul_le_mul_left _ enlarge)) extra).trans_eq
  change K*a*cap*b + 2^16*a*cap*b = (K+2^16)*a*cap*b
  ring

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion ProfileEscape
open private sevenFourthsMomentSlack_bounds from roadmap.critical_first_capped_window
private noncomputable abbrev power : ℝ := 201/100

/-- Count unmarked quotients of the positive residual with the original
tree coefficients and control all later activation locations. -/
def PositiveUnmarkedExcessAndLaterEstimates (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c S d
    let g := f.filter (HorizontalTasks.cappedTree ε d)
    let T := firstMomentTreeCutoff d
    firstPositiveUnmarkedExcessTotal ε d (m d) T g ≤ C*(d:ℝ)^(4-power) ∧
      LaterActivationWordsAt power C ε d (m d) f

/-- The aggregate unmarked count with every deficit-zero Wick refinement
removed suffices on the fitting and refutation samples. -/
theorem seven_fourths_of_positive_unmarked_total
    (horiz : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) PositiveUnmarkedExcessAndLaterEstimates)
    (base : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.TransverseBaseTask)
    (unit : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.UnitPrefixPower) :
    CriticalWindow (1/4) := by
  apply seven_fourths_of_unmarked_excess_total _ base unit
  intro m c fam
  let τ := sevenFourthsMomentSlack power
  obtain ⟨hlo,hhi,_⟩ := sevenFourthsMomentSlack_bounds (by norm_num : 2 < power)
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hu : τ < 1/2 := by dsimp [τ]; linarith
  obtain ⟨C,hC,hh⟩ := horiz fam
  obtain ⟨B,hB,hb⟩ := calibrated_first_unmarked_total_le_positive hτ hu fam
  let M := C+B
  have hCM : C ≤ M := le_add_of_nonneg_right hB
  refine ⟨M,hC.trans hCM,?_⟩
  filter_upwards [hh,hb,eventually_ge_atTop (1:ℕ)] with d hh hb hd
  obtain ⟨pos,later⟩ := hh
  have h1 : (1:ℝ) ≤ (d:ℝ)^(4-power) := Real.one_le_rpow (by exact_mod_cast hd) (by norm_num [power])
  have slackB := le_mul_of_one_le_right hB h1
  constructor
  · apply (hb (HorizontalTasks.cappedTree τ d) (firstMomentTreeCutoff d)).trans
    exact (add_le_add pos slackB).trans_eq (add_mul ..).symm
  · intro n hn hD
    exact (later n hn hD).imp
      (fun h => h.trans (mul_le_mul_of_nonneg_right hCM (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
      (fun h => h.trans (mul_le_mul_of_nonneg_right hCM (Real.rpow_nonneg (Nat.cast_nonneg _) _)))

/-- The static encoding test needs twenty-three initial addresses and
eleven more per unit of original excess on the positive unmarked residual. -/
theorem seven_fourths_of_positive_unmarked_address_counts
    (counts : ∃ K D : ℕ, FirstPositiveUnmarkedAddressCount K D)
    (later : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) (fun ε m c S =>
      ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ d : ℕ in atTop, LaterActivationWordsAt power L ε d (m d) (retainedWith ε c S d)))
    (base : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.TransverseBaseTask)
    (unit : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.UnitPrefixPower) :
    CriticalWindow (1/4) := by
  obtain ⟨K,D,h⟩ := counts
  exact seven_fourths_of_unmarked_address_counts ⟨_,_,first_unmarked_address_count_of_positive h⟩ later base unit

end EllipsoidFitting.Roadmap
