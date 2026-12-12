import roadmap.critical_first_excess_coarsening_mass

/-! # Additional column addresses from the product of sixteen tree costs

For each word, the product of all its tree costs pays for between one and
sixteen additional original addresses in the matched column sector. The
allowance is nineteen for every word and reaches thirty-four when all
sixteen tree costs agree. The estimate holds across all positive deficits. -/

open Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical ActualMixedCollision
  ShortCollision HorizontalJoin
open private tier_price from roadmap.critical_first_excess_column_tiers
open private calibrated_merge_ratio scale from roadmap.critical_first_excess_coarsening_mass
open private scheduled_cost from roadmap.critical_first_circle_window

private abbrev Trees := Fin 16 → DerivationTree
private abbrev costProduct (ts : Trees) := ∏ i, (ts i).cost
private abbrev addresses (ts : Trees) := 1+∑ i, (ts i).cost
private noncomputable abbrev old (ts : Trees) := firstMatchingBudget ts+firstStemMatchingBudget ts
private noncomputable abbrev power : ℝ := 201/100
private noncomputable abbrev slack := sevenFourthsMomentSlack power
private abbrev candidates (ts : Trees) := (Finset.range 17).filter (fun u => (addresses ts)^u ≤ 17^u*costProduct ts)

/-- Largest number of extra address choices backed by the product of all sixteen costs. -/
def firstCostedAddressBonus (ts : Trees) : ℕ := (candidates ts).sup id

private theorem one_feasible (ts : Trees) : 1 ∈ candidates ts := by
  have h (i : Fin 16) : (ts i).cost ≤ costProduct ts :=
    Finset.single_le_prod (f:=fun j => (ts j).cost) (fun j _ => (ts j).cost_pos) (Finset.mem_univ i)
  have sum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 16))) => h i)
  have pos : 0 < costProduct ts := Finset.prod_pos fun i _ => (ts i).cost_pos
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  exact Finset.mem_filter.mpr ⟨by decide,by simp only [addresses,pow_one]; omega⟩

theorem first_costed_address_bonus_bounds (ts : Trees) :
    1 ≤ firstCostedAddressBonus ts ∧ firstCostedAddressBonus ts ≤ 16 ∧
      (addresses ts)^(firstCostedAddressBonus ts) ≤ 17^(firstCostedAddressBonus ts)*costProduct ts := by
  obtain ⟨x,hx,he⟩ := Finset.sup_mem_of_nonempty (f:=id) (show (candidates ts).Nonempty from ⟨1,one_feasible ts⟩)
  have mem : firstCostedAddressBonus ts ∈ candidates ts := by change (candidates ts).sup id ∈ _; rw [← he]; exact hx
  exact ⟨Finset.le_sup (f:=id) (one_feasible ts),Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp mem).1),
    (Finset.mem_filter.mp mem).2⟩

theorem first_costed_address_bonus_equal_costs (ts : Trees) (k : ℕ) (same : ∀ i, (ts i).cost=k) :
    firstCostedAddressBonus ts=16 := by
  have pos : 0< k := same 0 ▸ (ts 0).cost_pos
  have size : addresses ts ≤ 17*k := by simp [addresses,same]; omega
  have prod : costProduct ts=k^16 := by simp [costProduct,same]
  apply Nat.le_antisymm (first_costed_address_bonus_bounds ts).2.1
  apply Finset.le_sup (f:=id) (b:=16)
  exact Finset.mem_filter.mpr ⟨by decide, by simpa only [mul_pow,prod] using Nat.pow_le_pow_left size 16⟩

/-- Positive-excess patterns lying in the explicitly enlarged column-matching sector. -/
noncomputable def firstCostedColumnSector {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ) : FirstExcessSelector f :=
  fun w => let ts := fun i => (w i).val
    (firstUnpaidExcessPatterns ε d T w).filter fun p => FirstPairedColumnSector (18+firstCostedAddressBonus ts) p.circle

private theorem fixed_bonus_cost (u : ℕ) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0 < slack) (hu : slack < 1/2) (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith slack c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ (T : ℕ) (w : Fin 16 → f.support),
      let ts := fun i => (w i).val
      firstCostedAddressBonus ts=u →
      (∑ a ∈ firstCostedColumnSector slack d T w, firstExcessMatchingWeight d ts a) ≤
        (d:ℝ)^(4-power)*(costProduct ts*old ts:ℕ) := by
  obtain ⟨K,price⟩ := tier_price 0 (18+u)
  obtain ⟨B,hB,hsize⟩ := scheduled_cost 23 hε hu fam
  have margin : 23*exponent slack < 4-power := by norm_num [slack,power,sevenFourthsMomentSlack,exponent,min_def]
  have absorb := absorb_rpow_constant (p:=-(23*exponent slack)) (q:=-(4-power)) (by linarith only [margin]) (K*(17:ℝ)^u*B)
  simp only [neg_neg] at absorb
  have ratio := calibrated_merge_ratio 9 4096 hε hu fam (by norm_num [slack,power,sevenFourthsMomentSlack,exponent,min_def])
  filter_upwards [hsize,ratio,absorb] with d size ratio absorb f₀ f sub T w ts hu'
  let X : ℝ := 1+∑ i, ((ts i).cost:ℝ)
  let V := firstCostedColumnSector slack d T w
  have hts (i : Fin 16) : ts i ∈ f₀.support := sub (w i).property
  have hx0 : 0 ≤ X := by dsimp only [X]; positivity
  have hx : X ≤ (scale ts:ℝ) := by
    dsimp [X,scale]
    push_cast
    linarith only [show (0:ℝ) ≤ ∑ i, ((ts i).cost:ℝ) from Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)]
  have hratio : 2^80/d*X^9 ≤ (1/2:ℝ) := by
    calc _ ≤ 2^80/d*(scale ts:ℝ)^9 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx 9) (by positivity)
         _ = 2^68/d*(4096*(scale ts:ℝ)^9) := by ring
         _ ≤ _ := ratio ts hts
  have bound := price d w V hratio (fun a h => ⟨(first_unpaid_excess_middle (Finset.mem_filter.mp h).1).1,
    Nat.zero_le _,hu' ▸ (Finset.mem_filter.mp h).2⟩)
  have bonus := (first_costed_address_bonus_bounds ts).2.2
  rw [hu'] at bonus
  have hbu : X^u ≤ (17:ℝ)^u*(costProduct ts:ℝ) := by
    have hcast := Nat.cast_le (α:=ℝ).mpr bonus
    push_cast [addresses] at hcast
    simpa only [X,costProduct,Nat.cast_prod] using hcast
  have hs := size ts hts
  change X^23 ≤ B*(d:ℝ)^(23*exponent slack) at hs
  change (∑ a ∈ V, firstExcessMatchingWeight d ts a) ≤ _
  calc _ ≤ K*X^(23+u)*(old ts:ℝ) := by simpa only [pow_zero,mul_one,show 5+0+(18+u)=23+u by omega] using bound
       _ = (K*X^23*X^u)*(old ts:ℝ) := by rw [pow_add]; ring
       _ ≤ (K*(B*(d:ℝ)^(23*exponent slack))*((17:ℝ)^u*(costProduct ts:ℝ)))*(old ts:ℝ) :=
         mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)) hbu
           (pow_nonneg hx0 _) (by positivity)) (Nat.cast_nonneg _)
       _ = (K*(17:ℝ)^u*B*(d:ℝ)^(23*exponent slack))*(costProduct ts*old ts:ℕ) := by push_cast; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right absorb (Nat.cast_nonneg _)

/-- The enlarged column sector fits in the cost-weighted allowance on
both calibrated samples, simultaneously for every word and cutoff. -/
theorem calibrated_first_costed_column_sector {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (hε : 0 < slack) (hu : slack < 1/2) (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith slack c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ (T : ℕ) (w : Fin 16 → f.support),
      let ts := fun i => (w i).val
      (∑ a ∈ firstCostedColumnSector slack d T w, firstExcessMatchingWeight d ts a) ≤
        (d:ℝ)^(4-power)*(costProduct ts*old ts:ℕ) := by
  have all := (eventually_all_finset (Finset.range 17)).mpr (fun u _ => fixed_bonus_cost u hε hu fam)
  filter_upwards [all] with d h f₀ f sub T w ts
  exact h _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (first_costed_address_bonus_bounds ts).2.1)) f sub T w rfl

end EllipsoidFitting.Roadmap.ProfileEscape
