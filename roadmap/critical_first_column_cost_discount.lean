import roadmap.critical_first_root_circle_count
import roadmap.critical_first_row_sharing_window

/-! # Tree-cost discounts in the remaining column count

The row extension bound is constant. The six marked columns spend one
address per interior copy, while the retained second cost moment pays one
address on every tree. This leaves the four end trees and one factor in
each of the six interior copies to discount the row-sharing column count.
-/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical ActualMixedCollision HorizontalJoin ShortCollision
open private copy_eq_iff from roadmap.critical_first_copy_columns
open private costFactor calibrated_cost_rows from roadmap.critical_first_branch_moments
open private firstMinimum_sdiff from roadmap.critical_first_minimum_orbits
private abbrev Pos := Fin 16
private abbrev Trees := Pos → DerivationTree
private def midCopy (j : Fin 6) : Fin 8 := ⟨j.val+1,by omega⟩
private abbrev Local (ts : Trees) (e : Fin 8) :=
  Fin (Shapes ts (copyFirstTree e)).circles ⊕ Fin (Shapes ts (copySecondTree e)).circles
private def occurrence {ts : Trees} (e : Fin 8) (a : Local ts e) : CircleOccurrence (Shapes ts) := match a with
  | .inl c => ⟨copyFirstTree e,c⟩
  | .inr c => ⟨copySecondTree e,c⟩

private theorem local_address {ts : Trees} (e : Fin 8) (z : CircleOccurrence (Shapes ts)) (h : copyOf (q:=4) z.1 = e) :
    ∃ a : Local ts e, occurrence e a = z := by
  obtain ⟨i,c⟩ := z
  rcases (copy_eq_iff i e).mp h with rfl | rfl
  · exact ⟨.inl c,rfl⟩
  · exact ⟨.inr c,rfl⟩

/-- Exact number of choices of one column in each of the six interior copies. -/
def firstInteriorColumnChoices (ts : Trees) : ℕ :=
  ∏ j : Fin 6, ((2*(ts (copyFirstTree (midCopy j))).cost+1)+(2*(ts (copySecondTree (midCopy j))).cost+1))

/-- At the first minimum only the six interior column choices are needed
before counting extensions of an already prescribed column relation. -/
theorem first_patterns_le_interior_column_choices :
    ∃ K : ℕ, ∀ {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
      (P : FirstPatternSelector), (∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) →
      let ts := fun i => (w i).val
      (P ts).card ≤ K*firstInteriorColumnChoices ts*firstSelectedCircleCompletions P ts := by
  obtain ⟨K,ext⟩ := first_minimum_patterns_constant_row_extensions
  refine ⟨K,?_⟩
  intro f w P hP ts
  let L := (j : Fin 6) → Local ts (midCopy j)
  let A (l : L) (j) := occurrence (midCopy j) (l j)
  let F (l : L) := (P ts).filter (fun p => realizesBranchAddresses ts p (A l))
  have cardL : Fintype.card L = firstInteriorColumnChoices ts := by
    simp only [L,Local,Fintype.card_pi,Fintype.card_sum,Fintype.card_fin,Shapes,Cactus.encode_circles,firstInteriorColumnChoices]
  have sub : P ts ⊆ Finset.univ.biUnion F := by
    intro p h
    obtain ⟨a,h₁,h₂,h₃⟩ := first_minimum_branch_addresses w p (hP ts h)
    have rep (j : Fin 6) := local_address (midCopy j) (a j) (Fin.ext (h₁ j))
    let l : L := fun j => (rep j).choose
    have heq : A l = a := funext fun j => (rep j).choose_spec
    exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,Finset.mem_filter.mpr ⟨h,heq ▸ ⟨h₁,h₂,h₃⟩⟩⟩
  have one (l : L) : (F l).card ≤ K*firstSelectedCircleCompletions P ts := by
    apply (ext w (F l) (fun p h => hP ts (Finset.mem_filter.mp h).1)).trans
    apply Nat.mul_le_mul_left
    exact Finset.le_sup (f:=fun a => (((P ts).filter fun p => realizesBranchAddresses ts p a).image TraceOverlapPattern.circle).card)
      (Finset.mem_univ (A l))
  apply (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans _)
  calc ∑ l : L, (F l).card ≤ ∑ _l : L, K*firstSelectedCircleCompletions P ts := Finset.sum_le_sum fun l _ => one l
       _ = _ := by simp [cardL,Nat.mul_left_comm,Nat.mul_assoc]

/-- The half-word column count, weighted by the ratio of the six actual
branch address counts to the sixteen per-tree cost factors. -/
noncomputable def firstCostDiscountedColumns {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ)
    (P : FirstPatternSelector) (x y : FirstHalfWord f) : ℝ :=
  (firstInteriorColumnChoices (firstJoinedTrees x y):ℝ)*firstSelectedCircleKernel ε d T P x y /
    (costFactor x*costFactor y)

/-- Cost-discounted column sums give the original d^(3-p) tests on either
calibrated sample for every subfamily of the minimum. -/
theorem calibrated_first_discounted_column_kernel : CalibratedFirstKernel (fun {_} => firstCostDiscountedColumns) := by
  intro ε hε hu m c fam
  obtain ⟨K,hK⟩ := first_patterns_le_interior_column_choices
  let G := fun {f : DerivationTree →₀ ℝ} (ε : ℝ) (d T : ℕ) (P : FirstPatternSelector) (x y : FirstHalfWord f) =>
    (K:ℝ)*firstCostDiscountedColumns ε d T P x y
  have costpos {f : DerivationTree →₀ ℝ} (x : FirstHalfWord f) : 0 < costFactor x :=
    Finset.prod_pos fun _ _ => by positivity
  have nonneg {f : DerivationTree →₀ ℝ} (d T : ℕ) (P : FirstPatternSelector) (x y : FirstHalfWord f) : 0 ≤ G ε d T P x y := by
    dsimp only [G,firstCostDiscountedColumns]
    have sc : 0 ≤ firstSelectedCircleKernel ε d T P x y := by dsimp only [firstSelectedCircleKernel]; split <;> positivity
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) sc) (mul_pos (costpos x) (costpos y)).le)
  have entry {f : DerivationTree →₀ ℝ} (d T : ℕ) (P : FirstPatternSelector) (hP : ∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts)
      (x y : FirstHalfWord f) : firstMinimumKernel ε d T P x y ≤ costFactor x*costFactor y*G ε d T P x y := by
    let ts := firstJoinedTrees x y
    have hcard : ((P ts).card:ℝ) ≤ (K:ℝ)*firstInteriorColumnChoices ts*firstSelectedCircleCompletions P ts :=
      by exact_mod_cast hK (Fin.append x y) P hP
    dsimp only [G,firstCostDiscountedColumns]
    rw [mul_left_comm,mul_div_cancel₀ _ (mul_pos (costpos x) (costpos y)).ne']
    dsimp only [firstMinimumKernel,firstSelectedCircleKernel]
    split_ifs
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity)).trans_eq (by ring)
    · simp
  obtain ⟨B,hB,hb⟩ := calibrated_cost_rows hε hu fam G nonneg entry
  refine ⟨B*K,mul_nonneg hB (Nat.cast_nonneg _),?_⟩
  filter_upwards [hb] with d hd f₀ keep _ f T P hP p C hC row col
  apply (hd keep T P hP p (K*C) (mul_nonneg (Nat.cast_nonneg _) hC) _ _).trans_eq
  · ring
  · intro x
    dsimp only [G]
    rw [←Finset.mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left (row x) (Nat.cast_nonneg _)
  · intro y
    dsimp only [G]
    rw [←Finset.mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left (col y) (Nat.cast_nonneg _)


private def price (t : DerivationTree) := 2*t.cost+2
private def both (ts : Trees) (e : Fin 8) := price (ts (copyFirstTree e))*price (ts (copySecondTree e))

/-- Address factors left after marking one column in each interior copy:
both factors at either end and the smaller one at each interior copy. -/
def firstUnusedColumnFactor (ts : Trees) :=
  both ts 0*both ts 7*∏ j : Fin 6, min (price (ts (copyFirstTree (midCopy j)))) (price (ts (copySecondTree (midCopy j))))

private theorem pairs_product (ts : Trees) : (∏ k, price (ts k)) =
    both ts 0*both ts 7*∏ j : Fin 6, both ts (midCopy j) := by
  rw [←Equiv.prod_comp (show Fin 8 × Fin 2 ≃ Pos from finProdFinEquiv) (fun i : Pos => price (ts i)),Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two]
  change (∏ e : Fin 8, both ts e) = _
  rw [Fin.prod_univ_succ,Fin.prod_univ_castSucc (fun i : Fin 7 => both ts i.succ)]
  change both ts 0*((∏ j : Fin 6, both ts (midCopy j))*both ts 7) = _
  ring

/-- The exact address ratio discounts the column count by all ten unused
factors, up to the 64 choices of trees bearing the six marks. -/
theorem first_interior_choices_times_unused (ts : Trees) :
    firstInteriorColumnChoices ts * firstUnusedColumnFactor ts ≤ 64*∏ i, price (ts i) := by
  let a := fun j : Fin 6 => ts (copyFirstTree (midCopy j))
  let b := fun j : Fin 6 => ts (copySecondTree (midCopy j))
  let n := fun j : Fin 6 => (2*(a j).cost+1)+(2*(b j).cost+1)
  let s := fun j : Fin 6 => min (price (a j)) (price (b j))
  have one (j : Fin 6) : n j * s j ≤ 2*both ts (midCopy j) := by
    have h₁ : (2*(a j).cost+1)*s j ≤ price (a j)*price (b j) :=
      Nat.mul_le_mul (by dsimp [price]; omega) (min_le_right _ _)
    have h₂ : (2*(b j).cost+1)*s j ≤ price (b j)*price (a j) :=
      Nat.mul_le_mul (by dsimp [price]; omega) (min_le_left _ _)
    rw [Nat.mul_comm (price (b j))] at h₂
    change ((2*(a j).cost+1)+(2*(b j).cost+1))*s j ≤ 2*(price (a j)*price (b j))
    rw [Nat.add_mul]
    omega
  have mid := Finset.prod_le_prod (s:=Finset.univ) (fun j _ => one j)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib] at mid
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at mid
  rw [pairs_product]
  change (∏ j, n j)*(both ts 0*both ts 7*∏ j, s j) ≤ _
  calc _ = both ts 0*both ts 7*((∏ j, n j)*∏ j,s j) := by ring
       _ ≤ both ts 0*both ts 7*(64*∏ j : Fin 6,both ts (midCopy j)) := Nat.mul_le_mul_left _ mid
       _ = _ := by ring

/-- The remaining row-sharing count can use the exact cost discount. -/
theorem calibrated_first_minimum_of_discounted_sharing {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (keep : DerivationTree → Prop) [DecidablePred keep], let f := f₀.filter keep
      ∀ (T : ℕ) (P : FirstPatternSelector), (∀ ts, P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts) →
      ∀ (C : ℝ), 0 ≤ C →
        (∀ x : FirstHalfWord f, ∑ y, firstCostDiscountedColumns ε d T (firstRowSharingMinimum P) x y ≤ C*(d:ℝ)^(99/100:ℝ)) →
        (∀ y : FirstHalfWord f, ∑ x, firstCostDiscountedColumns ε d T (firstRowSharingMinimum P) x y ≤ C*(d:ℝ)^(99/100:ℝ)) →
        |firstSelectedMinimum ε d (m d) T f P| ≤ (1+B*C)*(d:ℝ)^(-(201/100:ℝ)) :=
  calibrated_first_minimum_of_row_sharing_kernel (fun {_} => firstCostDiscountedColumns)
    calibrated_first_discounted_column_kernel hε hu fam

end EllipsoidFitting.Roadmap.ProfileEscape
