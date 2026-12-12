import graph.geometric_proper_trace

/-! # Fixed-deficit coefficient sums with unrestricted tree costs

At a fixed positive deficit the metadata polynomial can be absorbed by
part of the aspect discount. Summing all words then leaves one geometric
coefficient sum per tree position. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative CorePhysical

private theorem absorb_fixed_deficit_metadata (z : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℕ,
      (7/8 : ℝ)^R*(2*(fixedWordCoreBase R : ℝ))^z ≤ B*(15/16 : ℝ)^R := by
  let H (n : ℕ) := (n:ℝ)^(300*z)*(14/15:ℝ)^n
  let C := ((4:ℝ)*500^300)^z
  have hH : Summable H := summable_pow_mul_geometric_of_norm_lt_one (300*z) (by norm_num : ‖(14/15:ℝ)‖ < 1)
  have hpos (n : ℕ) : 0 ≤ H n := by dsimp [H]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C*((15/14:ℝ)*∑' n, H n),mul_nonneg hC (mul_nonneg (by norm_num) (tsum_nonneg hpos)),?_⟩
  intro R
  have shift : ((R:ℝ)+1)^(300*z)*(14/15:ℝ)^R ≤ (15/14:ℝ)*∑' n, H n := calc
    _ = (15/14:ℝ)*H (R+1) := by dsimp [H]; push_cast; rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hH.le_tsum (R+1) (fun n _ => hpos n)) (by norm_num)
  have base : 2*(fixedWordCoreBase R : ℝ) = (4*500^300)*((R:ℝ)+1)^300 := by
    simp only [fixedWordCoreBase,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,mul_pow]
    generalize (500:ℝ)^300 = a
    generalize ((R:ℝ)+1)^300 = b
    ring
  calc
    _ = C*(15/16:ℝ)^R * (((R:ℝ)+1)^(300*z)*(14/15:ℝ)^R) := by
      rw [base,mul_pow,←pow_mul,show (7/8:ℝ)=(15/16)*(14/15) by norm_num,mul_pow]
      dsimp only [C]
      generalize (500:ℝ)^300 = a
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left shift (mul_nonneg hC (by positivity))).trans_eq (mul_right_comm _ _ _)

/-- At fixed positive deficit the constant is uniform in the tree costs,
word length, dimension and coefficient support. -/
theorem actualDeficitCoefficientSum_geometric (z : ℕ) (hz : 0 < z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {d m k : ℕ}, 0 < d → 0 < k → ∀ f : DerivationTree →₀ ℝ,
      (∀ t ∈ f.support, Cactus.Proper t) → ∀ {γ : ℝ},
      (m:ℝ)/(d:ℝ)^2 = γ/2 → 0 ≤ γ → γ ≤ 3/4 →
      actualDeficitCoefficientSum f d m k z ≤ B*(d:ℝ)^(1-(z:ℝ))*
        (4*∑ t : f.support, |f t.val| *(15/16:ℝ)^t.val.cost)^k := by
  obtain ⟨B,hB,absorb⟩ := absorb_fixed_deficit_metadata z
  refine ⟨B,hB,?_⟩
  intro d m k hd hk f proper γ hcal hγ hupper
  let wt (t : f.support) := |f t.val| *(15/16:ℝ)^t.val.cost
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have dim : (d:ℝ)^(1-(z:ℝ)) = d/(d:ℝ)^z := by
    rw [Real.rpow_sub hd',Real.rpow_one,Real.rpow_natCast]
  unfold actualDeficitCoefficientSum
  calc
    _ ≤ ∑ word : Fin k → f.support, (B*(d:ℝ)^(1-(z:ℝ))*4^k)*(∏ i, wt (word i)) := by
      apply Finset.sum_le_sum
      intro word _
      let ts := fun i => (word i).val
      let R := ∑ i, (ts i).cost
      have hmass := fixedWord_actual_deficit_mass_le_geometric ts hd hk hz (fun i => proper _ (word i).property)
        (R:=R) le_rfl hcal hγ hupper
      have bound : (∑ p : GreedyNonzeroDeficitPattern ts d (z:ℤ), overlapWeight d m p.val) ≤
          (B*(d:ℝ)^(1-(z:ℝ))*4^k) * (15/16:ℝ)^R := calc
        _ ≤ _ := hmass
        _ = ((d:ℝ)*4^k/(d:ℝ)^z) * ((7/8:ℝ)^R*(2*(fixedWordCoreBase R : ℝ))^z) := by
          rw [div_pow]
          dsimp only [R]
          ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (absorb R) (by positivity)).trans_eq (by rw [dim]; ring)
      apply (mul_le_mul_of_nonneg_left bound (Finset.prod_nonneg fun i _ => abs_nonneg (f (word i).val))).trans_eq
      simp only [wt,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,R,ts]
      ring
    _ = _ := by
      rw [←Finset.mul_sum,←Fintype.sum_pow,mul_pow,mul_assoc]

end EllipsoidFitting.Graph.OriginalEstimatesProof
