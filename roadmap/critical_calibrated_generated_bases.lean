import roadmap.critical_sparse_generated_sum
import roadmap.critical_gram_sparse_fourths

/-! # Generated patterns at every calibrated Gram frequency -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.CriticalGram
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof CorePhysical
  ActualMixedCollision ActualOrientedIntervals HorizontalPins HorizontalTasks ShortTrees
  Quantitative.polynomialWitness
open private secondCostBound from roadmap.critical_remainder_word_mass

/-- At frequency one both factors are unrestricted. At every later
frequency the total cost of the complete tail is tested. -/
def gramWordSelection {n : ℕ} (ε : ℝ) (d S : ℕ) (f : DerivationTree →₀ ℝ)
    (w : Fin (n+2) → f.support) : Prop :=
  n=0 ∨ (∑j : Fin (n+1),((w j.succ).val.cost:ℝ))≤ wordCostBudget ε d (n+2)+S

private theorem sparse_succ {n : ℕ} (ε : ℝ) (d m S : ℕ) (f : DerivationTree →₀ ℝ) :
    gramSparseDeficits ε d m S f (n+1)=sparseDeficitSum d m f (gramWordSelection (n:=n) ε d S f) := by
  cases n with
  | zero => simp [gramSparseDeficits,gramWordSelection,sparseDeficitSum,firstIncidenceRemainder]
  | succ n => simp [gramSparseDeficits,gramWordSelection,budgetedSparseDeficits,sparseDeficitSum]

private theorem power_price {N d : ℕ} (cap : (N:ℝ)^6≤ d) (hd : 0< d) :
    65536*(N:ℝ)^2/d ≤ 65536*(d:ℝ)^(-(2/3:ℝ)) := by
  have pos : (0:ℝ)< d := by exact_mod_cast hd
  have b : (N:ℝ)^2≤(d:ℝ)^(1/3:ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) cap (by norm_num : (0:ℝ)≤1/3)
    have eq : ((N:ℝ)^6)^(1/3:ℝ)=(N:ℝ)^2 := by
      rw [←Real.rpow_natCast (N:ℝ) 6,←Real.rpow_mul (Nat.cast_nonneg N)]
      norm_num
    rwa [eq] at h
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤65536)) pos.le).trans_eq
  rw [mul_div_assoc,←Real.rpow_sub_one pos.ne']
  norm_num

/-- At every retained frequency on either sample, the difference between
the original sparse sum and its signed generated terms costs at most
65536 d^(-2/3) times the actual absolute base mass at deficits two to four. -/
theorem calibrated_sparse_generated_bases {ε : ℝ} (he : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily he hu m b) :
    ∀ᶠ d : ℕ in atTop,let S := (witness he hu).size d
      let f := retainedWith ε b (witness he hu).size d
      ∀n : ℕ,n+1< levels ε d → let P := gramWordSelection (n:=n) ε d S f
        |gramSparseDeficits ε d (m d) S f (n+1)-generatedSparseDeficitSum d (m d) f P| ≤
          observedFourthBaseMass d (m d) f P*(65536*(d:ℝ)^(-(2/3:ℝ))) := by
  filter_upwards [calibrated_word_volume_dimension he hu fam,eventually_ge_atTop (1:ℕ)] with d dim hd S f n hn P
  let N := 100000000000*levels ε d
  obtain ⟨hone,hcap,_,_,hm,_,hvol⟩ := dim
  have hN : 8≤ N := by dsimp [N]; omega
  have ratio := hvol (n+2) (by omega)
  have B : 0≤ wordCostBudget ε d (n+2) := by
    unfold wordCostBudget
    have hc := witnessCutoff_pos
    dsimp only [secondCostBound]
    positivity
  have volume (w : Fin (4*(n+2)) → f.support) (hw : ∀i,P (unflattenOriented (alternatingFlip 2) w i))
      (u : ProfileGroup) : 2*nativeGroupCost (alternatingFlip 2) w u+1≤ N := by
    rcases u with ⟨i,t⟩
    have root (j) : ((unflattenOriented (alternatingFlip 2) w i j).val.cost:ℝ)≤ S :=
      by exact_mod_cast retained_support_cost _ _ _ _ _ (unflattenOriented (alternatingFlip 2) w i j).property
    cases t
    · have tail : (∑j : Fin (n+1),((unflattenOriented (alternatingFlip 2) w i j.succ).val.cost:ℝ))≤
          wordCostBudget ε d (n+2)+S := by
        rcases hw i with h | h
        · subst n
          have one := Finset.sum_le_sum (s:=Finset.univ) (fun (j : Fin (0+1)) _ => root j.succ)
          rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin] at one
          exact one.trans (by simpa using (le_add_of_nonneg_left B : (S:ℝ)≤_))
        · exact h
      simp only [nativeGroupCost,Bool.false_eq_true,ite_false]
      exact_mod_cast (by push_cast; linarith only [tail,ratio] :
        2*((∑j : Fin (n+1),(unflattenOriented (alternatingFlip 2) w i j.succ).val.cost:ℕ):ℝ)+1≤ N)
    · simp only [nativeGroupCost,ite_true]
      exact_mod_cast (by linarith only [root 0,B,ratio] :
        2*((unflattenOriented (alternatingFlip 2) w i 0).val.cost:ℝ)+1≤ N)
  rw [sparse_succ]
  have mass : 0≤ observedFourthBaseMass d (m d) f P := by
    apply Finset.sum_nonneg
    intro w _
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => actualWickLabelFactor_nonneg ..)
    · exact le_rfl
  exact (sparseDeficitSum_sub_generated f P volume hN (by exact_mod_cast hcap) hm).trans
    (mul_le_mul_of_nonneg_left (power_price (N:=N) hcap hd) mass)

end EllipsoidFitting.Roadmap.CriticalGram
