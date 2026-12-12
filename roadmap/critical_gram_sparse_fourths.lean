import roadmap.critical_first_fourth_incidence
import roadmap.critical_calibrated_sparse_escape
import roadmap.critical_gram_truncation_error

/-! # The signed exceptional-incidence contribution at each Gram frequency -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.CriticalGram
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical HorizontalTasks
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
open private secondCostBound from roadmap.critical_remainder_word_mass

/-- Frequency one uses the entire first collision. Higher frequencies use the
same complete-tail cost restriction as the Gaussian escape estimate. -/
noncomputable def gramSparseDeficits (ε : ℝ) (d m S : ℕ) (f : DerivationTree →₀ ℝ) (s : ℕ) : ℝ :=
  if s=1 then firstIncidenceRemainder d m f else budgetedSparseDeficits ε d m S f s

/-- On either Gaussian sample, the signed fourth trace through the entire
escape range differs from the remaining incidence sum by at most a constant
times the squared frequency divided by dimension. -/
theorem calibrated_gram_fourth_incidence {ε : ℝ} (he : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily he hu m b) :
    ∃H : ℝ, 0≤ H ∧ ∀ᶠ d : ℕ in atTop, let S := (witness he hu).size d
      let f := retainedWith ε b (witness he hu).size d
      ∀s∈Finset.Ico 1 (levels ε d),
        |(∫v : Fin (m d) → Fin d → ℝ, let A := gramApproximation f S (wordCostBudget ε d) s v
          ((A*A.transpose)^2).trace ∂gaussianSample d (m d))-gramSparseDeficits ε d (m d) S f s|≤ H*(s:ℝ)^2/d := by
  let F : ℝ := 2*(2*2^520)^104+5*(3*300000000)^4*2^6000
  obtain ⟨K,hK,tail⟩ := calibrated_budgeted_sparse_fourth he hu hs fam
  refine ⟨max F K,hK.trans (le_max_right ..),?_⟩
  filter_upwards [calibrated_word_volume_dimension he hu fam,calibrated_backtrack_inputs he hu hs fam,tail,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (((2:ℝ)^520)^48)]
    with d dim ⟨hd,_,hc,_,hv,hM⟩ ht big S f s loc
  have hj := Finset.mem_Ico.mp loc
  have dd : (0:ℝ)≤ d := Nat.cast_nonneg _
  by_cases eq : s=1
  · subst s
    obtain ⟨hn,hvol,hD,hR,hm,hm',cap⟩ := dim
    let γ := aspect d (m d)
    let N := 100000000000*levels ε d
    have hγ : 0≤γ := by dsimp [γ,aspect]; positivity
    have mass : VerticalTailVariance.orderedMass γ f≤1 := by
      simpa only [VerticalTailVariance.orderedMass,γ,f,retainedWith,retained_leadingVariance_eq _ _ _ _ hc] using hv
    have B : 0≤ wordCostBudget ε d 0 := by
      unfold wordCostBudget
      have hcut := witnessCutoff_pos
      dsimp only [secondCostBound]
      positivity
    have ncap : 2*S+1≤ N := by
      have h := cap 0 (Nat.zero_le _)
      exact_mod_cast (by linarith only [h,B] : 2*(S:ℝ)+1≤ N)
    have est := first_random_fourth_sub_incidence hd hn hm hm' hR hD hvol big hγ
      (by dsimp [γ,aspect]; apply le_of_eq; ring) f (retained_support_proper _ _ _ _ hc) mass
      (retained_support_cost _ _ _ _) ncap
    let M := ∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)
    have cost : M≤300000000 := by
      apply le_trans (b:=∑t : f.support,γ^t.val.cost*(f t.val)^2*(t.val.cost:ℝ)^2)
      · apply Finset.sum_le_sum
        intro t _
        have one : (1:ℝ)≤ t.val.cost := by exact_mod_cast t.val.cost_pos
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg hγ _) (sq_nonneg _))
        simpa only [sq] using le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) t.val.cost) one
      · rw [Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)]
        exact hM
    have hm0 : 0≤ M := Finset.sum_nonneg fun t _ => mul_nonneg
      (mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)) (Nat.cast_nonneg _)
    have fourth := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤3) hm0)
      (mul_le_mul_of_nonneg_left cost (by norm_num : (0:ℝ)≤3)) 4
    have enlarge := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left fourth (by norm_num : (0:ℝ)≤5))
      (by positivity : 0≤(2:ℝ)^6000/d)
    simp only [gramApproximation,gramSparseDeficits,ite_true,Nat.cast_one,one_pow,mul_one]
    apply est.trans
    apply (add_le_add (le_refl (2*((2*(2:ℝ)^520)^104*(d:ℝ)⁻¹))) enlarge).trans
    apply le_trans (b:=F/d) _ (div_le_div_of_nonneg_right (le_max_left _ _) dd)
    dsimp only [F]
    rw [div_eq_mul_inv,div_eq_mul_inv]
    apply le_of_eq
    ring
  · obtain ⟨n, rfl⟩ : ∃n,s=n+2 := ⟨s-2,by omega⟩
    have got := (ht (n+2) (Finset.mem_Ico.mpr ⟨by omega,hj.2⟩)).2
    have scale := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right F K) (sq_nonneg ((n+2:ℕ):ℝ))) dd
    have same (v : Fin (m d) → Fin d → ℝ) : selectedMode f S (wordCostBudget ε d) (n+2) v =
        budgetedCollision (d:=d) (m:=m d) ε S f (n+2) v := rfl
    simp only [gramApproximation,gramSparseDeficits,ite_eq_right eq,same]
    exact got.trans scale

end EllipsoidFitting.Roadmap.CriticalGram
