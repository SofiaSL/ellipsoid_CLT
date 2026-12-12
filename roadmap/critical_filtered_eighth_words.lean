import roadmap.critical_first_eighth_words

/-! # Paid first-eighth words on filtered coefficient families

Removing any chosen tree shapes preserves both absolute counting estimates.
The resulting bound holds simultaneously for every such filter and every
long-tree cutoff at the first nonbacktracking collision.
-/

open Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical
  ShortCollision VerticalTailVariance Quantitative.polynomialWitness

private theorem orderedMass_filter_le (γ : ℝ) (hγ : 0 ≤ γ) (f : DerivationTree →₀ ℝ)
    (P : DerivationTree → Prop) [DecidablePred P] : orderedMass γ (f.filter P) ≤ orderedMass γ f := by
  unfold orderedMass
  rw [Finsupp.support_filter]
  calc
    _ = ∑ t ∈ f.support.filter P, γ^t.cost*(f t)^2 := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finsupp.filter_apply_pos _ _ (Finset.mem_filter.mp ht).2]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun t _ _ => mul_nonneg (pow_nonneg hγ _) (sq_nonneg _))

/-- Uniform removal of the paid first-eighth words for arbitrary deterministic
subsets of the calibrated coefficient support. -/
theorem calibrated_first_nonback_sub_unpaid_filter {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      ∀ (P : DerivationTree → Prop) [DecidablePred P], let g := f.filter P
      ∀ T : ℕ, |firstNonbackWickWords ε d (m d) T g - firstUnpaidEighthWords ε d (m d) T g| ≤
        4*(d:ℝ)^(-(3:ℝ)) + 2*(d:ℝ)^(-(9/4:ℝ)) := by
  have hdata : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧ (∀ᶠ d : ℕ in atTop, ∀ j, |c d j| ≤ 5) := by
    let P := witness hε hu
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨P.endpointPrimalAdmissible,P.eventually_primal_coefficients.mono fun _ h => h.2⟩
    · exact ⟨P.endpointDualAdmissible,P.eventually_dual_coefficients.mono fun _ h => h.2⟩
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hprice : 23*(1/2048:ℝ)+55*(1/512)+(1/16)*Real.log 2 < 3/16 := by linarith
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2048)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [controlled_diagrams_polynomial (q:=4) (by decide) (by norm_num) hprice (by norm_num),
    calibrated_profile_inputs hε hu fam,hdata.1.aspect_range,feedback_dimensions hdata.1,hdata.2,
    hlim.eventually_ge_atTop 3] with d hmom hd ha hdim hc h3 f P _ g T
  change (3:ℝ) ≤ (d:ℝ)^(1/2048:ℝ) at h3
  let γ := aspect d (m d)
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd.1
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd.1
  have sup (t : DerivationTree) (ht : t ∈ g.support) : t ∈ f.support ∧ P t :=
    Finset.mem_filter.mp ht
  have hM : orderedMass γ g ≤ 1 :=
    (orderedMass_filter_le γ (by unfold γ aspect; positivity) f P).trans hd.2.2.2.2.2.1
  apply first_nonback_sub_unpaid_le g
  · intro V hV
    have h := fixed_cost_paid_subset (by decide : 0 < 2*4*(0+2)) hd.1
      ((div_le_iff₀ (sq_pos_of_pos hd0)).mpr
        (by exact_mod_cast (show m d ≤ 1*d^2 by simpa using hdim.2.1))) g
      (fun t ht => by
        rw [show g t = f t from Finsupp.filter_apply_pos _ _ (sup t ht).2]
        exact retained_coefficient_abs_le _ _ _ _ hc t (sup t ht).1) 4 V hV
    simpa only [show 1-((4:ℕ):ℝ) = -(3:ℝ) by norm_num] using h
  · have h := hmom (m d) 0 ⌊(d:ℝ)^(1/512:ℝ)⌋₊ ⌊Real.log d/16⌋₊ γ g (by simpa only [Nat.cast_zero,zero_add] using h3)
      (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      ((Nat.floor_le (div_nonneg (Real.log_nonneg hd1) (by norm_num : (0:ℝ) ≤ 16))).trans_eq (by ring))
      (fun t ht => hd.2.2.2.1 t (sup t ht).1) (by unfold γ aspect; ring) ha.1 ha.2 hM (fun _ => false)
    simpa only [activationPairedDiagrams, show (1+(3/16-1)*((4:ℕ):ℝ)) = -(9/4:ℝ) by norm_num] using h

end EllipsoidFitting.Roadmap.ProfileEscape
