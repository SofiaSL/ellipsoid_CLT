import roadmap.critical_first_minimum_labels
import roadmap.critical_first_aspect_series

/-! # Five signed row-count moments at the first collision

A degree-four expansion about row density one quarter replaces every
finite-label factor at minimum deficit. On the seven-fourths schedules the
uniform remainder gains d^(-62/75) against the absolute critical mass. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin
open private bareMinimumInputs rowCount colCount criticalTerm class_bounds calibrated_class_scales
  minimum_product_comparison label_factor_deficit from roadmap.critical_first_minimum_labels

/-- The j-th signed binomial moment of the number of distinct rows. -/
noncomputable def firstMinimumRowMoment (ε : ℝ) (d T : ℕ) (f : DerivationTree →₀ ℝ) (j : ℕ) : ℝ :=
  ∑ X ∈ bareMinimumInputs ε d T f, ((rowCount X).choose j:ℝ)*criticalTerm f X

/-- Taylor polynomial at critical density, evaluated at relative displacement x. -/
noncomputable def firstMinimumTaylor (ε : ℝ) (d T : ℕ) (f : DerivationTree →₀ ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 5, x^j * firstMinimumRowMoment ε d T f j

private theorem firstMinimumTaylor_eq (ε : ℝ) (d T : ℕ) (f : DerivationTree →₀ ℝ) (x : ℝ) :
    firstMinimumTaylor ε d T f x = ∑ X ∈ bareMinimumInputs ε d T f,
      (∑ j ∈ Finset.range 5, ((rowCount X).choose j:ℝ)*x^j)*criticalTerm f X := by
  unfold firstMinimumTaylor firstMinimumRowMoment
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem quartic_label_error {a b d m : ℕ} {u A B : ℝ} (hd : 0 < d) (hm : d ≤ m)
    (hu : 0 ≤ u) (hA : 0 ≤ A) (hpow : u^a ≤ Real.exp 1)
    (hF' : 1-finiteLabelFactor d m b a ≤ B*(d:ℝ)^(-(62/75:ℝ)))
    (hx : (a:ℝ)*|u-1| ≤ A*(d:ℝ)^(-(1/6:ℝ))) (hsmall : A*(d:ℝ)^(-(1/6:ℝ)) ≤ 1/2) :
    |finiteLabelRatio d b*finiteLabelRatio m a*u^a -
      ∑ j ∈ Finset.range 5, (a.choose j:ℝ)*(u-1)^j| ≤
      (Real.exp 1*B+2*A^5)*(d:ℝ)^(-(62/75:ℝ)) := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have e5 : ((d:ℝ)^(-(1/6:ℝ)))^5 ≤ (d:ℝ)^(-(62/75:ℝ)) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg d)]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  let F := finiteLabelFactor d m b a
  have hF := (finiteLabelFactor_deficit_le hd (hd.trans_le hm) b a).1
  have hser := truncated_aspect_error a 5 (u-1) (hx.trans hsmall)
  rw [show 1+(u-1)=u by ring] at hser
  have htail : ((a:ℝ)*|u-1|)^5 ≤ A^5*(d:ℝ)^(-(62/75:ℝ)) := by
    apply (pow_le_pow_left₀ (by positivity) hx 5).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left e5 (pow_nonneg hA 5)
  let J := ∑ j ∈ Finset.range 5, (a.choose j:ℝ)*(u-1)^j
  change |F*u^a-J| ≤ _
  rw [show F*u^a-J = (u^a-J)-u^a*(1-F) by ring]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg hu _) hF)]
  have e := add_le_add (hser.trans (mul_le_mul_of_nonneg_left htail (by norm_num : (0:ℝ) ≤ 2)))
    (mul_le_mul hpow hF' hF (Real.exp_pos 1).le)
  exact e.trans_eq (by ring)

private theorem calibrated_first_taylor_factors {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hlo : 6/25 ≤ ε)
    (hs : ε ≤ 1/4) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ T : ℕ, ∀ X ∈ bareMinimumInputs ε d T f,
        let u := 4*((m d:ℝ)/(d:ℝ)^2)
        let a := rowCount X
        |finiteLabelRatio d (colCount X)*finiteLabelRatio (m d) a*u^a -
          ∑ j ∈ Finset.range 5, (a.choose j:ℝ)*(u-1)^j| ≤ C*(d:ℝ)^(-(62/75:ℝ)) := by
  obtain ⟨A,B,hA,hB,hsizes⟩ := calibrated_class_scales hε hu hs fam
  refine ⟨Real.exp 1*B+2*A^5,by positivity,?_⟩
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hsmall : ∀ᶠ d : ℕ in atTop, A*(d:ℝ)^(-(1/6:ℝ)) ≤ 1/2 := by
    simpa only [mul_zero,Function.comp_apply] using (ht.const_mul A).eventually_le_const (by norm_num : A*0 < 1/2)
  filter_upwards [calibrated_profile_inputs hε hu fam,calibrated_first_aspect_power hε hu fam,hsizes,hsmall]
    with d hc hpow hsz hsmall f₀ f hsub T
  let N := 16*(witness hε hu).size d
  let u : ℝ := 4*((m d:ℝ)/(d:ℝ)^2)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hc.1
  have hκ := Real.rpow_le_rpow_of_exponent_le hd1 (show 2*exponent ε-1 ≤ -(62/75:ℝ) by unfold exponent; linarith)
  intro X hX
  obtain ⟨ha,hb⟩ := class_bounds (fun t ht => hc.2.2.2.2.1 t (hsub ht)) X hX
  let a := rowCount X
  let b := colCount X
  have hF := (label_factor_deficit hc.1 hc.2.2.1 a b ha hb).trans
    (hsz.2.trans (mul_le_mul_of_nonneg_left hκ hB))
  have hx : (a:ℝ)*|u-1| ≤ A*(d:ℝ)^(-(1/6:ℝ)) :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ha : (a:ℝ) ≤ N) (abs_nonneg _)).trans hsz.1
  exact quartic_label_error (u:=u) hc.1 hc.2.2.1 (by positivity) hA (hpow a ha) hF hx hsmall

/-- The only sample-size dependence in the approximating sum is the point of
evaluation of a degree-four polynomial with signed bare-pattern coefficients. -/
theorem calibrated_first_minimum_taylor {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hlo : 6/25 ≤ ε)
    (hs : ε ≤ 1/4) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ T : ℕ,
        |(d:ℝ)^3*firstUnpaidMinimumPatterns ε d (m d) T f -
          firstMinimumTaylor ε d T f (4*((m d:ℝ)/(d:ℝ)^2)-1)| ≤
          C*(d:ℝ)^(-(62/75:ℝ))*firstCriticalMinimumMass ε d T f := by
  obtain ⟨C,hC,h⟩ := calibrated_first_taylor_factors hε hu hlo hs fam
  refine ⟨C,hC,?_⟩
  filter_upwards [h,calibrated_profile_inputs hε hu fam] with d h hc f₀ f hsub T
  rw [firstMinimumTaylor_eq]
  exact minimum_product_comparison hc.1 (hc.1.trans_le hc.2.2.1) ε T f
    (fun a => ∑ j ∈ Finset.range 5, (a.choose j:ℝ)*(4*((m d:ℝ)/(d:ℝ)^2)-1)^j) _ (h f hsub T)

end EllipsoidFitting.Roadmap.ProfileEscape
