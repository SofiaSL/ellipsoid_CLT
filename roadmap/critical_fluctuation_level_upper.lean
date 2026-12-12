import roadmap.critical_window_tasks
import graph.polynomial.horizontal.direct_replacement
import roadmap.critical_horizontal_polynomial_levels
import roadmap.critical_fluctuation_level_roots
import graph.polynomial.horizon

/-!
# Critical fluctuation level upper

This module collects the following parts, each in its own section:

- `critical_horizontal_tree_cap`: Removing tall trees and long stems at the critical degree
- `critical_horizontal_calibrated_levels`: Short-cost collisions on the calibrated critical samples
- `critical_fluctuation_level_gap`: Short-tree mass below one at the critical witness degree
- `critical_fluctuation_level_upper`: An inverse-cube upper bound for branching roots
-/

/-! ## `critical_horizontal_tree_cap` -/

section

/-! # Removing tall trees and long stems at the critical degree

The subcritical offspring law and geometric stem weights give an exponentially
small excluded mass. At the calibrated degree, this pays for replacing the
whole collision recurrence simultaneously at all locations below dimension.
The truncated recurrence keeps the original signed coefficients and arities. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.HorizontalTasks
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin ShortTrees
  OriginalEstimatesProof VerticalTailVariance
open private cap_decay from graph.polynomial.horizontal.direct
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

/-- Both the height and each individual stem are bounded by the logarithmic cap. -/
def cappedTree (ε : ℝ) (d : ℕ) : DerivationTree → Prop :=
  BoundedTree.InShortFamily (12 * degree ε d + 2) (logarithmicTreeCap d) (logarithmicTreeCap d)

private theorem excluded_mass_le {d K S : ℕ} (hd : 0 < d) (hT : logarithmicTreeCap d ≤ K)
    (b : ℕ → ℝ) {γ : ℝ} (hg : 0 ≤ γ) (hu : γ ≤ 3/4)
    (hA : 0 < ∑ j : Fin (12*K+2+1), b j.val^2)
    (hcrit : γ * (∑ j : Fin (12*K+2+1), b j.val^2) ≤ 1-γ)
    (hmean : (OffspringLaw.ofSquaredCoefficients (fun j : Fin (12*K+2+1) => b j.val) hA).mean ≤ 8/9) :
    excludedMass γ (retained b K (12*K+2) S)
      (BoundedTree.InShortFamily (12*K+2) (logarithmicTreeCap d) (logarithmicTreeCap d)) ≤ 10/(d:ℝ)^80 := by
  let T := logarithmicTreeCap d
  have h := retained_outside_short_mass b (S:=S) hT T hA hg (by linarith) hcrit hmean (by norm_num)
  have hpow : γ^(T+1) ≤ (8/9:ℝ)^T := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg hg _) (by linarith)).trans
      (pow_le_pow_left₀ hg (by linarith) T)
  apply h.trans
  have hdecay := cap_decay d hd
  change (8/9:ℝ)^T ≤ 1/(d:ℝ)^80 at hdecay
  rw [show (1-(8/9:ℝ))=1/9 by norm_num,div_div_eq_mul_div,div_one]
  change (8/9:ℝ)^T + γ^(T+1)*9 ≤ 10/(d:ℝ)^80
  rw [div_eq_mul_inv (10:ℝ),one_div] at *
  linarith only [hpow,hdecay]

/-- Excluded squared coefficient mass for either of the actual critical witnesses. -/
theorem calibrated_excluded_mass {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, excludedMass (aspect d (m d))
      (retainedWith ε c (witness hε hu).size d) (cappedTree ε d) ≤ 10/(d:ℝ)^80 := by
  let P := witness hε hu
  filter_upwards [P.eventually_primal_mass, P.eventually_dual_mass, P.eventually_scalar_parameters,
    (degree_tendsto hu).eventually positiveLocalizedOffspringLaw_moment_bounds,
    eventually_cap_near_optimal hu (κ:=720) (by norm_num),eventually_gt_atTop (0:ℕ)]
    with d hm hp hpar hlaw hcap hd
  let K := degree ε d
  have hT : logarithmicTreeCap d ≤ K := hcap.2.2
  rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply excluded_mass_le hd hT _ hpar.1 (by linarith only [hpar.2.1]) hm.1 hm.2
    change (OffspringLaw.ofSquaredCoefficients (fun j : Fin (12*K+2+1) =>
      primalActivationCoefficients K j.val) _).mean ≤ 8/9
    rw [primalActivationCoefficients_law]
    exact hlaw.1
  · let γ := P.aspectPlus d
    have ha : dualRatio γ * (∑ j, positiveLocalizedOffspringCoefficients K j ^ 2) ≤ 1 := by
      rw [positiveLocalizedOffspringCoefficients_mass]
      exact hpar.2.2.2.2.2.1
    have hc0 : positiveLocalizedOffspringCoefficients K 0 ≠ 0 := by
      have hh : 1/2 ≤ positiveLocalizedOffspringCoefficients K 0 := hpar.2.2.2.2.2.2.1
      linarith
    apply excluded_mass_le hd hT _ (by linarith only [hpar.2.2.1.1]) hpar.2.2.1.2 hp.1 hp.2
    change (OffspringLaw.ofSquaredCoefficients (fun j : Fin (12*K+2+1) =>
      dualActivationCoefficients K (dualRatio γ) j.val) _).mean ≤ 8/9
    rw [dualActivationCoefficients_law K _ hpar.2.2.2.1 ha hc0]
    exact (dualOffspringLaw_mean_le _ _ hpar.2.2.2.1 ha hc0
      (positiveLocalizedOffspringCoefficients_mass_pos K)).trans hlaw.1

private theorem replacement_budgets {x : ℝ} (hx : 1 ≤ x) :
    (1/x^26)*x^10 + (x^10+1/x^26)*(1/x^26) + 1/x^26 + 1/x^26 ≤ 5/x^16 ∧
    x*(2*x*x/(x^10)^2 + 2*x*x*(10/x^80)/(1/x^26)^2) ≤ 22/x^17 := by
  have hp := zero_lt_one.trans_le hx
  have hpow (a b : ℕ) (hab : a ≤ b) : 1/x^b ≤ 1/x^a :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hx hab)
  constructor
  · calc _ = 2*(1/x^16) + 1/x^52 + 2*(1/x^26) := by field_simp; ring
         _ ≤ 5/x^16 := by
              have a := hpow 16 52 (by decide)
              have b := hpow 16 26 (by decide)
              simp only [div_eq_mul_inv,one_mul] at a b ⊢
              linarith
  · calc _ = 2*(1/x^17) + 20*(1/x^25) := by field_simp; ring
         _ ≤ 22/x^17 := by
              have a := hpow 17 25 (by decide)
              simp only [div_eq_mul_inv,one_mul] at a ⊢
              linarith

/-- With one exceptional event for all locations below dimension, restricting
the original collision to capped trees costs at most five over d^16. -/
theorem calibrated_tree_replacement {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 d, 5/(d:ℝ)^16 <
        ‖semicircleCollision f s v - shortCollision f (cappedTree ε d) s v‖} ≤
          ENNReal.ofReal (22/(d:ℝ)^17) := by
  filter_upwards [calibrated_excluded_mass hε hu fam, calibrated_backtrack_inputs hε hu hs fam]
    with d hbad ⟨hd,_,hc,_,hv,_⟩
  let f := retainedWith ε c (witness hε hu).size d
  let γ := aspect d (m d)
  have hm : orderedMass γ f ≤ 1 := by
    simpa only [orderedMass,γ,f,retainedWith,retained_leadingVariance_eq _ _ _ _ hc] using hv
  have hcal : (m d:ℝ)/(d:ℝ)^2 = γ/2 := by dsimp [γ,aspect]; ring
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  obtain ⟨hr,hp⟩ := replacement_budgets hd1
  have h := replacement_failure (J:=d) hd (by dsimp [γ,aspect]; positivity) hcal.le f
    (retained_support_proper _ _ _ _ hc) hm (cappedTree ε d) hbad
    (B:=(d:ℝ)^10) (r:=1/(d:ℝ)^26) (by positivity) (by positivity)
  apply le_trans _ (h.trans (ENNReal.ofReal_le_ofReal hp))
  apply measure_mono
  rintro v ⟨s,hs',hfail⟩
  exact ⟨s,hs',hr.trans_lt hfail⟩

/-- It suffices to bound the recurrence on capped trees at half the original
radius and half the failure budget, at the original polynomial degree. -/
def CappedLowLevelTail (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Icc 1 (2*(12*degree ε d+2)),
    gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/16 <
      ‖shortCollision (retainedWith ε c S d) (cappedTree ε d) s v‖} ≤
        ENNReal.ofReal (1/(2*(d:ℝ)^2))

/-- The entire low-level witness range lies strictly below the dimension. -/
theorem low_horizon_lt_dimension {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) :
    ∀ᶠ d : ℕ in atTop, 2*(12*degree ε d+2)< d := by
  filter_upwards [(levels_fourth_div_tendsto_zero hε hu).eventually_le_const zero_lt_one,
    eventually_gt_atTop (0:ℕ)] with d hJ hd
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hD := polynomialEscapeLength_ge (degree ε) d
  have hJ4 : (levels ε d:ℝ)^4 ≤ d := by
    simpa only [one_mul] using (div_le_iff₀ hd0).mp hJ
  have hJ4' : (levels ε d)^4 ≤ d := by exact_mod_cast hJ4
  have hJl : 2 ≤ levels ε d := by change 2 ≤ polynomialEscapeLength (degree ε) d; omega
  have h2J : 2*levels ε d < (levels ε d)^4 := by
    have hJ3 := Nat.pow_le_pow_left hJl 3
    rw [pow_succ]
    nlinarith only [hJ3,hJl,mul_le_mul_of_nonneg_right hJ3 (Nat.zero_le (levels ε d))]
  change 12*degree ε d+2 ≤ levels ε d at hD
  omega

theorem lowLevelTail_of_tree_cap {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (short : CappedLowLevelTail ε m c (witness hε hu).size) :
    LowLevelTail ε m c (witness hε hu).size := by
  filter_upwards [short,calibrated_tree_replacement hε hu hs fam,low_horizon_lt_dimension hε hu,eventually_ge_atTop (80:ℕ)]
    with d hshort hreplace hJ hd s hs'
  let f := retainedWith ε c (witness hε hu).size d
  let cap := shortCollision (d:=d) (m:=m d) f (cappedTree ε d)
  let r := (d:ℝ)^(-(1/2:ℝ)+ε/8)/16
  let bad := {v : Fin (m d) → Fin d → ℝ | ∃ j ∈ Finset.Ico 1 d,
    5/(d:ℝ)^16 < ‖semicircleCollision f j v - cap j v‖}
  have hd80 : (80:ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by linarith
  have hd0 := zero_lt_one.trans_le hd1
  have hsl := Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hs').1,
    ((Finset.mem_Icc.mp hs').2).trans_lt hJ⟩
  have hrad : 5/(d:ℝ)^16 ≤ r := by
    have h15 : 80 ≤ (d:ℝ)^15 := hd80.trans (le_self_pow₀ hd1 (by decide : 15≠0))
    have h₁ : 5/(d:ℝ)^16 ≤ (d:ℝ)⁻¹/16 := by
      rw [←one_div,div_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [show 16=15+1 by decide,pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_right h15 hd0.le]
    apply h₁.trans
    dsimp only [r]
    rw [←Real.rpow_neg_one]
    gcongr
    linarith
  have hprob : 22/(d:ℝ)^17 ≤ 1/(2*(d:ℝ)^2) := by
    have h15 : 44 ≤ (d:ℝ)^15 := (by linarith : (44:ℝ) ≤ d).trans (le_self_pow₀ hd1 (by decide : 15≠0))
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [show 17=15+2 by decide,pow_add]
    linarith only [mul_le_mul_of_nonneg_right h15 (sq_nonneg (d:ℝ))]
  have hsub : {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/8 < ‖semicircleCollision f s v‖} ⊆
      bad ∪ {v | r < ‖cap s v‖} := by
    intro v (hv : (d:ℝ)^(-(1/2:ℝ)+ε/8)/8 < ‖semicircleCollision f s v‖)
    by_contra h
    have hdiff : ‖semicircleCollision f s v-cap s v‖ ≤ 5/(d:ℝ)^16 :=
      le_of_not_gt (fun h' => h (Or.inl ⟨s,hsl,h'⟩))
    have hcap : ‖cap s v‖ ≤ r := le_of_not_gt (fun hc => h (Or.inr hc))
    have hn := (norm_sub_le (semicircleCollision f s v-cap s v) (-cap s v)).trans
      (add_le_add (hdiff.trans hrad) (by simpa using hcap : ‖-cap s v‖ ≤ r))
    rw [sub_neg_eq_add,sub_add_cancel] at hn
    refine (not_lt_of_ge (hn.trans_eq ?_)) hv
    dsimp [r]; ring
  apply (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  apply (add_le_add hreplace (hshort s hs')).trans
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [hprob,show 1/(2*(d:ℝ)^2)+1/(2*(d:ℝ)^2)=1/(d:ℝ)^2 by ring]

end EllipsoidFitting.Roadmap.HorizontalTasks

end

/-! ## `critical_horizontal_calibrated_levels` -/

section

/-! # Short-cost collisions on the calibrated critical samples

The same retained coefficients and the same Gaussian sample are used at every
location. A union bound over the locations gives one exceptional event. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof
  CorePhysical HorizontalJoin VerticalTailVariance
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

/-- Individual cost cutoff used at polynomially growing locations. -/
noncomputable def markedTreeCutoff (η : ℝ) (d : ℕ) : ℕ := ⌊(η/100)*Real.log d⌋₊

/-- On either witness the same event controls both random sectors at every
location s=n+1 with n+3 ≤ d^(η/100), at any requested polynomial failure rate. -/
theorem calibrated_polynomial_levels {ε η : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    (hη : 0<η) (hηu : η≤1/4) (A : ℕ)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      gaussianSample d (m d) {v | ∃ n : ℕ, (n:ℝ)+3 ≤ (d:ℝ)^(η/100) ∧
        (d:ℝ)^(-(1/2:ℝ)+η)/16 < ‖randomCollisionPart (shortInput (markedTreeCutoff η d) f) (n+1) v‖} ≤
          ENNReal.ofReal ((d:ℝ)^(-(A:ℝ))) := by
  let P := witness hε hu
  have ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact P.endpointPrimalAdmissible
    · exact P.endpointDualAdmissible
  filter_upwards [marked_tail_small_polynomial_levels hη hηu (A+1),
    calibrated_backtrack_inputs hε hu hs fam,ha.aspect_range] with d h ⟨hd,_,hc,_,hv,_⟩ hγ
  let γ := aspect d (m d)
  let f := retainedWith ε c P.size d
  let T := markedTreeCutoff η d
  let g := shortInput T f
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hT : (T:ℝ)≤(η/100)*Real.log d := Nat.floor_le (mul_nonneg (by positivity) (Real.log_nonneg hd1))
  have proper (t) (ht : t∈g.support) := retained_support_proper _ _ _ _ hc t (Finset.mem_filter.mp ht).1
  have hcost (t) (ht : t∈g.support) : t.cost≤ T := (Finset.mem_filter.mp ht).2
  have mass : orderedMass γ g ≤ 1 := by
    apply le_trans _ (show orderedMass γ f ≤ 1 by
      simpa only [orderedMass,γ,f,retainedWith,retained_leadingVariance_eq _ _ _ _ hc] using hv)
    unfold orderedMass
    calc _ = ∑ t ∈ g.support, γ^t.cost*(f t)^2 := by
               apply Finset.sum_congr rfl
               intro t ht
               simp only [g,shortInput,Finsupp.filter_apply,hcost t ht,ite_true]
         _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun t _ _ =>
           mul_nonneg (pow_nonneg (by dsimp [γ,aspect]; positivity) _) (sq_nonneg _))
  let I := (Finset.range d).filter (fun n : ℕ => (n:ℝ)+3 ≤ (d:ℝ)^(η/100))
  let E := fun n => {v : Fin (m d) → Fin d → ℝ | (d:ℝ)^(-(1/2:ℝ)+η)/16 < ‖randomCollisionPart g (n+1) v‖}
  have hall (n) (hn : n∈I) := h (m d) n T γ g (Finset.mem_filter.mp hn).2 hT proper hcost
    (by dsimp [γ,aspect]; ring) hγ.1 hγ.2 mass
  apply (measure_mono (t:=⋃ n∈I,E n) ?_).trans ((measure_biUnion_finset_le _ _).trans ?_)
  · rintro v ⟨n,hn,he⟩
    have hpow := Real.rpow_le_rpow_of_exponent_le hd1 (show η/100≤1 by linarith)
    rw [Real.rpow_one] at hpow
    have hnd : (n:ℝ)< d := by linarith
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by exact_mod_cast hnd),hn⟩,he⟩⟩
  · apply (Finset.sum_le_sum hall).trans
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    have hcard : (I.card:ℝ) ≤ d := by
      apply Nat.cast_le.mpr
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range d)
    apply (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hd0.le _)).trans_eq
    rw [show -(A:ℝ)=1+(-((A+1:ℕ):ℝ)) by push_cast; ring,Real.rpow_add hd0,Real.rpow_one]

/-- The level factor in the present marked count already costs more than
one dimension at the witness degree, even with zero tree-cost budget. -/
theorem marked_base_exceeds_dimension_at_degree {ε : ℝ} (hs : ε≤1/4) (d q T : ℕ) (hd : 2≤ d) :
    (d:ℝ) < markedBase q (degree ε d) T := by
  have h1 : (1:ℝ) < d := by exact_mod_cast hd
  have hd0 := zero_le_one.trans_lt h1
  have hk : (d:ℝ)^exponent ε ≤ (degree ε d:ℝ) := Nat.le_ceil _
  have he : 1 < exponent ε*(23:ℕ) := by unfold exponent; norm_num; linarith
  have hlt : (d:ℝ) < (degree ε d:ℝ)^23 := by
    calc (d:ℝ) = (d:ℝ)^(1:ℝ) := Real.rpow_one _ |>.symm
         _ < (d:ℝ)^(exponent ε*(23:ℕ)) := Real.rpow_lt_rpow_of_exponent_lt h1 he
         _ ≤ _ := by rw [Real.rpow_mul_natCast hd0.le]; exact pow_le_pow_left₀ (Real.rpow_nonneg hd0.le _) hk _
  have hconst : 1 ≤ referenceMarkedMassConstant*((q:ℝ)+1)^16*(3*(T:ℝ)+2)^55 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le referenceMarkedMassConstant_one_le
      (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) q]))) (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) T]))
  refine hlt.trans_le ?_
  calc _ ≤ ((degree ε d:ℝ)+3)^23 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 23
       _ ≤ _ := (le_mul_of_one_le_left (by positivity) hconst).trans
         (le_mul_of_one_le_right (by positivity [zero_le_one.trans hconst]) (one_le_pow₀ (by norm_num : (1:ℝ)≤2)))

end EllipsoidFitting.Roadmap.ShortCollision

namespace EllipsoidFitting.Roadmap.HorizontalTasks
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin ShortTrees OriginalEstimatesProof
  ShortCollision

/-- The capped recurrence after subtracting the controlled random sector
where the polynomial-location estimate applies. The finite backtrack is
included in the recurrence at every location. -/
noncomputable def remainingLowCollision {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  shortCollision f (cappedTree ε d) s v -
    if (s:ℝ)+2 ≤ (d:ℝ)^((ε/16)/100)
    then randomCollisionPart (shortInput (markedTreeCutoff (ε/16) d) f) s v else 0

/-- A tail estimate for one explicit signed remainder implies the low-level
task on the same calibrated sample, with the original degree and tree family. -/
theorem lowLevelTail_of_remaining {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (rem : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Icc 1 (2*(12*degree ε d+2)),
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/32 <
        ‖remainingLowCollision ε (retainedWith ε c (witness hε hu).size d) s v‖} ≤
          ENNReal.ofReal (1/(4*(d:ℝ)^2))) :
    LowLevelTail ε m c (witness hε hu).size := by
  have hη : 0 < ε/16 := by positivity
  have hg := (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply lowLevelTail_of_tree_cap hε hu hs fam
  filter_upwards [rem,calibrated_polynomial_levels hε hu hs hη (by linarith) 3 fam,
    hg.eventually_ge_atTop 2,eventually_ge_atTop (4:ℕ)] with d hr hshort hg hd s hs'
  let f := retainedWith ε c (witness hε hu).size d
  let g := shortInput (markedTreeCutoff (ε/16) d) f
  let u := (d:ℝ)^(-(1/2:ℝ)+ε/8)/32
  let r := (d:ℝ)^(-(1/2:ℝ)+ε/16)/16
  let B := {v : Fin (m d) → Fin d → ℝ | ∃ n : ℕ, (n:ℝ)+3 ≤ (d:ℝ)^((ε/16)/100) ∧
    r < ‖randomCollisionPart g (n+1) v‖}
  have hd4 : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have hrad : r ≤ u := by
    dsimp only [r,u]
    rw [show -(1/2:ℝ)+ε/8 = (-(1/2:ℝ)+ε/16)+ε/16 by ring,Real.rpow_add hd0 (-(1/2:ℝ)+ε/16) (ε/16)]
    change 2 ≤ (d:ℝ)^(ε/16) at hg
    linarith only [mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg hd0.le (-(1/2:ℝ)+ε/16))]
  have hsub : {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/16 < ‖shortCollision f (cappedTree ε d) s v‖}
      ⊆ B ∪ {v | u < ‖remainingLowCollision ε f s v‖} := by
    intro v (hv : (d:ℝ)^(-(1/2:ℝ)+ε/8)/16 < ‖shortCollision f (cappedTree ε d) s v‖)
    by_contra hn
    have herr : ‖remainingLowCollision ε f s v‖ ≤ u := le_of_not_gt (fun h => hn (Or.inr h))
    have hfit : ‖shortCollision f (cappedTree ε d) s v‖ ≤ u+u := by
      unfold remainingLowCollision at herr
      split_ifs at herr with ht
      · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := (Finset.mem_Icc.mp hs').1; omega : s≠0)
        have ht' : (n:ℝ)+3 ≤ (d:ℝ)^((ε/16)/100) := by push_cast at ht; linarith only [ht]
        have hsmall : ‖randomCollisionPart g (n+1) v‖ ≤ r :=
          le_of_not_gt (fun h => hn (Or.inl ⟨n,ht',h⟩))
        exact (by simpa only [sub_add_cancel] using
          (norm_add_le (shortCollision f (cappedTree ε d) (n+1) v - randomCollisionPart g (n+1) v)
            (randomCollisionPart g (n+1) v)).trans (add_le_add herr (hsmall.trans hrad)))
      · rw [sub_zero] at herr
        exact herr.trans (le_add_of_nonneg_right (by dsimp [u]; positivity))
    refine (not_lt_of_ge (hfit.trans_eq ?_)) hv
    dsimp [u]; ring
  apply (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hshort (hr s hs')).trans ?_))
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [Nat.cast_ofNat,Real.rpow_neg hd0.le,Real.rpow_ofNat,←one_div]
  have hdim : 4*(d:ℝ)^2 ≤ (d:ℝ)^3 := by rw [pow_succ]; linarith only [mul_le_mul_of_nonneg_left hd4 (sq_nonneg (d:ℝ))]
  have hp := one_div_le_one_div_of_le (by positivity : 0<4*(d:ℝ)^2) hdim
  linarith only [hp,show 1/(4*(d:ℝ)^2)+1/(4*(d:ℝ)^2)=1/(2*(d:ℝ)^2) by ring]

end EllipsoidFitting.Roadmap.HorizontalTasks

end

/-! ## `critical_fluctuation_level_gap` -/

section

/-! # Short-tree mass below one at the critical witness degree

A tree of cost at most `T` has at most `T` children at the root. For the
localized activation at degree `K`, the even modes between `2T+2` and
`4T+2` contribute order `(T+1)⁻³` in squared coefficient mass whenever
`10000(T+1) ≤ K`. Both signed calibrated witnesses inherit this estimate. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph ProperRecursion VerticalTailVariance
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

/-- Ordered mass of the short input expressed on the original support. -/
theorem orderedMass_shortInput (γ : ℝ) (f : DerivationTree →₀ ℝ) (T : ℕ) :
    orderedMass γ (shortInput T f) =
      ∑ t ∈ f.support.filter (fun a => a.cost ≤ T), γ^t.cost*(f t)^2 := by
  unfold orderedMass
  apply Finset.sum_congr rfl
  intro t ht
  have hc : t.cost ≤ T := (Finset.mem_filter.mp ht).2
  simp only [shortInput, Finsupp.filter_apply, hc, ite_true]

/-- Removing high-arity roots from the two actual signed expansions costs an
inverse cube in arity even at cutoffs proportional to degree. -/
theorem calibrated_low_arity_mass_gap_linear {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, 10000*(T+1) ≤ degree ε d →
      let f := retainedWith ε c (witness hε hu).size d
      (∑ t ∈ f.support.filter (fun t => rootArity t ≤ T), (aspect d (m d))^t.cost*(f t)^2) ≤
        1 - 1/(18432*((T:ℝ)+1)^3) := by
  let P := witness hε hu
  filter_upwards [P.eventually_scalar_parameters, P.eventually_primal_mass, P.eventually_dual_mass,
    P.eventually_dual_mass_eq, (positiveLocalizedActivation_mass_tendsto.comp (degree_tendsto hu)).eventually_le_const
      (by norm_num : (1:ℝ)<2)] with d hp hpri hdual heq ha T hscale
  let K := degree ε d
  let r := (T:ℝ)+1
  let D := 12*K+2
  let b := c d
  let γ := aspect d (m d)
  let A := ∑ j : Fin (D+1), b j.val ^ 2
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hdegree : 4*T+2 ≤ D := by
    change 10000*(T+1) ≤ K at hscale
    dsimp only [D]
    omega
  have hparams : 0 ≤ γ ∧ 0 < A ∧ A ≤ 2 ∧ γ*A ≤ 1-γ ∧
      (∀ j, 2 ≤ j → (activationCoefficients K j)^2 ≤ 9*(b j)^2) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨hp.1,hpri.1,?_,hpri.2,?_⟩
      · change (∑ j : Fin (P.arity d+1), P.primalCoefficients d j.val ^ 2) ≤ 2
        rw [P.primal_mass_eq]
        exact ha
      · intro j _
        change _ ≤ 9*(-activationCoefficients K j)^2
        nlinarith only [sq_nonneg (activationCoefficients K j)]
    · obtain ⟨_,_,hγ,hρ,hρ1,_⟩ := hp
      refine ⟨by change 0 ≤ P.aspectPlus d; linarith only [hγ.1],hdual.1,?_,hdual.2,?_⟩
      · change (∑ j : Fin (P.arity d+1), P.dualCoefficients d j.val ^ 2) ≤ 2
        rw [heq]
        linarith only [hρ1]
      · intro j hj
        have hρ3 : 1/3 ≤ dualRatio (P.aspectPlus d) := by
          unfold dualRatio
          apply (le_div_iff₀ (by linarith only [hγ.1])).mpr
          linarith only [hγ.2]
        change _ ≤ 9*(P.dualCoefficients d j)^2
        rw [P.dualCoefficients_positive_arity d j hj, mul_pow]
        change _ ≤ 9*(dualRatio (P.aspectPlus d)^2*(activationCoefficients K j)^2)
        have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/3) hρ3 2
        nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (activationCoefficients K j))]
  obtain ⟨hγ,hA,hA2,hcrit,hcoeff⟩ := hparams
  let B := ∑ j ∈ Finset.univ.filter (fun j : Fin (D+1) => T < j.val), b j.val ^ 2
  have hB : 1/(9216*r^3) ≤ B :=
    high_arity_sum_linear b hdegree hscale hcoeff
  have hratio : 1/(18432*r^3) ≤ B/A := by
    apply (le_div_iff₀ hA).mpr
    apply (mul_le_mul_of_nonneg_left hA2 (by positivity)).trans
    convert hB using 1
    field_simp
    ring
  have hshort := retained_root_mass_le (L:=K) (S:=P.size d) (T:=T) b hA hγ hcrit
  change (∑ t ∈ (retained b K D (P.size d)).support.filter (fun t => rootArity t ≤ T),
    γ^t.cost*(retained b K D (P.size d) t)^2) + B/A ≤ 1 at hshort
  exact le_sub_iff_add_le.mpr ((add_le_add_right hratio _).trans hshort)

/-- Both calibrated samples have an inverse-cube deficit in the short-tree
mass, uniformly for cutoffs up to a fixed fraction of the activation degree. -/
theorem calibrated_short_mass_gap_linear {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, 10000*(T+1) ≤ degree ε d →
      orderedMass (aspect d (m d)) (shortInput T (retainedWith ε c (witness hε hu).size d)) ≤
        1 - 1/(18432*((T:ℝ)+1)^3) := by
  filter_upwards [calibrated_low_arity_mass_gap_linear hε hu fam] with d h T hT
  rw [orderedMass_shortInput]
  apply le_trans _ (h T hT)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro t ht
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hm,(rootArity_le_cost t).trans hc⟩
  · intro t _ _
    exact mul_nonneg (pow_nonneg (by unfold aspect; positivity) _) (sq_nonneg _)

/-- The degree-four condition also implies the deficit bound, with a uniform
dimension threshold for every cutoff. -/
theorem calibrated_short_mass_gap_uniform {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, ((T:ℝ)+1)^4 ≤ degree ε d →
      orderedMass (aspect d (m d)) (shortInput T (retainedWith ε c (witness hε hu).size d)) ≤
        1 - 1/(18432*((T:ℝ)+1)^3) := by
  filter_upwards [calibrated_short_mass_gap_linear hε hu fam, (degree_tendsto hu).eventually_ge_atTop (10^9)]
    with d h hk T hs
  apply h T
  by_cases ht : T < 10000
  · omega
  have hs' : (T+1)^4 ≤ degree ε d := by exact_mod_cast hs
  apply le_trans _ hs'
  rw [pow_succ]
  apply Nat.mul_le_mul_right
  exact (by omega : 10000 ≤ T+1).trans (Nat.le_self_pow (by decide) _)

/-- Trees whose root has more than `T` children carry inverse-cube mass in
the full retained expansions of both witnesses. -/
theorem calibrated_high_arity_mass_linear {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, 10000*(T+1) ≤ degree ε d →
      let f := retainedWith ε c (witness hε hu).size d
      1/(40000*((T:ℝ)+1)^3) ≤ ∑ t ∈ f.support.filter (fun t => T < rootArity t),
        (aspect d (m d))^t.cost*(f t)^2 := by
  have hdeg := (pow_div_dimension hu 3 (t:=1) (by unfold exponent; push_cast; linarith)).trans_tendsto
    (quadraticDegree.slack_tendsto (degree_tendsto hu))
  filter_upwards [calibrated_low_arity_mass_gap_linear hε hu fam, calibrated_backtrack_inputs hε hu hs fam,
    hdeg.eventually_le_const (by norm_num : (0:ℝ)<1/40000)] with d hg ⟨hd,_,hc,hv,_,_⟩ hdK T hT
  let f := retainedWith ε c (witness hε hu).size d
  let γ := aspect d (m d)
  let r := (T:ℝ)+1
  have hr : 0 < r := by dsimp [r]; positivity
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  simp only [Real.rpow_one] at hdK
  have hsmall : 1/(d:ℝ) ≤ 1/(40000*r^3) := by
    have hrK : r ≤ degree ε d := by
      dsimp only [r]
      exact_mod_cast (show T+1 ≤ degree ε d by omega)
    apply one_div_le_one_div_of_le (by positivity)
    linarith only [pow_le_pow_left₀ hr.le hrK 3, (div_le_iff₀ hd0).mp hdK]
  have hfull : 1-1/(d:ℝ) ≤ orderedMass γ f := by
    simpa only [f,γ,orderedMass,retainedWith,retained_leadingVariance_eq _ _ _ _ hc] using hv
  have htotal := Finset.sum_filter_add_sum_filter_not f.support (fun t => rootArity t ≤ T)
    (fun t => γ^t.cost*(f t)^2)
  simp only [not_le] at htotal
  have hshort := hg T hT
  change (∑ t ∈ f.support.filter (fun t => rootArity t ≤ T), γ^t.cost*(f t)^2) ≤ 1-1/(18432*r^3) at hshort
  change 1-1/(d:ℝ) ≤ ∑ t ∈ f.support, γ^t.cost*(f t)^2 at hfull
  have htwice : 2*(1/(40000*r^3)) ≤ 1/(18432*r^3) := by
    field_simp
    nlinarith only [pow_nonneg hr.le 3]
  change 1/(40000*r^3) ≤ ∑ t ∈ f.support.filter (fun t => T < rootArity t), γ^t.cost*(f t)^2
  linarith only [hfull,htotal,hshort,hsmall,htwice]

/-- On the full signed witness the mass of the discarded trees itself is at
least an inverse cube. The variance rounding error is absorbed uniformly. -/
theorem calibrated_long_mass_linear {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, 10000*(T+1) ≤ degree ε d →
      let f := retainedWith ε c (witness hε hu).size d
      1/(40000*((T:ℝ)+1)^3) ≤ ∑ t ∈ f.support.filter (fun t => T < t.cost),
        (aspect d (m d))^t.cost*(f t)^2 := by
  filter_upwards [calibrated_high_arity_mass_linear hε hu hs fam] with d h T hT
  apply (h T hT).trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro t ht
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hm, hc.trans_le (rootArity_le_cost t)⟩
  · intro t _ _
    exact mul_nonneg (pow_nonneg (by unfold aspect; positivity) _) (sq_nonneg _)

/-- A logarithmic marked cutoff lies in the admissible fourth-root range on
the near-optimal degree schedule. -/
theorem markedTreeCutoff_fourth_le_degree {ε η : ℝ} (hu : ε < 1/2)
    (hη : 0 < η) (hηu : η ≤ 1/4) :
    ∀ᶠ d : ℕ in atTop, ((markedTreeCutoff η d:ℝ)+1)^4 ≤ degree ε d := by
  let a := exponent ε / 4
  have ha : 0 < a := div_pos (exponent_pos hu) (by norm_num)
  have hlog := (isLittleO_log_rpow_atTop ha).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hpow := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.bound (by norm_num : (0:ℝ)<1), hpow.eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℕ)] with d hl hp hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_le_one.trans hd1
  have hL := Real.log_nonneg hd1
  have hlogd : Real.log d ≤ (d:ℝ)^a := by
    simpa only [Function.comp_apply,Real.norm_of_nonneg hL,
      Real.norm_of_nonneg (Real.rpow_nonneg hd0 _),one_mul] using hl
  have ht : (markedTreeCutoff η d:ℝ) ≤ (η/100)*Real.log d := Nat.floor_le (mul_nonneg (by positivity) hL)
  have hth : (markedTreeCutoff η d:ℝ)+1 ≤ (d:ℝ)^a := by
    change 2 ≤ (d:ℝ)^a at hp
    linarith only [ht, hlogd, hp, mul_le_mul_of_nonneg_right (by linarith : η/100 ≤ 1/2) hL]
  apply (pow_le_pow_left₀ (by positivity) hth 4).trans
  rw [←Real.rpow_natCast, ←Real.rpow_mul hd0, show a*(4:ℕ) = exponent ε by dsimp [a]; ring]
  exact Nat.le_ceil _

/-- The short-cost field at the marked cutoff loses order `(1+T)⁻³` in
squared mass on either calibrated critical sample. -/
theorem calibrated_short_mass_gap {ε η : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hη : 0 < η) (hηu : η ≤ 1/4) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let T := markedTreeCutoff η d
      orderedMass (aspect d (m d)) (shortInput T (retainedWith ε c (witness hε hu).size d)) ≤
        1 - 1/(18432*((T:ℝ)+1)^3) := by
  filter_upwards [calibrated_short_mass_gap_uniform hε hu fam,
    markedTreeCutoff_fourth_le_degree hu hη hηu] with d hm hs
  exact hm _ hs

end EllipsoidFitting.Roadmap.ShortCollision

end

/-! ## `critical_fluctuation_level_upper` -/

section

/-! # An inverse-cube upper bound for branching roots

The exact limiting even coefficients have squared tail of order `T⁻³`.
Bessel's inequality over the whole tail gives the same upper bound after
localizing the activation. This matches the lower bound for root arity in
the calibrated tree field. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph ProperRecursion
open private relu_nonlinear_weighted_abs from graph.polynomial.horizon
open private root_weight_le from roadmap.critical_fluctuation_level_roots

private theorem cube_telescope_step {x : ℝ} (hx : 1 ≤ x) :
    64/x^4 ≤ 512*(1/x^3-1/(x+1)^3) := by
  have hx0 := zero_lt_one.trans_le hx
  have hle : x+1 ≤ 2*x := by linarith
  have hpow := pow_le_pow_left₀ (by positivity) hle 3
  have hd : x^2 ≤ (x+1)^3 - x^3 := by nlinarith only [sq_nonneg x,hx]
  have he : 512*(1/x^3-1/(x+1)^3) = 512*((x+1)^3-x^3)/(x^3*(x+1)^3) := by field_simp
  rw [he]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hpow (pow_nonneg hx0.le 3),
    mul_le_mul_of_nonneg_right hd (pow_nonneg hx0.le 4)]

private theorem relu_squares_tail (D T : ℕ) (ht : 1 ≤ T) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (D+1) => T< j.val), chebCoeff outerF j.val^2) ≤
      512/((T:ℝ)+1)^3 := by
  let pot (j : ℕ) : ℝ := 1/((max (T+1) j:ℕ):ℝ)^3
  have hstep (j : ℕ) : (if T< j then chebCoeff outerF j^2 else 0) ≤ 512*(pot j-pot (j+1)) := by
    by_cases hj : T< j
    · have hj1 : T+1 ≤ j := hj
      have hx : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      have hx0 := zero_lt_one.trans_le hx
      have hsq : chebCoeff outerF j ^2 ≤ 64/(j:ℝ)^4 := by
        apply (le_div_iff₀ (by positivity)).mpr
        have h := pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ)^2*|chebCoeff outerF j|)
          (relu_nonlinear_weighted_abs (by omega : 2 ≤ j)) 2
        rw [mul_pow,sq_abs,←pow_mul] at h
        simpa only [Nat.reduceMul, (by norm_num : (8:ℝ)^2=64), mul_comm] using h
      simpa only [hj,ite_true,pot,max_eq_right hj1,max_eq_right (by omega : T+1 ≤ j+1),
        Nat.cast_add,Nat.cast_one] using hsq.trans (cube_telescope_step hx)
    · rw [ite_eq_right hj]
      have hpot : pot j = pot (j+1) := by
        dsimp only [pot]
        rw [max_eq_left (by omega : j≤ T+1), max_eq_left (by omega : j+1≤ T+1)]
      rw [hpot,sub_self,mul_zero]
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun j => if T< j then chebCoeff outerF j^2 else 0)]
  apply (Finset.sum_le_sum (s:=Finset.range (D+1)) (fun j _ => hstep j)).trans
  rw [←Finset.mul_sum,Finset.sum_range_sub']
  have hp : 0 ≤ pot (D+1) := by dsimp [pot]; positivity
  have h0 : pot 0 = 1/((T:ℝ)+1)^3 := by
    dsimp only [pot]
    rw [sup_eq_left.mpr (Nat.zero_le _)]
    push_cast
    rfl
  apply (mul_le_mul_of_nonneg_left (sub_le_self _ hp) (by norm_num : (0:ℝ) ≤ 512)).trans_eq
  rw [h0]
  ring

/-- Upper tail of the actual localized coefficients, estimated over all high
arities at once. -/
theorem activation_squares_tail_linear {K D T : ℕ} (ht : 1 ≤ T) (hK : 10000*(T+1)≤ K) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (D+1) => T< j.val), (activationCoefficients K j.val)^2) ≤
      1025/((T:ℝ)+1)^3 := by
  let J := Finset.univ.filter (fun j : Fin (D+1) => T< j.val)
  let f (j : Fin (D+1)) := activationCoefficients K j.val
  let F (j : Fin (D+1)) := chebCoeff outerF j.val
  let r := (T:ℝ)+1
  have hr : 0 < r := by dsimp [r]; positivity
  have he := band_squared_error hK (fun j : J => j.val.val)
    (fun _ _ h => Subtype.ext (Fin.ext h)) (fun j => by have := (Finset.mem_filter.mp j.property).2; omega)
  change (∑ j : J, (f j.val-F j.val)^2) ≤ 1/(1024*r^3) at he
  rw [Finset.sum_coe_sort J (fun j => (f j-F j)^2)] at he
  have hf : (∑ j ∈ J, (F j)^2) ≤ 512/r^3 := relu_squares_tail D T ht
  have htri : (∑ j ∈ J, (f j)^2) ≤ 2*(∑ j ∈ J, (f j-F j)^2) + 2*∑ j ∈ J, (F j)^2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ => by nlinarith only [sq_nonneg (f j-2*F j)])
  change (∑ j ∈ J, (f j)^2) ≤ 1025/r^3
  apply htri.trans ((add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤2))
    (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ)≤2))).trans ?_)
  field_simp
  nlinarith only [pow_nonneg hr.le 3]

private theorem retained_high_roots_le {L D S T : ℕ} (b : ℕ → ℝ) {γ : ℝ}
    (hA : 0 < ∑ j : Fin (D+1), b j.val ^ 2) (hγ : 0 ≤ γ)
    (hc : γ*(∑ j : Fin (D+1), b j.val^2) ≤ 1-γ) :
    let f := retained b L D S
    (∑ t ∈ f.support.filter (fun t => T < rootArity t), γ^t.cost*(f t)^2) ≤
      (∑ j ∈ Finset.univ.filter (fun j : Fin (D+1) => T < j.val), b j.val ^ 2) /
        (∑ j : Fin (D+1), b j.val ^ 2) := by
  let f := retained b L D S
  let s := f.support.filter (fun t => T < rootArity t)
  let p := OffspringLaw.ofSquaredCoefficients (fun j : Fin (D+1) => b j.val) hA
  have hs := finite_full_squared_mass_le_weight b L D hA hγ hc s (fun t => T < rootArity t)
    (fun _ h => (Finset.mem_filter.mp h).2)
  have hle := hs.trans (root_weight_le p hγ (by nlinarith only [hc,mul_nonneg hγ hA.le]) _ (fun j => T < j))
  have he : (∑ t ∈ s, γ^t.cost*(f t)^2) = ∑ t ∈ s, γ^t.cost*(fullCoefficient b L D t)^2 := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [show f t = fullCoefficient b L D t from ite_eq_left
      (retained_support_cost b L D S t (Finset.mem_filter.mp ht).1)]
  change (∑ t ∈ s, _) ≤ _
  rw [he,Finset.sum_div]
  apply hle.trans_eq
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

/-- On both calibrated witnesses the mass of roots with more than `T`
children is at most an inverse cube, uniformly on the linear cutoff range. -/
theorem calibrated_high_arity_mass_upper {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, 10000*(T+1) ≤ degree ε d →
      let f := retainedWith ε c (witness hε hu).size d
      (∑ t ∈ f.support.filter (fun t => T < rootArity t), (aspect d (m d))^t.cost*(f t)^2) ≤
        1025/((T:ℝ)+1)^3 := by
  let P := witness hε hu
  filter_upwards [P.eventually_scalar_parameters,P.eventually_primal_mass,P.eventually_dual_mass,
    P.eventually_dual_mass_eq] with d hp hpri hdual heq T hT
  let K := degree ε d
  let D := 12*K+2
  let γ := aspect d (m d)
  let b := c d
  let J := Finset.univ.filter (fun j : Fin (D+1) => T < j.val)
  let A := ∑ j : Fin (D+1), (b j.val)^2
  let B := ∑ j ∈ J, (b j.val)^2
  let U := ∑ j ∈ J, (activationCoefficients K j.val)^2
  have hparam : 0 ≤ γ ∧ 0 < A ∧ γ*A ≤ 1-γ ∧ (1 ≤ T → B/A ≤ U) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨hp.1,hpri.1,hpri.2,?_⟩
      intro _
      have hA : 1 ≤ A := by
        change 1 ≤ ∑ j : Fin (P.arity d + 1), (P.primalCoefficients d j.val)^2
        rw [P.primal_mass_eq]
        change 1 ≤ activationMass (fun x => (positiveLocalizedActivation K).eval x)
        linarith only [positiveLocalizedActivation_gap_nonneg K]
      have hB : B = U := by
        dsimp only [B,U]
        exact Finset.sum_congr rfl (fun _ _ => neg_sq _)
      rw [hB]
      exact div_le_self (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hA
    · have hρ := hp.2.2.2.1
      have hγ0 := hp.2.2.1.1
      have hρ1 := hp.2.2.2.2.1
      refine ⟨by change 0 ≤ P.aspectPlus d; linarith only [hγ0],hdual.1,hdual.2,?_⟩
      intro ht
      let ρ := dualRatio (P.aspectPlus d)
      have hA : A = ρ := heq
      have hB : B = ρ^2*U := by
        rw [show U=∑ j ∈ J, (activationCoefficients K j.val)^2 from rfl, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hge := (Finset.mem_filter.mp hj).2
        change (P.dualCoefficients d j.val)^2 = _
        rw [P.dualCoefficients_positive_arity d j.val (by omega),mul_pow]
        rfl
      rw [hB,hA,show ρ^2*U/ρ=ρ*U by field_simp [show ρ ≠ 0 from hρ.ne']]
      exact mul_le_of_le_one_left (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hρ1
  obtain ⟨hγ,hA,hcrit,hB⟩ := hparam
  apply (retained_high_roots_le (L:=K) (S:=P.size d) (T:=T) b hA hγ hcrit).trans
  change B/A ≤ _
  by_cases ht : 1 ≤ T
  · exact (hB ht).trans (activation_squares_tail_linear ht hT)
  · have hzero : T = 0 := by omega
    have hBA : B ≤ A := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)
    apply ((div_le_one hA).mpr hBA).trans
    rw [hzero]
    norm_num

end EllipsoidFitting.Roadmap.ShortCollision

end
