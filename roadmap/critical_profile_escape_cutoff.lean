import roadmap.critical_recovered_escape
import roadmap.critical_remainder_first_mean

/-! # Polynomial tree and location cutoffs on the actual critical witnesses

At every critical witness, trees of cost at most `floor(d^α)` meet the
one-sixteenth random collision budget across the entire escape schedule for
`0 ≤ α < 1/57`. The inverse-cube deficit in their squared mass suppresses
long locations. A bound on the full collision minus this truncation would
finish the random escape estimate. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  VerticalTailVariance ShortCollision

private theorem costMoment_short_le (T : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (f : DerivationTree →₀ ℝ) :
    FiniteForcing.costMoment γ (shortInput T f) ≤ FiniteForcing.costMoment γ f := by
  unfold FiniteForcing.costMoment shortInput
  rw [Finsupp.support_filter]
  apply le_trans (Finset.sum_congr rfl (fun t ht =>
    show γ^t.cost*(((Finsupp.filter (fun t : DerivationTree => t.cost ≤ T) f) t)^2)*(t.cost:ℝ)^2 =
      γ^t.cost*(f t)^2*(t.cost:ℝ)^2 by simp only [Finsupp.filter_apply,ite_eq_left (Finset.mem_filter.mp ht).2])).le
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun t _ _ => mul_nonneg (mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)) (sq_nonneg _))

/-- The second cost moment bounds the squared mass carried by all coefficients
above the tree cutoff. The bound is uniform in the signs of the coefficients. -/
theorem discarded_mass_le_second_cost {γ : ℝ} (hγ : 0 ≤ γ) (f : DerivationTree →₀ ℝ) (T : ℕ) :
    orderedMass γ f - orderedMass γ (shortInput T f) ≤
      FiniteForcing.costMoment γ f / ((T:ℝ)+1)^2 := by
  let p (t : DerivationTree) := γ^t.cost*(f t)^2
  have hp (t) : 0 ≤ p t := mul_nonneg (pow_nonneg hγ _) (sq_nonneg _)
  have hsplit := Finset.sum_filter_add_sum_filter_not f.support (fun t => t.cost ≤ T) p
  rw [orderedMass_shortInput]
  change (∑t ∈ f.support,p t) - (∑t ∈ f.support.filter (·.cost ≤ T),p t) ≤ _
  rw [← hsplit,add_sub_cancel_left]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [Finset.sum_mul]
  apply (Finset.sum_le_sum (g:=fun t => p t*(t.cost:ℝ)^2) ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun t _ _ => mul_nonneg (hp t) (sq_nonneg _)))
  intro t ht
  have ht' : T+1 ≤ t.cost := by have := (Finset.mem_filter.mp ht).2; omega
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht') 2) (hp t)

/-- On both calibrated samples, for every cutoff at once the discarded
squared coefficient mass is at most a constant times the inverse square
of the cutoff plus one. -/
theorem calibrated_discarded_coefficient_mass {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, let f := retainedWith ε c (witness hε hu).size d
      let γ := aspect d (m d)
      orderedMass γ f - orderedMass γ (shortInput T f) ≤ 300000000/((T:ℝ)+1)^2 := by
  filter_upwards [calibrated_profile_inputs hε hu fam] with d ⟨_,_,_,_,_,_,hM⟩ T
  exact (discarded_mass_le_second_cost (by dsimp [aspect]; positivity) _ T).trans
    (div_le_div_of_nonneg_right hM (by positivity))

/-- Independently chosen location and tree-cost cutoffs on the original
primal or dual family. Only their maximum enters the degree condition. -/
theorem calibrated_truncated_escape {ε κ : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    {radius : ℝ} (hradius : 0 < radius) (T J : ℕ → ℕ) (hκ : 19*κ < 1)
    (hH : ∀ᶠ d : ℕ in atTop,((max (T d) (J d+1):ℕ):ℝ) ≤ (d:ℝ)^κ) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      ∑s ∈ Finset.Ico 2 (J d), ‖randomCollisionPart (shortInput (T d) f) s v‖ ≤ radius) := by
  apply escape_good_of_cost_and_length_at (skip:=1) hradius (S:=T) (J:=J) (M₀:=300000000) _ (by norm_num) hκ hH
  filter_upwards [calibrated_profile_inputs hε hu fam] with d h
  let γ := aspect d (m d)
  let f := retainedWith ε c (witness hε hu).size d
  have hγ : 0 ≤ γ := by dsimp [γ,aspect]; positivity
  obtain ⟨hd,hm,hmd,hf,_,hv,hM⟩ := h
  refine ⟨hd,hm,hmd,(fun t ht => hf t (Finset.mem_filter.mp ht).1),
    (fun t ht => (Finset.mem_filter.mp ht).2),?_,(costMoment_short_le (T d) hγ f).trans hM⟩
  rw [orderedMass_shortInput]
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun t _ _ => mul_nonneg (pow_nonneg hγ _) (sq_nonneg (f t)) )) hv

private theorem floor_succ_cap {α κ : ℝ} (hα : 0 ≤ α) (hgap : α < κ) :
    ∀ᶠ d : ℕ in atTop,((⌊(d:ℝ)^α⌋₊+1+1:ℕ):ℝ) ≤ (d:ℝ)^κ := by
  have hlarge := ((tendsto_rpow_atTop (sub_pos.mpr hgap)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 3
  filter_upwards [hlarge,eventually_ge_atTop (1:ℕ)] with d h hd
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hfloor : ((⌊(d:ℝ)^α⌋₊:ℕ):ℝ) ≤ (d:ℝ)^α := Nat.floor_le (by positivity)
  have h1 := Real.one_le_rpow hd1 hα
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ 3*(d:ℝ)^α := by linarith only [hfloor,h1]
    _ ≤ (d:ℝ)^(κ-α)*(d:ℝ)^α := mul_le_mul_of_nonneg_right (show 3 ≤ (d:ℝ)^(κ-α) from h) (by positivity)
    _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hd1), sub_add_cancel]

/-- For every critical witness, retain all trees through cost
`floor(d^α)` and all random collision locations from two through that
same cutoff, including its final location. -/
theorem calibrated_polynomial_core_escape {ε α : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hα : 0 ≤ α) (hpow : 19*α < 1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let T := ⌊(d:ℝ)^α⌋₊
      let f := retainedWith ε c (witness hε hu).size d
      ∑s ∈ Finset.Icc 2 T, ‖randomCollisionPart (shortInput T f) s v‖ ≤ 1/8) := by
  let κ := (α+1/19)/2
  have hκ : 19*κ < 1 := by dsimp [κ]; linarith
  let T := fun d : ℕ => ⌊(d:ℝ)^α⌋₊
  have hcap : ∀ᶠ d : ℕ in atTop, ((max (T d) (T d+1+1):ℕ):ℝ) ≤ (d:ℝ)^κ :=
    (floor_succ_cap hα (by dsimp [κ];linarith : α < κ)).mono fun d h => by
    simpa only [max_eq_right (show T d ≤ T d+1+1 by omega)] using h
  have H := calibrated_truncated_escape hε hu fam (by norm_num : (0:ℝ)<1/8) T (fun d => T d+1) hκ hcap
  have hI (k : ℕ) : Finset.Ico 2 (k+1)=Finset.Icc 2 k := by
    ext s; simp only [Finset.mem_Ico,Finset.mem_Icc]; omega
  simpa only [hI,T] using H

private theorem polynomial_power_budget {α β : ℝ} (hα : 0 ≤ α) (hβ : 3*α < β) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, (d:ℝ)^β < (n:ℝ)+2 →
      ∀ M : ℝ, 0 ≤ M → M ≤ 1-1/(18432*(((⌊(d:ℝ)^α⌋₊:ℕ):ℝ)+1)^3) →
        M^(n+1) ≤ 1/((d:ℝ)^3)^6 := by
  have hl := ((isLittleO_log_rpow_atTop (sub_pos.mpr hβ)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (by norm_num : (0:ℝ)<1/5308416)
  filter_upwards [hl,eventually_ge_atTop (1:ℕ)] with d hl hd n hn M hM hgap
  let t := ((⌊(d:ℝ)^α⌋₊:ℕ):ℝ)+1
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hu := Real.one_le_rpow hd1 hα
  have hlog : Real.log d ≤ 1/5308416*(d:ℝ)^(β-3*α) := by
    simpa only [Function.comp_apply,Real.norm_of_nonneg (Real.log_nonneg hd1),
      Real.norm_of_nonneg (Real.rpow_nonneg hd0.le _)] using hl
  have ht : t ≤ 2*(d:ℝ)^α := by
    dsimp [t]
    linarith only [Nat.floor_le (Real.rpow_nonneg hd0.le α),hu]
  have ht0 : 0 < t := by dsimp [t]; positivity
  have hsplit : ((d:ℝ)^α)^3*(d:ℝ)^(β-3*α)=(d:ℝ)^β := by
    rw [← Real.rpow_mul_natCast hd0.le,← Real.rpow_add hd0]
    congr 1; push_cast; ring
  have hbound : 18*Real.log d*(18432*t^3) ≤ (n:ℝ)+1 := by
    have ht' := pow_le_pow_left₀ ht0.le ht 3
    have h₁ := mul_le_mul hlog ht' (pow_nonneg ht0.le _) (by positivity)
    nlinarith only [h₁,hsplit,hn,Nat.cast_nonneg (α:=ℝ) n]
  have hdlt := (le_div_iff₀ (show 0<18432*t^3 by positivity)).mpr hbound
  change M ≤ 1-1/(18432*t^3) at hgap
  have hex : M ≤ Real.exp (-(1/(18432*t^3))) := by
    linarith only [hgap,Real.add_one_le_exp (-(1/(18432*t^3)))]
  apply (pow_le_pow_left₀ hM hex (n+1)).trans
  rw [← Real.exp_nat_mul]
  trans Real.exp (Real.log d*(-((3:ℝ)*6)))
  · apply Real.exp_le_exp.mpr
    push_cast
    linarith only [hdlt,show ((n:ℝ)+1)*(-(1/(18432*t^3))) = -(((n:ℝ)+1)/(18432*t^3)) by ring]
  · rw [←Real.rpow_def_of_pos hd0,Real.rpow_neg hd0.le,Real.rpow_mul hd0.le,
      show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast,
      show (6:ℝ)=(6:ℕ) by norm_num,Real.rpow_natCast,one_div]

private theorem floor_below_degree {ε α : ℝ} (hu : ε < 1/2) (hα : 0 ≤ α) (hsmall : α < exponent ε) :
    ∀ᶠ d : ℕ in atTop, 10000*(⌊(d:ℝ)^α⌋₊+1) ≤ degree ε d := by
  have H := ((tendsto_rpow_atTop (sub_pos.mpr hsmall)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 20000
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with d h hd
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hu1 := Real.one_le_rpow hd1 hα
  have h1 : 10000*(((⌊(d:ℝ)^α⌋₊:ℕ):ℝ)+1) ≤ (degree ε d:ℝ) := calc
    _ ≤ 20000*(d:ℝ)^α := by linarith only [Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg d) α),hu1]
    _ ≤ (d:ℝ)^(exponent ε-α)*(d:ℝ)^α := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hd1),sub_add_cancel]; exact (degree_bounds hu hd).1
  exact_mod_cast h1

private theorem far_locations_good {ε α β : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hα : 0 ≤ α) (hsmall : α < exponent ε) (hβ : 3*α < β) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      ∀s ∈ Finset.Ico 2 d, ⌊(d:ℝ)^β⌋₊ < s →
        ‖randomCollisionPart (shortInput ⌊(d:ℝ)^α⌋₊ f) s v‖ ≤ 3/(d:ℝ)^3) := by
  have hzero : Tendsto (fun d : ℕ => ENNReal.ofReal (8*((d:ℝ)⁻¹)^4)) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).pow 4).const_mul 8
    simpa using ENNReal.tendsto_ofReal h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ => zero_le)
  have hcoeff : ∀ᶠ d : ℕ in atTop,c d 1=0 := by
    rcases fam with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (witness hε hu).eventually_primal_coefficients.mono fun _ h => h.1
    · exact (witness hε hu).eventually_dual_coefficients.mono fun _ h => h.1
  filter_upwards [calibrated_profile_inputs hε hu fam,calibrated_short_mass_gap_linear hε hu fam,
    floor_below_degree hu hα hsmall,polynomial_power_budget hα hβ,hcoeff]
    with d ⟨hd,_,hm,hf,_,_,_⟩ hgap hT hb hc
  let γ := aspect d (m d)
  let f := retainedWith ε c (witness hε hu).size d
  let g := shortInput ⌊(d:ℝ)^α⌋₊ f
  let z := (d:ℝ)^3
  let M := orderedMass γ g
  let μ := gaussianSample d (m d)
  let E (s : ℕ) := {v : Fin (m d) → Fin d → ℝ | 3/(d:ℝ)^3 < ‖randomCollisionPart g s v‖}
  let I := (Finset.Ico 2 d).filter (⌊(d:ℝ)^β⌋₊ < ·)
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hg : 0≤γ := by dsimp [γ,aspect]; positivity
  have hcal : (m d:ℝ)/(d:ℝ)^2=γ/2 := by dsimp [γ,aspect]; ring
  have hM0 : 0≤ M := Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg hg _) (sq_nonneg _)
  have hgap' := hgap _ hT
  have hM : M≤1 := hgap'.trans (sub_le_self _ (by positivity))
  have hv : leadingVariance γ g≤1 := by
    dsimp only [M,g,f,retainedWith] at hM ⊢
    rw [shortInput_retained] at hM ⊢
    exact (retained_leadingVariance_eq _ _ _ _ hc γ).le.trans hM
  have proper (t) (ht : t∈g.support) := hf t (Finset.mem_filter.mp ht).1
  have hz : 0< z := pow_pos hd0 _
  have hz1 : 1≤ z := one_le_pow₀ hd1
  have hrad : 1/z+2/z^2 ≤ 3/z := by
    have hz' := one_div_le_one_div_of_le hz (le_self_pow₀ hz1 (by decide : 2≠0))
    linarith only [hz',show 3/z=3*(1/z) by ring,show 2/z^2=2*(1/z^2) by ring]
  have hsingle (s : ℕ) (hs : s∈I) : μ (E s) ≤ ENNReal.ofReal (8*d/z^2) := by
    obtain ⟨hs₁,hs₂⟩ := Finset.mem_filter.mp hs
    have hs' := (Finset.mem_Ico.mp hs₁).1
    obtain ⟨n,rfl⟩ : ∃n,s=n+2 := ⟨s-2,by omega⟩
    have hn := (Nat.floor_lt (Real.rpow_nonneg hd0.le _)).mp hs₂
    have hp := hb n (by exact_mod_cast hn) M hM0 hgap'
    exact (measure_mono (fun v (h : v∈E (n+2)) => hrad.trans_lt h)).trans
      (randomCollision_large_level_tail hd (hd.trans_le hm) hg hcal g proper hv hM n hz hp)
  apply (measure_mono (t:=⋃s∈I,E s) ?_).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum hsingle).trans ?_))
  · intro v h
    by_contra hn
    apply h
    change ∀s ∈ Finset.Ico 2 d, ⌊(d:ℝ)^β⌋₊ < s → ‖randomCollisionPart g s v‖ ≤ 3/z
    intro s hs hcut
    exact le_of_not_gt fun he => hn (Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hs,hcut⟩,he⟩⟩)
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    have hcard : (I.card:ℝ)≤ d := by
      apply Nat.cast_le.mpr
      apply (Finset.card_filter_le _ _).trans
      simp only [Nat.card_Ico]; omega
    apply (mul_le_mul_of_nonneg_right hcard (by positivity : 0≤8*(d:ℝ)/z^2)).trans_eq
    dsimp [z]
    field_simp

/-- Throughout the critical window, trees through cost `floor(d^α)` can be
retained over the entire original escape schedule for any `α < 1/57`. -/
theorem calibrated_truncated_full_escape_at {ε α ρ : ℝ} (hr : 0 < ρ) (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hα : 0 ≤ α) (hpow : 57*α < 1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      ∑s ∈ Finset.Ico 2 (levels ε d), ‖randomCollisionPart (shortInput ⌊(d:ℝ)^α⌋₊ f) s v‖ ≤ ρ) := by
  let T := fun d : ℕ => ⌊(d:ℝ)^α⌋₊
  by_cases hdeg : exponent ε ≤ α
  · obtain ⟨κ,hκ,hκ'⟩ := exists_between (show α < (1:ℝ)/19 by linarith)
    apply calibrated_truncated_escape hε hu fam hr T (levels ε) (by linarith : 19*κ<1)
    filter_upwards [calibrated_escape_schedule_bounds hε hu (hdeg.trans_lt hκ),eventually_ge_atTop (1:ℕ)] with d H hd
    rw [Nat.cast_max]
    apply max_le ((Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg d) α)).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) hκ.le))
    exact (Nat.cast_le.mpr (le_max_right _ _)).trans H.1
  have hdeg' := lt_of_not_ge hdeg
  obtain ⟨β,hβ,hβ'⟩ := exists_between (show 3*α < (1:ℝ)/19 by linarith)
  obtain ⟨κ,hκ,hκ'⟩ := exists_between hβ'
  let J := fun d : ℕ => ⌊(d:ℝ)^β⌋₊+1
  have hcap : ∀ᶠ d : ℕ in atTop,((max (T d) (J d+1):ℕ):ℝ) ≤ (d:ℝ)^κ := by
    filter_upwards [floor_succ_cap (by linarith : 0≤β) hκ,eventually_ge_atTop (1:ℕ)] with d h hd
    have hT : T d ≤ ⌊(d:ℝ)^β⌋₊ := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by linarith))
    rw [max_eq_right (by dsimp [J]; omega)]
    exact h
  have hearly := calibrated_truncated_escape hε hu fam (half_pos hr) T J (by linarith : 19*κ<1) hcap
  apply (hearly.and (far_locations_good hε hu fam hα hdeg' hβ)).mono
  have hl : Tendsto (fun d : ℕ => (3:ℝ)/(d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [levels_le_dimension hε hu,eventually_ge_atTop (1:ℕ),hl.eventually_le_const (half_pos hr)]
    with d hlev hd hsmall v hv
  let y (s : ℕ) := ‖randomCollisionPart (shortInput (T d) (retainedWith ε c (witness hε hu).size d)) s v‖
  let I := Finset.Ico 2 (levels ε d)
  let E := Finset.Ico 2 (J d)
  have hE : ∑s ∈ E,y s ≤ ρ/2 := hv.1
  have hlev' : levels ε d ≤ d := by exact_mod_cast hlev
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have hpt (s) (hs : s∈I) : y s ≤ (if s∈E then y s else 0)+3/(d:ℝ)^3 := by
    split_ifs with h
    · linarith only [show 0≤3/(d:ℝ)^3 by positivity]
    · have hsi := Finset.mem_Ico.mp hs
      have hj : J d ≤ s := by
        by_contra! hn
        exact h (Finset.mem_Ico.mpr ⟨hsi.1,hn⟩)
      simpa only [zero_add] using hv.2 s (Finset.mem_Ico.mpr ⟨hsi.1,hsi.2.trans_le hlev'⟩)
        (show ⌊(d:ℝ)^β⌋₊ < s by dsimp only [J] at hj; omega)
  have hpart : (I.filter (·∈E)) ⊆ E := fun _ h => (Finset.mem_filter.mp h).2
  have hpartsum := (Finset.sum_le_sum_of_subset_of_nonneg hpart (fun t _ _ => show 0 ≤ y t from norm_nonneg _)).trans hE
  have hcard : (I.card:ℝ)≤ d := by
    apply Nat.cast_le.mpr
    simp only [I,Nat.card_Ico]
    omega
  have hcost : (I.card:ℝ)*(3/(d:ℝ)^3) ≤ ρ/2 := calc
    _ ≤ (d:ℝ)*(3/(d:ℝ)^3) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 3/(d:ℝ)^2 := by field_simp
    _ ≤ 3/(d:ℝ) := div_le_div_of_nonneg_left (by norm_num) hd0 (le_self_pow₀ hd1 (by decide))
    _ ≤ ρ/2 := hsmall
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at hsum
  change ∑s∈I,y s ≤ ρ
  linarith

/-- Half of the random escape budget suffices for the polynomial truncation. -/
theorem calibrated_truncated_full_escape {ε α : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hα : 0 ≤ α) (hpow : 57*α < 1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      ∑s ∈ Finset.Ico 2 (levels ε d), ‖randomCollisionPart (shortInput ⌊(d:ℝ)^α⌋₊ f) s v‖ ≤ 1/16) :=
  calibrated_truncated_full_escape_at (by norm_num) hε hu fam hα hpow

/-- It suffices to bound the signed difference between the full collision
and the polynomial tree truncation to conclude the original escape estimate. -/
theorem calibrated_escape_of_polynomial_remainder {ε α : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hα : 0 ≤ α) (hpow : 57*α < 1)
    (hrem : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      ∑s ∈ Finset.Ico 2 (levels ε d),
        ‖randomCollisionPart f s v - randomCollisionPart (shortInput ⌊(d:ℝ)^α⌋₊ f) s v‖ ≤ 1/16)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 2 (levels ε d), ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) s v‖ ≤ 1/8) := by
  apply (hrem.and (calibrated_truncated_full_escape hε hu fam hα hpow)).mono
  apply Eventually.of_forall
  intro d v ⟨hr,hs⟩
  let f := retainedWith ε c (witness hε hu).size d
  let g := shortInput ⌊(d:ℝ)^α⌋₊ f
  have hsum := Finset.sum_le_sum (s:=Finset.Ico 2 (levels ε d)) fun s _ =>
    norm_le_norm_sub_add (randomCollisionPart f s v) (randomCollisionPart g s v)
  rw [Finset.sum_add_distrib] at hsum
  exact hsum.trans ((add_le_add hr hs).trans_eq (by norm_num))

end EllipsoidFitting.Roadmap.ProfileEscape
