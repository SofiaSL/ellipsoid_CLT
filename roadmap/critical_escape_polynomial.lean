import roadmap.critical_remainder_first_mean
import graph.polynomial.horizontal.unpaired

/-! # A polynomial tree-cost cutoff for horizontal escape

For a tree cutoff of order `d^(1/500)`, fourth moments control levels up to
`d^(7/1000)`. Beyond these levels the missing ordered mass damps the
horizontal words faster than any fixed power of the dimension. The sum of the
truncated collision norms through dimension tends to zero in probability.
-/

open MeasureTheory Matrix Filter Topology Asymptotics
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
  CorePhysical HorizontalJoin ActualMixedCollision VerticalTailVariance Quantitative.polynomialWitness
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

/-- Tree cost through which the full escape sum is controlled. -/
noncomputable def escapeTreeCutoff (d : ℕ) : ℕ := ⌊(d:ℝ)^(1/500:ℝ)⌋₊

private noncomputable def scale (d : ℕ) : ℝ := (d:ℝ)^(1/1000:ℝ)

private theorem scale_pow (d k : ℕ) : (scale d)^k = (d:ℝ)^((k:ℝ)/1000) := by
  unfold scale
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg d)]
  congr 1
  ring

private theorem scale_grows : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/1000)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))

private theorem fourth_tail {d m n : ℕ} (f : DerivationTree →₀ ℝ) {r : ℝ} (hr : 0< r)
    (h : (∫ v : Fin m → Fin d → ℝ, let A := randomCollisionPart f (n+1) v
      ((A*A.transpose)^2).trace ∂gaussianSample d m) ≤ r^5) :
    gaussianSample d m {v | r < ‖randomCollisionPart f (n+1) v‖} ≤ ENNReal.ofReal r := by
  let A := fun v : Fin m → Fin d → ℝ => randomCollisionPart f (n+1) v
  let F := fun v => ((A v*(A v).transpose)^2).trace
  have hp (i j) : IsPolyFn (fun v => A v i j) := by
    have hh := (randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=n) f false i j).add
      (randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=n) f true i j)
    simpa only [A,randomCollisionPart,Matrix.add_apply,randomCollisionLevel,
      Bool.false_eq_true,ite_false,ite_true] using hh
  have hi : Integrable F (gaussianSample d m) := by
    apply (IsPolyFn.trace_pow (fun i j => ?_) 2).integrable
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact IsPolyFn.sum _ fun k _ => (hp i k).mul (hp j k)
  have hn (v) : ‖A v‖^4 ≤ F v := norm_four_mul_le_trace_mul_transpose _ (by decide : 0<1)
  have hh := mul_meas_ge_le_integral_of_nonneg (.of_forall fun v => (pow_nonneg (norm_nonneg _) 4).trans (hn v)) hi (r^4)
  apply (measure_mono (t:={v | r^4 ≤ F v}) (fun v hv =>
    (pow_le_pow_left₀ hr.le (le_of_lt hv) 4).trans (hn v))).trans
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  apply (le_of_mul_le_mul_left (a:=r^4) _ (pow_pos hr 4))
  exact hh.trans (h.trans_eq (by ring))

private theorem early_tail {d m n T : ℕ} {γ u : ℝ} (hd : 0< d) (hu : 3≤ u)
    (hpow : ∀ k : ℕ, u^k = (d:ℝ)^((k:ℝ)/1000))
    (hbig : (2:ℝ)^440 ≤ (d:ℝ)^(1/100:ℝ)) (hm : d^2 ≤ 8*m) (hm' : m≤ d^2) (hdm : d≤ m)
    (hcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2) (hg : 0≤γ)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t∈f.support,Cactus.Proper t)
    (ht : ∀ t∈f.support,t.cost≤ T) (hM : orderedMass γ f≤1)
    (hT : (T:ℝ)≤ u^2) (hn : ((n+1:ℕ):ℝ)≤ u^7) :
    gaussianSample d m {v | 1/u^8 < ‖randomCollisionPart f (n+1) v‖} ≤
      ENNReal.ofReal (1/u^8) := by
  let N := 2*((n+1)*T)+1
  have hu1 : 1≤ u := by linarith
  have hu0 : 0< u := by linarith
  have hv : (N:ℝ) ≤ u^10 := by
    have hm0 := mul_le_mul hn hT (Nat.cast_nonneg _) (by positivity)
    dsimp only [N]
    push_cast at hm0 ⊢
    have h9 := one_le_pow₀ (n:=9) hu1
    have hx := mul_le_mul_of_nonneg_right hu (by positivity : 0≤ u^9)
    nlinarith only [hm0,h9,hx]
  have hv' : (N:ℝ)≤(d:ℝ)^(1/100:ℝ) := hv.trans_eq (by rw [hpow]; norm_num)
  have hd' : u^1000=(d:ℝ) := by rw [hpow]; norm_num
  have hNe : 2*N≤ d := by
    have h11 := pow_le_pow_right₀ hu1 (by decide : 11≤1000)
    have hx := mul_le_mul_of_nonneg_right (by linarith : 2≤ u) (by positivity : 0≤ u^10)
    exact_mod_cast (show 2*(N:ℝ) ≤ d by rw [←hd']; nlinarith only [hv,h11,hx])
  apply fourth_tail f (by positivity)
  apply (collision_fourth_eq_wick_sum f n).le.trans
  apply (Finset.sum_le_sum fun C _ => Finset.sum_le_sum fun X _ => le_abs_self _).trans
  apply (HorizontalPins.native_fourth_bound hd (by dsimp [N]; omega) hm hm' (hNe.trans hdm)
    hNe hv' hbig hg hcal f hf ht hM le_rfl).trans
  have h250 : u^250=(d:ℝ)^(1/4:ℝ) := by rw [hpow]; norm_num
  rw [Real.rpow_neg (Nat.cast_nonneg d),←h250,←one_div,_root_.one_div_pow,←pow_mul,
    ←mul_div_assoc,mul_one,div_le_div_iff₀ (pow_pos hu0 _) (pow_pos hu0 _),one_mul]
  have hp := pow_le_pow_right₀ hu1 (by decide : 41≤250)
  have hx := mul_le_mul_of_nonneg_right (by linarith : 2≤ u) (by positivity : 0≤ u^40)
  change 2*u^40≤ u^250
  exact hx.trans ((show u*u^40=u^41 by ring).le.trans hp)

private theorem late_damping :
    ∀ᶠ d : ℕ in atTop, ∀ (n T : ℕ) (M : ℝ), 0≤ M →
      M≤1-1/(18432*((T:ℝ)+1)^3) → (T:ℝ)≤(scale d)^2 →
      (scale d)^7 < ((n+2:ℕ):ℝ) → M^(n+1) ≤ 1/((d:ℝ)^2)^6 := by
  have hlog := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/1000)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (by norm_num : (0:ℝ)<1/4000000)
  filter_upwards [hlog,scale_grows.eventually_ge_atTop 3,eventually_ge_atTop (1:ℕ)]
    with d hl hu hd n T M hM hgap hT hn
  let u := scale d
  have hu3 : 3≤ u := hu
  have hu0 : 0< u := by linarith
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hl' : Real.log d ≤ (1/4000000)*u := by
    simpa only [u,scale,Function.comp_apply,Real.norm_of_nonneg (Real.log_nonneg hd1),
      Real.norm_of_nonneg (Real.rpow_nonneg hd0.le _)] using hl
  have ht : (T:ℝ)+1 ≤ 2*u^2 := by
    change (T:ℝ)≤ u^2 at hT
    nlinarith only [hT,hu3,sq_nonneg (u-1)]
  have hpay : (12*Real.log d)*(18432*((T:ℝ)+1)^3) ≤ (n:ℝ)+1 := by
    have hh : (12*Real.log d)*(18432*((T:ℝ)+1)^3) ≤
        (12*((1/4000000)*u))*(18432*(2*u^2)^3) := by gcongr
    have hu7' : 3≤ u^7 := hu3.trans (le_self_pow₀ (by linarith : 1≤ u) (by decide : 7≠0))
    change u^7 < ((n+2:ℕ):ℝ) at hn
    push_cast at hn
    nlinarith only [hh,hn,hu7']
  have hp : 0 < 18432*((T:ℝ)+1)^3 := by positivity
  have hex : M ≤ Real.exp (-(1/(18432*((T:ℝ)+1)^3))) := by
    linarith only [hgap,Real.add_one_le_exp (-(1/(18432*((T:ℝ)+1)^3)))]
  apply (pow_le_pow_left₀ hM hex (n+1)).trans
  rw [←Real.exp_nat_mul]
  trans Real.exp (Real.log d * (-12))
  · apply Real.exp_le_exp.mpr
    have hb := (le_div_iff₀ hp).mpr hpay
    push_cast
    linarith only [hb,show ((n:ℝ)+1)*(-(1/(18432*((T:ℝ)+1)^3))) =
      -(((n:ℝ)+1)/(18432*((T:ℝ)+1)^3)) by ring]
  · rw [←Real.rpow_def_of_pos hd0,Real.rpow_neg hd0.le,←one_div,←pow_mul]
    norm_num

private noncomputable def levelBudget (d s : ℕ) : ℝ :=
  if (s:ℝ) ≤ (scale d)^7 then 1/(scale d)^8 else 1/((d:ℝ)*scale d)

private theorem late_radius {d : ℕ} (hd : 0< d) {u : ℝ} (hu : 8≤ u) (hpow : u^1000=(d:ℝ)) :
    1/(d:ℝ)^2+2/((d:ℝ)^2)^2 ≤ 1/((d:ℝ)*u) ∧ 8*(d:ℝ)/((d:ℝ)^2)^2 ≤ 1/((d:ℝ)*u) := by
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hu1 : 1≤ u := by linarith
  have hu0 : 0< u := by linarith
  have hdu : 8*u ≤ (d:ℝ) := by
    have hdu2 := pow_le_pow_right₀ hu1 (by decide : 2≤1000)
    nlinarith only [hdu2,hpow,mul_le_mul_of_nonneg_right hu hu0.le]
  constructor
  · have hden := pow_le_pow_right₀ hd1 (by decide : 2≤4)
    have hi := one_div_le_one_div_of_le (pow_pos hd0 2) hden
    have ha : 3/(d:ℝ)^2 ≤ 1/((d:ℝ)*u) := by
      rw [div_le_div_iff₀ (pow_pos hd0 _) (mul_pos hd0 hu0),one_mul]
      nlinarith only [mul_le_mul_of_nonneg_left hdu hd0.le, mul_pos hd0 hu0]
    rw [←pow_mul]; norm_num only [Nat.reduceMul]
    linarith only [hi,ha,show 2/(d:ℝ)^4=2*(1/(d:ℝ)^4) by ring,
      show 3/(d:ℝ)^2=3*(1/(d:ℝ)^2) by ring]
  · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have h34 := pow_le_pow_right₀ hd1 (by decide : 3≤4)
    nlinarith only [mul_le_mul_of_nonneg_right hdu (sq_nonneg (d:ℝ)),h34]

private theorem budget_sum {d : ℕ} (hd : 0< d) (hu : 0< scale d) :
    ∑ s ∈ Finset.Ico 1 d, levelBudget d s ≤ 2/scale d := by
  let I := Finset.Ico 1 d
  let u := scale d
  let p := fun s : ℕ => (s:ℝ)≤ u^7
  have hu' : 0< u := hu
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hI : ((I.filter p).card:ℝ) ≤ u^7 := by
    have hs : I.filter p ⊆ Finset.Ico 1 (⌊u^7⌋₊+1) := by
      intro s hs
      obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hs).1,
        Nat.lt_succ_of_le (Nat.le_floor hp)⟩
    have h := Finset.card_le_card hs
    simp only [Nat.card_Ico,Nat.add_sub_cancel] at h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  have hL : ((I.filter (fun s => ¬p s)).card:ℝ)≤ d := by
    apply Nat.cast_le.mpr
    exact (Finset.card_filter_le ..).trans (by simp [I,Nat.card_Ico])
  change ∑ s ∈ I, levelBudget d s ≤ _
  rw [←Finset.sum_filter_add_sum_filter_not I p]
  have he : ∑ s ∈ I.filter p, levelBudget d s = (I.filter p).card*(1/u^8) := by
    calc _ = ∑ _s ∈ I.filter p, 1/u^8 := by
              apply Finset.sum_congr rfl
              intro s hs
              exact ite_eq_left (Finset.mem_filter.mp hs).2
         _ = _ := by simp
  have hl : ∑ s ∈ I.filter (fun s => ¬p s), levelBudget d s =
      (I.filter (fun s => ¬p s)).card*(1/((d:ℝ)*u)) := by
    calc _ = ∑ _s ∈ I.filter (fun s => ¬p s), 1/((d:ℝ)*u) := by
              apply Finset.sum_congr rfl
              intro s hs
              exact ite_eq_right (Finset.mem_filter.mp hs).2
         _ = _ := by simp
  rw [he,hl]
  apply (add_le_add (mul_le_mul_of_nonneg_right hI (by positivity : 0≤1/u^8))
    (mul_le_mul_of_nonneg_right hL (by positivity : 0≤1/((d:ℝ)*u)))).trans_eq
  change _ = 2/u
  field_simp <;> ring

private theorem cutoff_tails {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let g := shortInput (escapeTreeCutoff d) (retainedWith ε c (witness hε hu).size d)
      ∀ s ∈ Finset.Ico 1 d, gaussianSample d (m d) {v | levelBudget d s < ‖randomCollisionPart g s v‖}
        ≤ ENNReal.ofReal (levelBudget d s) := by
  let P := witness hε hu
  have hdims : ∀ᶠ d : ℕ in atTop, (d:ℝ)^2/8≤ m d ∧ m d≤(d:ℝ)^2 ∧ 0< m d := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact feedback_dimensions P.endpointPrimalAdmissible
    · exact feedback_dimensions P.endpointDualAdmissible
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [scale_grows.eventually_ge_atTop 20000,hlarge.eventually_ge_atTop ((2:ℝ)^440),
      hdims,calibrated_backtrack_inputs hε hu hs fam, calibrated_short_mass_gap_linear hε hu fam,
      late_damping] with d hu0 hbig hm ⟨hd,hdm,hc,_,_,_⟩ hgap hdamp
  let u := scale d
  let T := escapeTreeCutoff d
  let f := retainedWith ε c P.size d
  let g := shortInput T f
  let γ := aspect d (m d)
  have h20 : 20000≤ u := hu0
  have hu1 : 1≤ u := by linarith
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hpow (k : ℕ) : u^k=(d:ℝ)^((k:ℝ)/1000) := scale_pow d k
  have hT : (T:ℝ)≤ u^2 := by
    rw [hpow]
    exact_mod_cast (Nat.floor_le (Real.rpow_nonneg hd0.le (1/500:ℝ)) :
      (⌊(d:ℝ)^(1/500:ℝ)⌋₊:ℝ)≤(d:ℝ)^(1/500:ℝ)) |>.trans_eq (by norm_num)
  have hK : 10000*(T+1)≤ degree ε d := by
    have h3 := mul_le_mul_of_nonneg_right h20 (by positivity : 0≤ u^2)
    have h2 := one_le_pow₀ (n:=2) hu1
    have h := (show (10000:ℝ)*((T:ℝ)+1)≤ u^3 by nlinarith only [hT,h3,h2]).trans
      ((hpow 3).le.trans ((Real.rpow_le_rpow_of_exponent_le hd1 (show ((3:ℕ):ℝ)/1000≤ exponent ε by
        unfold exponent; linarith)).trans (Nat.le_ceil _)))
    exact_mod_cast h
  have hgap' := hgap T hK
  change orderedMass γ g ≤ 1-1/(18432*((T:ℝ)+1)^3) at hgap'
  have hg : 0≤γ := by dsimp [γ,aspect]; positivity
  have hcal : (m d:ℝ)/(d:ℝ)^2=γ/2 := by dsimp [γ,aspect]; ring
  have hM : orderedMass γ g ≤ 1 := hgap'.trans (sub_le_self _ (by positivity))
  have hM0 : 0≤ orderedMass γ g := Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg hg _) (sq_nonneg _)
  have hv : leadingVariance γ g ≤ 1 := by
    dsimp only [g,f,retainedWith] at hM ⊢
    rw [shortInput_retained] at hM ⊢
    exact (retained_leadingVariance_eq _ _ _ _ hc γ).le.trans hM
  have proper (t) (ht : t∈g.support) := retained_support_proper _ _ _ _ hc t (Finset.mem_filter.mp ht).1
  have cost (t) (ht : t∈g.support) : t.cost≤ T := (Finset.mem_filter.mp ht).2
  intro _ s hsi
  change gaussianSample d (m d) {v | levelBudget d s < ‖randomCollisionPart g s v‖} ≤ _
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := (Finset.mem_Ico.mp hsi).1; omega : s≠0)
  change gaussianSample d (m d) {v | levelBudget d (n+1) < ‖randomCollisionPart g (n+1) v‖} ≤
    ENNReal.ofReal (levelBudget d (n+1))
  by_cases hh : ((n+1:ℕ):ℝ)≤ u^7
  · rw [show levelBudget d (n+1)=1/u^8 from ite_eq_left hh]
    apply early_tail hd (by linarith : 3≤ u) hpow hbig _ _ hdm hcal.le hg g proper cost hM hT hh
    · exact_mod_cast (show (d:ℝ)^2≤8*m d by linarith only [hm.1])
    · exact_mod_cast hm.2.1
  · rw [show levelBudget d (n+1)=1/((d:ℝ)*u) from ite_eq_right hh]
    cases n with
    | zero =>
      have hx := one_le_pow₀ (n:=7) hu1
      norm_num at hh
      linarith
    | succ n =>
      have hpower := hdamp n T _ hM0 hgap' hT (lt_of_not_ge hh)
      have ht := randomCollision_large_level_tail hd hm.2.2 hg hcal g proper hv hM n
        (sq_pos_of_pos hd0) hpower
      have hb := late_radius hd (by linarith only [h20] : 8≤ u) (by rw [hpow]; norm_num)
      exact (measure_mono (fun v hv => hb.1.trans_lt hv)).trans (ht.trans (ENNReal.ofReal_le_ofReal hb.2))

/-- On both calibrated samples the sum of all collision norms for the
polynomially truncated input tends to zero in probability. -/
theorem calibrated_polynomial_cutoff_escape {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    {r : ℝ} (hr : 0< r) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑ s ∈ Finset.Ico 1 d, ‖randomCollisionPart
        (shortInput (escapeTreeCutoff d) (retainedWith ε c (witness hε hu).size d)) s v‖ ≤ r) := by
  have hlim : Tendsto (fun d => 2/scale d) atTop (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop scale_grows
  apply feedback_good_of_rate (r:=fun d => ENNReal.ofReal (2/scale d)) (by simpa using ENNReal.tendsto_ofReal hlim)
  filter_upwards [hlim.eventually_le_const hr,cutoff_tails hε hu hs fam,eventually_gt_atTop (0:ℕ),
      scale_grows.eventually_ge_atTop 1] with d hsmall htail hd hu1
  let I := Finset.Ico 1 d
  let g := shortInput (escapeTreeCutoff d) (retainedWith ε c (witness hε hu).size d)
  let E := fun s => {v : Fin (m d) → Fin d → ℝ | levelBudget d s < ‖randomCollisionPart g s v‖}
  have hsum := budget_sum hd (by linarith : 0< scale d)
  apply (measure_mono (t:=⋃ s∈I,E s) ?_).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum htail).trans ?_))
  · intro v hv
    by_contra hn
    apply hv
    apply (Finset.sum_le_sum fun s hs' => le_of_not_gt (fun he => hn (Set.mem_iUnion.mpr
      ⟨s,Set.mem_iUnion.mpr ⟨hs',he⟩⟩))).trans (hsum.trans hsmall)
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => by
        unfold levelBudget; split <;> positivity)]
    exact ENNReal.ofReal_le_ofReal hsum

/-- It suffices to control the collision difference containing a tree
above the polynomial cutoff. -/
theorem escape_of_polynomial_long_difference {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (h : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let f := retainedWith ε c (witness hε hu).size d
      ∑ s ∈ Finset.Ico 2 (levels ε d), ‖randomCollisionPart f s v -
        randomCollisionPart (shortInput (escapeTreeCutoff d) f) s v‖ ≤ 1/16)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑ s ∈ Finset.Ico 2 (levels ε d), ‖randomCollisionPart
        (retainedWith ε c (witness hε hu).size d) s v‖ ≤ 1/8) := by
  apply (h.and (calibrated_polynomial_cutoff_escape hε hu hs fam (by norm_num : (0:ℝ)<1/16))).mono
  filter_upwards [levels_le_dimension hε hu] with d hd v hv
  let f := retainedWith ε c (witness hε hu).size d
  let g := shortInput (escapeTreeCutoff d) f
  let I := Finset.Ico 2 (levels ε d)
  have hsub : I ⊆ Finset.Ico 1 d := Finset.Ico_subset_Ico (by decide) (by exact_mod_cast hd)
  have hsum := Finset.sum_le_sum (s:=I) (fun s _ => (norm_sub_le _ _ :
    ‖randomCollisionPart f s v - randomCollisionPart g s v - (-randomCollisionPart g s v)‖ ≤
    ‖randomCollisionPart f s v - randomCollisionPart g s v‖+‖-randomCollisionPart g s v‖))
  simp only [sub_neg_eq_add,sub_add_cancel,norm_neg,Finset.sum_add_distrib] at hsum
  have hshort := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => norm_nonneg (randomCollisionPart g s v))
  have hlong : ∑ s ∈ I, ‖randomCollisionPart f s v-randomCollisionPart g s v‖ ≤ 1/16 := hv.1
  have hpart : ∑ s ∈ Finset.Ico 1 d, ‖randomCollisionPart g s v‖ ≤ 1/16 := hv.2
  exact hsum.trans (by linarith only [hlong,hshort,hpart])

end EllipsoidFitting.Roadmap.ShortCollision
