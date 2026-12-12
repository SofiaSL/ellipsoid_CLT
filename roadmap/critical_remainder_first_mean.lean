import roadmap.critical_fluctuation_level_upper
import graph.norm.correction
import roadmap.critical_remainder_backtrack
import graph.polynomial.random_collision_mean
import roadmap.critical_window_tasks

/-!
# Critical remainder first mean

This module collects the following parts, each in its own section:

- `critical_fluctuation_short_all`: The actual short-tree collision at every location below dimension
- `critical_nonback_moment_local`: Polynomial-size trees inside the counted part of the full Wick sum
- `critical_remainder_mean`: Exact mean of the remaining collision after location one
- `critical_remainder_first_mean`: The first-location mean of the capped signed collision remainder
-/

/-! ## `critical_fluctuation_short_all` -/

section

/-! # The actual short-tree collision at every location below dimension

The marked trace bound covers initial locations. Beyond them, the short
input has deficient squared coefficient mass. This damps all three long
chains in the random collision, including the norm-weighted backtrack.
-/

open MeasureTheory Matrix Filter Topology
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
  HorizontalJoin ShortTrees FramedShape VerticalTailVariance
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
variable {d m : ℕ}
private abbrev Sample (d m : ℕ) := Fin m → Fin d → ℝ

theorem shortInput_retained (b : ℕ → ℝ) (L D S T : ℕ) :
    shortInput T (retained b L D S) = retained b L D (min S T) := by
  ext t
  change (if t.cost ≤ T then retainedCoefficient b L D S t else 0) =
    retainedCoefficient b L D (min S T) t
  by_cases hs : t.cost≤ S <;> by_cases ht : t.cost≤ T <;> simp [retainedCoefficient,hs,ht]

private theorem normTail_le_one (hd : 0< d) (hm : 0 < m) {γ : ℝ} (hg : 0≤γ)
    (f : DerivationTree →₀ ℝ) (hv : leadingVariance γ f ≤ 1) (ν : FramedShape) :
    |normTailCoefficient γ f ν d m| ≤ 1 := by
  have hr (C : Cactus.GraphClass) : 0 ≤ classBacktrackRatio ν d m C ∧ classBacktrackRatio ν d m C ≤ 1 := by
    unfold classBacktrackRatio
    exact ⟨mul_nonneg (finiteExtensionRatio_nonneg ..) (finiteExtensionRatio_nonneg ..),
      (mul_le_of_le_one_right (finiteExtensionRatio_nonneg ..) (finiteExtensionRatio_le_one hd ..)).trans (finiteExtensionRatio_le_one hm ..)⟩
  rw [normTailCoefficient,weightedCovariance_eq_classes]
  rw [leadingVariance_eq_sum_class_squares] at hv
  rw [abs_of_nonneg (Finset.sum_nonneg (fun C _ => mul_nonneg
    (mul_nonneg (Cactus.classWeight_nonneg hg _) (hr C).1) (sq_nonneg _)))]
  apply le_trans _ hv
  apply Finset.sum_le_sum
  intro C _
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Cactus.classWeight_nonneg hg _) (hr C).2) (sq_nonneg _)

private theorem weighted_failure (hd : 0< d) {γ : ℝ} (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2≤γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀ t∈f.support,Cactus.Proper t)
    {j : ℕ} (hj : 0< j) (w : FramedShape → ℝ) (hw : ∀ t, |w t|≤1) {r : ℝ} (hr : 0< r) :
    gaussianSample d m {v | r<‖weightedHorizontalWord f w j v‖} ≤
      ENNReal.ofReal (2*d*(orderedMass γ f)^j/r^2) := by
  let X := weightedHorizontalWord (d:=d) (m:=m) f w j
  let μ := gaussianSample d m
  have hi i k := ((weightedHorizontalWord_isPolyFn (d:=d) (m:=m) f w j i k).pow 2).integrable
  have hI : Integrable (fun v => frobInner (X v) (X v)) μ := by
    simp only [frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi i k
  have hsum : (∫ v,frobInner (X v) (X v) ∂μ) = ∑ i,∑ k,∫ v,(X v i k)^2 ∂μ := by
    simp only [frobInner_eq_sum,←sq]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun k _ => hi i k)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun k _ => hi i k)
  have h := TerminalChain.weighted_word_second_moment hd hg hcal f hf j hj w (by norm_num : (0:ℝ)≤1)
    (fun a => hw _)
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hE : (∫ v,frobInner (X v) (X v) ∂μ) ≤ 2*d*(orderedMass γ f)^j := by
    rw [hsum]
    simp only [X,weightedHorizontalWord_eq_sum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    linarith only [(div_le_iff₀ hd0).mp h]
  have htail := (hI.div_const (r^2)).measure_le_integral (.of_forall fun v =>
    div_nonneg (frobInner_self_nonneg _) (sq_nonneg _)) (s:={v | r<‖X v‖}) (fun v hv => by
      apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
      rw [one_mul]
      exact (pow_le_pow_left₀ hr.le (show r<‖X v‖ from hv).le 2).trans (opNorm_sq_le_frobInner _))
  rw [integral_div] at htail
  exact htail.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hE (sq_nonneg _)))

private theorem random_eq_weighted (hd : 0< d) (hm : 0 < m) {γ : ℝ}
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ) (n : ℕ) (v : Sample d m) :
    let X := weightedHorizontalWord f (fun _ => 1)
    randomCollisionPart f (n+2) v = X 1 v * X (n+2) v - X (n+3) v -
      weightedHorizontalWord f (fun t => normTailCoefficient γ f t d m) (n+1) v := by
  intro X
  have hX {j : ℕ} (hj : 0< j) : horizontalRecurrenceLevel f j v = X j v := by
    rw [horizontalRecurrenceLevel_pos f hj,evaluate_horizontal_tuple]
    simp only [X,weightedHorizontalWord_eq_sum,mul_one]
  have h := semicircleCollision_eq_three_sectors f (by omega : 0< n+2) v
  change _ = randomCollisionPart f (n+2) v + _ at h
  rw [semicircleCollision,←horizontalRecurrenceLevel_one,hX (by decide),hX (by omega),hX (by omega),
    backtrackNormCorrection,normBacktrackLevel_firstTail hd hm hcal] at h
  rw [weightedHorizontalWord_eq_sum]
  exact (eq_sub_of_add_eq h.symm).trans (by abel)

/-- A deficit in the ordered mass bounds the actual operator norm of the
random collision at large locations, with its finite backtrack included. -/
theorem randomCollision_large_level_tail (hd : 0< d) (hm : 0 < m) {γ : ℝ} (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀ t∈f.support,Cactus.Proper t)
    (hv : leadingVariance γ f≤1) (hM : orderedMass γ f≤1) (n : ℕ) {z : ℝ} (hz : 0< z)
    (hsmall : (orderedMass γ f)^(n+1) ≤ 1/z^6) :
    gaussianSample d m {v | 1/z+2/z^2 < ‖randomCollisionPart f (n+2) v‖} ≤
      ENNReal.ofReal (8*d/z^2) := by
  let M := orderedMass γ f
  let X := weightedHorizontalWord (d:=d) (m:=m) f (fun _ => 1)
  let G := weightedHorizontalWord (d:=d) (m:=m) f (fun t => normTailCoefficient γ f t d m)
  let μ := gaussianSample d m
  let b := 2*(d:ℝ)/z^2
  let H := {v | z<‖X 1 v‖}
  let E := fun j => {v | 1/z^2<‖X j v‖}
  let F := {v | 1/z^2<‖G (n+1) v‖}
  have hM0 : 0≤ M := Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg hg _) (sq_nonneg _)
  have hhead : μ H ≤ ENNReal.ofReal b := by
    apply (weighted_failure hd hg hcal.le f hf (by decide : 0<1) (fun _ => 1) (by simp) hz).trans
    apply ENNReal.ofReal_le_ofReal
    simp only [pow_one]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hM) (sq_nonneg _)
  have tail {j : ℕ} (hj : n+1≤ j) (w : FramedShape → ℝ) (hw : ∀ t, |w t|≤1) :
      μ {v | 1/z^2 < ‖weightedHorizontalWord f w j v‖} ≤ ENNReal.ofReal b := by
    apply (weighted_failure hd hg hcal.le f hf (by omega) w hw (by positivity : 0<1/z^2)).trans
    apply ENNReal.ofReal_le_ofReal
    have hM' := (pow_le_pow_of_le_one hM0 hM hj).trans hsmall
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM' (by positivity : 0≤2*(d:ℝ))) (sq_nonneg _)).trans_eq
    dsimp only [b]
    field_simp
  have he := tail (j:=n+2) (by omega) (fun _ => 1) (by simp)
  have he' := tail (j:=n+3) (by omega) (fun _ => 1) (by simp)
  have hf' := tail (j:=n+1) le_rfl _ (normTail_le_one hd hm hg f hv)
  apply (measure_mono (t:=((H ∪ E (n+2)) ∪ E (n+3)) ∪ F) ?_).trans
    ((measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add hhead he)) he')) hf').trans ?_))
  · intro v he
    by_contra hn
    have a : ‖X 1 v‖≤ z := le_of_not_gt (fun h => hn (Or.inl (Or.inl (Or.inl h))))
    have b' : ‖X (n+2) v‖≤1/z^2 := le_of_not_gt (fun h => hn (Or.inl (Or.inl (Or.inr h))))
    have c : ‖X (n+3) v‖≤1/z^2 := le_of_not_gt (fun h => hn (Or.inl (Or.inr h)))
    have e : ‖G (n+1) v‖≤1/z^2 := le_of_not_gt (fun h => hn (Or.inr h))
    have hprod := (norm_mul_le (X 1 v) (X (n+2) v)).trans (mul_le_mul a b' (norm_nonneg _) hz.le)
    have hsub := (norm_sub_le (X 1 v * X (n+2) v) (X (n+3) v)).trans (add_le_add hprod c)
    have hs := (norm_sub_le (X 1 v * X (n+2) v - X (n+3) v) (G (n+1) v)).trans (add_le_add hsub e)
    rw [show z*(1/z^2)=1/z by field_simp] at hs
    apply (not_lt_of_ge (hs.trans_eq (by ring)) : ¬ 1/z+2/z^2 < _)
    simpa only [random_eq_weighted hd hm hcal] using (show 1/z+2/z^2 < ‖randomCollisionPart f (n+2) v‖ from he)
  · have hb : 0≤ b := by dsimp [b]; positivity
    rw [← ENNReal.ofReal_add hb hb, ← ENNReal.ofReal_add (by positivity) hb, ← ENNReal.ofReal_add (by positivity) hb]
    apply ENNReal.ofReal_le_ofReal
    dsimp [b]
    exact le_of_eq (by ring)

private theorem long_power_budget {η : ℝ} (hη : 0<η) (hu : η≤1/4) (H : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, (d:ℝ)^(η/100) < (n:ℝ)+4 →
      ∀ M : ℝ, 0≤ M → M ≤ 1-1/(18432*((markedTreeCutoff η d:ℝ)+1)^3) →
        M^(n+1) ≤ 1/((d:ℝ)^H)^6 := by
  let a := η/500
  have ha : 0< a := by dsimp [a]; positivity
  let C := 6*(H:ℝ)*18432*8
  have hC : 0≤ C := by dsimp [C]; positivity
  have hl := ((isLittleO_log_rpow_atTop ha).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))).bound
    (by norm_num : (0:ℝ)<1)
  have hp := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl,hp.eventually_ge_atTop (C+4),eventually_ge_atTop (1:ℕ)] with d hl hp hd n hn M hM hgap
  let u := (d:ℝ)^a
  let t := (markedTreeCutoff η d:ℝ)+1
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hu1 : 1≤ u := Real.one_le_rpow hd1 ha.le
  have hL : Real.log d ≤ u := by
    simpa only [Function.comp_apply,Real.norm_of_nonneg (Real.log_nonneg hd1),
      Real.norm_of_nonneg (Real.rpow_nonneg hd0.le _),one_mul] using hl
  have hT : t≤2*u := by
    have ht := Nat.floor_le (mul_nonneg (show 0≤η/100 by positivity) (Real.log_nonneg hd1))
    change (markedTreeCutoff η d:ℝ) ≤ η/100*Real.log d at ht
    dsimp only [t]
    linarith only [ht,hL,hu1,mul_le_of_le_one_left (Real.log_nonneg hd1) (show η/100≤1 by linarith)]
  have hn' : u^5 < (n:ℝ)+4 := by
    rw [show η/100=a*(5:ℕ) by dsimp [a];ring,Real.rpow_mul_natCast hd0.le] at hn
    exact hn
  have hbound : 6*H*Real.log d*(18432*t^3) ≤ (n:ℝ)+1 := by
    have h₁ : 6*(H:ℝ)*Real.log d*(18432*t^3) ≤ 6*H*u*(18432*(2*u)^3) := by
      gcongr
    change C+4≤ u at hp
    have h₄ := one_le_pow₀ (n:=4) hu1
    have h₂ := mul_le_mul_of_nonneg_right hp (by positivity : 0≤ u^4)
    dsimp only [C] at h₂
    nlinarith only [h₁,h₄,h₂,hn']
  have ht0 : 0< t := by dsimp [t]; positivity
  have hdlt : (6*H*Real.log d) ≤ ((n:ℝ)+1)/(18432*t^3) := (le_div_iff₀ (by positivity)).mpr hbound
  change M ≤ 1-1/(18432*t^3) at hgap
  have hex : M ≤ Real.exp (-(1/(18432*t^3))) := by linarith only [hgap,Real.add_one_le_exp (-(1/(18432*t^3)))]
  apply (pow_le_pow_left₀ hM hex (n+1)).trans
  rw [←Real.exp_nat_mul]
  trans Real.exp (Real.log d*(-((H:ℝ)*6)))
  · apply Real.exp_le_exp.mpr
    push_cast
    linarith only [hdlt,show ((n:ℝ)+1)*(-(1/(18432*t^3))) = -(((n:ℝ)+1)/(18432*t^3)) by ring]
  · rw [←Real.rpow_def_of_pos hd0,Real.rpow_neg hd0.le,Real.rpow_mul hd0.le,Real.rpow_natCast,
      show (6:ℝ)=(6:ℕ) by norm_num,Real.rpow_natCast,one_div]

/-- On both calibrated witnesses, the same sample satisfies the short-tree
random collision bound at all locations below dimension. The exceptional
probability has arbitrary polynomial order. -/
theorem calibrated_short_collision_all {ε η : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (hs : ε≤1/4) (hη : 0<η) (hηu : η≤1/4) (A : ℕ)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c (witness hε hu).size d
      gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 d,
        (d:ℝ)^(-(1/2:ℝ)+η)/16 < ‖randomCollisionPart (shortInput (markedTreeCutoff η d) f) s v‖} ≤
          ENNReal.ofReal ((d:ℝ)^(-(A:ℝ))) := by
  let H := A+6
  have ha := (tendsto_rpow_atTop (show 0<η/100 by positivity)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [calibrated_polynomial_levels hε hu hs hη hηu (A+1) fam,
    calibrated_short_mass_gap hε hu hη hηu fam,calibrated_backtrack_inputs hε hu hs fam,
    long_power_budget hη hηu H,ha.eventually_ge_atTop 4,eventually_ge_atTop (48:ℕ)] with
    d hmark hgap ⟨hd,hm,hc,_,_,_⟩ hbudget h4 hd48
  let T := markedTreeCutoff η d
  let f := retainedWith ε c (witness hε hu).size d
  let g := shortInput T f
  let γ := aspect d (m d)
  let z := (d:ℝ)^H
  let r := (d:ℝ)^(-(1/2:ℝ)+η)/16
  let μ := gaussianSample d (m d)
  let E (s : ℕ) := {v : Sample d (m d) | r < ‖randomCollisionPart g s v‖}
  let M := orderedMass γ g
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hd48' : (48:ℝ)≤ d := by exact_mod_cast hd48
  have hd1 : 1≤(d:ℝ) := by linarith
  have hg : 0≤γ := by dsimp [γ,aspect]; positivity
  have hcal : (m d:ℝ)/(d:ℝ)^2=γ/2 := by dsimp [γ,aspect]; ring
  have hM0 : 0≤ M := Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg hg _) (sq_nonneg _)
  have hM1 : M≤1 := hgap.trans (sub_le_self _ (by positivity))
  have hv : leadingVariance γ g≤1 := by
    dsimp only [M,g,f,retainedWith] at hM1 ⊢
    rw [shortInput_retained] at hM1 ⊢
    exact (retained_leadingVariance_eq _ _ _ _ hc γ).le.trans hM1
  have proper (t) (ht : t∈g.support) := retained_support_proper _ _ _ _ hc t (Finset.mem_filter.mp ht).1
  have hz : 0< z := by dsimp [z]; positivity
  have hbe : 8*d/z^2 ≤ (d:ℝ)^(-((A+1:ℕ):ℝ)) := by
    rw [Real.rpow_neg hd0.le,Real.rpow_natCast,←one_div]
    apply (div_le_div_iff₀ (sq_pos_of_pos hz) (pow_pos hd0 _)).mpr
    rw [one_mul]
    calc 8*(d:ℝ)*(d:ℝ)^(A+1) ≤ (d:ℝ)*d*(d:ℝ)^(A+1) := by gcongr; linarith
         _ = (d:ℝ)^(A+3) := by ring
         _ ≤ z^2 := by
           dsimp only [z]
           rw [←pow_mul]
           exact pow_le_pow_right₀ hd1 (by dsimp only [H]; omega)
  have hrad : 1/z+2/z^2 ≤ r := by
    have h1 : 1≤ z := one_le_pow₀ hd1
    have hdz : (d:ℝ)^2≤ z := pow_le_pow_right₀ hd1 (by dsimp only [H]; omega)
    have hd' := one_div_le_one_div_of_le (sq_pos_of_pos hd0) hdz
    have hz' := one_div_le_one_div_of_le hz (le_self_pow₀ h1 (by decide : 2≠0))
    have hpow := Real.rpow_le_rpow_of_exponent_le hd1 (show -(1:ℝ)≤-(1/2:ℝ)+η by linarith)
    rw [Real.rpow_neg hd0.le,Real.rpow_one,←one_div] at hpow
    change _ ≤ (d:ℝ)^(-(1/2:ℝ)+η)/16
    apply le_trans _ (div_le_div_of_nonneg_right hpow (by norm_num))
    have hdiv : 3/(d:ℝ)^2 ≤ 1/(d:ℝ)/16 := by
      rw [div_div,div_le_div_iff₀ (sq_pos_of_pos hd0) (by positivity)]; nlinarith only [mul_le_mul_of_nonneg_right hd48' hd0.le]
    linarith only [hd',hz',hdiv, show 3/(d:ℝ)^2 = 3*(1/(d:ℝ)^2) by ring, show 2/z^2=2*(1/z^2) by ring]
  have hsingle (s : ℕ) (hs' : s∈Finset.Ico 1 d) : μ (E s) ≤ ENNReal.ofReal ((d:ℝ)^(-((A+1:ℕ):ℝ))) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := (Finset.mem_Ico.mp hs').1; omega : s≠0)
    by_cases h : (n:ℝ)+3 ≤ (d:ℝ)^(η/100)
    · apply le_trans _ hmark
      apply measure_mono
      intro v hv
      exact ⟨n,h,hv⟩
    · cases n with
      | zero =>
        change (4:ℝ) ≤ (d:ℝ)^(η/100) at h4
        norm_num at h
        linarith
      | succ n =>
        have hn : (d:ℝ)^(η/100)<(n:ℝ)+4 := by push_cast at h; linarith
        have hl := randomCollision_large_level_tail hd (hd.trans_le hm) hg hcal g proper hv hM1 n hz (hbudget n hn M hM0 hgap)
        exact (measure_mono (fun v (hv : v∈E (n+2)) => hrad.trans_lt hv)).trans (hl.trans (ENNReal.ofReal_le_ofReal hbe))
  let I := Finset.Ico 1 d
  apply (measure_mono (t:=⋃ s∈I,E s) ?_).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum hsingle).trans ?_))
  · rintro v ⟨s,hs',he⟩
    exact Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨hs',he⟩⟩
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    have hc : (I.card:ℝ) ≤ d := by
      apply Nat.cast_le.mpr
      simp only [I,Nat.card_Ico]
      omega
    apply (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hd0.le _)).trans_eq
    rw [show -(A:ℝ)=1+(-((A+1:ℕ):ℝ)) by push_cast; ring,Real.rpow_add hd0,Real.rpow_one]

end EllipsoidFitting.Roadmap.ShortCollision

end

/-! ## `critical_nonback_moment_local` -/

section

/-! # Polynomial-size trees inside the counted part of the full Wick sum

The unpaired-cost estimate applies to a filtered coefficient family. Its
supported diagrams embed back into the original field with exactly the
same signed coefficient. This yields a dimension-power tree cutoff on a
literal subset of the original full-support trace. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical
  ActualMixedCollision ActualOrientedIntervals MinimalMarkedWick HorizontalJoin VerticalTailVariance

open private unpairedBase_nonneg from roadmap.critical_remainder_backtrack
private abbrev Inputs (f : DerivationTree →₀ ℝ) (q n : ℕ) := SupportedOriginalWickInput f (2*q*(n+2))

private def embedInput {f : DerivationTree →₀ ℝ} {T k : ℕ}
    (X : SupportedOriginalWickInput (shortInput T f) k) : SupportedOriginalWickInput f k :=
  ⟨fun i => ⟨(X.1 i).val,(Finset.mem_filter.mp (X.1 i).property).1⟩,X.2⟩

private theorem embedInput_injective {f : DerivationTree →₀ ℝ} {T k : ℕ} :
    Function.Injective (embedInput (f:=f) (T:=T) (k:=k)) := by
  rintro ⟨w,x⟩ ⟨v,y⟩ h
  have hw : w=v := by
    funext i
    exact Subtype.ext (congrArg (fun X : SupportedOriginalWickInput f k => X.trees i) h)
  subst v
  have hh := Sigma.mk.inj h
  exact Sigma.ext rfl hh.2

private theorem embedInput_term {d m q n T : ℕ} (f : DerivationTree →₀ ℝ)
    (C : Fin (2*q) → Bool) (X : Inputs (shortInput T f) q n) :
    signedCollisionTerm d m C (embedInput X) = signedCollisionTerm d m C X := by
  have hc i : shortInput T f (X.trees i)=f (X.trees i) := by
    simp only [shortInput,Finsupp.filter_apply,(Finset.mem_filter.mp (X.1 i).property).2,ite_true]
  unfold signedCollisionTerm
  simp only [embedInput,SupportedOriginalWickInput.trees,SupportedOriginalWickInput.pattern,
    SupportedOriginalWickInput.witness] at hc ⊢
  simp_rw [hc]
  rfl

/-- The original diagrams whose trees fit T and whose selected quotient
has unpaired cost at most L per unit of deficit. -/
noncomputable def controlledDiagrams (f : DerivationTree →₀ ℝ) (d n q T L : ℕ) : Finset (Inputs f q n) :=
  ((Finset.univ : Finset (Inputs (shortInput T f) q n)).filter (smallUnpaired d T L)).image embedInput

/-- The actual absolute mass of the designated diagrams inside the full input.
T imposes no size restriction on the support of f itself. -/
theorem controlled_diagrams_mass {d m T L n q : ℕ} {γ : ℝ} (hd : 0< d) (hq : 0< q)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (hg : 1/4≤γ) (hu : γ≤3/4) (hV : orderedMass γ f≤1)
    (hbase : unpairedBase q n T L/(d:ℝ)≤1/2) (C : Fin (2*q) → Bool) :
    (∑ X ∈ controlledDiagrams f d n q T L, |signedCollisionTerm d m C X|) ≤
      2*((d:ℝ)*(unpairedBase q n T L/(d:ℝ))^q) := by
  let g := shortInput T f
  have hVg : orderedMass γ g ≤ 1 := by
    rw [orderedMass_shortInput]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun t _ _ => mul_nonneg (pow_nonneg (by linarith : 0≤γ) _) (sq_nonneg _))).trans hV
  rw [controlledDiagrams,Finset.sum_image (fun _ _ _ _ he => embedInput_injective he),Finset.sum_filter]
  simp only [embedInput_term]
  exact smallUnpaired_sector_mass hd hq g (fun t ht => hf t (Finset.mem_filter.mp ht).1)
    (fun t ht => (Finset.mem_filter.mp ht).2) hcal hg hu hVg hbase C

/-- Polynomial locations and tree sizes fit the marked budget whenever
the stated exponent includes their polynomial factors and the unpaired
logarithmic cost. -/
theorem unpaired_base_at_polynomial_sizes (q : ℕ) {a b c σ : ℝ} (hc : 0≤ c)
    (hσ : 23*a+55*c+b*Real.log 2<σ) :
    ∀ᶠ d : ℕ in atTop, ∀ n T L : ℕ, (n:ℝ)+3 ≤ (d:ℝ)^a → (T:ℝ)≤(d:ℝ)^c →
      (L:ℝ)≤ b*Real.log d → unpairedBase q n T L ≤ (d:ℝ)^σ := by
  let e := σ-(23*a+55*c+b*Real.log 2)
  have he : 0< e := sub_pos.mpr hσ
  let C := referenceMarkedMassConstant*((q:ℝ)+1)^16*5^55
  have hK := zero_le_one.trans referenceMarkedMassConstant_one_le
  have ht := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop C,eventually_ge_atTop (1:ℕ)] with d hC hd n T L hn hT hL
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hT' : 3*(T:ℝ)+2 ≤ 5*(d:ℝ)^c := by linarith only [hT,Real.one_le_rpow hd1 hc]
  have hL' : (2:ℝ)^L ≤ (d:ℝ)^(b*Real.log 2) := by
    apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hd0 _)).mp
    rw [Real.log_pow,Real.log_rpow hd0]
    nlinarith only [mul_le_mul_of_nonneg_right hL (Real.log_nonneg (by norm_num : 1≤(2:ℝ)))]
  have hfactor : referenceMarkedMassConstant*((q:ℝ)+1)^16*(3*(T:ℝ)+2)^55 ≤
      (d:ℝ)^e*((d:ℝ)^c)^55 := by
    calc _ ≤ referenceMarkedMassConstant*((q:ℝ)+1)^16*(5*(d:ℝ)^c)^55 := by gcongr
         _ ≤ _ := by
           rw [mul_pow,←mul_assoc]
           exact mul_le_mul_of_nonneg_right hC (by positivity)
  unfold unpairedBase
  apply (mul_le_mul (mul_le_mul hfactor (pow_le_pow_left₀ (by positivity) hn _) (by positivity) (by positivity))
    hL' (by positivity) (by positivity)).trans_eq
  rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_mul_natCast hd0.le,←Real.rpow_add hd0,
    ←Real.rpow_add hd0,←Real.rpow_add hd0]
  congr 1
  dsimp only [e]
  ring

/-- On the unrestricted family, the selected diagrams have the target
trace scaling for polynomial-sized trees and short unpaired quotients. -/
theorem controlled_diagrams_polynomial {a b c σ : ℝ} {q : ℕ} (hq : 0< q)
    (hc : 0≤ c) (hbgt : 23*a+55*c+b*Real.log 2<σ) (hσ : σ<1) :
    ∀ᶠ d : ℕ in atTop, ∀ (m n T L : ℕ) (γ : ℝ) (f : DerivationTree →₀ ℝ),
      (n:ℝ)+3 ≤ (d:ℝ)^a → (T:ℝ)≤(d:ℝ)^c → (L:ℝ)≤ b*Real.log d →
      (∀ t ∈ f.support, Cactus.Proper t) → (m:ℝ)/(d:ℝ)^2=γ/2 → 1/4≤γ → γ≤3/4 → orderedMass γ f≤1 →
      ∀ C : Fin (2*q) → Bool, (∑ X ∈ controlledDiagrams f d n q T L, |signedCollisionTerm d m C X|) ≤
        2*(d:ℝ)^(1+(σ-1)*q) := by
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hσ)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [unpaired_base_at_polynomial_sizes q hc hbgt, ht.eventually_le_const (by norm_num : (0:ℝ)<1/2),
    eventually_ge_atTop (1:ℕ)] with d hB hhalf hd m n T L γ f hn hT hL hf hcal hg hu hV C
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hdiv : unpairedBase q n T L/(d:ℝ) ≤ (d:ℝ)^(σ-1) := by
    simpa only [Real.rpow_sub hd0,Real.rpow_one] using div_le_div_of_nonneg_right (hB n T L hn hT hL) hd0.le
  have hhalf' : (d:ℝ)^(σ-1)≤1/2 := by simpa only [Function.comp_apply,neg_sub] using hhalf
  have hb := controlled_diagrams_mass hd hq f hf hcal hg hu hV (hdiv.trans hhalf') C
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤2)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (unpairedBase_nonneg q n T L) hd0.le) hdiv q) hd0.le).trans_eq
  rw [←Real.rpow_mul_natCast hd0.le,Real.rpow_add hd0,Real.rpow_one]

end EllipsoidFitting.Roadmap.ShortCollision

end

/-! ## `critical_remainder_mean` -/

section

/-! # Exact mean of the remaining collision after location one

Selecting trees word by word gives the ordinary horizontal recurrence of the
filtered input. Both the resulting collision and the subtracted random sector
have zero entrywise Gaussian mean at every location from two onward. -/

open Matrix MeasureTheory
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.HorizontalTasks
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin ShortTrees OriginalEstimatesProof
  ShortCollision

/-- Selecting every letter of the word by a tree predicate agrees exactly
with filtering the original finitely supported coefficient family. -/
theorem shortLevel_eq_filtered {d m : ℕ} (f : DerivationTree →₀ ℝ) (P : DerivationTree → Prop)
    (s : ℕ) (v : Fin m → Fin d → ℝ) :
    shortLevel f P s v = horizontalRecurrenceLevel (f.filter P) s v := by
  classical
  by_cases hs : s=0
  · subst s; simp [shortLevel]
  rw [horizontalRecurrenceLevel_pos _ (Nat.pos_of_ne_zero hs),evaluate_horizontal_tuple,
    shortLevel,ite_eq_right hs]
  let U := Finset.univ.filter (fun w : Fin s → f.support => ∀ i, P (w i).val)
  have hmem (t : DerivationTree) : t ∈ (f.filter P).support ↔ t ∈ f.support ∧ P t := by
    rw [Finsupp.support_filter,Finset.mem_filter]
  let e : U ≃ (Fin s → (f.filter P).support) := {
    toFun := fun w i => ⟨(w.val i).val,(hmem _).mpr ⟨(w.val i).property,(Finset.mem_filter.mp w.property).2 i⟩⟩
    invFun := fun w => ⟨fun i => ⟨(w i).val,((hmem _).mp (w i).property).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => ((hmem _).mp (w i).property).2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let A (w : Fin s → f.support) := (∏ i, f (w i).val) •
    (FramedShape.chain (List.ofFn (fun i => Cactus.encode (w i).val))).toShape.matrix v
  calc
    _ = ∑ w ∈ U, A w := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : ∀ i, P (w i).val <;> simp [A,h]
    _ = ∑ w : U, A w.val := (Finset.sum_coe_sort U A).symm
    _ = _ := by
      apply Fintype.sum_equiv e
      intro w
      change (∏ i, f ((e w) i).val) • _ = _
      have he : (∏ i, f ((e w) i).val) = ∏ i, (f.filter P) ((e w) i).val := by
        apply Finset.prod_congr rfl
        intro i _
        rw [Finsupp.filter_apply_pos _ _ (((hmem _).mp ((e w) i).property).2)]
      rw [he]
      rfl

/-- The capped recurrence is an ordinary semicircle collision for the
filtered signed input, including its finite backtrack sector. -/
theorem shortCollision_eq_filtered {d m : ℕ} (f : DerivationTree →₀ ℝ) (P : DerivationTree → Prop)
    (s : ℕ) (v : Fin m → Fin d → ℝ) :
    shortCollision f P s v = semicircleCollision (f.filter P) s v := by
  simp only [shortCollision,shortLevel_eq_filtered,horizontalRecurrenceLevel_one,semicircleCollision]

open EllipsoidFitting.Roadmap (random_poly)

/-- At each positive location, subtracting the short random sector preserves
the mean of the ordinary filtered collision. -/
theorem remainingLowCollision_mean_eq {d m s : ℕ} (hd : 0 < d) (hm : 0 < m) (hs : 1 ≤ s)
    (ε : ℝ) (f : DerivationTree →₀ ℝ) (i j : Fin d) :
    (∫ v : Fin m → Fin d → ℝ, remainingLowCollision ε f s v i j ∂gaussianSample d m) =
      collisionMean d m (f.filter (cappedTree ε d)) s i j := by
  unfold remainingLowCollision collisionMean
  simp_rw [shortCollision_eq_filtered]
  split_ifs
  · simp only [Matrix.sub_apply]
    rw [integral_sub (semicircleCollision_isPolyFn _ _ _ _).integrable
      (random_poly _ (by omega : 0< s) i j).integrable,
      randomCollisionPart_mean_eq_zero hd hm _ hs i j,sub_zero]
  · simp only [sub_zero]

/-- At the first location the entire deterministic mean is the ordinary
second bias of the filtered input. -/
theorem remainingLowCollision_first_mean {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (ε : ℝ) (f : DerivationTree →₀ ℝ) (i j : Fin d) :
    (∫ v : Fin m → Fin d → ℝ, remainingLowCollision ε f 1 v i j ∂gaussianSample d m) =
      semicircleBias d m (f.filter (cappedTree ε d)) 2 i j := by
  rw [remainingLowCollision_mean_eq hd hm (by decide : 1 ≤ 1),collisionMean_one]

/-- Exact centering of each entry of the signed low-level remainder,
including locations beyond the controlled short-cost block. -/
theorem remainingLowCollision_mean {d m s : ℕ} (hd : 0 < d) (hm : 0 < m) (hs : 2 ≤ s)
    (ε : ℝ) (f : DerivationTree →₀ ℝ) (i j : Fin d) :
    (∫ v : Fin m → Fin d → ℝ, remainingLowCollision ε f s v i j ∂gaussianSample d m)=0 := by
  rw [remainingLowCollision_mean_eq hd hm (by omega : 1 ≤ s),collisionMean_eq_zero _ _ _ hs]
  rfl

end EllipsoidFitting.Roadmap.HorizontalTasks

end

/-! ## `critical_remainder_first_mean` -/

section

/-! # The first-location mean of the capped signed collision remainder

Removing an arbitrary set of retained trees loses at most twice its ordered
squared mass in the finite backtrack coefficient. Each missing ordered pair
is charged to an excluded endpoint, and the covariance row is summed first.
-/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.HorizontalTasks
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin ShortTrees OriginalEstimatesProof
  ShortCollision BipartiteShape

/-- Entrywise Gaussian mean of the first signed remainder as an operator. -/
noncomputable def firstRemainderMean (ε : ℝ) (f : DerivationTree →₀ ℝ) (d m : ℕ) : Mat d :=
  fun i j => ∫ v : Fin m → Fin d → ℝ, remainingLowCollision ε f 1 v i j ∂gaussianSample d m

/-- At location one the exact remaining mean is the finite backtrack scalar
for the capped input, on the original Gaussian sample. -/
theorem first_remainder_mean_eq_scalar {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (ε : ℝ) (f : DerivationTree →₀ ℝ) :
    firstRemainderMean ε f d m =
      (normTerminalCoefficient (aspect d m) (f.filter (cappedTree ε d)) d m - 1) • (1 : Mat d) := by
  have hcal : (m:ℝ)/(d:ℝ)^2 = aspect d m / 2 := by unfold aspect; ring
  ext i j
  unfold firstRemainderMean
  rw [remainingLowCollision_first_mean hd hm,semicircleBias_two_eq_second_trace _ hd,
    ← normTerminalCoefficient_eq_second_trace hd hm hcal]

private theorem retained_kernel_eq_square {b : ℕ → ℝ} {L D S : ℕ} (hb : b 1 = 0)
    (γ : ℝ) {t u : DerivationTree} (ht : t ∈ (retained b L D S).support)
    (hu : u ∈ (retained b L D S).support) :
    let f := retained b L D S
    f t * f u * Cactus.leadingCovariance γ t u = (f t)^2 * Cactus.leadingCovariance γ t u := by
  intro f
  by_cases h : Nonempty (Iso (Cactus.encode t).toShape (Cactus.encode u).toShape)
  · have e : f t = f u := Cactus.retainedCoefficient_eq_of_iso
      (retained_support_proper b L D S hb t ht) (retained_support_proper b L D S hb u hu) h.some b L D S
    rw [e,pow_two]
  · have hz := Fintype.card_eq_zero_iff.mpr (show IsEmpty (Iso (Cactus.encode t).toShape
        (Cactus.encode u).toShape) from ⟨fun e => h ⟨e⟩⟩)
    simp [Cactus.leadingCovariance,hz]

/-- Deleting either endpoint of a finite backtrack costs at most twice the
excluded ordered mass for any retained family and any tree filter. -/
theorem retained_terminal_filter_loss {d m : ℕ} (hd : 0 < d) (hm : 0 < m) {γ : ℝ} (hg : 0≤γ)
    (b : ℕ → ℝ) (L D S : ℕ) (hb : b 1=0) (P : DerivationTree → Prop) :
    let f := retained b L D S
    0 ≤ normTerminalCoefficient γ f d m - normTerminalCoefficient γ (f.filter P) d m ∧
    normTerminalCoefficient γ f d m - normTerminalCoefficient γ (f.filter P) d m ≤
      2 * excludedMass γ f P := by
  classical
  intro f
  let K (t u : DerivationTree) := f t * f u * Cactus.leadingCovariance γ t u *
    classTerminalRatio d m (Cactus.graphClass u)
  let A (t u : DerivationTree) := (f t)^2 * Cactus.leadingCovariance γ t u
  have hP : ∀ t ∈ f.support, Cactus.Proper t := retained_support_proper b L D S hb
  have hw (t u : DerivationTree) (ht : t ∈ f.support) (hu : u ∈ f.support) :
      0 ≤ K t u ∧ K t u ≤ A t u ∧ K t u ≤ A u t := by
    have here := retained_kernel_eq_square hb γ ht hu
    have there := retained_kernel_eq_square hb γ hu ht
    change f t*f u*_ = _ at here
    change f u*f t*_ = _ at there
    rw [mul_comm (f u) (f t),←Cactus.leadingCovariance_symm γ t u] at there
    have hR₀ : 0 ≤ classTerminalRatio d m (Cactus.graphClass u) :=
      mul_nonneg (finiteExtensionRatio_nonneg ..) (finiteExtensionRatio_nonneg ..)
    have hR₁ : classTerminalRatio d m (Cactus.graphClass u) ≤ 1 :=
      (mul_le_of_le_one_right (finiteExtensionRatio_nonneg ..) (finiteExtensionRatio_le_one hd _ _)).trans
        (finiteExtensionRatio_le_one hm _ _)
    have hA : 0 ≤ A t u := mul_nonneg (sq_nonneg _) (Cactus.leadingCovariance_nonneg hg _ _)
    have he : K t u = A t u * classTerminalRatio d m (Cactus.graphClass u) :=
      congrArg (· * classTerminalRatio d m (Cactus.graphClass u)) here
    rw [he]
    have hL := mul_le_of_le_one_right hA hR₁
    refine ⟨mul_nonneg hA hR₀,hL,hL.trans_eq ?_⟩
    exact here.symm.trans (there.trans (congrArg ((f u)^2 * ·) (Cactus.leadingCovariance_symm γ t u)))
  let B (t u : DerivationTree) := if P t then 0 else A t u
  have hB : ∑ t ∈ f.support, ∑ u ∈ f.support, B t u ≤ excludedMass γ f P := by
    unfold excludedMass
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro t _
    by_cases h : P t
    · simp [B,h]
    · simpa [B,h,A,← Finset.mul_sum,mul_comm ((f t)^2), Finset.sum_mul] using
        mul_le_mul_of_nonneg_left (Cactus.leadingCovariance_row_le hg t f.support hP) (sq_nonneg (f t))
  have he : normTerminalCoefficient γ f d m - normTerminalCoefficient γ (f.filter P) d m =
      ∑ t ∈ f.support, ∑ u ∈ f.support, (if P t ∧ P u then 0 else K t u) := by
    unfold normTerminalCoefficient weightedCovariance
    rw [Finsupp.support_filter,Finset.sum_filter,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases htP : P t
    · simp only [htP,ite_true,true_and,Finset.sum_filter,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro u hu
      by_cases huP : P u <;> simp [K,htP,huP]
    · simp [htP,K]
  rw [he]
  refine ⟨Finset.sum_nonneg fun t ht => Finset.sum_nonneg fun u hu => by
    split_ifs <;> simp_all [(hw t u ht hu).1],?_⟩
  calc
    _ ≤ ∑ t ∈ f.support, ∑ u ∈ f.support, (B t u + B u t) := by
      apply Finset.sum_le_sum
      intro t ht
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨_,h1,h2⟩ := hw t u ht hu
      by_cases h : P t <;> by_cases h' : P u <;> simp [B,h,h',h1,h2]
      exact h1.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Cactus.leadingCovariance_nonneg hg _ _)))
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f:=fun t u => B u t),two_mul]
      exact add_le_add hB hB

open private calibrated_backtrack_inputs from roadmap.critical_window_construction

/-- The full first-location bias on either calibrated schedule costs
O(1/d), with the additional loss from capping bounded by 20/d^80. -/
theorem calibrated_first_remainder_mean_bound {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    ∀ᶠ d : ℕ in atTop,
      ‖firstRemainderMean ε (retainedWith ε c S d) d (m d)‖ ≤
        (1+7*300000000)/(d:ℝ) + 20/(d:ℝ)^80 := by
  intro S
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,calibrated_excluded_mass hε hu fam]
    with d ⟨hd,hdm,hc,hV,hU,hM⟩ hcap
  let f := retainedWith ε c S d
  let γ := aspect d (m d)
  let g := f.filter (cappedTree ε d)
  have hg : 0 ≤ γ := by dsimp [γ,aspect]; positivity
  have hm := hd.trans_le hdm
  have hl := retained_terminal_filter_loss hd hm hg (c d) (degree ε d) (12*degree ε d+2)
    (S d) hc (cappedTree ε d)
  change 0 ≤ normTerminalCoefficient γ f d (m d) - normTerminalCoefficient γ g d (m d) ∧
    normTerminalCoefficient γ f d (m d) - normTerminalCoefficient γ g d (m d) ≤
      2*excludedMass γ f (cappedTree ε d) at hl
  have hb := Backtrack.coefficient_loss hd hdm hg (c d) (degree ε d) (12*degree ε d+2)
    (S d) hc 0 1 hV hU
  change |normTerminalCoefficient γ f d (m d)-1| ≤ _ at hb
  have hfb : |normTerminalCoefficient γ f d (m d)-1| ≤ (1+7*300000000)/(d:ℝ) := by
    apply hb.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d))
    norm_num
    change FiniteForcing.costMoment _ (retained _ _ _ _) ≤ _ at hM
    linarith only [hM]
  have hdiff : |normTerminalCoefficient γ g d (m d)-normTerminalCoefficient γ f d (m d)| ≤ 20/(d:ℝ)^80 := by
    rw [abs_sub_comm,abs_of_nonneg hl.1]
    apply hl.2.trans
    change excludedMass γ f (cappedTree ε d) ≤ _ at hcap
    exact (mul_le_mul_of_nonneg_left hcap (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  rw [first_remainder_mean_eq_scalar hd hm,norm_smul,norm_one,mul_one,Real.norm_eq_abs]
  exact (abs_sub_le (normTerminalCoefficient γ g d (m d)) (normTerminalCoefficient γ f d (m d)) 1).trans
    ((add_le_add hdiff hfb).trans_eq (add_comm ..))

/-- The deterministic first-location mean fits any fixed fraction of the tail scale. -/
theorem calibrated_first_remainder_mean_fits_fixed {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (A : ℝ) (hA : 0 < A) :
    let S := (witness hε hu).size
    ∀ᶠ d : ℕ in atTop, ‖firstRemainderMean ε (retainedWith ε c S d) d (m d)‖ ≤
      (d:ℝ)^(-(1/2:ℝ)+ε/8)/A := by
  intro S
  have hg := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  let C : ℝ := 1+7*300000000+20
  filter_upwards [calibrated_first_remainder_mean_bound hε hu hs fam,hg.eventually_ge_atTop (A*C),
      eventually_ge_atTop (1:ℕ)] with d h hh hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have h80 : (d:ℝ) ≤ (d:ℝ)^80 := by
    simpa only [pow_one] using pow_le_pow_right₀ hd1 (show 1 ≤ 80 by decide)
  have hb : (1+7*300000000)/(d:ℝ) + 20/(d:ℝ)^80 ≤ C/d := by
    unfold C
    rw [add_div (1+7*300000000:ℝ) 20]
    exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 20) hd0 h80) _
  have he : (d:ℝ)^(-(1/2:ℝ))*(d:ℝ) = (d:ℝ)^(1/2:ℝ) := by
    convert (Real.rpow_add hd0 (-(1/2):ℝ) 1).symm using 1 <;> norm_num
  have hf : C / (d:ℝ) ≤ (d:ℝ)^(-(1/2:ℝ))/A := by
    apply (div_le_iff₀ hd0).mpr
    change A*C ≤ (d:ℝ)^(1/2:ℝ) at hh
    rw [div_mul_eq_mul_div,he]
    exact (le_div_iff₀ hA).mpr (by simpa only [mul_comm] using hh)
  exact (h.trans (hb.trans hf)).trans (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hd1 (show -(1/2:ℝ) ≤ -(1/2)+ε/8 by linarith)) hA.le)

/-- The first-location mean fits half the radius in the low-level remainder tail. -/
theorem calibrated_first_remainder_mean_fits {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    ∀ᶠ d : ℕ in atTop, ‖firstRemainderMean ε (retainedWith ε c S d) d (m d)‖ ≤
      (d:ℝ)^(-(1/2:ℝ)+ε/8)/64 :=
  calibrated_first_remainder_mean_fits_fixed hε hu hs fam 64 (by norm_num)

end EllipsoidFitting.Roadmap.HorizontalTasks

end
