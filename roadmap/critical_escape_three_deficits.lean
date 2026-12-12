import roadmap.critical_escape_anchor_fourth
import roadmap.critical_escape_marked_window

/-! # The critical window from three signed escape deficits

A pin at a tail boundary saves one placement power. At deficit five the
remaining volume costs at most twenty powers, so each full localized fourth
moment is at most `d^(-2/3)`. The marked signed escape hypotheses are then
needed only at deficits two, three, and four. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
  VerticalTailVariance HorizontalTasks
open private tree_size_le_suffix_cap third_cost_nonneg from roadmap.critical_escape_head_budget
open private eventually_power_cap from roadmap.critical_profile_escape_rate
open private escape_length_decay from roadmap.critical_escape_minimum_stratum

/-- The volume and fourth-root exponents may differ. Taking the volume
exponent strictly between the degree exponent and `p` allows equality
in the budget `(3z+9)p ≤ z-1`. -/
theorem calibrated_volume_stratum_fourth_with_tail_anchors {z : ℕ} (hz2 : 2 ≤ z) (hz6 : z ≤ 6)
    {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) (hκ : exponent ε < p)
    (hp : (3*(z:ℝ)+9)*p ≤ (z:ℝ)-1) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, volumeStratumFourth z d (m d) n
      (suffixVolumeCap ε d ((witness hε hu).size d)) (retainedWith ε c (witness hε hu).size d) ≤ (d:ℝ)^(-4*p) := by
  obtain ⟨q,hκq,hqp⟩ := exists_between hκ
  let N := fun d => suffixVolumeCap ε d ((witness hε hu).size d)
  let k := 6*z+10
  let t := (z:ℝ)-1-((k:ℝ)/2*q+4*p)
  have hpos : 0 < 3*(z:ℝ)+5 := by positivity
  have hkp : (k:ℝ)/2 = 3*z+5 := by dsimp only [k]; push_cast; ring
  have ht : 0 < t := by
    dsimp only [t]; rw [hkp]; linarith only [hp,mul_lt_mul_of_pos_left hqp hpos]
  have hq1 : q < 1 := by interval_cases z <;> norm_num at hp <;> linarith
  have hN := calibrated_suffix_volume_le_rpow hε hu hκq
  have hdim := eventually_power_cap (N:=N) 1 16 (by simpa only [one_mul] using hq1 : (1:ℝ)*q<1) hN
  filter_upwards [calibrated_profile_inputs hε hu fam,calibrated_third_cost hε hu fam,hN,hdim,
    eventually_cubic_cost_price hε hu ht anchorProfileConstant] with d ⟨hd,hm,hdm,hf,hs,hv,_⟩ hM hN hdim hC n
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hNd : 16*N d ≤ d := by rw [pow_one] at hdim; exact_mod_cast hdim
  have hone : 1 ≤ N d := by apply Nat.one_le_ceil_iff.mpr; unfold wordCostBudget; positivity [witnessCutoff_pos]
  have he := volume_stratum_fourth_with_tail_anchors (n:=n) hd hone hm (hNd.trans hdm) hNd (by unfold aspect; positivity)
    (show (m d:ℝ)/(d:ℝ)^2 ≤ aspect d (m d)/2 by unfold aspect; apply le_of_eq; ring)
    _ hf hs hv hz2 hz6 (tree_size_le_suffix_cap ..) (third_cost_nonneg _) hM
  apply he.trans
  apply (div_le_div_of_nonneg_right (mul_le_mul hC (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hN) k)
    (by positivity) (by positivity)) (by positivity : 0 ≤ (d:ℝ)^(z-1))).trans_eq
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul hd'.le,←Real.rpow_mul_natCast hd'.le,←Real.rpow_add hd',
    ←Real.rpow_natCast (d:ℝ) (z-1),←Real.rpow_sub hd',Nat.cast_sub (by omega : 1≤ z),Nat.cast_one]
  congr 1
  dsimp only [t]; ring

/-- Every positive calibrated endpoint pays the full localized fifth
deficit with fourth-root exponent up to and including one sixth. -/
theorem calibrated_fifth_volume_fourth {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hκ : exponent ε < p) (hp : p ≤ 1/6) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, volumeStratumFourth 5 d (m d) n
      (suffixVolumeCap ε d ((witness hε hu).size d)) (retainedWith ε c (witness hε hu).size d) ≤ (d:ℝ)^(-4*p) := by
  apply calibrated_volume_stratum_fourth_with_tail_anchors (by decide) (by decide) hε hu fam hκ
  norm_num; linarith

/-- Uniform absolute fifth-deficit fourth moment `d^(-2/3)` over all word lengths. -/
theorem calibrated_fifth_volume_fourth_endpoint {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, volumeStratumFourth 5 d (m d) n
      (suffixVolumeCap ε d ((witness hε hu).size d)) (retainedWith ε c (witness hε hu).size d) ≤ (d:ℝ)^(-(2/3):ℝ) := by
  have H := calibrated_fifth_volume_fourth (p:=1/6) hε hu fam (by unfold exponent; linarith) le_rfl
  norm_num at H ⊢
  exact H

/-- The sum of the actual fourth roots of all localized fifth-deficit moments
along the calibrated escape levels converges to zero. -/
theorem calibrated_fifth_volume_fourth_roots {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    Tendsto (fun d : ℕ => ∑s∈Finset.Ico 2 (levels ε d),
      (volumeStratumFourth 5 d (m d) (s-2+1) (suffixVolumeCap ε d ((witness hε hu).size d))
        (retainedWith ε c (witness hε hu).size d))^(1/4:ℝ)) atTop (𝓝 0) := by
  have hκ : exponent ε < 1/6 := by unfold exponent; linarith
  apply squeeze_zero' (.of_forall fun d => Finset.sum_nonneg fun s _ =>
    Real.rpow_nonneg (volumeStratumFourth_nonneg ..) _) _ (escape_length_decay hε hu hκ)
  filter_upwards [calibrated_fifth_volume_fourth_endpoint hε hu fam] with d hd
  apply Finset.sum_le_sum
  intro s _
  apply (Real.rpow_le_rpow (volumeStratumFourth_nonneg ..) (hd (s-2+1)) (by norm_num : (0:ℝ)≤1/4)).trans_eq
  rw [←Real.rpow_mul (Nat.cast_nonneg d)]
  congr 1; ring

/-- A marked signed stratum is dominated by the full absolute Wick sum
once the suffix condition is converted to its realized group-volume cap. -/
theorem head_dense_stratum_le_volume {ε : ℝ} {d m n S : ℕ} (z k T : ℕ) (f : DerivationTree →₀ ℝ)
    (hcut : ∀t∈f.support,t.cost ≤ S) (hn : n+2 < levels ε d) :
    headDenseStratum z k T ε d m n f ≤ volumeStratumFourth z d m (n+1) (suffixVolumeCap ε d S) f := by
  unfold headDenseStratum volumeStratumFourth
  apply Finset.sum_le_sum
  intro C _
  apply Finset.sum_le_sum
  intro X _
  split_ifs with h h' h'
  · exact le_abs_self _
  · exact (h' ⟨everySuffixFits_volume hcut hn (alternatingFlip 2) X.1 h.2.1.1,h.1⟩).elim
  · exact abs_nonneg _
  · exact le_rfl

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion ProfileEscape
open private escape_length_decay from roadmap.critical_escape_minimum_stratum

/-- Include one further signed stratum in a fourth-root budget by using its
uniform absolute volume estimate. The existing signed budgets are preserved
at the lower deficits. -/
theorem remaining_head_deficits_succ_of_volume {z : ℕ} (hz : 2 ≤ z)
    {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) (hκ : exponent ε < p)
    (hprice : ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, volumeStratumFourth z d (m d) n
      (suffixVolumeCap ε d ((witness hε hu).size d)) (retainedWith ε c (witness hε hu).size d) ≤ (d:ℝ)^(-4*p))
    (T : ℕ → ℕ) (H : RemainingHeadDeficits z T ε m c (witness hε hu).size) :
    RemainingHeadDeficits (z+1) T ε m c (witness hε hu).size := by
  obtain ⟨b,hb,hlim⟩ := H
  refine ⟨fun d s => b d s+(d:ℝ)^(-p),?_,?_⟩
  · filter_upwards [hb,hprice,calibrated_profile_inputs hε hu fam] with d hb hrate ⟨hd,_,_,_,hs,_,_⟩ s hloc
    obtain ⟨hb0,hb4⟩ := hb s hloc
    obtain ⟨hs2,hsJ⟩ := Finset.mem_Ico.mp hloc
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    have hx := Real.rpow_nonneg hd'.le (-p)
    refine ⟨add_nonneg hb0 hx,?_⟩
    unfold headDenseFourth at hb4 ⊢
    rw [Finset.sum_Ico_succ_top hz]
    have he := (head_dense_stratum_le_volume (m:=m d) z (12*z-20) (T d) _ hs (by omega : s-2+2 < levels ε d)).trans
      (hrate (s-2+1))
    apply (add_le_add hb4 he).trans
    rw [show (d:ℝ)^(-4*p) = ((d:ℝ)^(-p))^4 by rw [←Real.rpow_mul_natCast hd'.le]; congr 1; ring]
    nlinarith only [mul_nonneg (pow_nonneg hb0 3) hx,mul_nonneg (sq_nonneg (b d s)) (sq_nonneg ((d:ℝ)^(-p))),
      mul_nonneg hb0 (pow_nonneg hx 3)]
  · simp only [Finset.sum_add_distrib]
    simpa only [add_zero] using hlim.add (escape_length_decay hε hu hκ)

/-- At a fixed calibrated schedule the required signed strata stop immediately
below `q` whenever the degree exponent is below `(q-1)/(3q+9)`. -/
theorem calibrated_escape_of_remaining_anchored_deficits {q : ℕ} (hq2 : 2 ≤ q) (hq6 : q ≤ 6)
    {ε α : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hα : 0 ≤ α) (hpow : 57*α < 1) (hκ : (3*(q:ℝ)+9)*exponent ε < (q:ℝ)-1)
    (H : RemainingHeadDeficits q (fun d : ℕ => ⌊(d:ℝ)^α⌋₊) ε m c (witness hε hu).size) :
    RandomEscapeGood ε m c (witness hε hu).size := by
  let T := fun d : ℕ => ⌊(d:ℝ)^α⌋₊
  have hden : 0<3*(q:ℝ)+9 := by positivity
  obtain ⟨p,hlo,hup⟩ := exists_between (lt_min (by unfold exponent; linarith : exponent ε < 1/6)
    ((lt_div_iff₀ hden).mpr ((mul_comm ..).trans_lt hκ)))
  obtain ⟨hp6,hp⟩ := lt_min_iff.mp hup
  have lift (r : ℕ) (hr : q ≤ r) : r ≤ 6 → RemainingHeadDeficits r T ε m c (witness hε hu).size := by
    induction r,hr using Nat.le_induction with
    | base => exact fun _ => H
    | succ z hz ih =>
      intro hb
      have hzq : (q:ℝ) ≤ z := by exact_mod_cast hz
      have hh : (3*(z:ℝ)+9)*p ≤ (z:ℝ)-1 := by
        nlinarith only [(lt_div_iff₀ hden).mp hp, mul_nonneg (sub_nonneg.mpr hzq) (show 0 ≤ 1-3*p by linarith)]
      exact remaining_head_deficits_succ_of_volume (hq2.trans hz) hε hu fam hlo
        (calibrated_volume_stratum_fourth_with_tail_anchors (hq2.trans hz) (by omega) hε hu fam hlo hh) T (ih (by omega))
  apply calibrated_escape_of_remaining_head_deficits (q:=6) (by decide) (by decide) hε hu hs fam hα hpow _ (lift 6 hq6 le_rfl)
  unfold exponent
  norm_num
  linarith

/-- On both calibrated samples only the three marked, signed escape strata at
deficits two, three, and four require further estimates for the critical window. -/
theorem criticalWindow_of_three_head_deficits {α : ℝ} (hα : 0 ≤ α) (hpow : 57*α < 1)
    (low : OnCalibratedFamilies HorizontalTasks.SimultaneousLowGood)
    (escape : OnCalibratedFamilies (RemainingHeadDeficits 5 (fun d : ℕ => ⌊(d:ℝ)^α⌋₊)))
    (base : OnCalibratedFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnCalibratedFamilies VerticalPolynomial.ReferencePairingTask) :
    ∀ ε : ℝ, 0 < ε → CriticalWindow ε := by
  apply criticalWindow_of_random_escape_tasks low _ base pairing
  intro τ hτ hu hs m c fam
  apply calibrated_escape_of_remaining_anchored_deficits (q:=5) (by decide) (by decide)
    hτ hu hs fam hα hpow _ (escape hτ hu hs fam)
  unfold exponent
  norm_num
  linarith

end EllipsoidFitting.Roadmap
