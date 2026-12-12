import roadmap.critical_escape_three_deficits
import roadmap.critical_escape_anchor_sparse

/-! # The signed escape terms beyond the calibrated absolute estimate

A term of deficit `z` and tail-adjusted incidence count `e` requires a
signed estimate only when `(4+e/2)κ ≥ z-1`. All smaller integer counts
admit a common absolute fourth-root exponent strictly above `κ`. At the
three remaining deficits the largest possible counts are 22, 28 and 34. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
  VerticalTailVariance HorizontalTasks
open private tree_size_le_suffix_cap third_cost_nonneg from roadmap.critical_escape_head_budget
open private eventually_power_cap from roadmap.critical_profile_escape_rate
open private escape_length_decay from roadmap.critical_escape_minimum_stratum

/-- The volume exponent and the fourth-root decay exponent may be chosen independently. -/
theorem calibrated_anchored_sparse_volume_fourth_at_scale {z k : ℕ} (hz2 : 2 ≤ z) (hz6 : z ≤ 6)
    {ε p a : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) (hκ : exponent ε < a) (ha : a < 1)
    (hbudget : (4*p+(k:ℝ)/2*a) < (z:ℝ)-1) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, anchoredSparseVolumeFourth z k d (m d) n
      (suffixVolumeCap ε d ((witness hε hu).size d)) (retainedWith ε c (witness hε hu).size d) ≤ (d:ℝ)^(-4*p) := by
  let N := fun d => suffixVolumeCap ε d ((witness hε hu).size d)
  let t := (z:ℝ)-1-(4*p+(k:ℝ)/2*a)
  have ht : 0 < t := sub_pos.mpr hbudget
  have hN := calibrated_suffix_volume_le_rpow hε hu hκ
  have hdim := eventually_power_cap (N:=N) 1 16 (by simpa only [one_mul] using ha : (1:ℝ)*a<1) hN
  filter_upwards [calibrated_profile_inputs hε hu fam,calibrated_third_cost hε hu fam,hN,hdim,
    eventually_cubic_cost_price hε hu ht multiProfileConstant] with d ⟨hd,hm,hdm,hf,hs,hv,_⟩ hM hN hdim hC n
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hNd : 16*N d ≤ d := by rw [pow_one] at hdim; exact_mod_cast hdim
  have hone : 1 ≤ N d := by apply Nat.one_le_ceil_iff.mpr; unfold wordCostBudget; positivity [witnessCutoff_pos]
  have he := sparse_anchor_stratum_fourth (n:=n) (k:=k) hd hone hm (hNd.trans hdm) hNd
    (by unfold aspect; positivity) (show (m d:ℝ)/(d:ℝ)^2 ≤ aspect d (m d)/2 by unfold aspect; apply le_of_eq; ring)
    _ hf hs hv hz2 hz6 (tree_size_le_suffix_cap ..) (third_cost_nonneg _) hM
  apply he.trans
  apply (div_le_div_of_nonneg_right (mul_le_mul hC (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hN) k)
    (by positivity) (by positivity)) (by positivity : 0 ≤ (d:ℝ)^(z-1))).trans_eq
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul hd'.le,←Real.rpow_mul_natCast hd'.le,←Real.rpow_add hd',
    ←Real.rpow_natCast (d:ℝ) (z-1),←Real.rpow_sub hd',Nat.cast_sub (by omega : 1≤ z),Nat.cast_one]
  congr 1
  dsimp only [t]; ring

/-- The absolute part of a deficit with at most `k` tail-adjusted incidences. -/
theorem calibrated_anchored_sparse_volume_fourth {z k : ℕ} (hz2 : 2 ≤ z) (hz6 : z ≤ 6)
    {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) (hκ : exponent ε < p) (hp : p < 1)
    (hbudget : (4+(k:ℝ)/2)*p < (z:ℝ)-1) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, anchoredSparseVolumeFourth z k d (m d) n
      (suffixVolumeCap ε d ((witness hε hu).size d)) (retainedWith ε c (witness hε hu).size d) ≤ (d:ℝ)^(-4*p) := by
  exact calibrated_anchored_sparse_volume_fourth_at_scale hz2 hz6 hε hu fam hκ hp (by nlinarith)

/-- The signed fourth moment over the terms outside the calibrated absolute
budget, with the four long-copy marks and the physical suffix restriction. -/
noncomputable def anchoredDenseStratum (z T : ℕ) (ε : ℝ) (d m n : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*((n+1)+2)),
    let e := multiTailAnchorExponent X.pattern (alternatingFlip 2)
    if (dimensionDeficit X.trees X.pattern).toNat=z ∧
      (everySuffixFits ε d (alternatingFlip 2) X.trees ∧ EveryCopyLong T (alternatingFlip 2) X.trees) ∧
      (z:ℝ)-1 ≤ (4+(e:ℝ)/2)*exponent ε then collisionFourthTerm d m C X else 0

/-- At the quarter schedule the only unpaid incidences have deficit two and
a tail-adjusted count between sixteen and twenty-two, inclusive. -/
theorem quarter_anchor_budget_iff {z e : ℕ} (hz2 : 2 ≤ z) (hz4 : z ≤ 4) (he : e ≤ 6*z+10) :
    (z:ℝ)-1 ≤ (4+(e:ℝ)/2)*exponent (1/4) ↔ z=2 ∧ 16 ≤ e ∧ e ≤ 22 := by
  rw [show exponent (1/4) = 1/12 by norm_num [exponent]]
  have hr : (z:ℝ)-1 ≤ (4+(e:ℝ)/2)*(1/12) ↔ 24*z ≤ e+32 := by
    constructor
    · intro h
      exact_mod_cast (show 24*(z:ℝ) ≤ (e:ℝ)+32 by linarith)
    · intro h
      have : 24*(z:ℝ) ≤ (e:ℝ)+32 := by exact_mod_cast h
      linarith
  rw [hr]
  omega

private theorem exists_anchored_cutoff {z : ℕ} (hz : 2 ≤ z) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ p : ℝ, exponent ε < p ∧ p < 1 ∧ (4+(k:ℝ)/2)*p < (z:ℝ)-1 ∧
      ∀ e ≤ 6*z+10, (4+(e:ℝ)/2)*exponent ε < (z:ℝ)-1 → e ≤ k := by
  let P (j : ℕ) := (4+(j:ℝ)/2)*exponent ε < (z:ℝ)-1
  let k := Nat.findGreatest P (6*z+10)
  have hκ : exponent ε < 1/6 := by unfold exponent; linarith
  have hz' : (2:ℝ) ≤ z := by exact_mod_cast hz
  have h0 : P 0 := by dsimp [P]; norm_num; linarith
  have hk : P k := Nat.findGreatest_spec (Nat.zero_le _) h0
  have hD : 0 < 4+(k:ℝ)/2 := by positivity
  have hb : exponent ε < ((z:ℝ)-1)/(4+k/2) := (lt_div_iff₀ hD).mpr ((mul_comm ..).trans_lt hk)
  obtain ⟨p,hlo,hup⟩ := exists_between (lt_min (by linarith : exponent ε<1) hb)
  refine ⟨k,p,hlo,(lt_min_iff.mp hup).1,(mul_comm ..).trans_lt ((lt_div_iff₀ hD).mp (lt_min_iff.mp hup).2),?_⟩
  exact fun _ he hp => Nat.le_findGreatest (P:=P) he hp

private theorem outside_budget_raw_dense {z e j : ℕ} (hz : 2 ≤ z) (hej : e ≤ j) {ε : ℝ} (hε : 0 < ε)
    (hfail : (z:ℝ)-1 ≤ (4+(e:ℝ)/2)*exponent ε) : 12*z-20 < j := by
  by_contra! h
  have hj : (e:ℝ) ≤ 12*(z:ℝ)-20 := by
    have : (e:ℝ) ≤ ((12*z-20:ℕ):ℝ) := by exact_mod_cast hej.trans h
    simpa only [Nat.cast_sub (show 20 ≤ 12*z by omega),Nat.cast_mul,Nat.cast_ofNat] using this
  have hκ : exponent ε < 1/6 := by unfold exponent; linarith
  linarith only [hfail,mul_lt_mul_of_pos_left hκ (show 0 < 4+(e:ℝ)/2 by positivity),hj]

private theorem split_signed {P B L V : Prop} [Decidable P] [Decidable B] [Decidable L] [Decidable V] (v : ℝ)
    (hLB : L → B) (hV : v≠0 → P → B → ¬L → V) :
    (if P ∧ B then v else 0) ≤ (if P ∧ L then v else 0)+(if V then |v| else 0) := by
  by_cases hv : v=0
  · simp [hv]
  by_cases h : P
  · by_cases hl : L
    · simp only [h,hl,hLB hl,true_and,ite_true]
      split_ifs <;> simp
    · by_cases hb : B
      · simpa [h,hb,hl,hV hv h hb hl] using le_abs_self v
      · simp only [h,hb,hl,true_and,ite_false,zero_add]
        split_ifs <;> positivity
  · simp only [h,false_and,ite_false,zero_add]
    split_ifs <;> positivity

private theorem head_dense_le_anchored_add_sparse {ε : ℝ} (hε : 0 < ε) {d m n z k S : ℕ} (hz : 2 ≤ z)
    (T : ℕ) (f : DerivationTree →₀ ℝ) (hs : ∀t∈f.support,t.cost ≤ S) (hn : n+2 < levels ε d)
    (hk : ∀ e ≤ 6*z+10, (4+(e:ℝ)/2)*exponent ε < (z:ℝ)-1 → e ≤ k) :
    headDenseStratum z (12*z-20) T ε d m n f ≤ anchoredDenseStratum z T ε d m n f +
      anchoredSparseVolumeFourth z k d m (n+1) (suffixVolumeCap ε d S) f := by
  unfold headDenseStratum anchoredDenseStratum anchoredSparseVolumeFourth
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro C _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro X _
  dsimp only
  let flip := alternatingFlip 2
  let e := multiTailAnchorExponent X.pattern flip
  let j := profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) flip)
  have hej : e ≤ j := Nat.sub_le ..
  simp only [←and_assoc]
  apply split_signed _ (outside_budget_raw_dense hz hej hε)
  rintro hv ⟨⟨hdz,hfit⟩,_⟩ _ hl
  have hw : dimensionDeficit X.trees X.pattern=z := by omega
  have hupper : e ≤ 6*z+10 := live_multiTailAnchorExponent_le C X hv hw
  exact ⟨⟨everySuffixFits_volume hs hn flip X.1 hfit,hdz⟩,hk e hupper (lt_of_not_ge hl)⟩

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion ProfileEscape
open private escape_length_decay from roadmap.critical_escape_minimum_stratum

/-- A signed fourth-root budget for each of the three physical escape strata
on the actual schedules, restricted by the tail-adjusted power test. -/
def ThreeAnchoredDeficits (T : ℕ → ℕ) (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∀z∈Finset.Ico 2 5, ∃b : ℕ → ℕ → ℝ,
    (∀ᶠ d : ℕ in atTop, ∀s∈Finset.Ico 2 (levels ε d), 0 ≤ b d s ∧
      anchoredDenseStratum z (T d) ε d (m d) (s-2) (retainedWith ε c S d) ≤ (b d s)^4) ∧
    Tendsto (fun d => ∑s∈Finset.Ico 2 (levels ε d), b d s) atTop (𝓝 0)

private theorem remaining_head_of_three_anchored {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) (T : ℕ → ℕ)
    (H : ThreeAnchoredDeficits T ε m c (witness hε hu).size) :
    RemainingHeadDeficits 5 T ε m c (witness hε hu).size := by
  let S := (witness hε hu).size
  let f := retainedWith ε c S
  have per (z : ℕ) (hz : z∈Finset.Ico 2 5) : ∃b : ℕ → ℕ → ℝ,
      (∀ᶠ d : ℕ in atTop, ∀s∈Finset.Ico 2 (levels ε d), 0 ≤ b d s ∧
        headDenseStratum z (12*z-20) (T d) ε d (m d) (s-2) (f d) ≤ (b d s)^4) ∧
      Tendsto (fun d => ∑s∈Finset.Ico 2 (levels ε d), b d s) atTop (𝓝 0) := by
    obtain ⟨hz2,hz5⟩ := Finset.mem_Ico.mp hz
    obtain ⟨k,p,hκ,hp,hbudget,hk⟩ := exists_anchored_cutoff hz2 hε
    obtain ⟨b,hb,hlim⟩ := H z hz
    refine ⟨fun d s => b d s+(d:ℝ)^(-p),?_,?_⟩
    · filter_upwards [hb,calibrated_anchored_sparse_volume_fourth hz2 (by omega) hε hu fam hκ hp hbudget,
        calibrated_profile_inputs hε hu fam] with d hb hpaid ⟨hd,_,_,_,hs,_,_⟩ s hloc
      obtain ⟨hb0,hb4⟩ := hb s hloc
      obtain ⟨hs2,hsJ⟩ := Finset.mem_Ico.mp hloc
      have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
      have hx := Real.rpow_nonneg hd'.le (-p)
      refine ⟨add_nonneg hb0 hx,(head_dense_le_anchored_add_sparse (m:=m d) hε hz2 (T d) (f d) hs (by omega : s-2+2< levels ε d) hk).trans ?_⟩
      apply (add_le_add hb4 (hpaid (s-2+1))).trans
      rw [show (d:ℝ)^(-4*p) = ((d:ℝ)^(-p))^4 by rw [←Real.rpow_mul_natCast hd'.le]; congr 1; ring]
      nlinarith only [mul_nonneg (pow_nonneg hb0 3) hx,mul_nonneg (sq_nonneg (b d s)) (sq_nonneg ((d:ℝ)^(-p))),
        mul_nonneg hb0 (pow_nonneg hx 3)]
    · simp only [Finset.sum_add_distrib]
      simpa only [add_zero] using hlim.add (escape_length_decay hε hu hκ)
  let b (z : ℕ) := if hz : z∈Finset.Ico 2 5 then (per z hz).choose else (fun _ _ => 0)
  apply remaining_head_deficits_of_separate (by decide : 5≤6) T ε m S c b
  · intro z hz
    simpa only [b,dite_eq_left hz] using (per z hz).choose_spec.1
  · intro z hz
    simpa only [b,dite_eq_left hz] using (per z hz).choose_spec.2

/-- The critical window follows from the low-level and vertical estimates
and the three marked signed strata outside the calibrated absolute budget. -/
theorem criticalWindow_of_three_anchored_deficits {α : ℝ} (hα : 0 ≤ α) (hpow : 57*α < 1)
    (low : OnCalibratedFamilies HorizontalTasks.SimultaneousLowGood)
    (escape : OnCalibratedFamilies (ThreeAnchoredDeficits (fun d : ℕ => ⌊(d:ℝ)^α⌋₊)))
    (base : OnCalibratedFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnCalibratedFamilies VerticalPolynomial.ReferencePairingTask) :
    ∀ ε : ℝ, 0 < ε → CriticalWindow ε := by
  apply criticalWindow_of_three_head_deficits hα hpow low _ base pairing
  intro ε hε hu hs m c fam
  exact remaining_head_of_three_anchored hε hu fam _ (escape hε hu hs fam)

end EllipsoidFitting.Roadmap
