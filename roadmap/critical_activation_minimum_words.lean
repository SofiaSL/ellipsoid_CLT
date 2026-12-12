import roadmap.critical_quarter_collision_energy
import roadmap.critical_escape_centered_head_payment
import roadmap.critical_escape_deficit_thresholds
import roadmap.critical_escape_marked_suffix

/-! # Fourth moments for activation up to the minimum-deficit tree words

On the seven-fourths schedule the contribution of every deficit above two
is bounded by twice the dimension to the power −11/10. This holds at every
location, both for the localized collision and for its long-tree remainder. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
  HorizontalTasks ShortCollision
open private eventually_power_cap from roadmap.critical_profile_escape_rate
open private eventually_scaled_power from roadmap.critical_escape_minimum_stratum
open private initial_volume_of_cutoff from roadmap.critical_escape_uncentered_edge

private theorem volume_tail_four_at_scale {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hκ : exponent ε < 7/80) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, volumeTailFourth 4 d (m d) n
      (suffixVolumeCap ε d ((witness hε hu).size d)) (retainedWith ε c (witness hε hu).size d) ≤ (d:ℝ)^(-(11/10:ℝ)) := by
  let N := fun d => suffixVolumeCap ε d ((witness hε hu).size d)
  let B := recoveredProfileConstant
  let C := (2:ℝ)^(4-2:ℕ)*B^(4+3)
  have hB : 0 ≤ B := by unfold B recoveredProfileConstant; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hN := calibrated_suffix_volume_le_rpow hε hu hκ
  have hdim := eventually_power_cap (N:=N) 1 16 (by norm_num : (1:ℝ)*(7/80)<1) hN
  have hcap := eventually_power_cap (N:=N) 4 (2*B) (by norm_num : (4:ℝ)*(7/80)<1) hN
  have hrate := eventually_scaled_power (X:=N) (2*C) (3*4+9) (4-1) (b:=-(11/10:ℝ)) (by norm_num) hN
  filter_upwards [calibrated_profile_inputs hε hu fam,hdim,hcap,hrate] with d inputs hdN hc h n
  obtain ⟨hd,hm,hdm,hf,hs,hv,_⟩ := inputs
  have hdN' : 16*N d ≤ d := by rw [pow_one] at hdN; exact_mod_cast hdN
  have hnone : 1 ≤ N d := by apply Nat.one_le_ceil_iff.mpr; unfold wordCostBudget; positivity [witnessCutoff_pos]
  let A := C*(N d:ℝ)^(3*4+9)/(d:ℝ)^(4-1:ℕ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  apply (volume_fourth_of_sorted_strata (q:=4) (r:=2) (n:=n) hd _ hs (by decide) hA ?_).trans
    ((show 2*A=(2*C)*(N d:ℝ)^(3*4+9)/(d:ℝ)^(4-1:ℕ) by dsimp only [A]; ring).trans_le h)
  intro z hz
  exact volume_sorted_geometric_from hd hnone hm (hdN'.trans hdm) hdN' (by unfold aspect; positivity)
    (show (m d:ℝ)/(d:ℝ)^2 ≤ aspect d (m d)/2 by unfold aspect; apply le_of_eq; ring)
    _ hf hv hc (by decide) (by decide) hz

/-- The full absolute volume-localized fourth trace at deficits at least three
is negligible at the fourth power of the inverse-cube activation scale. -/
theorem calibrated_activation_higher_fourth {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hκ : exponent ε < 7/80) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, volumeTailFourth 3 d (m d) n
      (suffixVolumeCap ε d ((witness hε hu).size d)) (retainedWith ε c (witness hε hu).size d) ≤ 2*(d:ℝ)^(-(11/10:ℝ)) := by
  have h3 := calibrated_neighbor_sparse_volume_fourth_at_scale (z:=3) (k:=6*3+2) (by decide) (by decide)
    hε hu fam hκ (by norm_num) (p:=11/40) (by norm_num)
  filter_upwards [h3,volume_tail_four_at_scale hε hu fam hκ] with d hb ht n
  let f := retainedWith ε c (witness hε hu).size d
  let N := suffixVolumeCap ε d ((witness hε hu).size d)
  have he : volumeTailFourth 3 d (m d) n N f =
      volumeStratumFourth 3 d (m d) n N f + volumeTailFourth 4 d (m d) n N f := by
    unfold volumeStratumFourth volumeTailFourth
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C _
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro X _
    by_cases hv : everyGroupVolume N (alternatingFlip 2) X.trees
    · by_cases hz : (dimensionDeficit X.trees X.pattern).toNat = 3
      · simp [hv,hz]
      · by_cases hh : 4 ≤ (dimensionDeficit X.trees X.pattern).toNat
        · simp [hv,hz,hh,show 3 ≤ (dimensionDeficit X.trees X.pattern).toNat by omega]
        · simp [hv,hz,hh,show ¬3 ≤ (dimensionDeficit X.trees X.pattern).toNat by omega]
    · simp [hv]
  have hb' := hb n
  rw [show -4*(11/40:ℝ) = -(11/10:ℝ) by norm_num] at hb'
  rw [he,volume_stratum_eq_head_payment (by decide : 0 < 3),two_mul]
  exact add_le_add hb' (ht n)

/-- At location one only the optional long-tree mask is present. Later locations
also restrict the suffix cost separately in each of the four oriented copies. -/
def activationWordMask (ε : ℝ) (d : ℕ) (T : Option ℕ) :
    (n : ℕ) → (Fin (4*(n+2)) → DerivationTree) → Prop
  | 0, ts => ∀ t ∈ T, EveryCopyLong t (alternatingFlip 2) ts
  | _n+1, ts => everySuffixFits ε d (alternatingFlip 2) ts ∧ ∀ t ∈ T, EveryCopyLong t (alternatingFlip 2) ts

/-- The explicit signed tree-word sum left at location s=n+1, with all Wick
witnesses and sectors already summed into physical label and pairing factors. -/
noncomputable def activationMinimumWords (ε : ℝ) (d m n : ℕ) (T : Option ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  selectedMinimumWordSum d m f (n:=n) (fun w p => activationWordMask ε d T n (fun i => (w i).val) ∧
    (dimensionDeficit (fun i => (w i).val) p).toNat = 2)

private theorem minimum_words_eq_wick {n d m : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    (M : ∀ w : Fin (4*(n+2)) → f.support, TraceOverlapPattern (Shapes (fun i => (w i).val)) → Prop)
    (hM : ∀ w p, M w p → (dimensionDeficit (fun i => (w i).val) p).toNat = 2) :
    selectedMinimumWordSum d m f M = ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if M X.1 X.pattern then collisionFourthTerm d m C X else 0 := by
  rw [minimum_fourth_eq_pattern_sum (m:=m) hd f M hM]
  unfold selectedMinimumWordSum
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> simp only [mul_assoc,mul_zero]

private theorem masked_fourth_sub_minimum {n d m N : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    (P : (Fin (4*(n+2)) → DerivationTree) → Prop)
    (hV : ∀ w : Fin (4*(n+2)) → f.support, P (fun i => (w i).val) →
      everyGroupVolume N (alternatingFlip 2) (fun i => (w i).val)) :
    |(∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if P X.trees then collisionFourthTerm d m C X else 0) -
      selectedMinimumWordSum d m f (n:=n) (fun w p => P (fun i => (w i).val) ∧
        (dimensionDeficit (fun i => (w i).val) p).toNat = 2)| ≤ volumeTailFourth 3 d m n N f := by
  let M := fun (w : Fin (4*(n+2)) → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val))) =>
    P (fun i => (w i).val) ∧ (dimensionDeficit (fun i => (w i).val) p).toNat = 2
  have he := minimum_words_eq_wick (m:=m) hd f M (fun _ _ h => h.2)
  rw [he,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun C _ => ?_)
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun X _ => ?_)
  by_cases hw : collisionFourthTerm d m C X = 0
  · simp [hw]
  have hz := collisionFourthTerm_deficit hd C X hw
  by_cases h : P X.trees
  · have hv : everyGroupVolume N (alternatingFlip 2) X.trees := hV X.1 h
    by_cases h₂ : (dimensionDeficit X.trees X.pattern).toNat=2
    · have hm : M X.1 X.pattern := ⟨h,h₂⟩
      simp [h,hm,h₂]
    · have hm : ¬M X.1 X.pattern := fun h => h₂ h.2
      simp [h,hm,hv,show 3 ≤ (dimensionDeficit X.trees X.pattern).toNat by omega]
  · have hm : ¬M X.1 X.pattern := fun hp => h hp.1
    simp only [h,hm,ite_false,sub_zero,abs_zero]
    split_ifs <;> positivity

private theorem mask_volume {ε : ℝ} {d n S : ℕ} (f : DerivationTree →₀ ℝ) (T : Option ℕ)
    (hS : ∀ t ∈ f.support, t.cost ≤ S) (hJ : n+1 < levels ε d)
    (w : Fin (4*(n+2)) → f.support) (h : activationWordMask ε d T n (fun i => (w i).val)) :
    everyGroupVolume (suffixVolumeCap ε d S) (alternatingFlip 2) (fun i => (w i).val) := by
  cases n with
  | zero => exact initial_volume_of_cutoff hS w
  | succ n => exact everySuffixFits_volume hS hJ _ w h.1

/-- The actual localized fourth trace differs from its signed minimum-deficit word
sum by at most twice d^(-11/10), throughout the full escape horizon. -/
theorem calibrated_activation_fourth_sub_words {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hκ : exponent ε < 7/80) :
    ∀ᶠ d : ℕ in atTop, ∀ n, n+1 < levels ε d →
      let f := retainedWith ε c (witness hε hu).size d
      |(∫ v : Fin (m d) → Fin d → ℝ, let A := gramLocalizedCollision ε f (n+1) v
        ((A*A.transpose)^2).trace ∂gaussianSample d (m d)) - activationMinimumWords ε d (m d) n none f| ≤
          2*(d:ℝ)^(-(11/10:ℝ)) := by
  filter_upwards [calibrated_activation_higher_fourth hε hu fam hκ,calibrated_profile_inputs hε hu fam]
    with d hh ⟨hd,_,_,_,hcut,_,_⟩ n hJ f
  apply le_trans _ (hh n)
  apply le_trans (le_of_eq _) (masked_fourth_sub_minimum hd f (activationWordMask ε d none n)
    (mask_volume f none hcut hJ))
  congr 2
  cases n with
  | zero => simpa only [gramLocalizedCollision,ite_true,activationWordMask,Option.not_mem_none,
      false_implies,implies_true,ite_true] using collision_fourth_eq_wick_sum (d:=d) (m:=m d) f 0
  | succ n => simpa [gramLocalizedCollision,activationWordMask] using suffix_fourth_eq_wick (d:=d) (m:=m d) ε f n

private theorem marked_localized_fourth_eq {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ) (n T : ℕ) :
    (∫ v : Fin m → Fin d → ℝ, let A := gramLocalizedCollision ε f (n+1) v - gramLocalizedCollision ε (shortInput T f) (n+1) v
      ((A*A.transpose)^2).trace ∂gaussianSample d m) =
        ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)),
          if activationWordMask ε d (some T) n X.trees then collisionFourthTerm d m C X else 0 := by
  cases n with
  | zero => simpa [gramLocalizedCollision,activationWordMask] using remainder_fourth_eq_marked_wick_sum (d:=d) (m:=m) T f 0
  | succ n => simpa [gramLocalizedCollision,activationWordMask] using suffix_remainder_fourth_eq_marked_wick (d:=d) (m:=m) ε T f n

/-- The same signed approximation for four copies each containing a tree above
the specified cutoff. The estimate is uniform in that cutoff. -/
theorem calibrated_marked_activation_fourth_sub_words {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hκ : exponent ε < 7/80) :
    ∀ᶠ d : ℕ in atTop, ∀ n T, n+1 < levels ε d →
      let f := retainedWith ε c (witness hε hu).size d
      |(∫ v : Fin (m d) → Fin d → ℝ, let A := gramLocalizedCollision ε f (n+1) v - gramLocalizedCollision ε (shortInput T f) (n+1) v
        ((A*A.transpose)^2).trace ∂gaussianSample d (m d)) - activationMinimumWords ε d (m d) n (some T) f| ≤
          2*(d:ℝ)^(-(11/10:ℝ)) := by
  filter_upwards [calibrated_activation_higher_fourth hε hu fam hκ,calibrated_profile_inputs hε hu fam]
    with d hh ⟨hd,_,_,_,hcut,_,_⟩ n T hJ f
  rw [marked_localized_fourth_eq]
  exact (masked_fourth_sub_minimum hd f (activationWordMask ε d (some T) n)
    (mask_volume f (some T) hcut hJ)).trans (hh n)

end EllipsoidFitting.Roadmap.ProfileEscape
