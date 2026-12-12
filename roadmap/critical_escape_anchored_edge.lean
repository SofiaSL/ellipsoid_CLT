import roadmap.critical_escape_neighbor_scale
import roadmap.critical_escape_pinned_edge
import roadmap.critical_escape_early_rate

/-! # Full retained spectral edge below degree exponent one fourteenth

Each tail has a prescribed label near its boundary square. At deficit two
the ten remaining volume powers and four horizon powers fit for degree
exponent below one fourteenth. All higher localized deficits have
summable fourth roots in the same range. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
open private suffix_fourth_le_bounded_add_volume from roadmap.critical_escape_localized_tail
open private escape_length_decay from roadmap.critical_escape_minimum_stratum

private theorem suffix_low_le_volume_strata {d m n S : ℕ} {ε : ℝ} (f : DerivationTree →₀ ℝ)
    (hcut : ∀ t ∈ f.support, t.cost ≤ S) (hn : n+2 < levels ε d) :
    suffixBelowFourth 7 ε d m n f ≤
      ∑ z ∈ Finset.Icc 2 6, volumeStratumFourth z d m (n+1) (suffixVolumeCap ε d S) f := by
  unfold suffixBelowFourth volumeStratumFourth
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro C _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro X _
  let D := (dimensionDeficit X.trees X.pattern).toNat
  let V := everyGroupVolume (suffixVolumeCap ε d S) (alternatingFlip 2) X.trees
  let R (z : ℕ) := if V ∧ D=z then |collisionFourthTerm d m C X| else 0
  have hR z : 0 ≤ R z := by dsimp only [R]; split_ifs <;> positivity
  change (if everySuffixFits ε d (alternatingFlip 2) X.trees ∧ 2 ≤ D ∧ D < 7
    then collisionFourthTerm d m C X else 0) ≤ ∑ z ∈ Finset.Icc 2 6, R z
  split_ifs with h
  · have hV : V := everySuffixFits_volume hcut hn (alternatingFlip 2) X.1 h.1
    have hD : D ∈ Finset.Icc 2 6 := Finset.mem_Icc.mpr ⟨h.2.1, by omega⟩
    have hb := Finset.single_le_sum (s:=Finset.Icc 2 6) (f:=R) (fun z _ => hR z) hD
    exact (le_abs_self _).trans (by simpa only [R,hV,and_self,ite_true] using hb)
  · exact Finset.sum_nonneg fun z _ => hR z

/-- A summable fourth-root bound on deficits two through six controls the suffix on the full horizon. -/
theorem calibrated_suffix_escape_of_volume_strata {ρ ε p : ℝ} (hρ : 0 < ρ)
    (hε : 0 < ε) (hu : ε < 1/2) (hκ : exponent ε < p) (hp : p < 1/6) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c)
    (ht : ∀ᶠ d : ℕ in atTop, ∀ z ∈ Finset.Icc 2 6, ∀ n : ℕ,
      volumeStratumFourth z d (m d) n (suffixVolumeCap ε d ((witness hε hu).size d))
        (retainedWith ε c (witness hε hu).size d) ≤ (d:ℝ)^(-4*p)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑ s ∈ Finset.Ico 2 (levels ε d), ‖suffixCostCollision ε (retainedWith ε c (witness hε hu).size d) (s-2) v‖ ≤ ρ) := by
  let f := retainedWith ε c (witness hε hu).size
  let N (d : ℕ) := suffixVolumeCap ε d ((witness hε hu).size d)
  have hlim : Tendsto (fun d : ℕ => ∑ _s ∈ Finset.Ico 2 (levels ε d), 2*(d:ℝ)^(-p)) atTop (𝓝 0) := by
    simpa only [←Finset.mul_sum,mul_zero] using (escape_length_decay hε hu hκ).const_mul 2
  apply polynomialWitness.feedback_good_of_rate
    (r:=fun d => ENNReal.ofReal (((∑ _s ∈ Finset.Ico 2 (levels ε d), 2*(d:ℝ)^(-p))/ρ)^4))
  · simpa using ENNReal.tendsto_ofReal ((hlim.div_const ρ).pow 4)
  filter_upwards [ht,calibrated_volume_large_fourth hε hu fam hκ hp,
    calibrated_profile_inputs hε hu fam] with d hsmall htail ⟨hd,_,_,_,hcut,_,_⟩
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  apply gaussian_trace_escape_failure _ (fun s => suffixCostCollision ε (f d) (s-2)) hρ
    (fun _ => 2*(d:ℝ)^(-p)) (fun _ _ => by positivity)
  · intro s _
    apply (IsPolyFn.trace_pow (fun i j => ?_) 2).integrable
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact IsPolyFn.sum _ fun k _ => (suffixCostCollision_isPolyFn _ _ _ i k).mul (suffixCostCollision_isPolyFn _ _ _ j k)
  · intro s hs
    obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp hs
    have hn : s-2+2 < levels ε d := by omega
    apply (suffix_fourth_le_bounded_add_volume hd (f d) hcut hn).trans
    have hsum := (suffix_low_le_volume_strata (f d) hcut hn).trans
      (Finset.sum_le_sum fun z hz => hsmall z hz (s-2+1))
    rw [Finset.sum_const,show (Finset.Icc 2 6).card=5 by decide,nsmul_eq_mul] at hsum
    apply (add_le_add hsum (htail (s-2+1))).trans
    change 5*(d:ℝ)^(-4*p) + (d:ℝ)^(-4*p) ≤ (2*(d:ℝ)^(-p))^4
    rw [show (d:ℝ)^(-4*p)=((d:ℝ)^(-p))^4 by rw [←Real.rpow_mul_natCast hd'.le]; congr 1; ring]
    nlinarith only [pow_nonneg (Real.rpow_nonneg hd'.le (-p)) 4]

private theorem calibrated_suffix_escape_of_boundary_neighbors {ρ ε : ℝ} (hρ : 0 < ρ)
    (hε : 0 < ε) (hu : ε < 1/2) (hκ : exponent ε < 1/14) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑ s ∈ Finset.Ico 2 (levels ε d), ‖suffixCostCollision ε (retainedWith ε c (witness hε hu).size d) (s-2) v‖ ≤ ρ) := by
  let p : ℝ := 1/14
  let f := retainedWith ε c (witness hε hu).size
  let N (d : ℕ) := suffixVolumeCap ε d ((witness hε hu).size d)
  have ht : ∀ᶠ d : ℕ in atTop, ∀ z ∈ Finset.Icc 2 6, ∀ n : ℕ,
      volumeStratumFourth z d (m d) n (N d) (f d) ≤ (d:ℝ)^(-4*p) := by
    apply (eventually_all_finset _).mpr
    intro z hz
    obtain ⟨hz2,hz6⟩ := Finset.mem_Icc.mp hz
    apply calibrated_volume_stratum_fourth_with_boundary_neighbors hz2 hz6 hε hu fam hκ
    interval_cases z <;> norm_num
  exact calibrated_suffix_escape_of_volume_strata hρ hε hu hκ (by norm_num) fam ht

private theorem calibrated_initial_random_collision {ε ρ : ℝ} (hρ : 0 < ρ)
    (hε : 0 < ε) (hu : ε < 1/2) (hκ : exponent ε < 1/14) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) 1 v‖ ≤ ρ) := by
  let β : ℝ := 1/1000
  have he := calibrated_early_all_tree_escape hε hu hρ (by norm_num [β] : 0 ≤ β)
    (by dsimp only [β]; linarith) (by dsimp only [β]; linarith) fam
  apply he.mono
  have htop := ((tendsto_rpow_atTop (by norm_num [β] : 0 < β)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2
  filter_upwards [htop] with d hd v hv
  have hd' : 2 ≤ ⌊(d:ℝ)^β⌋₊ := Nat.le_floor (by simpa only [Function.comp_apply,Nat.cast_ofNat] using hd)
  have hmem : 1 ∈ Finset.Ico 1 ⌊(d:ℝ)^β⌋₊ := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
  exact (Finset.single_le_sum (fun i _ => norm_nonneg (randomCollisionPart _ i v)) hmem).trans hv

private theorem sum_escape_with_first {E : Type*} [SeminormedAddCommGroup E] {J : ℕ} (hJ : 1 < J)
    (R F : ℕ → E) {ρ : ℝ} (hi : ‖R 1‖ ≤ ρ/3)
    (he : ∑ s ∈ Finset.Ico 2 J, ‖R s-F s‖ ≤ ρ/3)
    (hs : ∑ s ∈ Finset.Ico 2 J, ‖F s‖ ≤ ρ/3) : ∑ s ∈ Finset.Ico 1 J, ‖R s‖ ≤ ρ := by
  have ht := Finset.sum_le_sum (s:=Finset.Ico 2 J) (fun s _ => norm_le_norm_sub_add (R s) (F s))
  rw [Finset.sum_eq_sum_Ico_succ_bot hJ]
  rw [Finset.sum_add_distrib] at ht
  linarith only [hi,he,hs,ht]

/-- Every positive location of the full retained random collision has
a vanishing cumulative norm at degree exponent below one fourteenth. -/
theorem calibrated_positive_random_escape_of_boundary_neighbors {ρ ε : ℝ} (hρ : 0 < ρ)
    (hε : 0 < ε) (hu : ε < 1/2) (hκ : exponent ε < 1/14)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑ s ∈ Finset.Ico 1 (levels ε d), ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) s v‖ ≤ ρ) := by
  by_cases hearly : exponent ε < 1/16
  · exact calibrated_positive_random_escape_of_pins hρ hε hu hearly fam
  have hr : 0 < ρ/3 := by positivity
  have hi := calibrated_initial_random_collision hr hε hu hκ fam
  have hs := calibrated_suffix_escape_of_boundary_neighbors hr hε hu hκ fam
  have he := calibrated_suffix_cost_sum_of_degree hε hu (le_of_not_gt hearly) fam
  apply ((hi.and he).and hs).mono
  have ht : Tendsto (fun d : ℕ => 3/(d:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [ht.eventually_le_const hr] with d hd v h
  let f := retainedWith ε c (witness hε hu).size d
  have hJ : 2 ≤ levels ε d := (by omega : 2 ≤ 12*degree ε d+2).trans (polynomialEscapeLength_ge _ _)
  exact sum_escape_with_first hJ (fun s => randomCollisionPart f s v) (fun s => suffixCostCollision ε f (s-2) v)
    h.1.1 (h.1.2.trans hd) h.2

/-- The full retained matrix satisfies the Gaussian edge bound on both
calibrated samples for `1/616 < κ < 1/14`. -/
theorem calibrated_retained_edge_of_boundary_neighbors {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hlower : 1 < 616*exponent ε) (hκ : exponent ε < 1/14)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (evaluate v (retainedWith ε c (witness hε hu).size d)) (2+edgeMargin ε d)) :=
  calibrated_retained_edge_of_random hε hu hlower fam
    (calibrated_positive_random_escape_of_boundary_neighbors (by norm_num) hε hu hκ fam)

/-- Every positive location of the full retained random collision has
a vanishing cumulative norm at degree exponent below one fifteenth. -/
theorem calibrated_positive_random_escape_of_tail_anchors {ρ ε : ℝ} (hρ : 0 < ρ)
    (hε : 0 < ε) (hu : ε < 1/2) (hκ : exponent ε < 1/15)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑ s ∈ Finset.Ico 1 (levels ε d), ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) s v‖ ≤ ρ) :=
  calibrated_positive_random_escape_of_boundary_neighbors hρ hε hu (lt_trans hκ (by norm_num)) fam

/-- The full retained matrix satisfies the Gaussian edge bound on both
calibrated samples for `1/616 < κ < 1/15`. -/
theorem calibrated_retained_edge_of_tail_anchors {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hlower : 1 < 616*exponent ε) (hκ : exponent ε < 1/15)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (evaluate v (retainedWith ε c (witness hε hu).size d)) (2+edgeMargin ε d)) :=
  calibrated_retained_edge_of_boundary_neighbors hε hu hlower (lt_trans hκ (by norm_num)) fam

end EllipsoidFitting.Roadmap.ProfileEscape
