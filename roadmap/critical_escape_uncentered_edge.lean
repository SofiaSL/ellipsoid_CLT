import roadmap.critical_quarter_head_payment
import roadmap.critical_escape_anchored_edge
import roadmap.critical_escape_neighbor_subcritical_words

/-! # Full-horizon signed tree-word and retained edge bounds below degree exponent one eleventh

Every surviving minimum-deficit term is uncentered. The native head and tail
payments therefore reduce the effective count in the entire absolute stratum to
fourteen. Seven volume powers and four horizon powers suffice. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins HorizontalTasks
open private escape_length_decay from roadmap.critical_escape_minimum_stratum
open private sum_escape_with_first from roadmap.critical_escape_anchored_edge

/-- The filtered neighbor quartic with fourteen incidences contains the full absolute
minimum-deficit stratum, including the original sum over all centering sectors. -/
theorem volume_minimum_eq_fourteen_neighbor {d m n N : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ) :
    volumeStratumFourth 2 d m n N f = neighborSparseVolumeFourth 2 14 d m n N f := by
  unfold volumeStratumFourth neighborSparseVolumeFourth
  apply Finset.sum_congr rfl
  intro C _
  apply Finset.sum_congr rfl
  intro X _
  by_cases hw : collisionFourthTerm d m C X = 0
  · simp [hw]
  by_cases hz : (dimensionDeficit X.trees X.pattern).toNat = 2
  · have hz' : dimensionDeficit X.trees X.pattern = 2 := by omega
    have hc := ShortCollision.minimum_sector_eq_false (q:=2) hd C X hw hz'
    subst C
    have hsec : recoveredPatternSector X.trees (fun _ => false) (alternatingFlip 2) X.pattern := by
      by_contra hn
      exact hw (by simp [collisionFourthTerm,hn])
    have hk : tailNeighborExponent X.pattern (alternatingFlip 2) ≤ 14 :=
      uncentered_tailNeighborExponent_le (z:=2) hsec X.witness hz'
    simp [hz,hk]
  · simp [hz]

/-- Absolute minimum-deficit quartic, uniformly in the location of the trace. -/
theorem calibrated_minimum_volume_fourteen {ε p : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hκ : exponent ε < p) (hp : p ≤ 1/11) :
    ∀ᶠ d : ℕ in atTop, ∀ n, volumeStratumFourth 2 d (m d) n
      (suffixVolumeCap ε d ((witness hε hu).size d)) (retainedWith ε c (witness hε hu).size d) ≤ (d:ℝ)^(-4*p) := by
  obtain ⟨a,ha,hap⟩ := exists_between hκ
  have he := calibrated_neighbor_sparse_volume_fourth_at_scale (z:=2) (k:=14) (by decide) (by decide)
    hε hu fam ha (by linarith : a<1) (p:=p) (by norm_num; linarith)
  filter_upwards [he,eventually_gt_atTop (0:ℕ)] with d he hd n
  simpa only [volume_minimum_eq_fourteen_neighbor hd] using he n

/-- For every selection of volume-localized minimum-deficit tree words and patterns
the signed sum has a summable fourth-root bound throughout the range κ < 1/11. -/
theorem calibrated_signed_minimum_words_of_head_payment {ε : ℝ} (hε : 0<ε) (hu : ε<1/2)
    (hκ : exponent ε < 1/11) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    let f := retainedWith ε c S
    let N (d : ℕ) := suffixVolumeCap ε d (S d)
    Tendsto (fun d : ℕ => ∑ _s∈Finset.Ico 2 (levels ε d), (d:ℝ)^(-(1/11:ℝ))) atTop (𝓝 0) ∧
    ∀ᶠ d : ℕ in atTop, ∀ n, ∀ P : ∀ w : Fin (4*(n+2)) → (f d).support,
      TraceOverlapPattern (Shapes (fun i => (w i).val)) → Prop,
      (∀ w p, P w p → everyGroupVolume (N d) (alternatingFlip 2) (fun i => (w i).val) ∧
        (dimensionDeficit (fun i => (w i).val) p).toNat=2) →
      |selectedMinimumWordSum d (m d) (f d) P| ≤ ((d:ℝ)^(-(1/11:ℝ)))^4 := by
  intro S f N
  refine ⟨escape_length_decay hε hu hκ,?_⟩
  filter_upwards [calibrated_minimum_volume_fourteen hε hu fam hκ le_rfl,eventually_gt_atTop (0:ℕ)] with d H hd n P hP
  apply (selectedMinimumWordSum_abs_le hd (f d) P hP).trans ((H n).trans_eq ?_)
  rw [←Real.rpow_mul_natCast (Nat.cast_nonneg d)]
  congr 1
  norm_num

private theorem initial_volume_of_cutoff {d S : ℕ} {ε : ℝ} {f : DerivationTree →₀ ℝ}
    (hs : ∀ t∈f.support, t.cost ≤ S) (w : Fin (4*(0+2)) → f.support) :
    everyGroupVolume (n:=0) (suffixVolumeCap ε d S) (alternatingFlip 2) (fun a => (w a).val) := by
  have hS : 2*S+1 ≤ suffixVolumeCap ε d S := by
    apply Nat.cast_le (α:=ℝ).mp
    apply le_trans _ (Nat.le_ceil _)
    push_cast
    have hb : 0 ≤ wordCostBudget ε d (levels ε d) := by unfold wordCostBudget; positivity [witnessCutoff_pos]
    linarith [Nat.cast_nonneg (α:=ℝ) S]
  intro i
  let u := unflattenOriented (alternatingFlip 2) w i
  change 2*(u 0).val.cost+1 ≤ _ ∧ 2*(∑j : Fin 1,(u j.succ).val.cost)+1 ≤ _
  rw [Fin.sum_univ_one]
  exact ⟨(by have := hs _ (u 0).property; omega),(by have := hs _ (u (0 : Fin 1).succ).property; omega)⟩

private theorem initial_collision_of_head_payment {ε ρ : ℝ} (hρ : 0<ρ) (hε : 0<ε) (hu : ε<1/2)
    (hκ : exponent ε < 1/11) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) 1 v‖ ≤ ρ) := by
  obtain ⟨q,hq,hq'⟩ := exists_between hκ
  let S := (witness hε hu).size
  let f := retainedWith ε c S
  have hq0 := (exponent_pos hu).trans hq
  have hj := ((tendsto_rpow_atTop (by linarith : 0< q/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2
  have hfull : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s∈Finset.Ico 1 2, ‖randomCollisionPart (f d) s v‖ ≤ ρ) := by
    apply escape_of_fourth_power (J:=fun _ => 2) f hρ (show q/2< q by linarith) (by simpa using hj)
    filter_upwards [calibrated_minimum_volume_fourteen hε hu fam hq hq'.le,calibrated_higher_deficit_fourth hε hu fam hq hq',
      calibrated_profile_inputs hε hu fam] with d hmin hhi ⟨hd,_,_,_,hs,_,_⟩ n hn
    have hn0 : n=0 := by omega
    subst n
    have hJ : 1 < levels ε d := (by omega : 2 ≤ 12*degree ε d+2).trans (polynomialEscapeLength_ge _ _)
    apply (native_fourth_le_minimum_add_higher hd (f d)).trans
    have hle : (∑C : Fin 4 → Bool, ∑X : SupportedOriginalWickInput (f d) (4*(0+2)),
        if (dimensionDeficit X.trees X.pattern).toNat=2 then |collisionFourthTerm d (m d) C X| else 0) =
        volumeStratumFourth 2 d (m d) 0 (suffixVolumeCap ε d (S d)) (f d) := by
      unfold volumeStratumFourth
      apply Finset.sum_congr rfl
      intro C _
      apply Finset.sum_congr rfl
      intro X _
      have hv : everyGroupVolume (suffixVolumeCap ε d (S d)) (alternatingFlip 2) X.trees := initial_volume_of_cutoff hs X.1
      by_cases he : (dimensionDeficit X.trees X.pattern).toNat=2 <;> simp [he,hv]
    rw [hle,two_mul]
    exact add_le_add (hmin 0) (hhi 0 hJ)
  simpa only [show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide,Finset.sum_singleton] using hfull

/-- Full cumulative random escape, including the first positive location, for κ < 1/11. -/
theorem calibrated_positive_random_escape_of_head_payment {ρ ε : ℝ} (hρ : 0<ρ)
    (hε : 0<ε) (hu : ε<1/2) (hκ : exponent ε < 1/11)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s∈Finset.Ico 1 (levels ε d), ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) s v‖ ≤ ρ) := by
  by_cases hearly : exponent ε < 1/14
  · exact calibrated_positive_random_escape_of_boundary_neighbors hρ hε hu hearly fam
  have hr : 0 < ρ/3 := by positivity
  have hi := initial_collision_of_head_payment hr hε hu hκ fam
  have hs := calibrated_suffix_escape_of_volume_strata hr hε hu hκ (by norm_num) fam (by
    apply (eventually_all_finset _).mpr
    intro z hz
    obtain ⟨hz2,hz6⟩ := Finset.mem_Icc.mp hz
    by_cases htwo : z=2
    · subst z
      exact calibrated_minimum_volume_fourteen hε hu fam hκ le_rfl
    · apply calibrated_volume_stratum_fourth_with_boundary_neighbors hz2 hz6 hε hu fam hκ
      interval_cases z <;> norm_num at *)
  have he := calibrated_suffix_cost_sum_of_degree hε hu (by linarith : 1/16 ≤ exponent ε) fam
  apply ((hi.and he).and hs).mono
  have ht : Tendsto (fun d : ℕ => 3/(d:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [ht.eventually_le_const hr] with d hd v h
  let f := retainedWith ε c (witness hε hu).size d
  have hJ : 2 ≤ levels ε d := (by omega : 2 ≤ 12*degree ε d+2).trans (polynomialEscapeLength_ge _ _)
  exact sum_escape_with_first hJ (fun s => randomCollisionPart f s v) (fun s => suffixCostCollision ε f (s-2) v)
    h.1.1 (h.1.2.trans hd) h.2

/-- Gaussian spectral edge of the full retained matrix throughout 1/616 < κ < 1/11. -/
theorem calibrated_retained_edge_of_head_payment {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hlower : 1 < 616*exponent ε) (hκ : exponent ε < 1/11)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (evaluate v (retainedWith ε c (witness hε hu).size d)) (2+edgeMargin ε d)) :=
  calibrated_retained_edge_of_random hε hu hlower fam
    (calibrated_positive_random_escape_of_head_payment (by norm_num) hε hu hκ fam)

end EllipsoidFitting.Roadmap.ProfileEscape
