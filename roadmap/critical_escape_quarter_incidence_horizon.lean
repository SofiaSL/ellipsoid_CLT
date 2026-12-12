import roadmap.critical_escape_outer_seam_budget
import roadmap.critical_escape_uncentered_minimum

/-! # Incidence-dependent location cutoffs at the quarter schedule

At deficit two, a quartic with at most `k` tail-adjusted incidences costs
`d^(-1+k/24+o(1))`. Its fourth roots sum to zero over the first `d^δ`
locations whenever `96δ+k<24`. The cutoffs can be applied simultaneously
to the signed sum. -/

open Filter Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
  VerticalTailVariance HorizontalTasks

/-- The absolute fourth-root decay exceeds any strict location exponent
`δ < (24-k)/96`, uniformly over the quartic locations. -/
theorem calibrated_quarter_incidence_decay {k : ℕ} (hk : k ≤ 22) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcost : 96*δ+(k:ℝ) < 24) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c) :
    ∃ p : ℝ, δ < p ∧ ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, anchoredSparseVolumeFourth 2 k d (m d) n
      (suffixVolumeCap (1/4) d ((witness (ε:=1/4) (by norm_num) (by norm_num)).size d))
      (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d) ≤ (d:ℝ)^(-4*p) := by
  let t := (24-96*δ-(k:ℝ))/1000
  have ht : 0< t := by dsimp [t]; linarith
  have hk' : (k:ℝ) ≤ 22 := by exact_mod_cast hk
  refine ⟨δ+t,by linarith,?_⟩
  apply calibrated_anchored_sparse_volume_fourth_at_scale (by decide) (by decide)
    (by norm_num) (by norm_num) fam (a:=1/12+t) (by norm_num [exponent]; linarith)
  · dsimp [t]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  · have hkt := mul_le_mul_of_nonneg_right hk' ht.le
    push_cast
    dsimp [t] at hkt ⊢
    nlinarith only [hcost,hkt]

open private escape_length_decay from roadmap.critical_escape_minimum_stratum

/-- Full-horizon absolute estimate for the newly paid part of the original
late remainder. At old incidence count 16, one doubly pinned tail suffices.
Old counts 17, 18, and 19 require two, three, and four such tails. -/
theorem calibrated_quarter_double_endpoint_subrange {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c) :
    let S := (witness (ε:=1/4) (by norm_num) (by norm_num)).size
    let f := retainedWith (1/4) c S
    ∃ p : ℝ, 1/12 < p ∧
      Tendsto (fun d : ℕ => ∑_s∈Finset.Ico 2 (levels (1/4) d), (d:ℝ)^(-p)) atTop (𝓝 0) ∧
      ∀ᶠ d : ℕ in atTop, ∀n : ℕ,
        (∑C : Fin 4 → Bool, ∑X : SupportedOriginalWickInput (f d) (4*(n+2)),
          let flip := alternatingFlip 2
          let e := tailAnchorExponent X.pattern flip
          let h := (Finset.univ.filter (fun i => TailJoinPinned X.pattern flip i ∧
            3 ≤ (nativeColGroups flip (tailOuterJoin X.pattern flip i)).card)).card
          if everyGroupVolume (suffixVolumeCap (1/4) d (S d)) flip X.trees ∧
            (dimensionDeficit X.trees X.pattern).toNat=2 ∧ 16 ≤ e ∧ e ≤ 15+h
          then |collisionFourthTerm d (m d) C X| else 0) ≤ (d:ℝ)^(-4*p) := by
  intro S f
  obtain ⟨p,hp,habs⟩ := calibrated_quarter_incidence_decay (k:=15) (δ:=1/12)
    (by decide) (by norm_num) (by norm_num) fam
  refine ⟨p,hp,escape_length_decay (by norm_num) (by norm_num) (by norm_num [exponent]; exact hp),?_⟩
  filter_upwards [habs] with d hd n
  apply le_trans _ (hd n)
  unfold anchoredSparseVolumeFourth
  apply Finset.sum_le_sum
  intro C _
  apply Finset.sum_le_sum
  intro X _
  dsimp only
  split_ifs with h h' h'
  · exact le_rfl
  · apply False.elim (h' ⟨h.1,h.2.1,?_⟩)
    rw [multiTailAnchorExponent_eq,Nat.sub_le_iff_le_add]
    exact h.2.2.2
  · exact abs_nonneg _
  · exact le_rfl

/-- In the previous inner-join count, one exceptional outer join covers counts
sixteen and seventeen over the full horizon. Two such joins cover counts
eighteen and nineteen as well. -/
theorem calibrated_quarter_outer_join_subrange {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c) :
    let S := (witness (ε:=1/4) (by norm_num) (by norm_num)).size
    let f := retainedWith (1/4) c S
    ∃ p : ℝ, 1/12 < p ∧
      Tendsto (fun d : ℕ => ∑ _s ∈ Finset.Ico 2 (levels (1/4) d), (d:ℝ)^(-p)) atTop (𝓝 0) ∧
      ∀ᶠ d : ℕ in atTop, ∀ n : ℕ,
        (∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput (f d) (4*(n+2)),
          let flip := alternatingFlip 2
          let inner := profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) flip) -
            (Finset.univ.filter (TailJoinPinned X.pattern flip)).card
          if everyGroupVolume (suffixVolumeCap (1/4) d (S d)) flip X.trees ∧
            (dimensionDeficit X.trees X.pattern).toNat=2 ∧ inner ≤ 15+2*outerSeamCount X.pattern
          then |collisionFourthTerm d (m d) C X| else 0) ≤ (d:ℝ)^(-4*p) := by
  intro S f
  obtain ⟨p,hp,habs⟩ := calibrated_quarter_incidence_decay (k:=15) (δ:=1/12)
    (by decide) (by norm_num) (by norm_num) fam
  refine ⟨p,hp,escape_length_decay (by norm_num) (by norm_num) (by norm_num [exponent]; exact hp),?_⟩
  filter_upwards [habs] with d hd n
  simpa only [anchoredSparseVolumeFourth, multiTailAnchorExponent_eq_inner_sub_outer, Nat.sub_le_iff_le_add]
    using hd n

/-- The physical deficit, suffix, long-copy, incidence, and location tests
on a single overlap pattern at the quarter schedule. -/
abbrev quarterIncidenceHorizonFits (δ : ℕ → ℝ) (T d s : ℕ)
    {ts : Fin (4*((s-2+1)+2)) → DerivationTree} (p : TraceOverlapPattern (Shapes ts)) : Prop :=
  let k := multiTailAnchorExponent p (alternatingFlip 2)
  ((dimensionDeficit ts p).toNat=2 ∧
    (everySuffixFits (1/4) d (alternatingFlip 2) ts ∧ EveryCopyLong T (alternatingFlip 2) ts) ∧
    k ∈ Finset.Icc 16 22) ∧ ⌊(d:ℝ)^(δ k)⌋₊ ≤ s

/-- The late, signed, all-uncentered remainder, with a separate lower
location cutoff for each tail-adjusted incidence count. -/
noncomputable def quarterIncidenceHorizonStratum (δ : ℕ → ℝ) (T d m s : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ X : SupportedOriginalWickInput f (4*((s-2+1)+2)),
    if quarterIncidenceHorizonFits δ T d s X.pattern then collisionFourthTerm d m (fun _ => false) X else 0

private noncomputable def sectorSum (δ : ℕ → ℝ) (T d m s : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*((s-2+1)+2)),
    let k := multiTailAnchorExponent X.pattern (alternatingFlip 2)
    if ((dimensionDeficit X.trees X.pattern).toNat=2 ∧
        (everySuffixFits (1/4) d (alternatingFlip 2) X.trees ∧ EveryCopyLong T (alternatingFlip 2) X.trees) ∧
        (2:ℝ)-1 ≤ (4+(k:ℝ)/2)*exponent (1/4)) ∧ ⌊(d:ℝ)^(δ k)⌋₊ ≤ s
    then collisionFourthTerm d m C X else 0


private theorem sectorSum_eq_uncentered (δ : ℕ → ℝ) (T d m s : ℕ) (hd : 0< d) (f : DerivationTree →₀ ℝ) :
    sectorSum δ T d m s f = quarterIncidenceHorizonStratum δ T d m s f := by
  unfold sectorSum quarterIncidenceHorizonStratum quarterIncidenceHorizonFits
  dsimp only
  rw [minimum_fourth_masked_eq_uncentered hd _ (fun _ h => h.1.1)]
  apply Finset.sum_congr rfl
  intro X _
  by_cases hv : collisionFourthTerm d m (fun _ => false) X = 0
  · simp [hv]
  by_cases hz : (dimensionDeficit X.trees X.pattern).toNat=2
  · have he := live_multiTailAnchorExponent_le (fun _ => false) X hv (z:=2) (by omega)
    have hbudget : ((2:ℝ)-1 ≤ (4+(multiTailAnchorExponent X.pattern (alternatingFlip 2):ℝ)/2)*exponent (1/4)) ↔
        multiTailAnchorExponent X.pattern (alternatingFlip 2) ∈ Finset.Icc 16 22 := by
      simpa only [Nat.cast_ofNat,Finset.mem_Icc,eq_self,true_and] using
        (quarter_anchor_budget_iff (by decide : 2≤2) (by decide : 2≤4) he)
    simp only [hbudget]
  · simp [hz]

private theorem quarter_split_incidence_horizon (δ : ℕ → ℝ) {T d m S s : ℕ}
    (hd : 0< d) (f : DerivationTree →₀ ℝ) (hs : ∀t∈f.support,t.cost ≤ S) (hs2 : 2 ≤ s) (hJ : s < levels (1/4) d) :
    anchoredDenseStratum 2 T (1/4) d m (s-2) f ≤ quarterIncidenceHorizonStratum δ T d m s f +
      ∑k∈Finset.Icc 16 22, if s < ⌊(d:ℝ)^(δ k)⌋₊ then
        anchoredSparseVolumeFourth 2 k d m (s-2+1) (suffixVolumeCap (1/4) d S) f else 0 := by
  let K := Finset.Icc 16 22
  let q (k : ℕ) (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*((s-2+1)+2))) :=
    if s < ⌊(d:ℝ)^(δ k)⌋₊ ∧ everyGroupVolume (suffixVolumeCap (1/4) d S) (alternatingFlip 2) X.trees ∧
      (dimensionDeficit X.trees X.pattern).toNat=2 ∧ multiTailAnchorExponent X.pattern (alternatingFlip 2) ≤ k
    then |collisionFourthTerm d m C X| else 0
  have hq k C X : 0 ≤ q k C X := by dsimp [q]; split_ifs <;> simp
  have heq : (∑k∈K, if s < ⌊(d:ℝ)^(δ k)⌋₊ then
        anchoredSparseVolumeFourth 2 k d m (s-2+1) (suffixVolumeCap (1/4) d S) f else 0) =
        ∑ C, ∑ X, ∑k∈K, q k C X := by
    calc
      _ = ∑k∈K, ∑ C, ∑ X, q k C X := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases he : s < ⌊(d:ℝ)^(δ k)⌋₊
        · simp [he,q,anchoredSparseVolumeFourth]
        · simp [he,q]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro C _
        rw [Finset.sum_comm]
  rw [heq]
  rw [←sectorSum_eq_uncentered δ _ _ _ _ hd]
  unfold anchoredDenseStratum sectorSum
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro C _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro X _
  dsimp only
  have h0 : 0 ≤ ∑k∈K, q k C X := Finset.sum_nonneg fun k _ => hq k C X
  split_ifs with h hl hl
  · linarith
  · let k := multiTailAnchorExponent X.pattern (alternatingFlip 2)
    by_cases hv : collisionFourthTerm d m C X=0
    · simpa [hv] using h0
    have he := live_multiTailAnchorExponent_le C X hv (z:=2) (by have := h.1; omega)
    obtain ⟨_,hk0,hk1⟩ := (quarter_anchor_budget_iff (by decide : 2≤2) (by decide) he).mp h.2.2
    have hmem : k∈K := Finset.mem_Icc.mpr ⟨hk0,hk1⟩
    have hcut : s < ⌊(d:ℝ)^(δ k)⌋₊ := lt_of_not_ge fun hn => hl ⟨h,hn⟩
    have hfit := everySuffixFits_volume hs (show s-2+2 < levels (1/4) d by omega) (alternatingFlip 2) X.1 h.2.1.1
    have hterm : q k C X = |collisionFourthTerm d m C X| := ite_eq_left ⟨hcut,hfit,h.1,le_rfl⟩
    rw [zero_add]
    exact (le_abs_self _).trans (hterm ▸ Finset.single_le_sum (fun j _ => hq j C X) hmem)
  · exact (h hl.1).elim
  · simpa using h0


private theorem location_weight_tendsto {δ p : ℝ} (hp : δ < p) (L J : ℕ → ℕ) :
    Tendsto (fun d : ℕ => ∑s∈Finset.Ico (L d) (J d), if s < ⌊(d:ℝ)^δ⌋₊ then (d:ℝ)^(-p) else 0)
      atTop (𝓝 0) := by
  have hdecay := (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply squeeze_zero' (.of_forall fun d => Finset.sum_nonneg fun s _ => by split_ifs <;> positivity) _ hdecay
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  let j := ⌊(d:ℝ)^δ⌋₊
  have hc : ((Finset.Ico (L d) (J d)).filter (·< j)).card ≤ j :=
    (Finset.card_le_card (show (Finset.Ico (L d) (J d)).filter (·< j) ⊆ Finset.range j from
      fun _ hs => Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)).trans_eq (Finset.card_range _)
  rw [Finset.sum_ite,Finset.sum_const,Finset.sum_const_zero,add_zero,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.rpow_nonneg hd'.le δ)))
    (Real.rpow_nonneg hd'.le (-p))).trans_eq
  rw [←Real.rpow_add hd']
  dsimp only [Function.comp_apply]
  congr 1
  ring

/-- The signed task may use a different lower location cutoff for each
tail-adjusted incidence count, in addition to the common early-location cutoff. -/
theorem calibrated_quarter_escape_of_incidence_horizons {α β : ℝ} (hα : 0 ≤ α) (hpow : 57*α < 1)
    (hβ : 0 ≤ β) (hβ' : β < 1/28) (δ : ℕ → ℝ)
    (hδ : ∀k∈Finset.Icc 16 22, 0 ≤ δ k ∧ 96*δ k+(k:ℝ)<24)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c)
    (b : ℕ → ℕ → ℝ)
    (hb : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d), 0 ≤ b d s ∧
      quarterIncidenceHorizonStratum δ ⌊(d:ℝ)^α⌋₊ d (m d) s
        (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d) ≤ (b d s)^4)
    (hlim : Tendsto (fun d : ℕ => ∑s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d),b d s) atTop (𝓝 0)) :
    RandomEscapeGood (1/4) m c (witness (ε:=1/4) (by norm_num) (by norm_num)).size := by
  let K := Finset.Icc 16 22
  let S := (witness (ε:=1/4) (by norm_num) (by norm_num)).size
  let N d := suffixVolumeCap (1/4) d (S d)
  let f := retainedWith (1/4) c S
  let L (d : ℕ) := max 2 ⌊(d:ℝ)^β⌋₊
  have per (k : ℕ) (hk : k∈K) := calibrated_quarter_incidence_decay (Finset.mem_Icc.mp hk).2
    (hδ k hk).1 (hδ k hk).2 fam
  let p (k : ℕ) := if hk : k∈K then (per k hk).choose else 0
  have hp k (hk : k∈K) : δ k < p k := by simpa [p,hk] using (per k hk).choose_spec.1
  have hdec : ∀ᶠ d : ℕ in atTop, ∀k∈K, ∀n, anchoredSparseVolumeFourth 2 k d (m d) n (N d) (f d) ≤ (d:ℝ)^(-4*p k) := by
    apply (eventually_all_finset _).mpr
    intro k hk
    simpa [p,hk,N,f,S] using (per k hk).choose_spec.2
  let w (k d s : ℕ) := if s < ⌊(d:ℝ)^(δ k)⌋₊ then (d:ℝ)^(-p k) else 0
  let B (d s : ℕ) := b d s+∑k∈K,w k d s
  have hw k d s : 0 ≤ w k d s := by dsimp [w]; split_ifs <;> positivity
  apply calibrated_quarter_escape_of_late_anchored_minimum hα hpow hβ hβ' fam (fun d s => 2*B d s)
  · filter_upwards [hb,hdec,calibrated_profile_inputs (by norm_num) (by norm_num) fam] with
      d hb hd ⟨hd0,_,_,_,hs,_,_⟩ s hloc
    obtain ⟨hb0,hb4⟩ := hb s hloc
    obtain ⟨hsL,hsJ⟩ := Finset.mem_Ico.mp hloc
    have hwb : b d s ≤ B d s := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hw k d s)
    have hB : 0 ≤ B d s := hb0.trans hwb
    refine ⟨by positivity,(quarter_split_incidence_horizon δ hd0 (f d) hs ((le_max_left ..).trans hsL) hsJ).trans ?_⟩
    have hsum := Finset.sum_le_sum (s:=K) (fun k hk => show
        (if s < ⌊(d:ℝ)^(δ k)⌋₊ then anchoredSparseVolumeFourth 2 k d (m d) (s-2+1) (N d) (f d) else 0) ≤ (B d s)^4 by
      have hle : w k d s ≤ B d s := (Finset.single_le_sum (fun j _ => hw j d s) hk).trans (le_add_of_nonneg_left hb0)
      apply le_trans _ (pow_le_pow_left₀ (hw k d s) hle 4)
      dsimp only [w]
      split_ifs
      · apply (hd k hk _).trans_eq
        rw [←Real.rpow_mul_natCast (Nat.cast_nonneg d)]
        congr 1
        ring
      · simp)
    apply (add_le_add (hb4.trans (pow_le_pow_left₀ hb0 hwb 4)) hsum).trans
    rw [Finset.sum_const,show K.card = 7 by decide,nsmul_eq_mul,mul_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [pow_nonneg hB 4]
  · have ht := tendsto_finsetSum K (fun k hk => location_weight_tendsto (hp k hk) L (levels (1/4)))
    simp only [Finset.sum_const_zero] at ht
    have he (d : ℕ) : (∑s∈Finset.Ico (L d) (levels (1/4) d), 2*B d s) =
        2*((∑s∈Finset.Ico (L d) (levels (1/4) d), b d s)+∑k∈K,∑s∈Finset.Ico (L d) (levels (1/4) d),w k d s) := by
      dsimp only [B]; rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_comm (s:=Finset.Ico _ _) (t:=K)]
    change Tendsto (fun d => ∑s∈Finset.Ico (L d) (levels (1/4) d), 2*B d s) _ _
    simpa only [he,w,add_zero,mul_zero] using (hlim.add ht).const_mul 2

end EllipsoidFitting.Roadmap.ProfileEscape
