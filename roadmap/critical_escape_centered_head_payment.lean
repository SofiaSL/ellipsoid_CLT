import roadmap.critical_quarter_head_payment
import roadmap.critical_escape_three_anchored
import roadmap.critical_remainder_first_centering

/-! # The fourth escape deficit on all calibrated schedules

A surviving centered copy has a row present in its head, its first tail block,
and a third block. Row injectivity within each group makes the row exceptional
in both the head and the tail. Together with the uncentered head estimate this
bounds the effective incidence count by `6z+2` in every surviving sector.
-/

open Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin HorizontalChainMoments
  OriginalEstimatesProof OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
open private atPos centered_exceptional_row from roadmap.critical_remainder_first_centering

variable {n : ℕ} {ts : Fin (4*(n+2)) → DerivationTree} {p : TraceOverlapPattern (Shapes ts)}
  {C flip : Fin 4 → Bool}

/-- Distinct appearances of one quotient row lie in distinct groups. -/
private theorem row_appearance_groups (h : recoveredPatternSector ts C flip p) (s : Quotient p.square) :
    (appearanceBlocks p.square Sigma.fst s).card ≤ (nativeRowGroups flip s).card := by
  let A := appearanceBlocks p.square Sigma.fst s
  have inj : Set.InjOn (horizontalChainGroup (n:=n) flip) ↑A := by
    intro k hk l hl hg
    obtain ⟨a,ha,hs⟩ := (mem_appearanceBlocks_iff ..).mp hk
    obtain ⟨b,hb,ht⟩ := (mem_appearanceBlocks_iff ..).mp hl
    rw [←ha,←hb] at hg ⊢
    exact congrArg Sigma.fst (recoveredPatternSector_chain_row h a b hg (hs.trans ht.symm))
  rw [← Finset.card_image_of_injOn inj]
  apply Finset.card_le_card
  rintro u hu
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨a,ha,hs⟩ := (mem_appearanceBlocks_iff ..).mp hk
  exact (mem_vertexGroups ..).mpr ⟨a,hs,congrArg _ ha⟩

/-- Gaussian centering forces a prescribed row in both halves of the copy. -/
theorem centered_head_tail_row_pin (h : recoveredPatternSector ts C flip p)
    (W : OverlapWickWitness p)
    (hs : Disjoint (uniformBlockMarks (fun i => if C i then {none} else ∅))
      (wickIsolatedCopies (uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i))) W))
    (i : Fin 4) (hi : C i = true) :
    ∃ j, (i,true) ∈ (nativePinMembership (p:=p) flip).rows j ∧
      (i,false) ∈ (nativePinMembership (p:=p) flip).rows j := by
  obtain ⟨s,hex,h₀,h₁⟩ := centered_exceptional_row W h hs i hi
  have hthree : 3 ≤ (appearanceBlocks p.square Sigma.fst s).card := (Finset.mem_filter.mp hex).2
  obtain ⟨j,hj⟩ := (numberedClasses_range (nativeRowGroups (p:=p) flip) s).mpr
    (hthree.trans (row_appearance_groups h s))
  have at_group (k : Fin (n+2)) : horizontalChainGroup flip (atPos flip i k) = (i,decide (k=0)) := by
    cases hf : flip i <;> simp [horizontalChainGroup,atPos,orientedPairPosition,hf]
  have mem (k : Fin (n+2)) (hk : atPos flip i k ∈ appearanceBlocks p.square Sigma.fst s) :
      (i,decide (k=0)) ∈ nativeRowGroups flip s := by
    obtain ⟨a,ha,he⟩ := (mem_appearanceBlocks_iff ..).mp hk
    exact (mem_vertexGroups ..).mpr ⟨a,he,(congrArg (horizontalChainGroup flip) ha).trans (at_group k)⟩
  refine ⟨j,?_,?_⟩
  · change (i,true) ∈ nativeRowGroups flip (numberedClasses _ j)
    simpa [hj] using mem 0 h₀
  · change (i,false) ∈ nativeRowGroups flip (numberedClasses _ j)
    simpa [hj] using mem 1 h₁

/-- The `6z+2` neighbor bound includes the centered sectors that survive the
isolated-pair exclusion, at every deficit. -/
theorem live_tailNeighborExponent_of_head_payment {d m z : ℕ} {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2)))
    (hlive : collisionFourthTerm d m C X ≠ 0) (hz : dimensionDeficit X.trees X.pattern = z) :
    tailNeighborExponent X.pattern (alternatingFlip 2) ≤ 6*z+2 := by
  dsimp only [collisionFourthTerm] at hlive
  split_ifs at hlive with h
  · apply tailNeighborExponent_le_of_head_surplus h.1 X.witness hz
    intro i
    cases hi : C i with
    | false => exact uncentered_head_surplus_paid h.1 X.witness i hi
    | true =>
      obtain ⟨j,hhead,htail⟩ := centered_head_tail_row_pin h.1 X.witness h.2 i hi
      let M := nativePinMembership (p:=X.pattern) (alternatingFlip 2)
      have hh : 0 < rowCount M (i,true) := Fintype.card_pos_iff.mpr ⟨⟨j,hhead⟩⟩
      have ht : 0 < rowCount M (i,false) := Fintype.card_pos_iff.mpr ⟨⟨j,htail⟩⟩
      left
      change 3 ≤ min 3 (rowCount M (i,true) + colCount M (i,true)) +
        (rowCount M (i,true) + rowCount M (i,false))
      omega
  · exact (hlive rfl).elim

/-- Filtering at the actual head-payment cap preserves the entire absolute stratum. -/
theorem volume_stratum_eq_head_payment {z d m n N : ℕ} (hz : 0 < z) (f : DerivationTree →₀ ℝ) :
    volumeStratumFourth z d m n N f = neighborSparseVolumeFourth z (6*z+2) d m n N f := by
  unfold volumeStratumFourth neighborSparseVolumeFourth
  apply Finset.sum_congr rfl
  intro C _
  apply Finset.sum_congr rfl
  intro X _
  by_cases h : collisionFourthTerm d m C X = 0
  · simp [h]
  by_cases he : (dimensionDeficit X.trees X.pattern).toNat = z
  · have hdef : dimensionDeficit X.trees X.pattern = z := by omega
    simp [he,live_tailNeighborExponent_of_head_payment C X h hdef]
  · simp [he]

/-- The complete localized fourth trace pays `3z+1` powers of the volume;
summing fourth roots over the horizon costs the additional four. -/
theorem calibrated_volume_fourth_of_head_payment {z : ℕ} (hz2 : 2 ≤ z) (hz6 : z ≤ 6)
    {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) (hκ : exponent ε < p)
    (hp : (3*(z:ℝ)+5)*p ≤ (z:ℝ)-1) :
    ∀ᶠ d : ℕ in atTop, ∀ n, volumeStratumFourth z d (m d) n
      (suffixVolumeCap ε d ((witness hε hu).size d)) (retainedWith ε c (witness hε hu).size d) ≤ (d:ℝ)^(-4*p) := by
  obtain ⟨a,ha,hap⟩ := exists_between hκ
  have ha1 : a < 1 := by interval_cases z <;> norm_num at hp <;> linarith
  have hcost : 4*p+((6*z+2:ℕ):ℝ)/2*a < (z:ℝ)-1 := by
    push_cast
    have h := mul_lt_mul_of_pos_left hap (show 0 < 3*(z:ℝ)+1 by positivity)
    linarith only [h,hp]
  simpa only [volume_stratum_eq_head_payment (by omega : 0 < z)] using
    calibrated_neighbor_sparse_volume_fourth_at_scale (k:=6*z+2) hz2 hz6 hε hu fam ha ha1 hcost

private theorem abs_anchored_dense_le_volume {z T S d m n : ℕ} {ε : ℝ} (f : DerivationTree →₀ ℝ)
    (hs : ∀ t∈f.support, t.cost ≤ S) (hn : n+2 < levels ε d) :
    |anchoredDenseStratum z T ε d m n f| ≤
      volumeStratumFourth z d m (n+1) (suffixVolumeCap ε d S) f := by
  unfold anchoredDenseStratum volumeStratumFourth
  apply (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun C _ => ?_)
  apply (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun X _ => ?_)
  dsimp only
  split_ifs with h h' h'
  · rfl
  · exact (h' ⟨everySuffixFits_volume hs hn _ X.1 h.2.1.1,h.1⟩).elim
  · simp
  · simp

open private escape_length_decay from roadmap.critical_escape_minimum_stratum

/-- At a deficit meeting the head-payment inequality, the actual signed residual has
summable absolute fourth roots through the full horizon, uniformly in the long-tree cutoff. -/
theorem calibrated_anchored_deficit_summable {z : ℕ} (hz2 : 2 ≤ z) (hz6 : z ≤ 6)
    {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hbudget : (3*(z:ℝ)+5)*exponent ε < (z:ℝ)-1) (T : ℕ → ℕ) :
    let S := (witness hε hu).size
    let f := retainedWith ε c S
    ∃ p : ℝ, exponent ε < p ∧
      (∀ᶠ d : ℕ in atTop, ∀ s∈Finset.Ico 2 (levels ε d),
        |anchoredDenseStratum z (T d) ε d (m d) (s-2) (f d)| ≤ ((d:ℝ)^(-p))^4) ∧
      Tendsto (fun d : ℕ => ∑ _s∈Finset.Ico 2 (levels ε d), (d:ℝ)^(-p)) atTop (𝓝 0) := by
  intro S f
  let p := ((z:ℝ)-1)/(3*z+5)
  have hden : 0 < 3*(z:ℝ)+5 := by positivity
  have hp : exponent ε < p := (lt_div_iff₀ hden).mpr ((mul_comm ..).trans_lt hbudget)
  have he : (3*(z:ℝ)+5)*p = (z:ℝ)-1 := by dsimp [p]; field_simp
  refine ⟨p,hp,?_,escape_length_decay hε hu hp⟩
  filter_upwards [calibrated_volume_fourth_of_head_payment hz2 hz6 hε hu fam hp he.le,
    calibrated_profile_inputs hε hu fam] with d hd ⟨_,_,_,_,hS,_,_⟩ s hs
  obtain ⟨hs2,hsJ⟩ := Finset.mem_Ico.mp hs
  apply (abs_anchored_dense_le_volume (f d) hS (by omega : s-2+2 < levels ε d)).trans
  apply (hd (s-2+1)).trans_eq
  rw [←Real.rpow_mul_natCast (Nat.cast_nonneg d)]
  congr 1
  push_cast
  ring

/-- The explicit signed contribution outside both the endpoint and neighbor volume
budgets. At deficit two the remaining neighbor counts lie between 5 and 14, and
at deficit three between 17 and 20. -/
noncomputable def unpaidNeighborFourth (z T : ℕ) (ε : ℝ) (d m n : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*((n+1)+2)),
    let u := multiTailAnchorExponent X.pattern (alternatingFlip 2)
    let v := tailNeighborExponent X.pattern (alternatingFlip 2)
    if ((dimensionDeficit X.trees X.pattern).toNat=z ∧
      (everySuffixFits ε d (alternatingFlip 2) X.trees ∧ EveryCopyLong T (alternatingFlip 2) X.trees)) ∧
      ((z:ℝ)-1 ≤ (4+(u:ℝ)/2)*exponent ε ∧
        ((z:ℝ)-1 ≤ (4+(v:ℝ)/2)*exponent ε ∧ v∈Finset.Icc (12*z-19) (6*z+2)))
    then collisionFourthTerm d m C X else 0

open private exists_anchored_cutoff outside_budget_raw_dense split_signed from roadmap.critical_escape_three_anchored

private theorem dense_le_unpaid_add_neighbor {ε : ℝ} (hε : 0 < ε) {d m n z k S : ℕ} (hz : 2 ≤ z)
    (T : ℕ) (f : DerivationTree →₀ ℝ) (hs : ∀t∈f.support,t.cost ≤ S) (hn : n+2 < levels ε d)
    (hk : ∀ e ≤ 6*z+10, (4+(e:ℝ)/2)*exponent ε < (z:ℝ)-1 → e ≤ k) :
    anchoredDenseStratum z T ε d m n f ≤ unpaidNeighborFourth z T ε d m n f +
      neighborSparseVolumeFourth z k d m (n+1) (suffixVolumeCap ε d S) f := by
  unfold anchoredDenseStratum unpaidNeighborFourth neighborSparseVolumeFourth
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro C _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro X _
  dsimp only
  let flip := alternatingFlip 2
  let u := multiTailAnchorExponent X.pattern flip
  let v := tailNeighborExponent X.pattern flip
  let Z := (dimensionDeficit X.trees X.pattern).toNat=z
  let F := everySuffixFits ε d flip X.trees ∧ EveryCopyLong T flip X.trees
  let B := (z:ℝ)-1 ≤ (4+(u:ℝ)/2)*exponent ε
  let L := (z:ℝ)-1 ≤ (4+(v:ℝ)/2)*exponent ε
  let R := v∈Finset.Icc (12*z-19) (6*z+2)
  change (if Z ∧ F ∧ B then _ else 0) ≤ (if (Z ∧ F) ∧ (B ∧ L ∧ R) then _ else 0) + _
  simp only [←@and_assoc Z F B]
  apply split_signed _ And.left
  rintro hv ⟨hdz,hfit⟩ hb hl
  have hdef : dimensionDeficit X.trees X.pattern = z := by dsimp only [Z] at hdz; omega
  have hcap : v ≤ 6*z+2 := live_tailNeighborExponent_of_head_payment C X hv hdef
  have hsmall : ¬ L := by
    intro hbudget
    have hmin := outside_budget_raw_dense hz (le_refl v) hε hbudget
    exact hl ⟨hb,hbudget,Finset.mem_Icc.mpr ⟨by omega,hcap⟩⟩
  exact ⟨everySuffixFits_volume hs hn flip X.1 hfit.1,hdz,hk v (by omega) (lt_of_not_ge hsmall)⟩

/-- The terms removed by the neighbor-power test have a summable fourth-root price,
preserving cancellation in the remaining physically labeled signed sum. -/
theorem calibrated_anchored_of_unpaid_neighbor {z : ℕ} (hz : 2 ≤ z) (hz6 : z ≤ 6)
    {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) (T : ℕ → ℕ)
    (b : ℕ → ℕ → ℝ)
    (hb : ∀ᶠ d : ℕ in atTop, ∀ s∈Finset.Ico 2 (levels ε d), 0 ≤ b d s ∧
      unpaidNeighborFourth z (T d) ε d (m d) (s-2) (retainedWith ε c (witness hε hu).size d) ≤ (b d s)^4)
    (hlim : Tendsto (fun d => ∑s∈Finset.Ico 2 (levels ε d), b d s) atTop (𝓝 0)) :
    ∃ b' : ℕ → ℕ → ℝ, (∀ᶠ d : ℕ in atTop, ∀s∈Finset.Ico 2 (levels ε d), 0 ≤ b' d s ∧
      anchoredDenseStratum z (T d) ε d (m d) (s-2) (retainedWith ε c (witness hε hu).size d) ≤ (b' d s)^4) ∧
      Tendsto (fun d => ∑s∈Finset.Ico 2 (levels ε d), b' d s) atTop (𝓝 0) := by
  obtain ⟨k,p,hκ,hp,hpow,hk⟩ := exists_anchored_cutoff hz hε
  refine ⟨fun d s => b d s+(d:ℝ)^(-p),?_,?_⟩
  · filter_upwards [hb,calibrated_neighbor_sparse_volume_fourth_at_scale hz hz6 hε hu fam hκ hp
      (by nlinarith only [hpow] : 4*p+(k:ℝ)/2*p < (z:ℝ)-1),calibrated_profile_inputs hε hu fam]
      with d hd he ⟨hd₀,_,_,_,hs,_,_⟩ s hloc
    obtain ⟨hb₀,hb₄⟩ := hd s hloc
    obtain ⟨hs₂,hsJ⟩ := Finset.mem_Ico.mp hloc
    have hx := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) d) (-p)
    refine ⟨add_nonneg hb₀ hx,(dense_le_unpaid_add_neighbor hε hz (T d) _ hs (by omega : s-2+2 < levels ε d) hk).trans ?_⟩
    apply (add_le_add hb₄ (he (s-2+1))).trans
    rw [show (d:ℝ)^(-4*p) = ((d:ℝ)^(-p))^4 by rw [←Real.rpow_mul_natCast (Nat.cast_nonneg d)]; congr 1; ring]
    nlinarith only [mul_nonneg (pow_nonneg hb₀ 3) hx,mul_nonneg (sq_nonneg (b d s)) (sq_nonneg ((d:ℝ)^(-p))),
      mul_nonneg hb₀ (pow_nonneg hx 3)]
  · simp only [Finset.sum_add_distrib]
    simpa only [add_zero] using hlim.add (escape_length_decay hε hu hκ)

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion ProfileEscape

/-- The signed fourth-root estimate is needed at deficit two starting at κ = 1/11,
and at deficit three starting at κ = 1/7. -/
def TwoUnpaidAnchoredDeficits (T : ℕ → ℕ) (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∀ z∈Finset.Ico 2 (4:ℕ), (z:ℝ)-1 ≤ (3*(z:ℝ)+5)*exponent ε →
    ∃ b : ℕ → ℕ → ℝ, (∀ᶠ d : ℕ in atTop, ∀s∈Finset.Ico 2 (levels ε d), 0 ≤ b d s ∧
      unpaidNeighborFourth z (T d) ε d (m d) (s-2) (retainedWith ε c S d) ≤ (b d s)^4) ∧
    Tendsto (fun d => ∑s∈Finset.Ico 2 (levels ε d), b d s) atTop (𝓝 0)

/-- All positive window exponents follow from the two unpaid escape deficits
and the low-level and vertical estimates. The fourth deficit is paid at every schedule. -/
theorem criticalWindow_of_two_unpaid_anchored_deficits {α : ℝ} (hα : 0 ≤ α) (hpow : 57*α < 1)
    (low : OnCalibratedFamilies HorizontalTasks.SimultaneousLowGood)
    (escape : OnCalibratedFamilies (TwoUnpaidAnchoredDeficits (fun d : ℕ => ⌊(d:ℝ)^α⌋₊)))
    (base : OnCalibratedFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnCalibratedFamilies VerticalPolynomial.ReferencePairingTask) :
    ∀ ε : ℝ, 0 < ε → CriticalWindow ε := by
  apply criticalWindow_of_three_anchored_deficits hα hpow low _ base pairing
  intro ε hε hu hs m c fam z hz
  obtain ⟨hz2,hz5⟩ := Finset.mem_Ico.mp hz
  by_cases hpaid : (3*(z:ℝ)+5)*exponent ε < (z:ℝ)-1
  · obtain ⟨p,_,hp,hsum⟩ := calibrated_anchored_deficit_summable hz2 (by omega) hε hu fam hpaid
      (fun d : ℕ => ⌊(d:ℝ)^α⌋₊)
    refine ⟨fun d _ => (d:ℝ)^(-p),?_,hsum⟩
    filter_upwards [hp] with d hd s hloc
    exact ⟨by positivity,(le_abs_self _).trans (hd s hloc)⟩
  · have hfour : z ≠ 4 := by
      rintro rfl
      have hκ : exponent ε < 1/6 := by unfold exponent; linarith
      norm_num at hpaid
      linarith
    obtain ⟨b,hb,hlim⟩ := escape hε hu hs fam z (Finset.mem_Ico.mpr ⟨hz2,by omega⟩) (le_of_not_gt hpaid)
    exact calibrated_anchored_of_unpaid_neighbor hz2 (by omega) hε hu fam _ b hb hlim

end EllipsoidFitting.Roadmap
